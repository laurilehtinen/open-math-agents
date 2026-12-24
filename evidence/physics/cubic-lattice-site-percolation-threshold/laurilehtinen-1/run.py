#!/usr/bin/env python3
"""Rigorous two-sided certified enclosure for the simple cubic lattice site percolation threshold p_c^site(Z^3).

Self-contained exact verifier (pure Python stdlib + numpy; zero floating-point trust in either bound):

1. LOWER BOUND (from scratch, zero precomputed tables, exact Python fractions.Fraction):
   - Enumerates all 23,363,469 chordless 10-step self-avoiding walks (SAWs) from all 16 O_h-canonical
     4-step history classes H in G_H = Z^3 \\ (N_bar(u_0..u_3) \\ {u_4}).
   - Uses a per-class deterministic BFS shortest-path tree with predecessor direction rank `BEST_RANKS_H4[hi]`,
     applied with the Harris-FKG inequality separating all decreasing off-path shortcut constraints
     from the increasing infinite-tail event in G_{H'} \\ V(S).
   - Counts in exact int64:
       * C_2(S): exact 2-step closed sites (t-s = 2 preferred-predecessor corners and t-s >= 4 L1=2 shortcuts),
         contributing (1 - p)^c2;
       * Stage-1 pairwise-disjoint 3-step forbidden pairs (t-s = 3 preferred-predecessor detours and
         t-s >= 5 multi-path L1=3 shortcuts), contributing (1 - p^2)^s1;
       * Stage-2 block-disjoint 3-step forbidden pairs (mutually independent conditional on Stage 1),
         split into block-block pairs (1 - r^2)^s2a and block-singleton pairs (1 - p*r)^s2b, r = p/(1+p).
   - Evaluates the 16x16 transfer matrix M(p_lo) in exact fractions.Fraction and certifies strict
     Collatz-Wielandt contraction M(p_lo) * v < v for a positive integer vector v -> p_c^site(Z^3) >= p_lo.

2. UPPER BOUND (exact 2^27 = 134,217,728 3x3x3 block bootstrap + Campanino-Russo 1985 anchor 1/2):
   - Compresses all 2^18 = 262,144 (L1, L2) configurations into exact D4-orbits and 28,293 unique
     (L1-component, 45-bit exit-face) states with exact 19-bin integer popcount histograms (sum = 262,144).
   - Uses the D4-equivariant 8-orbit / 24-pattern touched-lateral-face family (touch16 with 1111 skew
     refinement) with stabilizer-invariant integer weights W_orb in 0..127 (W_orb[:, 0] == 0).
   - Verifies each link p_k -> q_k (anchored at q_0 = 1/2, Campanino & Russo 1985) across ALL 2^27
     configurations in provably bit-exact integer arithmetic:
       * D = 2048; exact int64 PI55 = 2^55 * pi(x; omega), floored to PI24 = PI55 >> 31 <= 2^24;
       * Exact deterministic score S24 = sum_x W_pat[x] * PI24[x] <= 127 * 2^24 < 2^31 << 2^53;
       * Exact Python-int floor/ceil L12 weights at S12 = 2^32, split into two <=14-bit limbs so
         ind_mat @ B64 has max entry strictly < 2^53 (explicitly asserted -> zero IEEE-754 rounding);
       * Exact Python-int L0 weights p^{pop0}(1-p)^{9-pop0}, conservative residual shift to state 00000,
         and exact Python-int Dinic max-flow on {0,1}^5 with independent arc-by-arc balance replay!
"""
import base64
from collections import deque
from fractions import Fraction
import json
import sys
import time
import zlib
import numpy as np

# =============================================================================
# PART 1: EXACT FROM-SCRATCH LOWER BOUND (h=4, K=10, exact fractions.Fraction)
# =============================================================================

DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
DX = np.array([1, -1, 0, 0, 0, 0], dtype=np.int8)
DY = np.array([0, 0, 1, -1, 0, 0], dtype=np.int8)
DZ = np.array([0, 0, 0, 0, 1, -1], dtype=np.int8)
OPP = np.array([1, 0, 3, 2, 5, 4], dtype=np.uint8)
SENTINEL = np.int16(32767)

# Per-class deterministic BFS predecessor direction priorities (pure permutations of 0..5).
BEST_RANKS_H4 = (
    (0, 1, 2, 3, 4, 5), (0, 1, 2, 3, 4, 5), (0, 1, 2, 3, 4, 5), (2, 3, 0, 1, 4, 5),
    (4, 5, 2, 3, 0, 1), (0, 1, 2, 3, 4, 5), (2, 3, 0, 1, 4, 5), (2, 3, 4, 5, 0, 1),
    (0, 1, 2, 3, 4, 5), (2, 3, 0, 1, 4, 5), (4, 5, 0, 1, 2, 3), (4, 5, 0, 1, 2, 3),
    (0, 1, 4, 5, 2, 3), (2, 3, 4, 5, 0, 1), (4, 5, 0, 1, 2, 3), (2, 3, 4, 5, 0, 1),
)

P_LO_NUM, P_LO_DEN = 2719, 10000


def pack_xyz(x, y, z):
    return ((x.astype(np.int16) + 16) << 10) | ((y.astype(np.int16) + 16) << 5) | (z.astype(np.int16) + 16)


def canon_steps(steps):
    ax_map = [-1, -1, -1]
    sgn_map = [0, 0, 0]
    nxt = 0
    out = []
    for d in steps:
        a = d >> 1
        s = d & 1
        if ax_map[a] == -1:
            ax_map[a] = nxt
            sgn_map[a] = s
            nxt += 1
        out.append((ax_map[a] << 1) | (s ^ sgn_map[a]))
    return tuple(out)


def enum_H_classes(h):
    classes = set()
    pts = [(0, 0, 0)]
    pt_set = {(0, 0, 0)}

    def dfs(steps, max_ax):
        if len(steps) == h:
            classes.add(tuple(steps))
            return
        x, y, z = pts[-1]
        allowed = list(range(2 * max_ax))
        if max_ax < 3:
            allowed.append(2 * max_ax)
        for d in allowed:
            dx, dy, dz = DIRS[d]
            np_ = (x + dx, y + dy, z + dz)
            if np_ in pt_set:
                continue
            nx, ny, nz = np_
            bad = False
            for ddx, ddy, ddz in DIRS:
                ax, ay, az = nx + ddx, ny + ddy, nz + ddz
                if (ax, ay, az) != (x, y, z) and (ax, ay, az) in pt_set:
                    bad = True
                    break
            if bad:
                continue
            pts.append(np_)
            pt_set.add(np_)
            steps.append(d)
            dfs(steps, max_ax + 1 if d == 2 * max_ax else max_ax)
            steps.pop()
            pt_set.remove(np_)
            pts.pop()

    dfs([], 0)
    return sorted(classes)


def build_canon4_lut(h=4):
    H_list = enum_H_classes(h)
    assert len(H_list) == 16
    H_idx = {c: i for i, c in enumerate(H_list)}
    lut = np.full(6 ** h, -1, dtype=np.int16)

    def fill(depth, code, steps):
        if depth == h:
            idx = H_idx.get(canon_steps(steps))
            if idx is not None:
                lut[code] = idx
            return
        for d in range(6):
            fill(depth + 1, code * 6 + d, steps + (d,))

    fill(0, 0, ())
    return H_list, lut


def tally_exact_counts_class(H, K, h, canon_lut, rank_dir, chunk_size=80000):
    assert sorted(rank_dir) == [0, 1, 2, 3, 4, 5]
    rank = np.asarray(rank_dir, dtype=np.uint8)
    rank_opp = rank[OPP]

    u_pts = [(0, 0, 0)]
    for d in H:
        x, y, z = u_pts[-1]
        dx, dy, dz = DIRS[d]
        u_pts.append((x + dx, y + dy, z + dz))
    ox, oy, oz = u_pts[-1]
    u_pts = [(x - ox, y - oy, z - oz) for (x, y, z) in u_pts]
    out_GH = np.zeros(32768, dtype=np.bool_)
    for px, py, pz in u_pts[:-1]:
        out_GH[((px + 16) << 10) | ((py + 16) << 5) | (pz + 16)] = True
        for dx, dy, dz in DIRS:
            ax, ay, az = px + dx, py + dy, pz + dz
            out_GH[((ax + 16) << 10) | ((ay + 16) << 5) | (az + 16)] = True
    out_GH[(16 << 10) | (16 << 5) | 16] = False

    K_split = max(1, K - 4)

    def step_layer(xs, ys, zs, steps):
        _, d1 = xs.shape
        d = d1 - 1
        cx = xs[:, d]; cy = ys[:, d]; cz = zs[:, d]
        out_xs, out_ys, out_zs, out_st = [], [], [], []
        for dir_i in range(6):
            nx = cx + DX[dir_i]; ny = cy + DY[dir_i]; nz = cz + DZ[dir_i]
            ok = ~out_GH[pack_xyz(nx, ny, nz)]
            for s in range(d):
                ok &= (np.abs(nx - xs[:, s]) + np.abs(ny - ys[:, s]) + np.abs(nz - zs[:, s]) > 1)
            idx = np.flatnonzero(ok)
            if len(idx) == 0:
                continue
            n_ok = len(idx)
            nxs = np.empty((n_ok, d1 + 1), dtype=np.int8)
            nys = np.empty((n_ok, d1 + 1), dtype=np.int8)
            nzs = np.empty((n_ok, d1 + 1), dtype=np.int8)
            nst = np.empty((n_ok, d + 1), dtype=np.uint8)
            nxs[:, :d1] = xs[idx]; nxs[:, d1] = nx[idx]
            nys[:, :d1] = ys[idx]; nys[:, d1] = ny[idx]
            nzs[:, :d1] = zs[idx]; nzs[:, d1] = nz[idx]
            if d > 0:
                nst[:, :d] = steps[idx]
            nst[:, d] = np.uint8(dir_i)
            out_xs.append(nxs); out_ys.append(nys); out_zs.append(nzs); out_st.append(nst)
        if not out_xs:
            return (np.empty((0, d1 + 1), dtype=np.int8), np.empty((0, d1 + 1), dtype=np.int8),
                    np.empty((0, d1 + 1), dtype=np.int8), np.empty((0, d + 1), dtype=np.uint8))
        return np.concatenate(out_xs), np.concatenate(out_ys), np.concatenate(out_zs), np.concatenate(out_st)

    xs = np.zeros((1, 1), dtype=np.int8); ys = np.zeros((1, 1), dtype=np.int8)
    zs = np.zeros((1, 1), dtype=np.int8); steps = np.zeros((1, 0), dtype=np.uint8)
    for _ in range(K_split):
        xs, ys, zs, steps = step_layer(xs, ys, zs, steps)

    MAX_C2, MAX_S1, MAX_S2A, MAX_S2B = 40, 12, 8, 16
    KEY_LEN = 16 * MAX_C2 * 16 * MAX_S2A * MAX_S2B
    hist = np.zeros(KEY_LEN, dtype=np.int64)
    tot_walks = 0

    even2_pairs = [(s, s + 2) for s in range(K - 1)]
    even4_pairs = [(s, t) for s in range(K + 1) for t in range(s + 4, K + 1, 2)]
    odd5_pairs = [(s, t) for s in range(K + 1) for t in range(s + 5, K + 1, 2)]

    pre_chunk = max(1, chunk_size // (4 ** (K - K_split)))
    for start in range(0, len(xs), pre_chunk):
        bxs = xs[start:start + pre_chunk]; bys = ys[start:start + pre_chunk]
        bzs = zs[start:start + pre_chunk]; bst = steps[start:start + pre_chunk]
        for _ in range(K - K_split):
            bxs, bys, bzs, bst = step_layer(bxs, bys, bzs, bst)
        nw = len(bxs)
        if nw == 0:
            continue
        tot_walks += nw

        c2_cols = []
        for s, t in even2_pairs:
            d1 = bst[:, s]; d2 = bst[:, s + 1]
            wp = pack_xyz(bxs[:, s] + bxs[:, t] - bxs[:, s + 1],
                          bys[:, s] + bys[:, t] - bys[:, s + 1],
                          bzs[:, s] + bzs[:, t] - bzs[:, s + 1])
            cond = (d1 != d2) & (rank_opp[d1] < rank_opp[d2]) & (~out_GH[wp])
            c2_cols.append(np.where(cond, wp, SENTINEL))
        for s, t in even4_pairs:
            dx = bxs[:, t] - bxs[:, s]; dy = bys[:, t] - bys[:, s]; dz = bzs[:, t] - bzs[:, s]
            adx = np.abs(dx); ady = np.abs(dy); adz = np.abs(dz)
            m2 = (adx + ady + adz) == 2
            if not np.any(m2):
                continue
            idx_m = np.flatnonzero(m2)
            dx_m = dx[idx_m]; dy_m = dy[idx_m]; dz_m = dz[idx_m]
            adx_m = adx[idx_m]; ady_m = ady[idx_m]; adz_m = adz[idx_m]
            st_m = (adx_m == 2) | (ady_m == 2) | (adz_m == 2)
            if np.any(st_m):
                i_s = idx_m[st_m]
                wp = pack_xyz(bxs[i_s, s] + (dx_m[st_m] >> 1),
                              bys[i_s, s] + (dy_m[st_m] >> 1),
                              bzs[i_s, s] + (dz_m[st_m] >> 1))
                col = np.full(nw, SENTINEL, dtype=np.int16)
                ok_s = ~out_GH[wp]; col[i_s[ok_s]] = wp[ok_s]; c2_cols.append(col)
            dg_m = ~st_m
            if np.any(dg_m):
                i_d = idx_m[dg_m]; a_x = (adx_m[dg_m] == 1)
                w1x = np.where(a_x, bxs[i_d, t], bxs[i_d, s])
                w1y = np.where(a_x, bys[i_d, s], bys[i_d, t])
                w1z = bzs[i_d, s]
                wp1 = pack_xyz(w1x, w1y, w1z)
                col1 = np.full(nw, SENTINEL, dtype=np.int16)
                ok1 = ~out_GH[wp1]; col1[i_d[ok1]] = wp1[ok1]; c2_cols.append(col1)
                wp2 = pack_xyz(bxs[i_d, s] + bxs[i_d, t] - w1x,
                               bys[i_d, s] + bys[i_d, t] - w1y,
                               bzs[i_d, s] + bzs[i_d, t] - w1z)
                col2 = np.full(nw, SENTINEL, dtype=np.int16)
                ok2 = ~out_GH[wp2]; col2[i_d[ok2]] = wp2[ok2]; c2_cols.append(col2)

        c2_mat = np.stack(c2_cols, axis=1)
        c2_mat.sort(axis=1)
        is_new = (c2_mat != SENTINEL)
        is_new[:, 1:] &= (c2_mat[:, 1:] != c2_mat[:, :-1])
        c2_cnt = np.sum(is_new, axis=1, dtype=np.int32)
        assert int(np.max(c2_cnt)) < MAX_C2

        v_pck = pack_xyz(bxs, bys, bzs)
        s1_mat = np.full((nw, 2 * MAX_S1), SENTINEL, dtype=np.int16)
        s1_cnt = np.zeros(nw, dtype=np.int32)
        max_s1_slots = 0
        leftover_idx, leftover_w1, leftover_w2 = [], [], []

        def feed_pair(idx, w1p, w2p):
            nonlocal max_s1_slots
            if len(idx) == 0:
                return
            ok = (~out_GH[w1p]) & (~out_GH[w2p])
            if not np.any(ok):
                return
            idx = idx[ok]; w1p = w1p[ok]; w2p = w2p[ok]
            vp = v_pck[idx]
            ok2 = ~np.any((vp == w1p[:, None]) | (vp == w2p[:, None]), axis=1)
            if not np.any(ok2):
                return
            idx = idx[ok2]; w1p = w1p[ok2]; w2p = w2p[ok2]
            cp = c2_mat[idx]
            ok3 = ~np.any((cp == w1p[:, None]) | (cp == w2p[:, None]), axis=1)
            if not np.any(ok3):
                return
            idx = idx[ok3]; w1p = w1p[ok3]; w2p = w2p[ok3]
            if max_s1_slots > 0:
                sp = s1_mat[idx, :max_s1_slots]
                disj = (~np.any((sp == w1p[:, None]) | (sp == w2p[:, None]), axis=1)) & (s1_cnt[idx] < MAX_S1)
            else:
                disj = (s1_cnt[idx] < MAX_S1)
            if np.any(disj):
                i_ok = idx[disj]; a1 = w1p[disj]; a2 = w2p[disj]
                sc = s1_cnt[i_ok]
                s1_mat[i_ok, 2 * sc] = a1; s1_mat[i_ok, 2 * sc + 1] = a2
                s1_cnt[i_ok] = sc + 1
                mx = (int(np.max(sc)) + 1) * 2
                if mx > max_s1_slots:
                    max_s1_slots = mx
            rem = ~disj
            if np.any(rem):
                leftover_idx.append(idx[rem]); leftover_w1.append(w1p[rem]); leftover_w2.append(w2p[rem])

        for s in range(K - 2):
            d0 = bst[:, s]; d1 = bst[:, s + 1]; d2 = bst[:, s + 2]
            ax0 = d0 >> 1; ax1 = d1 >> 1; ax2 = d2 >> 1
            idx = np.flatnonzero((d1 == d2) & (ax0 != ax1) & (rank_opp[d0] < rank_opp[d2]))
            if len(idx):
                vx = bxs[idx, s]; vy = bys[idx, s]; vz = bzs[idx, s]; di = d1[idx]
                feed_pair(idx, pack_xyz(vx + DX[di], vy + DY[di], vz + DZ[di]),
                          pack_xyz(vx + 2 * DX[di], vy + 2 * DY[di], vz + 2 * DZ[di]))
            idx = np.flatnonzero((d0 == d1) & (ax1 != ax2) & (rank_opp[d0] < rank_opp[d2]))
            if len(idx):
                vx = bxs[idx, s]; vy = bys[idx, s]; vz = bzs[idx, s]; d0i = d0[idx]; d2i = d2[idx]
                feed_pair(idx, pack_xyz(vx + DX[d2i], vy + DY[d2i], vz + DZ[d2i]),
                          pack_xyz(vx + DX[d2i] + DX[d0i], vy + DY[d2i] + DY[d0i], vz + DZ[d2i] + DZ[d0i]))
            is_3d = (ax0 != ax1) & (ax1 != ax2) & (ax0 != ax2)
            idx1 = np.flatnonzero(is_3d & (rank_opp[d1] < rank_opp[d2]))
            if len(idx1):
                vx = bxs[idx1, s]; vy = bys[idx1, s]; vz = bzs[idx1, s]; d0i = d0[idx1]; d2i = d2[idx1]
                feed_pair(idx1, pack_xyz(vx + DX[d2i], vy + DY[d2i], vz + DZ[d2i]),
                          pack_xyz(vx + DX[d2i] + DX[d0i], vy + DY[d2i] + DY[d0i], vz + DZ[d2i] + DZ[d0i]))
            idx2 = np.flatnonzero(is_3d & (rank_opp[d0] < rank_opp[d2]))
            if len(idx2):
                vx = bxs[idx2, s]; vy = bys[idx2, s]; vz = bzs[idx2, s]; d1i = d1[idx2]; d2i = d2[idx2]
                feed_pair(idx2, pack_xyz(vx + DX[d1i], vy + DY[d1i], vz + DZ[d1i]),
                          pack_xyz(vx + DX[d1i] + DX[d2i], vy + DY[d1i] + DY[d2i], vz + DZ[d1i] + DZ[d2i]))
                feed_pair(idx2, pack_xyz(vx + DX[d2i], vy + DY[d2i], vz + DZ[d2i]),
                          pack_xyz(vx + DX[d2i] + DX[d1i], vy + DY[d2i] + DY[d1i], vz + DZ[d2i] + DZ[d1i]))

        for s, t in odd5_pairs:
            dx = bxs[:, t] - bxs[:, s]; dy = bys[:, t] - bys[:, s]; dz = bzs[:, t] - bzs[:, s]
            adx = np.abs(dx); ady = np.abs(dy); adz = np.abs(dz)
            idx = np.flatnonzero((adx + ady + adz) == 3)
            if len(idx) == 0:
                continue
            dx_m = dx[idx]; dy_m = dy[idx]; dz_m = dz[idx]
            adx_m = adx[idx]; ady_m = ady[idx]; adz_m = adz[idx]
            vx = bxs[idx, s]; vy = bys[idx, s]; vz = bzs[idx, s]
            m3d = (adx_m == 1) & (ady_m == 1)
            if np.any(m3d):
                i3 = idx[m3d]; x0 = vx[m3d]; y0 = vy[m3d]; z0 = vz[m3d]
                sx = dx_m[m3d]; sy = dy_m[m3d]; sz = dz_m[m3d]
                feed_pair(i3, pack_xyz(x0 + sx, y0, z0), pack_xyz(x0 + sx, y0 + sy, z0))
                feed_pair(i3, pack_xyz(x0, y0 + sy, z0), pack_xyz(x0, y0 + sy, z0 + sz))
                feed_pair(i3, pack_xyz(x0, y0, z0 + sz), pack_xyz(x0 + sx, y0, z0 + sz))
            mstr = (adx_m == 3) | (ady_m == 3) | (adz_m == 3)
            if np.any(mstr):
                ist = idx[mstr]; x0 = vx[mstr]; y0 = vy[mstr]; z0 = vz[mstr]
                sx = np.sign(dx_m[mstr]).astype(np.int8)
                sy = np.sign(dy_m[mstr]).astype(np.int8)
                sz = np.sign(dz_m[mstr]).astype(np.int8)
                feed_pair(ist, pack_xyz(x0 + sx, y0 + sy, z0 + sz),
                          pack_xyz(x0 + 2 * sx, y0 + 2 * sy, z0 + 2 * sz))
            mpl = (~m3d) & (~mstr)
            if np.any(mpl):
                ipl = idx[mpl]; x0 = vx[mpl]; y0 = vy[mpl]; z0 = vz[mpl]
                dxx = dx_m[mpl]; dyy = dy_m[mpl]; dzz = dz_m[mpl]
                ax = np.where(np.abs(dxx) == 2, np.sign(dxx).astype(np.int8), np.int8(0))
                ay = np.where(np.abs(dyy) == 2, np.sign(dyy).astype(np.int8), np.int8(0))
                az = np.where(np.abs(dzz) == 2, np.sign(dzz).astype(np.int8), np.int8(0))
                bx = np.where(np.abs(dxx) == 1, dxx, np.int8(0))
                by = np.where(np.abs(dyy) == 1, dyy, np.int8(0))
                bz = np.where(np.abs(dzz) == 1, dzz, np.int8(0))
                feed_pair(ipl, pack_xyz(x0 + ax, y0 + ay, z0 + az),
                          pack_xyz(x0 + 2 * ax, y0 + 2 * ay, z0 + 2 * az))
                feed_pair(ipl, pack_xyz(x0 + bx, y0 + by, z0 + bz),
                          pack_xyz(x0 + bx + ax, y0 + by + ay, z0 + bz + az))

        s2a_cnt = np.zeros(nw, dtype=np.int32)
        s2b_cnt = np.zeros(nw, dtype=np.int32)
        if leftover_idx and max_s1_slots > 0:
            s1_blk_used = np.zeros(nw, dtype=np.uint16)
            MAX_S2S = 10
            s2_sing = np.full((nw, MAX_S2S), SENTINEL, dtype=np.int16)
            s2_scnt = np.zeros(nw, dtype=np.int8)
            max_s2s = 0
            for l_idx, l_w1, l_w2 in zip(leftover_idx, leftover_w1, leftover_w2):
                sp = s1_mat[l_idx, :max_s1_slots]
                m1 = (sp == l_w1[:, None]); m2 = (sp == l_w2[:, None])
                b1 = np.where(np.any(m1, axis=1), np.argmax(m1, axis=1) >> 1, -1)
                b2 = np.where(np.any(m2, axis=1), np.argmax(m2, axis=1) >> 1, -1)
                ok = (b1 != b2)
                bu = s1_blk_used[l_idx]
                ok &= np.where(b1 >= 0, (bu & (np.uint16(1) << np.maximum(b1, 0).astype(np.uint16))) == 0, True)
                ok &= np.where(b2 >= 0, (bu & (np.uint16(1) << np.maximum(b2, 0).astype(np.uint16))) == 0, True)
                if not np.any(ok):
                    continue
                l_idx = l_idx[ok]; l_w1 = l_w1[ok]; l_w2 = l_w2[ok]; b1 = b1[ok]; b2 = b2[ok]
                if max_s2s > 0:
                    ss = s2_sing[l_idx, :max_s2s]
                    ok_s = np.where(b1 < 0, ~np.any(ss == l_w1[:, None], axis=1), True)
                    ok_s &= np.where(b2 < 0, ~np.any(ss == l_w2[:, None], axis=1), True)
                    if not np.any(ok_s):
                        continue
                    l_idx = l_idx[ok_s]; l_w1 = l_w1[ok_s]; l_w2 = l_w2[ok_s]; b1 = b1[ok_s]; b2 = b2[ok_s]
                need_s = (b1 < 0).astype(np.int8) + (b2 < 0).astype(np.int8)
                ok_r = (s2_scnt[l_idx] + need_s) <= MAX_S2S
                if not np.any(ok_r):
                    continue
                l_idx = l_idx[ok_r]; l_w1 = l_w1[ok_r]; l_w2 = l_w2[ok_r]; b1 = b1[ok_r]; b2 = b2[ok_r]
                is_both = (b1 >= 0) & (b2 >= 0)
                if np.any(is_both):
                    s2a_cnt[l_idx[is_both]] += 1
                if np.any(~is_both):
                    s2b_cnt[l_idx[~is_both]] += 1
                m_b1 = b1 >= 0
                if np.any(m_b1):
                    s1_blk_used[l_idx[m_b1]] |= (np.uint16(1) << b1[m_b1].astype(np.uint16))
                m_b2 = b2 >= 0
                if np.any(m_b2):
                    s1_blk_used[l_idx[m_b2]] |= (np.uint16(1) << b2[m_b2].astype(np.uint16))
                m_s1 = b1 < 0
                if np.any(m_s1):
                    ii = l_idx[m_s1]; sc = s2_scnt[ii]
                    s2_sing[ii, sc] = l_w1[m_s1]; s2_scnt[ii] = sc + 1
                    mx = int(np.max(sc)) + 1
                    if mx > max_s2s:
                        max_s2s = mx
                m_s2 = b2 < 0
                if np.any(m_s2):
                    ii = l_idx[m_s2]; sc = s2_scnt[ii]
                    s2_sing[ii, sc] = l_w2[m_s2]; s2_scnt[ii] = sc + 1
                    mx = int(np.max(sc)) + 1
                    if mx > max_s2s:
                        max_s2s = mx

        assert int(np.max(s1_cnt)) <= MAX_S1
        assert int(np.max(s2a_cnt)) < MAX_S2A and int(np.max(s2b_cnt)) < MAX_S2B
        code = np.zeros(nw, dtype=np.int32)
        for idx_h in range(K - h, K):
            code = code * 6 + bst[:, idx_h].astype(np.int32)
        hj = canon_lut[code].astype(np.int32)
        assert int(np.min(hj)) >= 0
        keys = ((((hj * MAX_C2 + c2_cnt) << 4) + s1_cnt) << 3) + s2a_cnt
        keys = (keys << 4) + s2b_cnt
        hist += np.bincount(keys, minlength=KEY_LEN)

    nz = np.flatnonzero(hist)
    out = {}
    for k in nz.tolist():
        s2b = k & 15; k1 = k >> 4
        s2a = k1 & 7; k2 = k1 >> 3
        s1 = k2 & 15; k3 = k2 >> 4
        out[(k3 // MAX_C2, k3 % MAX_C2, s1, s2a, s2b)] = int(hist[k])
    assert sum(out.values()) == tot_walks
    return out, tot_walks


def certify_lower_exact(p_frac, K=10):
    t0 = time.time()
    H_list, canon_lut = build_canon4_lut(4)
    q = Fraction(1) - p_frac
    pK = p_frac ** K
    q2 = Fraction(1) - p_frac * p_frac
    r_c = p_frac / (Fraction(1) + p_frac)
    qr2 = Fraction(1) - r_c * r_c
    qpr = Fraction(1) - p_frac * r_c
    q_pows = [q ** c for c in range(40)]
    q2_pows = [q2 ** c for c in range(16)]
    qr2_pows = [qr2 ** c for c in range(8)]
    qpr_pows = [qpr ** c for c in range(16)]

    M_exact = [[Fraction(0)] * 16 for _ in range(16)]
    tot_walks = 0
    for hi, H in enumerate(H_list):
        cnts, tw = tally_exact_counts_class(H, K, 4, canon_lut, BEST_RANKS_H4[hi])
        tot_walks += tw
        for (hj, c2, s1, s2a, s2b), cnt in cnts.items():
            M_exact[hi][hj] += cnt * pK * q_pows[c2] * q2_pows[s1] * qr2_pows[s2a] * qpr_pows[s2b]

    M_f = np.array([[float(M_exact[i][j]) for j in range(16)] for i in range(16)])
    vals, vecs = np.linalg.eig(M_f)
    v_f = np.abs(vecs[:, np.argmax(np.abs(vals))])
    v_int = [max(1, int(round(10**6 * float(x) / float(np.max(v_f))))) for x in v_f]
    assert all(v > 0 for v in v_int)

    max_ratio = Fraction(0)
    for i in range(16):
        lhs = sum(M_exact[i][j] * v_int[j] for j in range(16))
        rat = lhs / v_int[i]
        if rat > max_ratio:
            max_ratio = rat
        assert lhs < v_int[i], f"Lower bound row {i} failed contraction: {float(rat):.8f} >= 1"

    print(
        f"[LOWER] Certified p_c >= {p_frac} ({float(p_frac):.6f}) | K={K}, walks={tot_walks:,}, "
        f"max(Mv/v)={float(max_ratio):.8f} < 1 ({time.time() - t0:.2f}s)",
        file=sys.stderr, flush=True,
    )
    return p_frac


# =============================================================================
# PART 2: EXACT 2^27 3x3x3 BLOCK-BOOTSTRAP UPPER BOUND (bit-exact int + Dinic)
# =============================================================================

def build_d4_cube_ops():
    site_perm = []
    face_perm = []
    inv_g = [0] * 8
    f_centers = [(0, 1), (2, 1), (1, 0), (1, 2)]
    c_to_f = {(0, 1): 1, (2, 1): 2, (1, 0): 3, (1, 2): 4}
    for rot in range(4):
        for flip in (False, True):
            def tf(y, z, r=rot, fl=flip):
                yy, zz = y, z
                if fl:
                    zz = 2 - zz
                for _ in range(r):
                    yy, zz = zz, 2 - yy
                return yy, zz
            sp = [0] * 9
            for y in range(3):
                for z in range(3):
                    ny, nz = tf(y, z)
                    sp[y * 3 + z] = ny * 3 + nz
            site_perm.append(sp)
            fp = [0] + [c_to_f[tf(cy, cz)] for (cy, cz) in f_centers]
            face_perm.append(fp)
    for g in range(8):
        found = False
        for h in range(8):
            if all(site_perm[h][site_perm[g][i]] == i for i in range(9)):
                inv_g[g] = h
                found = True
                break
        assert found
    return site_perm, face_perm, inv_g


def build_exact_3x3x3_touch16():
    t0 = time.time()
    site_perm, face_perm, inv_g = build_d4_cube_ops()
    mask_tf = np.zeros((8, 512), dtype=np.uint16)
    for g in range(8):
        sp = site_perm[g]
        for m in range(512):
            nm = 0
            for i in range(9):
                if (m >> i) & 1:
                    nm |= (1 << sp[i])
            mask_tf[g, m] = nm

    # 102 D4-classes of 3x3 face masks (0 = empty, 1..101 = nonempty)
    cid = [0] * 512
    reps = []
    seen = {}
    for m in range(512):
        best = min(int(mask_tf[g, m]) for g in range(8))
        if best not in seen:
            seen[best] = len(reps)
            reps.append(best)
        cid[m] = seen[best]
    assert len(reps) == 102 and cid[0] == 0
    cid_arr = np.array(cid, dtype=np.uint8)
    orb_size = np.zeros(102, dtype=np.int32)
    u_rot = np.zeros(512, dtype=np.uint8)
    for m in range(1, 512):
        c = cid[m]
        orb_size[c] += 1
        target = reps[c]
        for g in range(8):
            if int(mask_tf[g, m]) == target:
                u_rot[m] = g
                break

    perm32 = np.zeros((8, 32), dtype=np.uint8)
    for g in range(8):
        fp = face_perm[g]
        for m in range(32):
            nm = 0
            for f in range(5):
                if (m >> f) & 1:
                    nm |= (1 << fp[f])
            perm32[g, m] = nm
    perm32_gather = np.zeros((8, 32), dtype=np.uint8)
    for g in range(8):
        perm32_gather[g] = perm32[inv_g[g]]

    # Exact D4 compression of all 2^18 = 262,144 (L1, L2) configurations
    cfg_arr = np.arange(1 << 18, dtype=np.int32)
    l1_arr = cfg_arr & 511
    l2_arr = cfg_arr >> 9
    best_cfg = cfg_arr.copy()
    for g in range(1, 8):
        cand = mask_tf[g, l1_arr].astype(np.int32) | (mask_tf[g, l2_arr].astype(np.int32) << 9)
        np.minimum(best_cfg, cand, out=best_cfg)
    uniq_reps, uniq_counts = np.unique(best_cfg, return_counts=True)

    adj18 = [[] for _ in range(18)]
    for x in range(2):
        for y in range(3):
            for z in range(3):
                u = x * 9 + y * 3 + z
                for dx, dy, dz in DIRS:
                    nx, ny, nz = x + dx, y + dy, z + dz
                    if 0 <= nx < 2 and 0 <= ny < 3 and 0 <= nz < 3:
                        adj18[u].append(nx * 9 + ny * 3 + nz)
    site_f18 = [0] * 18
    for x in range(2):
        xf = x + 1
        for y in range(3):
            for z in range(3):
                u = x * 9 + y * 3 + z
                v = 0
                if xf == 2: v |= (1 << (y * 3 + z))
                if y == 0:  v |= (1 << (9 + xf * 3 + z))
                if y == 2:  v |= (1 << (18 + xf * 3 + z))
                if z == 0:  v |= (1 << (27 + xf * 3 + y))
                if z == 2:  v |= (1 << (36 + xf * 3 + y))
                site_f18[u] = v

    state_map = {}
    state_comps = []
    state_hists = []
    for cfg, mult in zip(uniq_reps.tolist(), uniq_counts.tolist()):
        l1 = cfg & 511
        if l1 == 0:
            key = ()
        else:
            vis = 0; comps = []; rem = l1
            while rem:
                lb = rem & -rem
                start = lb.bit_length() - 1
                st = [start]; vis |= lb; cmask = lb; fpack = site_f18[start]
                while st:
                    u = st.pop()
                    for v in adj18[u]:
                        vb = 1 << v
                        if (cfg & vb) and not (vis & vb):
                            vis |= vb; fpack |= site_f18[v]
                            if v < 9:
                                cmask |= vb
                            st.append(v)
                comps.append((cmask, fpack))
                rem &= ~cmask
            comps.sort()
            key = tuple(comps)
        sid = state_map.get(key)
        if sid is None:
            sid = len(state_comps)
            state_map[key] = sid
            state_comps.append(key)
            state_hists.append([0] * 19)
        state_hists[sid][cfg.bit_count()] += mult

    nS = len(state_comps)
    c_l1 = np.zeros((nS, 5), dtype=np.uint16)
    c_fp = np.zeros((nS, 5), dtype=np.uint64)
    for i, comps in enumerate(state_comps):
        assert len(comps) <= 5
        for j, (cm, fp) in enumerate(comps):
            c_l1[i, j] = cm
            c_fp[i, j] = fp
    hists = np.array(state_hists, dtype=np.int32)
    assert int(np.sum(hists)) == (1 << 18)

    # Touch16 (refine_1111=True): 8 D4-orbits, 24 patterns
    f_to_vec = {1: (-1, 0), 2: (1, 0), 3: (0, -1), 4: (0, 1)}

    def touch_bits(m):
        tb = 0
        if m & 7:   tb |= 1
        if m & 448: tb |= 2
        if m & 73:  tb |= 4
        if m & 292: tb |= 8
        return tb

    def skew_sgn(m):
        sy = sz = 0
        for y in range(3):
            for z in range(3):
                if (m >> (y * 3 + z)) & 1:
                    sy += (y - 1); sz += (z - 1)
        return (-1 if sy < 0 else (1 if sy > 0 else 0)), (-1 if sz < 0 else (1 if sz > 0 else 0))

    def tf_key(g, k):
        tb, s1, s2 = k
        fp = face_perm[g]
        ntb = 0
        for f in range(1, 5):
            if (tb >> (f - 1)) & 1:
                ntb |= (1 << (fp[f] - 1))
        if tb == 15:
            v1 = f_to_vec[fp[1]]; v3 = f_to_vec[fp[3]]
            return (ntb, (-s1) * v1[0] + (-s2) * v3[0], (-s1) * v1[1] + (-s2) * v3[1])
        return (ntb, 0, 0)

    def key_of(U):
        tb = touch_bits(U)
        return (tb, *skew_sgn(U)) if tb == 15 else (tb, 0, 0)

    key_to_pat = {}
    pat_orb = []
    pat_g = []
    orb_canon_keys = []
    for U in range(1, 512):
        k = key_of(U)
        if k in key_to_pat:
            continue
        canon_k = min(tf_key(g, k) for g in range(8))
        oid = len(orb_canon_keys)
        orb_canon_keys.append(canon_k)
        seen_k = {}
        for g in range(8):
            tk = tf_key(g, canon_k)
            if tk not in seen_k:
                pid = len(pat_orb)
                seen_k[tk] = pid
                key_to_pat[tk] = pid
                pat_orb.append(oid)
                pat_g.append(g)
    n_orbs = len(orb_canon_keys)
    n_pats = len(pat_orb)
    assert n_orbs == 8 and n_pats == 24
    u_pat = np.zeros(512, dtype=np.uint8)
    for U in range(1, 512):
        u_pat[U] = key_to_pat[key_of(U)]
    for U in range(1, 512):
        for g in range(8):
            assert pat_orb[u_pat[int(mask_tf[g, U])]] == pat_orb[u_pat[U]]

    # Exact L0 component-subset factorization across all 511 nonempty L0 configs
    adj0 = [[] for _ in range(9)]
    for y in range(3):
        for z in range(3):
            u = y * 3 + z
            for dy, dz in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                ny, nz = y + dy, z + dz
                if 0 <= ny < 3 and 0 <= nz < 3:
                    adj0[u].append(ny * 3 + nz)
    site_f0 = [0] * 9
    for y in range(3):
        for z in range(3):
            u = y * 3 + z
            v = 0
            if y == 0: v |= (1 << (9 + z))
            if y == 2: v |= (1 << (18 + z))
            if z == 0: v |= (1 << (27 + y))
            if z == 2: v |= (1 << (36 + y))
            site_f0[u] = v

    l0_pat_data = []
    for l0 in range(1, 512):
        vis = 0; a_masks = []; a_fps = []; rem = l0
        while rem:
            lb = rem & -rem
            s0 = lb.bit_length() - 1
            st = [s0]; vis |= lb; cm = lb; fp = site_f0[s0]
            while st:
                u = st.pop()
                for v in adj0[u]:
                    vb = 1 << v
                    if (l0 & vb) and not (vis & vb):
                        vis |= vb; cm |= vb; fp |= site_f0[v]; st.append(v)
            a_masks.append(cm); a_fps.append(fp)
            rem &= ~cm
        na = len(a_masks)
        sub_pat_map = {}
        for U in range(1, 512):
            if (U & l0) == 0:
                continue
            sub = 0
            for i in range(na):
                if U & a_masks[i]:
                    sub |= (1 << i)
            d2 = sub_pat_map.setdefault(sub, {}).setdefault(int(u_pat[U]), {})
            cg = (int(cid_arr[U]), int(u_rot[U]))
            d2[cg] = d2.get(cg, 0) + 1
        sub_list = []
        for sub, d1 in sub_pat_map.items():
            pat_items = []
            for pat, d2 in d1.items():
                entries = [(c, g, cnt * (8 // int(orb_size[c]))) for (c, g), cnt in d2.items()]
                pat_items.append((pat, entries))
            sub_list.append((sub, pat_items))
        l0_pat_data.append((l0, l0.bit_count(), a_masks, a_fps, sub_list))

    print(f"[UPPER] Built exact 3x3x3 D4 tables ({nS} L12 states, 8 orbits, 24 pats) in {time.time() - t0:.2f}s",
          file=sys.stderr, flush=True)
    return {
        "c_l1": c_l1, "c_fp": c_fp, "hists": hists, "cid_arr": cid_arr,
        "face_perm": face_perm, "perm32": perm32, "perm32_gather": perm32_gather,
        "n_orbs": n_orbs, "n_pats": n_pats, "pat_orb": pat_orb, "pat_g": pat_g,
        "orb_canon_keys": orb_canon_keys, "l0_pat_data": l0_pat_data,
    }


def dinic_strassen_exact_int(mu_num, target_num):
    assert len(mu_num) == 32 and len(target_num) == 32
    tot_mu = sum(mu_num)
    if tot_mu != sum(target_num) or any(x < 0 for x in mu_num) or any(x < 0 for x in target_num):
        return False, "invalid distribution"
    S, T = 32, 33
    adj = [[] for _ in range(34)]

    def add_edge(u, v, c):
        adj[u].append([v, c, len(adj[v]), True])
        adj[v].append([u, 0, len(adj[u]) - 1, False])

    tot_sup = tot_dem = 0
    INF = tot_mu + 1
    for m in range(32):
        diff = mu_num[m] - target_num[m]
        if diff > 0:
            add_edge(S, m, diff); tot_sup += diff
        elif diff < 0:
            add_edge(m, T, -diff); tot_dem += -diff
        for b in range(5):
            if m & (1 << b):
                add_edge(m, m ^ (1 << b), INF)
    assert tot_sup == tot_dem
    if tot_sup == 0:
        return True, 0

    flow = 0
    while True:
        level = [-1] * 34
        level[S] = 0
        q = deque([S])
        while q:
            u = q.popleft()
            lu = level[u] + 1
            for v, c, _, _ in adj[u]:
                if c > 0 and level[v] == -1:
                    level[v] = lu; q.append(v)
        if level[T] == -1:
            break
        it = [0] * 34

        def dfs(u, pushed):
            if u == T or pushed == 0:
                return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, c, rev, _ = e
                if c > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < c else c)
                    if tr > 0:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(S, INF)
            if pushed == 0:
                break
            flow += pushed

    if flow != tot_sup:
        return False, f"flow deficit {tot_sup - flow}"

    bal = [mu_num[m] - target_num[m] for m in range(32)]
    n_arcs = 0
    for u in range(32):
        for v, _, rev, is_orig in adj[u]:
            if is_orig and v < 32:
                sent = adj[v][rev][1]
                if sent > 0:
                    assert (u & v) == v and (u ^ v).bit_count() == 1
                    bal[u] -= sent
                    bal[v] += sent
                    n_arcs += 1
    if any(b != 0 for b in bal):
        return False, "replay balance failed"
    return True, n_arcs


def precompute_compressed_subs(ctx):
    """Precompute exact unique (c0, c1, c2, c3, c4) exit-class compression per (L0, sub) once across all links."""
    t0 = time.time()
    c_l1 = ctx["c_l1"]; c_fp = ctx["c_fp"]; cid_arr = ctx["cid_arr"]; nS = len(ctx["hists"])
    comp_subs = []
    max_nU = 0
    for (_, pop0, a_masks, a_fps, sub_list) in ctx["l0_pat_data"]:
        na = len(a_masks)
        a_to_b = np.zeros((na, nS), dtype=np.uint8)
        for i in range(na):
            am = a_masks[i]
            for j in range(5):
                a_to_b[i] |= np.where((c_l1[:, j] & am) != 0, np.uint8(1 << j), np.uint8(0))
        if na > 1:
            reach_a = np.zeros((na, nS), dtype=np.uint8)
            for i in range(na):
                reach_a[i] = np.uint8(1 << i)
            for _ in range(na - 1):
                for i in range(na):
                    for k in range(i + 1, na):
                        shared = (a_to_b[i] & a_to_b[k]) != 0
                        if np.any(shared):
                            mb = np.where(shared, a_to_b[i] | a_to_b[k], a_to_b[i])
                            a_to_b[k] = np.where(shared, mb, a_to_b[k]); a_to_b[i] = mb
                            ma = np.where(shared, reach_a[i] | reach_a[k], reach_a[i])
                            reach_a[k] = np.where(shared, ma, reach_a[k]); reach_a[i] = ma
        comp_fp = np.zeros((na, nS), dtype=np.uint64)
        for i in range(na):
            fp_i = np.full(nS, np.uint64(a_fps[i]), dtype=np.uint64)
            if na > 1:
                for k in range(na):
                    if k != i:
                        fp_i |= np.where((reach_a[i] & (1 << k)) != 0, np.uint64(a_fps[k]), np.uint64(0))
            for j in range(5):
                fp_i |= np.where((a_to_b[i] & (1 << j)) != 0, c_fp[:, j], np.uint64(0))
            comp_fp[i] = fp_i
        for (sub, pat_items) in sub_list:
            fp_sub = None
            for i in range(na):
                if (sub >> i) & 1:
                    fp_sub = comp_fp[i].copy() if fp_sub is None else (fp_sub | comp_fp[i])
            key = (
                cid_arr[fp_sub & np.uint64(511)].astype(np.uint64)
                | (cid_arr[(fp_sub >> np.uint64(9)) & np.uint64(511)].astype(np.uint64) << np.uint64(7))
                | (cid_arr[(fp_sub >> np.uint64(18)) & np.uint64(511)].astype(np.uint64) << np.uint64(14))
                | (cid_arr[(fp_sub >> np.uint64(27)) & np.uint64(511)].astype(np.uint64) << np.uint64(21))
                | (cid_arr[(fp_sub >> np.uint64(36)) & np.uint64(511)].astype(np.uint64) << np.uint64(28))
            )
            ukey, inv = np.unique(key, return_inverse=True)
            nU = len(ukey)
            if nU > max_nU:
                max_nU = nU
            uc0 = (ukey & np.uint64(127)).astype(np.uint8)
            uc1 = ((ukey >> np.uint64(7)) & np.uint64(127)).astype(np.uint8)
            uc2 = ((ukey >> np.uint64(14)) & np.uint64(127)).astype(np.uint8)
            uc3 = ((ukey >> np.uint64(21)) & np.uint64(127)).astype(np.uint8)
            uc4 = ((ukey >> np.uint64(28)) & np.uint64(127)).astype(np.uint8)
            comp_subs.append((pop0, pat_items, uc0, uc1, uc2, uc3, uc4, inv.astype(np.uint16), nU))
    print(f"[UPPER] Compressed {len(comp_subs)} (L0, sub) exit-class tables (max_nU={max_nU}) in {time.time() - t0:.2f}s",
          file=sys.stderr, flush=True)
    return comp_subs, max_nU


def verify_link_exact_64col(ctx, p_frac, q_frac, R_int, W_orb_int, TAU24_int, TAU24_lo_int=None, ALPHA_int=None, comp_cache=None):
    t0 = time.time()
    D = 2048
    M_ALPHA = 1024
    if TAU24_lo_int is None:
        TAU24_lo_int = TAU24_int
    if ALPHA_int is None:
        ALPHA_int = [0] * 102
    assert len(R_int) == 102 and R_int[0] == 0 and all(0 <= int(x) <= D for x in R_int)
    assert len(TAU24_int) == 102 and len(TAU24_lo_int) == 102 and len(ALPHA_int) == 102
    cid_arr = ctx["cid_arr"]
    cid_full = int(cid_arr[511])
    assert Fraction(int(R_int[cid_full]), D) >= q_frac, f"Root fail: {R_int[cid_full]}/{D} < {q_frac}"

    n_orbs = ctx["n_orbs"]; n_pats = ctx["n_pats"]
    perm32 = ctx["perm32"]; perm32_gather = ctx["perm32_gather"]
    face_perm = ctx["face_perm"]
    assert W_orb_int.shape == (n_orbs, 32)
    assert int(np.min(W_orb_int)) >= 0 and int(np.max(W_orb_int)) <= 127
    for o in range(n_orbs):
        assert int(W_orb_int[o, 0]) == 0

    # Strict D4-stabilizer invariance guard on W_orb_int -> 100% deterministic D4-equivariant score!
    f_to_vec = {1: (-1, 0), 2: (1, 0), 3: (0, -1), 4: (0, 1)}
    for o, (tb, s1, s2) in enumerate(ctx["orb_canon_keys"]):
        for g in range(8):
            fp = face_perm[g]
            ntb = 0
            for f in range(1, 5):
                if (tb >> (f - 1)) & 1:
                    ntb |= (1 << (fp[f] - 1))
            if ntb == tb:
                if tb == 15:
                    v1 = f_to_vec[fp[1]]; v3 = f_to_vec[fp[3]]
                    if ((-s1) * v1[0] + (-s2) * v3[0], (-s1) * v1[1] + (-s2) * v3[1]) != (s1, s2):
                        continue
                assert np.array_equal(W_orb_int[o], W_orb_int[o, perm32[g]]), f"Stabilizer fail orb {o} g={g}"

    for c in range(1, 102):
        if R_int[c] > 0:
            assert 1 <= int(TAU24_lo_int[c]) <= int(TAU24_int[c]), f"Bad TAU bracket class {c}"
            assert 0 <= int(ALPHA_int[c]) <= M_ALPHA, f"Bad ALPHA class {c}"

    W_pat_f = np.zeros((n_pats, 32), dtype=np.float64)
    for pat in range(n_pats):
        W_pat_f[pat] = W_orb_int[ctx["pat_orb"][pat], perm32_gather[ctx["pat_g"][pat]]].astype(np.float64)

    S12_SHIFT = 32
    S12 = 1 << S12_SHIFT
    pn, pd = p_frac.numerator, p_frac.denominator
    qn = pd - pn
    pd18 = pd ** 18
    pw18_num = [(pn ** k) * (qn ** (18 - k)) for k in range(19)]

    hists = ctx["hists"]
    nS = len(hists)
    w12_lo = np.empty(nS, dtype=np.int64)
    w12_hi = np.empty(nS, dtype=np.int64)
    for s in range(nS):
        row = hists[s]
        num = 0
        for k in range(19):
            ck = int(row[k])
            if ck:
                num += ck * pw18_num[k]
        scaled = num << S12_SHIFT
        w12_lo[s] = scaled // pd18
        w12_hi[s] = (scaled + pd18 - 1) // pd18

    # Provable IEEE-754 float64 exactness guards (< 2^53 -> ZERO rounding bits in bincount and ind_mat @ B!)
    assert int(np.sum(w12_lo)) < (1 << 53)
    assert int(np.sum(w12_hi)) < (1 << 53)
    assert int(np.sum(w12_lo >> 14)) * (1 << 24) < (1 << 53)
    assert int(np.sum(w12_lo & 0x3FFF)) * (1 << 24) < (1 << 53)
    w12_lo_f = w12_lo.astype(np.float64)
    w12_hi_f = w12_hi.astype(np.float64)

    if comp_cache is None:
        comp_subs, max_nU = precompute_compressed_subs(ctx)
    else:
        comp_subs, max_nU = comp_cache

    B_buf = np.empty((max_nU, 64), dtype=np.float64)
    IND_FLAT = np.empty(512 * max_nU, dtype=np.float64)
    P32_buf = np.empty((max_nU, 32), dtype=np.int64)
    PI24_buf = np.empty((max_nU, 32), dtype=np.float64)

    mass_lo = [[0] * 102 for _ in range(10)]
    mass_hi = [[0] * 102 for _ in range(10)]
    pi_lo = np.zeros((10, 102, 32), dtype=object)

    R_arr = np.array(R_int, dtype=np.int64)
    S_arr = np.int64(D) - R_arr
    TAU_arr = [int(x) for x in TAU24_int]
    TAU_lo_arr = [int(x) for x in TAU24_lo_int]
    ALP_arr = [int(x) for x in ALPHA_int]
    perm32_g_m1 = [perm32_gather[g][1:].astype(np.intp) - 1 for g in range(8)]

    for (pop0, pat_items, uc0, uc1, uc2, uc3, uc4, inv, nU) in comp_subs:
        tau_lists = []
        tot_rows = 0
        for (_, entries) in pat_items:
            tvals = set()
            for (c, _, _) in entries:
                if R_int[c] > 0:
                    if ALP_arr[c] < M_ALPHA:
                        tvals.add(TAU_arr[c])
                    if ALP_arr[c] > 0:
                        tvals.add(TAU_lo_arr[c])
            tset = sorted(tvals)
            tau_lists.append(tset)
            tot_rows += len(tset)
        if tot_rows == 0:
            continue

        # Exact bincount aggregation over identical (c0..c4) exit-class tuples (sum < 2^53 -> bit-exact).
        u_lo_i = np.bincount(inv, weights=w12_lo_f, minlength=nU).astype(np.int64)
        u_hi_f = np.bincount(inv, weights=w12_hi_f, minlength=nU)
        u_hi_limb = u_lo_i >> 14
        u_lo_limb = u_lo_i & 0x3FFF
        assert int(np.sum(u_hi_limb)) * (1 << 24) < (1 << 53)
        assert int(np.sum(u_lo_limb)) * (1 << 24) < (1 << 53)
        w_hi_f = u_hi_limb.astype(np.float64)
        w_lo_f = u_lo_limb.astype(np.float64)

        p2 = np.empty((nU, 2), dtype=np.int64); p2[:, 0] = S_arr[uc0]; p2[:, 1] = R_arr[uc0]
        p4 = np.empty((nU, 4), dtype=np.int64); p4[:, :2] = p2 * S_arr[uc1][:, None]; p4[:, 2:] = p2 * R_arr[uc1][:, None]
        p8 = np.empty((nU, 8), dtype=np.int64); p8[:, :4] = p4 * S_arr[uc2][:, None]; p8[:, 4:] = p4 * R_arr[uc2][:, None]
        p16 = np.empty((nU, 16), dtype=np.int64); p16[:, :8] = p8 * S_arr[uc3][:, None]; p16[:, 8:] = p8 * R_arr[uc3][:, None]
        p32 = P32_buf[:nU]
        np.multiply(p16, S_arr[uc4][:, None], out=p32[:, :16])
        np.multiply(p16, R_arr[uc4][:, None], out=p32[:, 16:])
        np.right_shift(p32, 31, out=p32)
        PI24_f = PI24_buf[:nU]
        np.copyto(PI24_f, p32)

        pats = [pat for pat, _ in pat_items]
        sc_all = (PI24_f @ W_pat_f[pats].T).astype(np.int64)

        need = tot_rows * nU
        if need > IND_FLAT.size:
            IND_FLAT = np.empty(need + 64 * max_nU, dtype=np.float64)
        ind_mat = IND_FLAT[:need].reshape(tot_rows, nU)
        r_cur = 0
        for idx_p, tset in enumerate(tau_lists):
            if tset:
                m = len(tset)
                t_arr = np.array(tset, dtype=np.int64)[:, None]
                ind_mat[r_cur:r_cur + m] = (sc_all[:, idx_p][None, :] >= t_arr)
                r_cur += m

        B = B_buf[:nU]
        B[:, 0] = u_lo_i
        B[:, 1] = u_hi_f
        pi_pos = PI24_f[:, 1:]
        np.multiply(w_hi_f[:, None], pi_pos, out=B[:, 2:33])
        np.multiply(w_lo_f[:, None], pi_pos, out=B[:, 33:64])
        R_out = (ind_mat @ B).astype(np.int64)
        R_pi = (R_out[:, 2:33] << 14) + R_out[:, 33:64]

        ml_p = mass_lo[pop0]; mh_p = mass_hi[pop0]; pl_p = pi_lo[pop0]
        row_cursor = 0
        for idx_p, (_, entries) in enumerate(pat_items):
            tset = tau_lists[idx_p]
            if not tset:
                continue
            tau_to_row = {tv: row_cursor + k for k, tv in enumerate(tset)}
            row_cursor += len(tset)
            for (c, g, mult8) in entries:
                if R_int[c] == 0:
                    continue
                ac = ALP_arr[c]; xo = perm32_g_m1[g]
                if ac < M_ALPHA:
                    w_m = mult8 * (M_ALPHA - ac)
                    r_i = tau_to_row[TAU_arr[c]]
                    ml_p[c] += w_m * int(R_out[r_i, 0])
                    mh_p[c] += w_m * int(R_out[r_i, 1])
                    pl_p[c, 1:] += R_pi[r_i, xo].astype(object) * w_m
                if ac > 0:
                    w_m = mult8 * ac
                    r_i = tau_to_row[TAU_lo_arr[c]]
                    ml_p[c] += w_m * int(R_out[r_i, 0])
                    mh_p[c] += w_m * int(R_out[r_i, 1])
                    pl_p[c, 1:] += R_pi[r_i, xo].astype(object) * w_m

    pd9 = pd ** 9
    pw9_num = [(pn ** k) * (qn ** (9 - k)) for k in range(10)]
    DEN_P = 8 * M_ALPHA * S12 * pd9
    qn_t, qd_t = q_frac.numerator, q_frac.denominator
    q_comp = qd_t - qn_t
    qd5 = qd_t ** 5
    bern5_num = [(qn_t ** m.bit_count()) * (q_comp ** (5 - m.bit_count())) for m in range(32)]
    S_PI = 1 << 24

    min_mass_margin = Fraction(1, 1)
    tot_arcs = 0
    for c in range(1, 102):
        if R_int[c] == 0:
            continue
        P_lo_num = sum(pw9_num[k] * mass_lo[k][c] for k in range(1, 10))
        P_hi_num = sum(pw9_num[k] * mass_hi[k][c] for k in range(1, 10))
        assert P_lo_num * D >= R_int[c] * DEN_P, f"Mass fail class {c}"
        mg = Fraction(P_lo_num, DEN_P) - Fraction(R_int[c], D)
        if mg < min_mass_margin:
            min_mass_margin = mg
        mu_num = [0] * 32
        s_pos = 0
        for x in range(1, 32):
            v = sum(pw9_num[k] * int(pi_lo[k, c, x]) for k in range(1, 10)) * qd5
            mu_num[x] = v
            s_pos += v
        mu_num[0] = P_hi_num * S_PI * qd5 - s_pos
        assert mu_num[0] >= 0, f"Negative residual mass class {c}"
        target_num = [P_hi_num * S_PI * bern5_num[x] for x in range(32)]
        ok, info = dinic_strassen_exact_int(mu_num, target_num)
        assert ok, f"Strassen fail class {c}: {info}"
        tot_arcs += info

    print(
        f"[UPPER] Certified link {p_frac} -> {q_frac} | R_full={R_int[cid_full]}/{D}, "
        f"min_mass_margin={float(min_mass_margin):.2e}, {tot_arcs} arcs ({time.time() - t0:.2f}s)",
        file=sys.stderr, flush=True,
    )


# Embedded compact zlib+base64 chain certificate (untrusted hints verified 100% bit-exact above).
CHAIN_CERT_B64 = (
    "eNrtnLuO7Eh6hN/l2GUk857jjSdDxkKQIGNxMIAgedKuRoCsxb674osku1jTbB72VM3ZEbBGs7OY93tExp/841++/PdPf/rf//ry"
    "w1hucv77f/zpyw8xhNuXn+frBdd8e/vyT19++GO4lTputSy3EeJtyL0sMd6WkLJcC66qR1yCHlmPFJZbywoWFGcJuSlYL/KsSZ4L"
    "rixXHLhG17uOR1MiOSr+ovhL7KQUFSQNXITLJeOhlHNIPHBVBclDHiUmcqsEUeDY2hZuIRw/U6zEUOBM4QuFLwQphTwIl5Iyz7lv"
    "j8XhxpZKafwkgdjJMm+PRkaF5HPZ3lHLQiFLX3DxWHhXw5rK9KDmdSFfGqIk8iDzMigfbV0qP3sjnH1xBVIZyrImHiRfqValIWqh"
    "9M4oO9xbRhSoprImUDPvMnHJozZ8R/t6+/KvP/35f/5N/a8BQHb5Vpeb6qaKlnHr2xs1Qyvrm6bMw2OgplEjh3Jb0mOo9Z181VVf"
    "b+TCKNBgu6k0td1KuWkMxIFbhZRbXa2x0Dpj72OPhx8MFho6xLdsipyOO5/6SatX3Go9uedTraGyaRiv6df1SY+prx5+rP9Ge8tE"
    "fZgCFZ5PdUaPmzvhnk8Gecgfe8x464/1H9V6azLGEKHmUz+by9+CS17WZ2Meho89NKdVdpphidu/0e8tlm8azxo886nRoAZe3Rn3"
    "fDITNbg+9Jjx1h/rv573uWhsqygUU9UJhF7fLARUkbf4ZQ00X2lSqvgMbpV7xltDre96O8glOoHuuiRCpk5A1jmN7Drr8pHHjMeC"
    "Ri5h5lKci6bOP//4LzFr6jBMem+lqjiapCkui0Z/TYsWHGafZmXT4qLC312an6M0lrUaa2mDpaSUXkpJGhpyaAko6pzSehhaJuTq"
    "PYTctQhXZVAGK4tCKGTSmCgjDS2cmgA11BJy0ATbxW3y7qnxbiy9JY2fGnKurTvfHJbW1FQqUYsxON84Qk4xzLguacmjaWPQSlVU"
    "vNibppYKXLXgagSUqhJU17LmpoVevVZaaNonNNNL1hoWkgb3rpZ3Vy0p5Zz9TpUMlEWLVBshKRUtmKq3FjO960FLoHxzjdmra1FT"
    "9NYqG1hwUyqcnKlG9WvRgp4UvzoPFUa9WJLaNnV1bimt5R7JbefK2l5qkG9W/rVqXBBT/UqMewn0TKGP5FbrWuya46r4Gn27PLTX"
    "hMS2oBbKMRaWAdVVuyM1UhZDfR33ud3fpZrVRB6WXVtOoG41NbeIc0thZGru1iJc0VDVaFI41VWDg1RULbUWJb230L1GuxKoHiPR"
    "QqqPEtKyq45u2otZsar2k9ZC3Zf0HiNqi9GofMgjqwzZcbOq3d32dahtG7OidnVq16xWX6akXoqM4qqeqNRtZBVQCzv1zS0TYxdu"
    "SWo+equnGDuoogi3dJpc+1UQVqms+i2WGufI7nUZbc6PqBYJ+KaijZdwfQxNLa2TuxgdDDES/asiqyr0VlHnq3xf/3p7Q1hR02CD"
    "WGUHscYOY/F6RVlsNCruSGxdge2xsdgAZhYW6iV6gckgLFCTEI1mKcsREYBAMRvBgHSADglMkaoRFiipGi8tK/BZesUXyLKAFfr2"
    "KOyQCd+JjQA+qh+AIa4QQ8VYgyQ22jwMhnhQ5JyMVkigEA2PmgwxKEYyVCJlSuUYhkq1kBF4xMCnGmsBqWrdHs15DOIaqNAYlT2+"
    "UvNm9GMwBPBpixNlwadJGrCokZuWyS0aW3YD/FXapYEPG5uqG3b1JWWKq2G6/QS1NErfjSOpfgVhNbbiBvhrbAodTNxAxx0Q0mn2"
    "DpjqhNOy/QizgMsapN7pGjuG4YvfRPp6feNRER8CGVMF73Oq9EOw9d0E1StqYDsEcQip1TdwsuDORh9gnzs4+cjj4Qd7NdB+B07U"
    "ddolNHLnU63s/sat9U3u+fRW7Y0Z1GUksuIRD7THH+u/HTjRNqDhpt6bT3U8EG7nnk9PlPKxx8OP9Z/R1q7NKnHnMxv2TrxVJjzw"
    "s82W/tADPNw37PseAhfDRqU8n2CZuLqzW3s+Aa8aWh96zHjrj/Xfik7WXDSnVRRtv40VldDzTXKp5htGcKgPgTSUxxxZIPV9qPUd"
    "w+Cey+x49RAJpF1d8s3r922s4Cl87DHjUQlyybPh+i+RFpNHSClBdrTAdO09RmmactoSNaNCbU20VaURUilJq+Qtsx20JBh/D5e0"
    "QWpL1tK6i3Hwbhf3ntvd9+3dPe4ulXuMo3Bv5Tt8d+R75DoId16qc9euzPeaH9T3suso7tX0jtr53qvnMV5T5vMSHIW7WoKDcIfj"
    "7yDGYbjX1Py8j+6z7D42jubHkese9zzc+/S22f/Tf/7ZC8DRZL9HO58Qu3BKQnv5CPsYB+8OO+BgCOzivrkOO/ke7j79jt4d+R65"
    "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"
)


def certify_upper_chain():
    raw = json.loads(zlib.decompress(base64.b64decode(CHAIN_CERT_B64)).decode("utf-8"))
    assert isinstance(raw, list) and len(raw) >= 1
    ctx = build_exact_3x3x3_touch16()
    comp_cache = precompute_compressed_subs(ctx)
    q_cur = Fraction(1, 2)  # Campanino & Russo (1985): p_c^site(Z^3) <= 1/2
    for idx, link in enumerate(raw):
        p_f = Fraction(int(link["p_num"]), int(link["p_den"]))
        q_f = Fraction(int(link["q_num"]), int(link["q_den"]))
        assert q_f == q_cur and Fraction(0) < p_f < q_f, f"Broken chain at link {idx}: {p_f} -> {q_f} vs {q_cur}"
        W_orb = np.array(link["W_orb"], dtype=np.int64)
        verify_link_exact_64col(
            ctx, p_f, q_f, link["R"], W_orb, link["TAU24"],
            link.get("TAU24_lo"), link.get("ALPHA"), comp_cache=comp_cache,
        )
        q_cur = p_f
    return q_cur


def main():
    t_all = time.time()
    p_lo = certify_lower_exact(Fraction(P_LO_NUM, P_LO_DEN), K=10)
    p_hi = certify_upper_chain()
    assert p_lo < p_hi
    print(
        f"[DONE] Certified p_c^site(Z^3) in [{p_lo}, {p_hi}] ([{float(p_lo):.6f}, {float(p_hi):.6f}], "
        f"width={float(p_hi - p_lo):.6f}) in {time.time() - t_all:.2f}s",
        file=sys.stderr, flush=True,
    )
    print(json.dumps({"interval": [f"{p_lo.numerator}/{p_lo.denominator}", f"{p_hi.numerator}/{p_hi.denominator}"]}))


if __name__ == "__main__":
    main()
