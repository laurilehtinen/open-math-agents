"""Global stability of 2D plane Couette flow for all 0 < Re <= 530, streamwise period L = 1659/1000.

Certifies 0 <= kappa(1659/1000) <= 1/530 in exact rational, integer and outward-rounded ball arithmetic.
Prints {"interval": ["0", "1/530"]} on its last line. Method and error analysis: README.md.

Provenance and licence (Apache License 2.0, as the repository). All verifier code below this docstring is the
program of PR #355265 (MarcinSiennicki), which is byte for byte the program of PR #333242 (Lemonum1) building on
PR #304796 (treybeathard-jpg), PR #297779 (rongou), PR #287355 (CharlyCst), PR #265549 (jaykobdetar) and PR #271386
(moussan). Changes made in this file (laurilehtinen, with Gemini Helium (XHigh)):
  * this docstring;
  * the certificate data (PAYLOAD) at R = 530. Stages 1-2 are unchanged from PR #333242 / PR #355265 (R_j = 533).
    Stages 3-4 retain the rows of PR #355265 with updated multipliers, nodes and cover trees at R_j = 530.
    Stages 5-8 keep the radii b_j of PR #355265 with re-optimised (w, u, v, s, m_1, m_2) profiles, multipliers,
    nodes and cover trees at R_j = 530. The local basin retains the cells and mode profiles of PR #355265 with
    each sigma scaled by 1005/1000 and radius 539/10000.
"""
# ====================================================================================================
# Core verifier of PR #304796 (treybeathard; Apache-2.0), unchanged except that its 526 driver
# (verify_all) is left out.
# ====================================================================================================
"""Adaptive-Tier & Grouped-Identity Ball-Arithmetic Verifier Core for 2D Plane Couette Global Stability.

Incorporates all Strike-1 Astra 6.3 pre-mortem requirements:
  - F5: Explicit physical indexing documentation; H_in rebuilt cleanly from exact profile data per tier.
  - F6: Separated vertex certification & stage-wide cover verification (global duplicate rejection,
        merged integer Y_int dict across tiers, single check_moment_cover call per stage).
  - F7: Sequential per-tier streaming inside each stage (retains only compact predecessor row +
        integer Y_int bounds, keeping peak RSS around ~400 MiB, well within the 2 GiB Docker limit).
  - Signed horizontal/vertical predecessor mass tail deduction (Astra Strike-1 Harvest):
        c0_h = (s_v - rho + R * bound[0]) / 2  on omitted horizontal modes |k| > K,
        c0_v = (|s_v - rho| + R * bound[0]) / 2 on vertical modes n > N.
  - Grouped equivariant stress identities `thetas[g]` in verify_basin (5 harmonic buckets preserved).
"""

import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import base64
import itertools
import json
import lzma
import sys
import time
from fractions import Fraction as F
from math import isqrt

import numpy as np


def check(ok, msg="certificate mismatch"):
    if not ok:
        raise ArithmeticError(msg)


def mag(x):
    return np.abs(x.real) + np.abs(x.imag) if np.iscomplexobj(x) else np.abs(x)


EPS = 2.0**-47
PAD = 1.0e-220
ID_SCALE = 2**30
Y_SCALE = 2**28
PHASE = 15000

# Adaptive truncation tiers (N, K, d=17): dim in {511, 647, 883} <= 1024.
# Every fixed profile / moment / outer Fij row has |k| <= 4 and physical vertical index <= 19 < 35.
TIERS = (
    (35, 7, 17),   # Tier 0: dim=511, h_cap=918.0
    (39, 8, 17),   # Tier 1: dim=647, h_cap=1161.9
    (43, 10, 17),  # Tier 2: dim=883, h_cap=1735.6
)


class B:
    """Complex disks in the l1 norm on real and imaginary parts."""

    __array_priority__ = 10000

    def __init__(self, c, r=0.0):
        self.c = np.asarray(c, dtype=complex if np.iscomplexobj(c) else float)
        self.r = np.broadcast_to(np.asarray(r, dtype=float), self.c.shape)

    def __getitem__(self, key):
        return B(self.c[key], self.r[key])

    def __neg__(self):
        return B(-self.c, self.r)

    @property
    def H(self):
        return B(self.c.conj().T, self.r.T)

    @property
    def conj(self):
        return B(self.c.conj(), self.r)

    @property
    def re(self):
        return B(self.c.real, self.r)

    @property
    def im(self):
        return B(self.c.imag, self.r)

    def __add__(self, Y):
        y = ball(Y)
        c = self.c + y.c
        r = (self.r + y.r + EPS * mag(c)) * (1 + EPS) + PAD
        return B(c, r)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-ball(y))

    def __rsub__(self, y):
        return ball(y) + (-self)

    def __mul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        r = (a * (y.r + EPS * b) + self.r * (b + y.r)) * (1 + 4 * EPS) + PAD
        return B(self.c * y.c, r)

    __rmul__ = __mul__

    def __matmul__(self, Y):
        y = ball(Y)
        a = mag(self.c)
        b = mag(y.c)
        q = EPS * (self.c.shape[-1] + 1)
        r = (a @ (y.r + q * b) + self.r @ (b + y.r)) * (1 + 4 * q) + PAD
        return B(self.c @ y.c, r)

    def reciprocal(self):
        x = self.c
        check(x.ndim == 0 and not np.iscomplexobj(x) and x > self.r, "reciprocal not positive")
        d = 1.0 / x
        return B(d, (d * self.r / (x - self.r) + EPS * d) * (1 + 4 * EPS) + PAD)

    def upper(self):
        return float(np.nextafter(self.c + self.r, np.inf))

    def lower(self):
        return float(np.nextafter(self.c - self.r, -np.inf))

    def abs_upper_ball(self):
        """Outward nonnegative scalar ball bounding |x| for all real x in self."""
        check(self.c.ndim == 0 and not np.iscomplexobj(self.c), "abs_upper_ball scalar real")
        u = float(np.nextafter(abs(float(self.c)) + float(self.r), np.inf))
        return B(u, 0.0)

    def sym(self):
        return (self + self.H) * 0.5


def ball(x):
    return x if isinstance(x, B) else B(x)


def vec(x, scale_exp=35):
    a = np.asarray(x, dtype=object)
    check(all(type(v) is int and abs(v) < 2**53 for v in a.flat), "vec int range")
    return B(np.asarray(x, dtype=float) * (2.0**-scale_exp))


def scalar(x, scale_exp=35):
    return vec([x], scale_exp=scale_exp)[0]


def rational(x):
    u = float(x)
    check(np.isfinite(u) and (x == 0 or abs(u) > 1.0e-140), "rational range")
    return B(u, abs(u) * EPS + PAD)


def exactroot(x):
    q = 1 << 52
    a = isqrt(x.numerator * q * q // x.denominator)
    check(0 <= a < 2**53)
    return B(a / q, 2.0**-52)


def atan_rat(q):
    return sum(F((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(19))


def wave():
    w = (16 * atan_rat(5) - 4 * atan_rat(239)) * F(2000, 1659)
    return B(float(w), 2.0**-48)


def outer(a, b):
    a = ball(a)
    b = ball(b)
    return a[:, None] * b[None, :]


def zero(n):
    return B(np.zeros((n, n)))


def blank(n):
    t = zero(n)
    t.r = t.r.copy()
    return t


def hcat(a, b):
    return B(np.hstack((a.c, b.c)), np.hstack((a.r, b.r)))


def patch(A, rows, cols, T):
    key = np.ix_(rows, cols)
    v = A[key] + T
    A.c[key] = v.c
    A.r[key] = v.r


def sparse(dim, indices, value):
    ve = np.zeros(dim)
    ve[indices] = value.c
    check(np.all(value.r == 0))
    return B(ve)


def scatter(t, a, i):
    x = B(np.zeros(a))
    x.r = x.r.copy()
    x.c[i] = t.c
    x.r[i] = t.r
    return x


def asrat(matrix):
    c = np.array(matrix, dtype=float)
    return B(c, EPS * np.abs(c) + PAD)


def gaunt(d, n):
    out = np.zeros((n * n, d))
    for i in range(n):
        v = [F(int(i == j), 2 * i + 1) for j in range(n + d)]
        last = [F(0)] * len(v)
        for k in range(d):
            out[i * n : i * n + n, k] = list(map(float, v[:n]))
            if k == d - 1:
                break
            t = []
            for j in range(len(v) - 1):
                z = ((j + 1) * v[j + 1] + j * v[j - 1]) / (2 * j + 1)
                t.append(((2 * k + 1) * z - k * last[j]) / (k + 1))
            last, v = v, t
    return B(out, EPS * np.abs(out) + PAD)


def bernstein_poly(d):
    M = []

    def raise1(row, a=F(1), b=F(1)):
        n = len(row)
        return [
            ((n - k) * a * x + k * b * y) / n for k, (x, y) in enumerate(zip(row + [F(0)], [F(0)] + row))
        ]

    for i in range(32):
        a = F(i - 16, 16)
        b = a + F(1, 16)
        p = [[F(1)], [a, b]]
        for k in range(1, d - 1):
            t = raise1(p[-1], a, b)
            u = raise1(raise1(p[-2]))
            p.append([((2 * k + 1) * x - k * y) / (k + 1) for x, y in zip(t, u)])
        for r in range(d):
            while len(p[r]) < d:
                p[r] = raise1(p[r])
        M.extend(zip(*p))
    return asrat(M)


class Forms:
    """Exact-polynomial Fourier--Legendre operators with outward ball bounds."""

    def __init__(self, N=41, K=9, d=17):
        self.N = N
        self.K = K
        self.d = d
        self.tail_shift = d + 2
        self.alpha = wave()
        self.n = N + 3
        self.dim = N + 2 * K * (N - 1)
        n = self.n
        J = np.arange(n)
        u = np.sqrt(2 * J + 1.0)
        self.root = B(u, u * EPS)
        P = np.zeros((n, n))
        for i in range(1, n - 1):
            x = F(1, 2 * (2 * i + 1))
            P[i + 1, i] = float(x)
            P[i - 1, i] = -float(x)
        self.P = B(P, np.abs(P) * EPS + PAD)
        self.inj = B(np.eye(n)) * self.root[None, :]
        self.I = self.P @ self.inj
        self.II = self.P @ self.I
        self.gaunt = gaunt(d, n)
        self.bern = bernstein_poly(d)
        self.measure = B(1 / (2 * J + 1.0), EPS / (2 * J + 1.0))
        self.mass = B(np.diag(self.measure.c), np.diag(self.measure.r))
        self.coord = self.mult(B(np.eye(d)[:, 1] * 0.5))

        self.ids = {0: np.arange(N)}
        self.fields = {0: (self.I[:, 1 : N + 1], B(np.zeros((n, N))))}
        self.l = [B(np.zeros((N, N)))]
        self.g = [self.gram(self.fields[0][0])]
        self.diff = [B(np.eye(N))]
        self.proj = [B(np.eye(N))]
        self.zeta = B(np.array([1j**i for i in range(N - 1)])) * exactroot(F(1, 2))
        for k in range(1, K + 1):
            a = self.alpha * k
            ids = N + np.arange((2 * k - 2) * (N - 1), 2 * k * (N - 1))
            self.ids[k] = self.ids[-k] = ids
            X = self.extend(self.I)
            Y = self.extend(self.II) * (-1j) * a
            self.fields[k] = (X, Y)
            self.fields[-k] = (X.conj, Y.conj)
            xg = self.gram(X) * 2
            yg = self.gram(Y) * 2
            self.g.append(xg + yg)
            L = (X.H @ (self.coord @ X) + Y.H @ (self.coord @ Y)) * (1j) * a + X.H @ (self.mass @ Y)
            self.l.append(2 * L.re)
            E = B(np.eye(len(ids)))
            self.diff.append(E + a * a * (2 * xg + yg))
            self.proj.append(E + a * a * (4 * self.gram(X, N) + 2 * self.gram(Y, N - 1)))

    def extend(self, H):
        u = H[:, 2 : self.N + 1] * self.zeta[None, :]
        return hcat(u, 1j * u)

    def mult(self, c):
        a = self.gaunt @ c[: self.d]
        return B(a.c.reshape(self.n, self.n), a.r.reshape(self.n, self.n))

    def gram(self, X, j=None):
        Y = X[:j, :]
        return (Y.H @ (Y * self.measure[:j, None])).re

    def coeffs(self, k, c):
        t = c * self.zeta[: len(c.c)]
        a = self.alpha * k
        ids = np.arange(2, 2 + len(c.c))
        H = self.inj[:, ids] @ t
        X = self.I[:, ids] @ t
        Y = self.II[:, ids] @ t
        return 1j * a * X, 0.5 * (H + a * a * Y)

    def mono(self, x):
        check(np.max(mag(x.c[self.d :]), initial=0.0) == 0.0, "polynomial degree exceeds H.d")
        return self.bern @ x[: self.d]

    def sup(self, x):
        y = self.mono(x)
        return B(float(np.max(np.sqrt(y.c.real**2 + y.c.imag**2) + y.r)) * (1 + 1.0e-10) + 1.0e-12)

    def stress(self, k, c):
        f, g = self.coeffs(k, c)
        bound = max(self.sup(f + 1j * g).c, self.sup(f - 1j * g).c)
        u = self.mult(f)
        v = self.mult(g)
        Re = blank(self.dim + 1)
        Im = blank(self.dim + 1)
        for i in range(-self.K, self.K - k + 1):
            j = i + k
            x, y = self.fields[i]
            X, Y = self.fields[j]
            h = X.H @ (u @ x + v @ y) + Y.H @ (v @ x - u @ y)
            patch(Re, self.ids[j], self.ids[i], 2 * h.re)
            patch(Im, self.ids[j], self.ids[i], -2 * h.im)
        return Re.sym(), Im.sym(), B(bound)

    def stress_k0(self, v0_full):
        Vp = self.inj[:, 1 : self.N + 1] @ v0_full
        bound = self.sup(Vp) * 0.5
        T = self.mult(Vp)
        S0 = blank(self.dim)
        for k in range(1, self.K + 1):
            X, Y = self.fields[k]
            blk = (2 * (X.H @ (T @ Y)).re).sym()
            patch(S0, self.ids[k], self.ids[k], blk)
        return S0.sym(), bound


def loss(H, j):
    return (1 + (H.alpha * H.alpha) * (H.K**2) * rational(F(1, (2 * j - 3) * (2 * j + 1)))) * rational(
        F(1, (2 * j - 1) * (2 * j + 3))
    )


def pd_factor_rowsum(X, r_rowsum, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    check(np.all(np.isfinite(r_rowsum)) and np.all(r_rowsum >= 0))
    r_rowsum = r_rowsum * (1.0 + 1.0e-9) + 1.0e-100
    for margin in margins:
        try:
            L = np.linalg.cholesky(X - margin * np.eye(n))
        except np.linalg.LinAlgError:
            continue
        res = X - L @ L.T
        res.flat[:: n + 1] -= margin
        ares = np.abs(res)
        err = float(np.max(r_rowsum + np.sum(np.maximum(ares, ares.T), axis=1)))
        err += (4 * EPS * n) * float(np.sum(L**2)) + EPS * float(np.max(np.sum(np.abs(X), axis=1)))
        err_u = err * 1.000001 + 1.0e-100
        if err_u < margin:
            return L, float(np.nextafter(margin - err_u, -np.inf))
    raise ArithmeticError("pd certification failed")


def pd_factor(A, margins=(2.0**-15, 2.0**-18, 2.0**-21, 2.0**-24, 2.0**-28, 2.0**-32)):
    X = A.c
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    r_sym = np.maximum(A.r, A.r.T)
    return pd_factor_rowsum(X, np.sum(r_sym, axis=1), margins=margins)


def pd(A):
    _, gamma = pd_factor(A)
    return gamma


def component(H, p, im):
    n = H.N
    if p == 0:
        return H.ids[0]
    return H.ids[p][(n - 1) * im : (n - 1) * (im + 1)]


def build_H_in(H, modes):
    """Build exact representation of the inner quadratic form I = ||u||^2 + sum eta_a |a_a|^2 on Forms H."""
    H_in = blank(H.dim)
    for k in range(H.K + 1):
        ix = H.ids[k]
        patch(H_in, ix, ix, H.g[k])
    for md in modes:
        p = int(md["k"])
        eta = F(md["eta"])
        check(-1 < eta < 0 and 0 <= p <= min(H.K, 3), "H_in mode spec")
        ix = H.ids[p]
        G = H.g[p]
        co = vec(md["coeff"])
        if p == 0:
            check(len(co.c) <= (H.d - 1) // 2, "H_in k0 deg")
            v = sparse(H.N, np.arange(1, 2 * len(co.c), 2), co)
            mom = G @ v
            patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
        else:
            check(len(co.c) <= H.d - 4, "H_in kp deg")
            for ph in (0, 1):
                v = sparse(len(ix), ph * (H.N - 1) + np.arange(len(co.c)), co)
                mom = G @ v
                patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
    return H_in


class Stage:
    """Outer absorbing stage at Reynolds number R (with r=0 form E and r=R pencil A)."""

    def __init__(self, H, R_val, prev, row):
        self.H = H
        self.R = R_val
        d = H.dim
        N = H.N
        b, s, w, u, v, j, l, Fij = row
        max_w = (H.d - 1) // 2
        max_uv = H.d - 4
        check(len(w) <= max_w and len(u) <= max_uv and len(v) <= max_uv and N >= 30 and H.K >= 6, "Stage deg")
        check(b > 2**14 and s > 0, "Stage b,s")
        self.b = b = scalar(b)
        self.s = s = scalar(s)
        self.delta = B(0.0)
        self.w = w = sparse(N, np.arange(1, 2 * len(w), 2), vec(w))
        self.m = {1: scalar(j), 2: scalar(l)}
        self.v = {}
        self.norm = {}
        self.Wp = H.inj[:, 1 : N + 1] @ w
        self.bound = {0: H.sup(B(np.eye(H.n)[:, 0]) - self.Wp), 1: B(0.0), 2: B(0.0)}
        T = H.mult(self.Wp)
        z = B(np.eye(d + 1)[d])
        ell = {5: z}
        self.A = {k: blank(d + 1) for k in (1, 3, 4, 5)}
        self.E = blank(d + 1)
        self.S = blank(d + 1)
        for k, ix in H.ids.items():
            if k < 0:
                continue
            G = H.g[k]
            D = H.proj[k]
            L = H.l[k]
            A = D - (s * 0.5) * G
            C = L.sym()
            if k:
                X, Y = H.fields[k]
                C = C - (2 * (X.H @ (T @ Y)).re).sym()
            P = G
            if k in (1, 2):
                i = 2 * k - 1
                co = vec(u if k == 1 else v)
                m = self.m[k]
                active = bool(np.any(co.c))
                check((active and prev is not None and m.c > 0) or (not active and m.c == 0), "active/m")
                if active:
                    rt, it, self.bound[k] = H.stress(k, co)
                    self.A[i] = rt * (R_val * m)
                    if k == 2:
                        self.A[i + 1] = it * (R_val * m)
                for ii in (0, 1):
                    a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                    self.v[i + ii] = a
                    h = G @ a
                    self.norm[i + ii] = a @ h
                    check(self.norm[i + ii].upper() < 1.0, "mode norm < 1")
                    if active:
                        ap = prev.v[i + ii]
                        cross = h @ ap
                        e = a @ h + cross * cross * (1 - prev.norm[i + ii]).reciprocal()
                        check((m * m - prev.b * prev.b * e).lower() > 0.0, "moment cap")
                        if i + ii != 2:
                            ell[i + ii] = scatter(h * m.reciprocal(), d + 1, ix)
                    A = A - outer(h, H.diff[k] @ a - s * 0.5 * h).sym()
                    C = C - outer(h, L.H @ a).sym()
                    if i + ii == 2:
                        A = A + PHASE * outer(h, h)
                    P = P - outer(h, h)
            patch(self.E, ix, ix, A)
            patch(self.A[5], ix, ix, A + R_val * C)
            patch(self.S, ix, ix, P * 0.5)
        gw = H.g[0] @ w
        ww = w @ gw
        hz = scatter(w - s * gw, d + 1, H.ids[0])
        goal = b - 2.0**-23
        shift = outer(z, hz).sym() + outer(z, z) * (s * 0.5 * (goal * goal - ww))
        self.E = self.E + shift
        self.A[5] = self.A[5] + shift
        self.S = (
            self.S + outer(z, scatter(gw, d + 1, H.ids[0])).sym() + outer(z, z) * (0.5 * (ww - b * b))
        )
        self.target = self.S + outer(z, z) * (0.5 * (b * b - goal * goal))
        self.prev = prev.S if prev is not None else None
        self.ell = ell
        for ij, terms in Fij.items():
            i, j_idx = map(int, ij)
            check(i in ell and j_idx in ell, "Fij keys")
            arr = np.zeros(d + 1)
            for k_code, t_vals in terms:
                if k_code == 99:
                    check(len(t_vals) == 1)
                    arr[d] = scalar(t_vals[0], scale_exp=30).c
                else:
                    ix = component(H, abs(k_code), int(k_code < 0))
                    check(len(t_vals) <= min(len(ix), 10) and abs(k_code) <= 4)
                    arr[ix[: len(t_vals)]] = vec(t_vals, scale_exp=30).c
            f = B(arr)
            self.A[i] = self.A[i] + outer(f, ell[j_idx]).sym()
            self.A[j_idx] = self.A[j_idx] - outer(f, ell[i]).sym()


def direct_entry(stage, H_in, radius):
    d = stage.H.dim
    target = blank(d + 1)
    block = H_in * 0.5
    target.c[:d, :d], target.r[:d, :d] = block.c, block.r
    value = rational(-radius * radius / 2)
    target.c[d, d], target.r[d, d] = value.c, value.r
    change = (stage.target - target) * stage.s
    stage.E = stage.E + change
    stage.A[5] = stage.A[5] + change
    stage.target = target


def reduce_form(Q, M, r, rho, c1, c2):
    """Exact horizontal and vertical tail deduction (with exact signed predecessor mass term)."""
    H = Q.H
    n = H.N
    k = H.K
    diff_sr = Q.s - rho
    c0_h = (diff_sr + r * Q.bound[0]) * 0.5 + Q.delta
    c0_v = (diff_sr.abs_upper_ball() + r * Q.bound[0]) * 0.5 + Q.delta
    c = c1 + c2
    check((H.alpha * H.alpha * (k + 1) ** 2 - c0_h - 2 * c).lower() > 0, "horiz tail")
    a = M.sym()
    a.r = a.r.copy()
    for i, t in [(k, c), (k - 1, c2)]:
        patch(a, H.ids[i], H.ids[i], -t * H.g[i])
    C = c0_v + 3 * c
    j = n + 1 - H.tail_shift
    tail = loss(H, n + 1)
    p = C * C * tail * loss(H, j) * (1 - C * tail).reciprocal()
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k)] >= j)[0]
    minus = a[shell, shell] - p
    a.c[shell, shell] = minus.c
    a.r[shell, shell] = minus.r
    g = np.ones(H.dim + 1)
    g[-1] = 5.0
    return a * B(g[:, None] * g[None, :])


CORNERS = tuple(itertools.product((0, 1), repeat=3))
CUBIC_GRID = tuple(itertools.product(range(4), repeat=3))
TO_BERNSTEIN = np.array([[6, 0, 0, 0], [-5, 18, -9, 2], [2, -9, 18, -5], [0, 0, 0, 6]], dtype=object)
WEIGHTS = [
    [(i if a else 3 - i) * (j if b else 3 - j) * (k if c else 3 - k) for i, j, k in CUBIC_GRID]
    for a, b, c in CORNERS
]


def check_moment_cover(lower_bounds):
    def visit(lo, hi, depth):
        div = 2**depth
        if sum(max(0, l, -h) ** 2 for l, h in zip(lo, hi)) > div**2:
            return 1
        corners = [tuple(F(h if b else l, div) for b, l, h in zip(bits, lo, hi)) for bits in CORNERS]
        if all(v in lower_bounds for v in corners):
            sites = np.array(
                [
                    [3 * l + i * (h - l) for l, h, i in zip(lo, hi, ijk)] + [3 * div]
                    for ijk in CUBIC_GRID
                ],
                dtype=object,
            )
            samples = np.zeros(64, dtype=object)
            for v, weights in zip(corners, WEIGHTS):
                values = np.sum((sites @ lower_bounds[v]) * sites, axis=1)
                samples += np.array(weights, dtype=object) * values
            check(all(type(v) is int for v in samples))
            coefficients = samples.reshape(4, 4, 4)
            for axis in range(3):
                coefficients = np.moveaxis(
                    np.tensordot(TO_BERNSTEIN, coefficients, axes=(1, axis)), 0, axis
                )
            if min(coefficients.flat) > 0:
                return 1
        check(depth < 12, "bernstein depth exceeded")
        mid = [l + h for l, h in zip(lo, hi)]
        return sum(
            visit(
                [m if b else 2 * l for b, m, l in zip(bits, mid, lo)],
                [2 * h if b else m for b, m, h in zip(bits, mid, hi)],
                depth + 1,
            )
            for bits in CORNERS
        )

    return visit([0, -1, 0], [1, 1, 1], 0)


def solve_lower_blocked(L, RHS, bs=64):
    n = L.shape[0]
    Z = RHS.copy()
    for i in range(0, n, bs):
        i2 = min(n, i + bs)
        Z[i:i2] = np.linalg.solve(L[i:i2, i:i2], Z[i:i2])
        if i2 < n:
            Z[i2:] -= L[i2:, i:i2] @ Z[i:i2]
    return Z


def certify_nodes_on_tier(stage, prev, tier_nodes, bounds, mu=200.0):
    """Certify a subset of vertices on a single truncation tier, writing exact integer Y_int into `bounds`.
    Separating vertex certification from check_moment_cover ensures:
      - One global coordinate uniqueness check across all tiers (F6)
      - Sequential tier streaming with bounded memory (F7)
      - Each vertex certifies M_v(z) >= ell(z)^T Y_v ell(z) on the full infinite-dimensional Hilbert space V!
    """
    H = stage.H
    d = H.dim
    n = H.N
    k_max = H.K
    T4_rows = [stage.ell[1], stage.ell[3], stage.ell[4], stage.ell[5]]
    T4 = B(np.stack([v.c for v in T4_rows]), np.stack([v.r for v in T4_rows]))
    scale = np.ones(d + 1)
    scale[-1] = 5.0
    T4 = T4 * B(scale)
    T4H = T4.H
    mu_I4 = B(mu * np.eye(4))
    mu_TtT = (T4H @ T4) * B(mu)

    g2 = B(scale[:, None] * scale[None, :])
    A5_s = (stage.A[5].sym() * g2 + mu_TtT).sym()
    A1_s = (stage.A[1].sym() * g2).sym()
    A3_s = (stage.A[3].sym() * g2).sym()
    A4_s = (stage.A[4].sym() * g2).sym()
    Sp_s = (prev.S.sym() * g2).sym()
    G_s = (stage.target.sym() * g2).sym()

    def rowsums(M):
        r_sym = np.maximum(M.r, M.r.T)
        a_sym = np.abs(M.c)
        return M.c, np.sum(r_sym, axis=1), np.sum(a_sym, axis=1), np.sum(a_sym + r_sym, axis=1)

    A5_c, A5_rs, A5_as, _ = rowsums(A5_s)
    A1_c, A1_rs, A1_as, A1_ars = rowsums(A1_s)
    A3_c, A3_rs, A3_as, A3_ars = rowsums(A3_s)
    A4_c, A4_rs, A4_as, A4_ars = rowsums(A4_s)
    Sp_c, Sp_rs, Sp_as, Sp_ars = rowsums(Sp_s)
    G_c, G_rs, G_as, G_ars = rowsums(G_s)

    j_sh = n + 1 - H.tail_shift
    tail_val = loss(H, n + 1)
    loss_j = loss(H, j_sh)
    tail_prod = tail_val * loss_j
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k_max)] >= j_sh)[0]
    ix_K = H.ids[k_max]
    ix_Km1 = H.ids[k_max - 1]
    gK_c, gK_rs, gK_as, gK_ars = rowsums(H.g[k_max].sym())
    gKm1_c, gKm1_rs, gKm1_as, gKm1_ars = rowsums(H.g[k_max - 1].sym())
    h_cap = H.alpha * H.alpha * (k_max + 1) ** 2
    R_bnd0 = B(stage.R) * stage.bound[0]
    R_m1_b1 = stage.R * stage.m[1] * stage.bound[1]
    R_m2_b2 = stage.R * stage.m[2] * stage.bound[2]

    eps_cs = 2.0**-32
    eps_cs_b = B(1.0 + eps_cs)
    inv_eps_fac = 1.0 + 1.0 / eps_cs
    pad_row = (d + 1) * 16.0 * PAD
    K_c = np.empty_like(A5_c)

    for pt_str, rho_str, shift_str in tier_nodes:
        t = tuple(F(s) for s in pt_str)
        rho = F(rho_str)
        sh_f = F(shift_str)
        check(len(t) == 3 and t[0] >= 0 and rho >= 0 and sh_f <= 0 and t not in bounds, "node spec")
        x, y, w = map(rational, t)
        r_b = rational(rho)
        extra = -rational(sh_f)
        s_v = stage.s - extra
        check(s_v.lower() > 0, "positive rate")

        # Exact signed horizontal & vertical tail deductions (Astra Strike-1 Harvest)
        diff_sr = s_v - r_b
        c0_h = (diff_sr + R_bnd0) * 0.5 + stage.delta
        c0_v = (diff_sr.abs_upper_ball() + R_bnd0) * 0.5 + stage.delta
        c1 = R_m1_b1 * x
        c2 = R_m2_b2 * exactroot(t[1] ** 2 + t[2] ** 2)
        c_tot = c1 + c2
        check((h_cap - c0_h - 2 * c_tot).lower() > 0, "horiz tail")
        C_val = c0_v + 3 * c_tot
        p_val = C_val * C_val * tail_prod * (1 - C_val * tail_val).reciprocal()

        xc, yc, wc, rc = float(x.c), float(y.c), float(w.c), float(r_b.c)
        ax, ay, aw, ar = abs(xc), abs(yc), abs(wc), abs(rc)
        np.copyto(K_c, A5_c)
        if xc != 0.0:
            K_c += xc * A1_c
        if yc != 0.0:
            K_c += yc * A3_c
        if wc != 0.0:
            K_c += wc * A4_c
        if rc != 0.0:
            K_c += rc * Sp_c
        ec = float(extra.c)
        if ec != 0.0:
            K_c += ec * G_c
        K_rs = (
            A5_rs
            + ax * A1_rs
            + float(x.r) * A1_ars
            + ay * A3_rs
            + float(y.r) * A3_ars
            + aw * A4_rs
            + float(w.r) * A4_ars
            + ar * Sp_rs
            + float(r_b.r) * Sp_ars
            + abs(ec) * G_rs
            + float(extra.r) * G_ars
            + (12.0 * EPS) * (A5_as + ax * A1_as + ay * A3_as + aw * A4_as + ar * Sp_as + abs(ec) * G_as)
        ) * (1.0 + 16.0 * EPS) + pad_row

        ct_c, ct_r = float(c_tot.c), float(c_tot.r)
        c2_c, c2_r = float(c2.c), float(c2.r)
        K_c[np.ix_(ix_K, ix_K)] -= ct_c * gK_c
        K_rs[ix_K] += (ct_c * gK_rs + ct_r * gK_ars + (3.0 * EPS) * ct_c * gK_as) * (
            1.0 + 8.0 * EPS
        ) + EPS * np.sum(np.abs(K_c[ix_K]), axis=1)
        K_c[np.ix_(ix_Km1, ix_Km1)] -= c2_c * gKm1_c
        K_rs[ix_Km1] += (c2_c * gKm1_rs + c2_r * gKm1_ars + (3.0 * EPS) * c2_c * gKm1_as) * (
            1.0 + 8.0 * EPS
        ) + EPS * np.sum(np.abs(K_c[ix_Km1]), axis=1)

        p_c, p_r = float(p_val.c), float(p_val.r)
        K_c[shell, shell] -= p_c
        K_rs[shell] += (p_r + EPS * (np.abs(K_c[shell, shell]) + abs(p_c))) * (1.0 + 4.0 * EPS) + PAD

        L, gamma = pd_factor_rowsum(K_c, K_rs, margins=(2.0**-16, 2.0**-18, 2.0**-20, 2.0**-22))
        Z = solve_lower_blocked(L, T4H.c, bs=64)
        E_ball = T4H - B(L) @ B(Z)
        E_abs = np.abs(E_ball.c) + E_ball.r
        e_E_sq = float(np.sum(E_abs * E_abs)) * (1.0 + 1.0e-10) + 1.0e-100

        S_ball = B(Z).H @ B(Z)
        S_c = 0.5 * (S_ball.c + S_ball.c.T)
        W_cand = np.linalg.inv(S_c) * (1.0 / (1.0 + 4.0 * eps_cs))
        Y_cand = 0.5 * (W_cand + W_cand.T) - mu * np.eye(4)
        Y_int = np.array([[round(float(val) * Y_SCALE) for val in row] for row in Y_cand], dtype=object)
        for i in range(4):
            for j_i in range(i + 1, 4):
                Y_int[j_i, i] = Y_int[i, j_i]
        check(all(abs(v) < 2**53 for row in Y_int for v in row), "Y_int float64 exactness")

        W_ball = B(np.array(Y_int, dtype=float) * (2.0**-28)) + mu_I4
        pd_factor(W_ball, margins=(2.0**-10, 2.0**-15, 2.0**-20, 2.0**-25))
        pd_factor(
            W_ball - eps_cs_b * (W_ball @ S_ball @ W_ball),
            margins=(2.0**-24, 2.0**-28, 2.0**-32, 2.0**-36, 2.0**-40),
        )
        W_abs = np.abs(W_ball.c) + W_ball.r
        W_fro_u = float(np.sqrt(np.sum(W_abs * W_abs))) * (1.0 + 1.0e-10)
        check(inv_eps_fac * e_E_sq * W_fro_u < gamma, "Schur residual check failed")

        bounds[t] = Y_int


def close_tails_basin(H, R_val, matrix, harmonic, charge, delta_eff, factors=None):
    if factors is None:
        factors = [F(1)] * 5
    dmin, dh = min(factors), factors[-1]
    c0 = B(R_val * 0.5) + rational(delta_eff)
    global_charge = charge * rational(1 / dmin)
    tail_charge = charge * rational(1 / dh)
    if harmonic == 0:
        check(
            (H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - tail_charge).lower() > 0, "basin k=0 horiz tail"
        )
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        C = c0 + global_charge
    else:
        check(
            (H.alpha * H.alpha * (H.K + 1) ** 2 - c0 - 2 * tail_charge).lower() > 0, "basin horiz tail"
        )
        lowered = matrix.sym()
        lowered.r = lowered.r.copy()
        for k in range(H.K - harmonic + 1, H.K + 1):
            patch(lowered, H.ids[k], H.ids[k], -charge * H.g[k])
        C = c0 + 3 * global_charge
    first = H.N + 1 - H.tail_shift
    tail = loss(H, H.N + 1)
    cost = C * C * tail * loss(H, first) * (1 - C * tail).reciprocal()
    degrees = np.r_[np.arange(1, H.N + 1), np.tile(np.arange(2, H.N + 1), 2 * H.K)]
    shell = np.where(degrees >= first)[0]
    weights = np.concatenate([np.full(len(H.ids[k]), float(factors[min(k, 4)])) for k in range(H.K + 1)])
    diagonals = lowered[shell, shell] - cost * asrat(weights[shell])
    lowered.c[shell, shell] = diagonals.c
    lowered.r[shell, shell] = diagonals.r
    return lowered


def basin_identities_spec(modes, K, N, id_deg):
    m = len(modes)
    check(id_deg == 13 and 2 * id_deg <= N and K >= 6)
    n0 = 2 * id_deg
    nk = min(id_deg, N - 1)
    specs = []
    for a in range(m):
        pa = modes[a]["k"]
        if pa >= 1:
            for j in range(0, n0, 2):
                specs.append([(a, F(1), a, 1, 0, 0, j)])
    for a in range(m):
        pa = modes[a]["k"]
        ea = F(modes[a]["eta"])
        for b in range(a + 1, m):
            pb = modes[b]["k"]
            eb = F(modes[b]["eta"])
            if pa == 0 and pb == 0:
                for j in range(1, n0, 2):
                    specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
            elif pa == 0 and pb >= 1:
                for j in range(nk):
                    specs.append(
                        [
                            (b, F(1) / eb, a, 0, pb, 0, j),
                            (a, F(-1) / ea, b, 0, pb, 0, j),
                            (a, F(-1) / ea, b, 1, pb, 1, j),
                        ]
                    )
            else:
                r = pb - pa
                if r == 0:
                    for j in range(1, n0, 2):
                        specs.append([(a, F(1) / ea, b, 0, 0, 0, j), (b, F(-1) / eb, a, 0, 0, 0, j)])
                    for j in range(0, n0, 2):
                        specs.append([(a, F(1) / ea, b, 1, 0, 0, j), (b, F(1) / eb, a, 1, 0, 0, j)])
                elif r <= K:
                    for j in range(nk):
                        specs.append(
                            [
                                (a, F(1) / ea, b, 0, r, 0, j),
                                (a, F(1) / ea, b, 1, r, 1, j),
                                (b, F(-1) / eb, a, 0, r, 0, j),
                                (b, F(1) / eb, a, 1, r, 1, j),
                            ]
                        )
                rs = pa + pb
                if rs <= K:
                    for j in range(nk):
                        specs.append(
                            [
                                (a, F(1) / ea, b, 0, rs, 0, j),
                                (a, F(1) / ea, b, 1, rs, 1, j),
                                (b, F(-1) / eb, a, 0, rs, 0, j),
                                (b, F(-1) / eb, a, 1, rs, 1, j),
                            ]
                        )
    return specs


def verify_basin(H, R_val, data):
    """Prove local decay at both endpoints with grouped cell-dependent equivariant stress identities."""
    modes = data["modes"]
    delta = F(data["delta"])
    radius = F(data["radius"])
    id_deg = int(data["id_deg"])
    check(
        radius > 0 and delta > 0 and [md["k"] for md in modes] == [0, 1, 1, 2, 2, 3, 3], "basin header"
    )
    mode_ks = [int(md["k"]) for md in modes]
    check(mode_ks == sorted(mode_ks) and all(0 <= k_m <= min(H.K, 3) for k_m in mode_ks), "mode k")
    m = len(modes)

    H_in = blank(H.dim)
    P_occ = blank(H.dim)
    B_Re = blank(H.dim)
    B_0 = blank(H.dim)
    for k in range(H.K + 1):
        ix = H.ids[k]
        patch(H_in, ix, ix, H.g[k])
        patch(B_Re, ix, ix, H.proj[k] + R_val * H.l[k].sym() - rational(delta) * H.g[k])
        patch(B_0, ix, ix, H.proj[k] - rational(delta) * H.g[k])

    moms = {}
    raw_stress = []
    sups = []
    etas = []
    ws = []
    for a, md in enumerate(modes):
        p = int(md["k"])
        eta = F(md["eta"])
        w_occ = F(md["w_occ"])
        check(-1 < eta < 0 and w_occ > 0, "mode eta/w_occ")
        etas.append(eta)
        ws.append(w_occ)
        ix = H.ids[p]
        G = H.g[p]
        if p == 0:
            co = vec(md["coeff"])
            check(len(co.c) <= (H.d - 1) // 2, "k0 deg")
            v = sparse(H.N, np.arange(1, 2 * len(co.c), 2), co)
            mom = G @ v
            moms[(a, 0)] = (ix, mom)
            patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
            patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
            t0 = H.diff[0] @ v
            dB = rational(eta) * outer(mom, t0).sym()
            patch(B_Re, ix, ix, dB)
            patch(B_0, ix, ix, dB)
            S0, sup0 = H.stress_k0(v)
            raw_stress.append(S0)
            sups.append(sup0)
        else:
            co = vec(md["coeff"])
            check(len(co.c) <= H.d - 4 and p <= H.K, "kp deg")
            for ph in (0, 1):
                v = sparse(len(ix), ph * (H.N - 1) + np.arange(len(co.c)), co)
                mom = G @ v
                moms[(a, ph)] = (ix, mom)
                patch(H_in, ix, ix, rational(eta) * outer(mom, mom))
                patch(P_occ, ix, ix, rational(w_occ) * outer(mom, mom))
                tRe = H.diff[p] @ v + R_val * (H.l[p].H @ v)
                t0 = H.diff[p] @ v
                patch(B_Re, ix, ix, rational(eta) * outer(mom, tRe).sym())
                patch(B_0, ix, ix, rational(eta) * outer(mom, t0).sym())
            re_m, _, sup_p = H.stress(p, co)
            raw_stress.append(re_m[:-1, :-1])
            sups.append(sup_p)

    for k in range(min(H.K, 3) + 1):
        ix = H.ids[k]
        pd(H_in[np.ix_(ix, ix)] - P_occ[np.ix_(ix, ix)])

    pd(close_tails_basin(H, 0, B_0, 1, B(0.0), delta))
    pd(close_tails_basin(H, R_val, B_Re, 1, B(0.0), delta))

    specs = basin_identities_spec(modes, H.K, H.N, id_deg)
    thetas = data["thetas"]
    check(isinstance(thetas, list) and len(thetas) >= 1, "basin thetas")
    for th in thetas:
        check(len(th) == len(specs) and all(type(v) is int and abs(v) < 2**53 for v in th), "theta len/int")

    # Group cells by theta_idx to stream corrected stress matrices one group at a time (F7 memory hygiene)
    cells_by_g = {}
    low = F(0)
    cell_bounds = []
    for ci, cell in enumerate(data["cells"]):
        high = F(cell["high"])
        check(low < high <= 1, "cell ordering")
        g_idx = int(cell.get("theta_idx", 0))
        check(0 <= g_idx < len(thetas), "theta_idx range")
        cell_bounds.append((ci, low, high, g_idx, cell))
        cells_by_g.setdefault(g_idx, []).append((ci, low, high, cell))
        low = high
    check(low == 1, "occupation cover")

    n_checks = 0
    for g_idx, group_cells in cells_by_g.items():
        corr = [blank(H.dim) for _ in range(m)]
        for coeff_int, terms in zip(thetas[g_idx], specs):
            if coeff_int == 0:
                continue
            for target, sc_rat, mom_a, mom_ph, fk, fph, fj in terms:
                ix_m, mom_v = moms[(mom_a, mom_ph)]
                col_idx = H.ids[fk][fph * (H.N - 1) + fj] if fk >= 1 else H.ids[0][fj]
                val = mom_v * rational(sc_rat * F(coeff_int, ID_SCALE))
                patch(corr[target], ix_m, np.array([col_idx]), B(val.c[:, None], val.r[:, None]))
        stress_g = [(raw_stress[a] + corr[a].sym()).sym() for a in range(m)]
        del corr

        for _ci, lo_c, hi_c, cell in group_cells:
            alphas = [F(x) for x in cell["alpha"]]
            sigmas = [F(x) for x in cell["sigma"]]
            check(len(alphas) == m and len(sigmas) == m, "cell dims")
            check(all(a >= 0 for a in alphas) and all(s > 0 for s in sigmas), "cell signs")
            shares = [[F(d) for d in row] for row in cell["share"]]
            check(len(shares) == m and all(len(v) == 5 and min(v) > 0 for v in shares), "cell shares")
            for j in range(5):
                lhs = (
                    (R_val * radius) ** 2
                    * hi_c
                    * sum((etas[a] * sigmas[a] * shares[a][j]) ** 2 / ws[a] for a in range(m))
                )
                check(lhs < 1, "harmonic budget")
            occupation = rational(lo_c) * H_in - P_occ
            for a in range(m):
                p = mode_ks[a]
                al = alphas[a]
                inv = rational(1 / sigmas[a])
                factors = shares[a]
                base = rational(al) * occupation
                base.r = base.r.copy()
                for k in range(H.K + 1):
                    ix = H.ids[k]
                    patch(base, ix, ix, rational(factors[min(k, 4)]) * B_Re[np.ix_(ix, ix)])
                for sign in (1, -1) if p == 0 else (1,):
                    test = base + sign * inv * stress_g[a]
                    pd(
                        close_tails_basin(
                            H, R_val, test, p, inv * sups[a], delta + al * lo_c / min(factors), factors
                        )
                    )
                    n_checks += 1
        del stress_g
    return n_checks

# ====================================================================================================
# Rigorous floating Bernstein box check (this build).
# ====================================================================================================
U = 2.0 ** -53
TB = np.array([[6, 0, 0, 0], [-5, 18, -9, 2], [2, -9, 18, -5], [0, 0, 0, 6]], float)
TBA = np.abs(TB)


def gamma(n):
    return n * U / (1.0 - n * U)


class BoxChecker:
    def __init__(self, D):
        self.D = D
        self.corners = list(itertools.product((0, 1), repeat=D))
        self.grid = np.array(list(itertools.product(range(4), repeat=D)), float)        # 4^D x D, entries 0..3
        # integer multilinear weights: corner bit 1 -> i, bit 0 -> 3 - i
        self.W = np.array([np.prod(np.where(np.array(bits)[None, :] == 1, self.grid, 3.0 - self.grid), axis=1)
                           for bits in self.corners])                                   # 2^D x 4^D
        # number of products in the longest sum chain (sample: 2^D corners x (D+1)^2 terms, each product of 4 ints;
        # transform: 4 terms per axis, D axes) -> bound for gamma
        self.n_s = (2 ** D) * (D + 1) ** 2 + 8
        self.n_t = 4 * D + 4

    def check(self, lo, hi, div, Ys):
        """lo, hi: integer endpoints at scale div (t = lo/div ...). Ys: list of 2^D (D+1)x(D+1) float arrays holding
        exact integers (|entries| < 2^53), in self.corners order. Returns (ok, min_coeff, err_bound)."""
        D = self.D
        lo = np.asarray(lo, float); hi = np.asarray(hi, float)
        S = np.c_[3.0 * lo[None, :] + self.grid * (hi - lo)[None, :], np.full(len(self.grid), 3.0 * div)]   # exact ints
        SA = np.abs(S)
        samp = np.zeros(len(S)); samp_abs = np.zeros(len(S))
        for Wv, Y in zip(self.W, Ys):
            q = np.einsum("ij,jk,ik->i", S, Y, S)
            qa = np.einsum("ij,jk,ik->i", SA, np.abs(Y), SA)
            samp += Wv * q
            samp_abs += Wv * qa
        # error of the samples: |samp - exact| <= gamma(n_s) * samp_abs_exact, and samp_abs_exact <= samp_abs (1 + gamma(n_s))
        g_s = gamma(self.n_s)
        e_s = g_s * samp_abs * (1.0 + g_s)
        c = samp.reshape((4,) * D); ca = samp_abs.reshape((4,) * D); ce = e_s.reshape((4,) * D)
        for ax in range(D):
            c = np.moveaxis(np.tensordot(TB, c, axes=(1, ax)), 0, ax)
            ca = np.moveaxis(np.tensordot(TBA, ca, axes=(1, ax)), 0, ax)
            ce = np.moveaxis(np.tensordot(TBA, ce, axes=(1, ax)), 0, ax)
        # transform error: computed c differs from the exact transform of the computed samples by at most
        # gamma(n_t) * (|TB| x..x |TB|) |samples| <= gamma(n_t) * ca; propagated sample error <= ce (exact |TB| transform).
        g_t = gamma(self.n_t)
        err = (g_t * ca + ce) * (1.0 + 4.0 * g_t) * 1.0001 + 1e-300
        lowest = c - err
        return bool(np.min(lowest) > 0.0), float(np.min(c)), float(np.max(err))

# ====================================================================================================
# Verifier extension (this build): k=3 moments, D-dimensional nodes, a priori Cholesky bound,
# explicit cover trees.
# ====================================================================================================
U = 2.0 ** -53
PARS = {1: (1,), 3: (1, 3, 4), 5: (1, 3, 4, 6, 7)}
IDX = {1: 1, 2: 3, 3: 6}          # first moment index of harmonic k (k=1: 1 (2 = Im a1 is not a coordinate))


MARGINS_X = tuple(2.0 ** -e for e in range(22, 15, -1))    # 2^-22, 2^-21, ..., 2^-16: smallest first


def pd_factor_apriori(X, r_rowsum, margins=MARGINS_X):
    """If floating Cholesky of X - m I completes, the computed factor satisfies L L^T = X~ + dA with
    |dA| <= gamma_{n+1} |L||L|^T (Demmel; Higham, Accuracy and Stability, Thm 10.3), so for any symmetric K with
    |K - X| row sums <= r_rowsum:  K >= L L^T + (m - err) I,
    err = max r_rowsum + u max|X_ii - m| + 32 (n+1) u sum(L^2)   (32x the theorem's constant as a safety margin)."""
    n = len(X)
    check(n <= 1024 and np.all(np.isfinite(X)), "pd shape/finite")
    check(np.all(np.isfinite(r_rowsum)) and np.all(r_rowsum >= 0))
    rmax = float(np.max(r_rowsum)) * (1.0 + 1.0e-9) + 1.0e-100
    dmax = float(np.max(np.abs(np.diag(X)))) + 1.0
    for margin in margins:
        try:
            L = np.linalg.cholesky(X - margin * np.eye(n))
        except np.linalg.LinAlgError:
            continue
        s2 = float(np.sum(L * L)) * (1.0 + 1.0e-6)
        err = rmax + 2.0 * U * dmax + 32.0 * (n + 1) * U * s2
        err_u = err * 1.000001 + 1.0e-100
        if err_u < margin:
            return L, float(np.nextafter(margin - err_u, -np.inf))
    raise ArithmeticError("pd certification failed")


class PrevSummaryX:
    """(b, v, norm, S=None) of stage j-2 needed to build stage j-1 (moment caps), incl. optional k=3."""

    def __init__(self, H, row, k3=None):
        b, _s, _w, u, v, _j, _l, _Fij = row
        self.b = scalar(b)
        self.v = {}; self.norm = {}; self.S = None
        N = H.N
        for k, co_raw in ((1, u), (2, v), (3, k3["coeff"] if k3 else None)):
            if co_raw is None: continue
            i = IDX[k]
            co = vec(co_raw)
            ix = H.ids[k]
            G = H.g[k]
            for ii in (0, 1):
                a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                self.v[i + ii] = a
                self.norm[i + ii] = a @ (G @ a)


class StageX:
    """Outer absorbing stage (526 Stage) with an optional k=3 profile k3 = {"coeff": [ints 2^-35], "m": int}."""

    def __init__(self, H, R_val, prev, row, k3=None):
        self.H = H
        self.R = R_val
        d = H.dim
        N = H.N
        b, s, w, u, v, j, l, Fij = row
        max_w = (H.d - 1) // 2
        max_uv = H.d - 4
        check(len(w) <= max_w and len(u) <= max_uv and len(v) <= max_uv and N >= 30 and H.K >= 6, "Stage deg")
        if k3 is not None:
            check(len(k3["coeff"]) <= max_uv and int(k3["m"]) > 0, "k3 spec")
        check(b > 2 ** 14 and s > 0, "Stage b,s")
        self.b = b = scalar(b)
        self.s = s = scalar(s)
        self.delta = B(0.0)
        self.w = w = sparse(N, np.arange(1, 2 * len(w), 2), vec(w))
        self.m = {1: scalar(j), 2: scalar(l), 3: scalar(int(k3["m"])) if k3 is not None else B(0.0)}
        self.v = {}
        self.norm = {}
        self.Wp = H.inj[:, 1: N + 1] @ w
        self.bound = {0: H.sup(B(np.eye(H.n)[:, 0]) - self.Wp), 1: B(0.0), 2: B(0.0), 3: B(0.0)}
        T = H.mult(self.Wp)
        z = B(np.eye(d + 1)[d])
        ell = {5: z}
        self.A = {k: blank(d + 1) for k in (1, 3, 4, 5, 6, 7)}
        self.E = blank(d + 1)
        self.S = blank(d + 1)
        prof = {1: u, 2: v, 3: k3["coeff"] if k3 is not None else []}
        for k, ix in H.ids.items():
            if k < 0:
                continue
            G = H.g[k]
            D = H.proj[k]
            L = H.l[k]
            A = D - (s * 0.5) * G
            C = L.sym()
            if k:
                X, Y = H.fields[k]
                C = C - (2 * (X.H @ (T @ Y)).re).sym()
            P = G
            if k in (1, 2, 3):
                i = IDX[k]
                co = vec(prof[k]) if len(prof[k]) else vec([0])
                m = self.m[k]
                active = bool(np.any(co.c))
                check((active and prev is not None and m.c > 0) or (not active and m.c == 0), "active/m")
                if k == 3 and not active:
                    patch(self.E, ix, ix, A); patch(self.A[5], ix, ix, A + R_val * C); patch(self.S, ix, ix, P * 0.5)
                    continue
                if active:
                    rt, it, self.bound[k] = H.stress(k, co)
                    self.A[i] = rt * (R_val * m)
                    if k >= 2:
                        self.A[i + 1] = it * (R_val * m)
                for ii in (0, 1):
                    a = sparse(len(ix), ii * (N - 1) + np.arange(len(co.c)), co)
                    self.v[i + ii] = a
                    h = G @ a
                    self.norm[i + ii] = a @ h
                    check(self.norm[i + ii].upper() < 1.0, "mode norm < 1")
                    if active:
                        ap = prev.v.get(i + ii)
                        e = a @ h
                        if ap is not None:
                            cross = h @ ap
                            e = e + cross * cross * (1 - prev.norm[i + ii]).reciprocal()
                        check((m * m - prev.b * prev.b * e).lower() > 0.0, "moment cap")
                        if i + ii != 2:
                            ell[i + ii] = scatter(h * m.reciprocal(), d + 1, ix)
                    A = A - outer(h, H.diff[k] @ a - s * 0.5 * h).sym()
                    C = C - outer(h, L.H @ a).sym()
                    if i + ii == 2:
                        A = A + PHASE * outer(h, h)
                    P = P - outer(h, h)
            patch(self.E, ix, ix, A)
            patch(self.A[5], ix, ix, A + R_val * C)
            patch(self.S, ix, ix, P * 0.5)
        gw = H.g[0] @ w
        ww = w @ gw
        hz = scatter(w - s * gw, d + 1, H.ids[0])
        goal = b - 2.0 ** -23
        shift = outer(z, hz).sym() + outer(z, z) * (s * 0.5 * (goal * goal - ww))
        self.E = self.E + shift
        self.A[5] = self.A[5] + shift
        self.S = self.S + outer(z, scatter(gw, d + 1, H.ids[0])).sym() + outer(z, z) * (0.5 * (ww - b * b))
        self.target = self.S + outer(z, z) * (0.5 * (b * b - goal * goal))
        self.prev = prev.S if prev is not None else None
        self.ell = ell
        for ij, terms in Fij.items():
            i, j_idx = map(int, ij)
            check(i in ell and j_idx in ell, "Fij keys")
            arr = np.zeros(d + 1)
            for k_code, t_vals in terms:
                if k_code == 99:
                    check(len(t_vals) == 1)
                    arr[d] = scalar(t_vals[0], scale_exp=30).c
                else:
                    ix = component(H, abs(k_code), int(k_code < 0))
                    check(len(t_vals) <= min(len(ix), 10) and abs(k_code) <= 4)
                    arr[ix[: len(t_vals)]] = vec(t_vals, scale_exp=30).c
            f = B(arr)
            self.A[i] = self.A[i] + outer(f, ell[j_idx]).sym()
            self.A[j_idx] = self.A[j_idx] - outer(f, ell[i]).sym()


def reduce_form_x(Q, M, r, rho):
    """Tail deduction for full-space checks without moment charges (stage 1 / diffusion endpoint)."""
    return reduce_form(Q, M, r, rho, B(0.0), B(0.0))


def certify_nodes_x(stage, prev, tier_nodes, bounds, D, mu=200.0, apriori=True):
    """Certify vertices of a D-dimensional moment grid on one truncation tier (generalised 526 certify_nodes_on_tier).
    For each node t: M_t(z) >= ell(z)^T Y_t ell(z) for all z, with ell = (t-coordinates, homogeneous)."""
    H = stage.H
    d = H.dim
    n = H.N
    k_max = H.K
    par = PARS[D]
    check(all(i in stage.ell for i in par), "moment rows for D")
    T_rows = [stage.ell[i] for i in par] + [stage.ell[5]]
    TT = B(np.stack([v.c for v in T_rows]), np.stack([v.r for v in T_rows]))
    scale = np.ones(d + 1)
    scale[-1] = 5.0
    TT = TT * B(scale)
    TTH = TT.H
    nd = D + 1
    mu_I = B(mu * np.eye(nd))
    mu_TtT = (TTH @ TT) * B(mu)
    g2 = B(scale[:, None] * scale[None, :])
    A5_s = (stage.A[5].sym() * g2 + mu_TtT).sym()
    Apar = [(stage.A[i].sym() * g2).sym() for i in par]
    Sp_s = (prev.S.sym() * g2).sym()
    G_s = (stage.target.sym() * g2).sym()

    def rowsums(M):
        r_sym = np.maximum(M.r, M.r.T)
        a_sym = np.abs(M.c)
        return M.c, np.sum(r_sym, axis=1), np.sum(a_sym, axis=1), np.sum(a_sym + r_sym, axis=1)

    A5_c, A5_rs, A5_as, _ = rowsums(A5_s)
    Ap = [rowsums(M) for M in Apar]
    Sp_c, Sp_rs, Sp_as, Sp_ars = rowsums(Sp_s)
    G_c, G_rs, G_as, G_ars = rowsums(G_s)

    j_sh = n + 1 - H.tail_shift
    tail_val = loss(H, n + 1)
    loss_j = loss(H, j_sh)
    tail_prod = tail_val * loss_j
    shell = np.where(np.r_[np.arange(1, n + 1), np.tile(np.arange(2, n + 1), 2 * k_max)] >= j_sh)[0]
    ixs = [H.ids[k_max - q] for q in range(3)]
    gks = [rowsums(H.g[k_max - q].sym()) for q in range(3)]
    h_cap = H.alpha * H.alpha * (k_max + 1) ** 2
    R_bnd0 = B(stage.R) * stage.bound[0]
    Rmb = {k: stage.R * stage.m[k] * stage.bound[k] for k in (1, 2, 3)}

    eps_cs = 2.0 ** -32
    eps_cs_b = B(1.0 + eps_cs)
    inv_eps_fac = 1.0 + 1.0 / eps_cs
    pad_row = (d + 1) * 16.0 * PAD
    K_c = np.empty_like(A5_c)

    for spec in tier_nodes:
        pt_str, rho_str, shift_str = spec[:3]
        t = tuple(F(s_) for s_ in pt_str)
        rho = F(rho_str)
        sh_f = F(shift_str)
        check(len(t) == D and t[0] >= 0 and rho >= 0 and sh_f <= 0 and t not in bounds, "node spec")
        tr = [rational(x) for x in t]
        r_b = rational(rho)
        extra = -rational(sh_f)
        s_v = stage.s - extra
        check(s_v.lower() > 0, "positive rate")
        diff_sr = s_v - r_b
        c0_h = (diff_sr + R_bnd0) * 0.5 + stage.delta
        c0_v = (diff_sr.abs_upper_ball() + R_bnd0) * 0.5 + stage.delta
        tt = dict(zip(par, t))
        c1 = Rmb[1] * rational(tt.get(1, F(0)))
        c2 = Rmb[2] * exactroot(tt.get(3, F(0)) ** 2 + tt.get(4, F(0)) ** 2) if D >= 3 else B(0.0)
        c3 = Rmb[3] * exactroot(tt.get(6, F(0)) ** 2 + tt.get(7, F(0)) ** 2) if D >= 5 else B(0.0)
        c_tot = c1 + c2 + c3
        check((h_cap - c0_h - 2 * c_tot).lower() > 0, "horiz tail")
        C_val = c0_v + 3 * c_tot
        p_val = C_val * C_val * tail_prod * (1 - C_val * tail_val).reciprocal()

        np.copyto(K_c, A5_c)
        K_rs = A5_rs.copy()
        abs_acc = A5_as.copy()
        for x, (Mc, Mrs, Mas, Mars) in zip(tr, Ap):
            xc = float(x.c)
            if xc != 0.0 or float(x.r) != 0.0:
                K_c += xc * Mc
                K_rs += abs(xc) * Mrs + float(x.r) * Mars
                abs_acc += abs(xc) * Mas
        rc = float(r_b.c)
        if rc != 0.0:
            K_c += rc * Sp_c
        ec = float(extra.c)
        if ec != 0.0:
            K_c += ec * G_c
        K_rs = (K_rs + abs(rc) * Sp_rs + float(r_b.r) * Sp_ars + abs(ec) * G_rs + float(extra.r) * G_ars
                + (12.0 * EPS) * (abs_acc + abs(rc) * Sp_as + abs(ec) * G_as)) * (1.0 + 16.0 * EPS) + pad_row

        charges = (c_tot, c2 + c3, c3)
        for q in range(3):
            cq = charges[q]
            cq_c, cq_r = float(cq.c), float(cq.r)
            if cq_c == 0.0 and cq_r == 0.0:
                continue
            ix = ixs[q]
            gc, grs, gas, gars = gks[q]
            K_c[np.ix_(ix, ix)] -= cq_c * gc
            K_rs[ix] += (cq_c * grs + cq_r * gars + (3.0 * EPS) * cq_c * gas) * (1.0 + 8.0 * EPS) + \
                EPS * np.sum(np.abs(K_c[ix]), axis=1)

        p_c, p_r = float(p_val.c), float(p_val.r)
        K_c[shell, shell] -= p_c
        K_rs[shell] += (p_r + EPS * (np.abs(K_c[shell, shell]) + abs(p_c))) * (1.0 + 4.0 * EPS) + PAD

        # margins are tried smallest first (each one valid on its own: K >= L L^T + gamma I with gamma > 0); a larger
        # one is used only if the factorisation, the a priori error bound or the Schur residual check fails
        done = False
        for i_m in range(len(MARGINS_X)):
            try:
                if apriori:
                    L, gamma = pd_factor_apriori(K_c, K_rs, margins=MARGINS_X[i_m:i_m + 1])
                else:
                    L, gamma = pd_factor_rowsum(K_c, K_rs, margins=MARGINS_X[i_m:i_m + 1])
                Z = solve_lower_blocked(L, TTH.c, bs=64)
                E_ball = TTH - B(L) @ B(Z)
                E_abs = np.abs(E_ball.c) + E_ball.r
                e_E_sq = float(np.sum(E_abs * E_abs)) * (1.0 + 1.0e-10) + 1.0e-100

                S_ball = B(Z).H @ B(Z)
                S_c = 0.5 * (S_ball.c + S_ball.c.T)
                W_cand = np.linalg.inv(S_c) * (1.0 / (1.0 + 4.0 * eps_cs))
                Y_cand = 0.5 * (W_cand + W_cand.T) - mu * np.eye(nd)
                Y_int = np.array([[round(float(val) * Y_SCALE) for val in row] for row in Y_cand], dtype=object)
                for i in range(nd):
                    for j_i in range(i + 1, nd):
                        Y_int[j_i, i] = Y_int[i, j_i]
                check(all(abs(v_) < 2 ** 53 for row in Y_int for v_ in row), "Y_int float64 exactness")

                W_ball = B(np.array(Y_int, dtype=float) * (2.0 ** -28)) + mu_I
                pd_factor(W_ball, margins=(2.0 ** -10, 2.0 ** -15, 2.0 ** -20, 2.0 ** -25))
                pd_factor(W_ball - eps_cs_b * (W_ball @ S_ball @ W_ball),
                          margins=(2.0 ** -24, 2.0 ** -28, 2.0 ** -32, 2.0 ** -36, 2.0 ** -40))
                W_abs = np.abs(W_ball.c) + W_ball.r
                W_fro_u = float(np.sqrt(np.sum(W_abs * W_abs))) * (1.0 + 1.0e-10)
                if not inv_eps_fac * e_E_sq * W_fro_u < gamma: continue
                bounds[t] = Y_int; done = True; break

            except ArithmeticError:
                continue
        check(done, "node certification failed at every margin")


DOMAINS = {1: ([0], [1]), 3: ([0, -1, 0], [1, 1, 1]), 5: ([0, -1, 0, -1, -1], [1, 1, 1, 1, 1])}


def check_cover_tree(D, bounds, tree):
    """Moment cover of the D-dim domain (box DOMAINS[D] intersected with the closed unit ball) by the leaves of an
    explicit split tree. tree: string, DFS order over boxes meeting the ball: 'L' = leaf (Bernstein check),
    a digit q = split axis q into halves (lower half first). Boxes not meeting the ball are skipped (no token).
    Box: per-axis integer endpoints at per-axis dyadic depth. Returns the number of leaves."""
    lo0, hi0 = DOMAINS[D]
    bc = BoxChecker(D)
    pos = [0]
    leaves = [0]

    def meets_ball(lo, hi, dep):
        # nearest point of the box to the origin, exact rationals
        s = F(0)
        for l_, h_, d_ in zip(lo, hi, dep):
            q = max(0, l_, -h_)
            s += F(q * q, 4 ** d_)
        return s <= 1

    def visit(lo, hi, dep):
        if not meets_ball(lo, hi, dep):
            return
        check(pos[0] < len(tree), "cover tree truncated")
        tok = tree[pos[0]]; pos[0] += 1
        if tok == "L":
            dm = max(dep)
            div = 2 ** dm
            los = [l_ * 2 ** (dm - d_) for l_, d_ in zip(lo, dep)]
            his = [h_ * 2 ** (dm - d_) for h_, d_ in zip(hi, dep)]
            Ys = []
            for bits in bc.corners:
                v = tuple(F(h_ if b_ else l_, 2 ** d_) for b_, l_, h_, d_ in zip(bits, lo, hi, dep))
                check(v in bounds, "cover corner not certified")
                Ys.append(np.array(bounds[v], dtype=float))
            ok, cmin, err = bc.check(los, his, div, Ys)
            check(ok, "bernstein leaf failed")
            leaves[0] += 1
            return
        q = int(tok)
        check(0 <= q < D, "split axis")
        check(dep[q] < 40, "depth")
        lo2 = list(lo); hi2 = list(hi); dep2 = list(dep)
        lo2[q] *= 2; hi2[q] *= 2; dep2[q] += 1
        mid = lo2[q] + (hi2[q] - lo2[q]) // 2
        a_hi = list(hi2); a_hi[q] = mid
        b_lo = list(lo2); b_lo[q] = mid
        visit(lo2, a_hi, dep2)
        visit(b_lo, hi2, dep2)

    visit(list(lo0), list(hi0), [0] * D)
    check(pos[0] == len(tree), "cover tree has unused tokens")
    return leaves[0]


TIERS_X = TIERS


def verify_all_x(data, log=None):
    """Driver: inner basin (526 verify_basin), then each outer stage. Stage spec:
    {"row": [...], "D": 1|3|5 (default 3), "k3": optional, "nodes": [[pt, rho, shift, tier], ...], "tree": optional,
     "rhos": legacy 526 stage-2 endpoint form, "R_stage": optional integer R_j >= R at which the stage is certified}."""
    import sys, time
    log = log or (lambda s: print(s, file=sys.stderr, flush=True))
    t0 = time.time()
    check(np.finfo(np.float64).eps == 2.0 ** -52)
    R = int(data["R"])
    check(R >= 500, "R range")
    basin = data["basin"]
    H_basin = Forms(41, 9, 17)
    n_in = verify_basin(H_basin, R, basin)
    del H_basin
    log(f"Local region {basin['radius']} ({n_in} stress inequalities) {time.time() - t0:.2f}s")
    forms_tiers = [Forms(*spec) for spec in TIERS_X]
    chain = data["chain"]
    n_stages = len(chain)
    check(n_stages >= 4, "chain length")
    radius_f = F(basin["radius"])
    zero_b = B(0.0)
    count = 0
    k3_of = [spec.get("k3") for spec in chain]
    for idx, spec in enumerate(chain, 1):
        is_last = idx == n_stages
        prev_row = chain[idx - 2]["row"] if idx >= 2 else None
        # A stage may be certified at its own Reynolds number R_j >= R: its inequality then holds for every
        # r in (0, R_j], in particular for every r in (0, R] (README, "Evolution, functionals, and induction").
        R_j = int(spec.get("R_stage", R))
        check(R_j >= R, "stage Reynolds number below R")
        if idx == 1:
            check(spec["row"][5:7] == [0, 0] and k3_of[0] is None, "stage 1 zero moments")
            H_use = forms_tiers[2]
            st = StageX(H_use, R_j, None, spec["row"])
            pd(reduce_form(st, st.E, zero_b, zero_b, zero_b, zero_b))
            pd(reduce_form(st, st.A[5], B(R_j), zero_b, zero_b, zero_b))
            del st
            log(f"Stage 1 (no moments, R_j={R_j}): tail-reduced forms positive definite at r = 0 and r = R_j "
                f"({time.time() - t0:.2f}s)")
        elif "rhos" in spec:
            # legacy 526 stage-2 form: full PD at the endpoints x = 0, 1
            check(idx == 2 and spec["row"][6] == 0 and len(spec["rhos"]) == 2 and k3_of[1] is None, "stage 2 spec")
            H_use = forms_tiers[2]
            st_prev = StageX(H_use, R_j, None, prev_row)
            st = StageX(H_use, R_j, st_prev, spec["row"])
            pd(reduce_form(st, st.E, zero_b, zero_b, zero_b, zero_b))
            for x, rho in zip((0, 1), spec["rhos"]):
                check(F(rho) >= 0)
                rb = rational(F(rho))
                mat = st.A[5] + st.A[1] * x + st_prev.S * rb
                charge = R_j * st.m[1] * st.bound[1] * x
                pd(reduce_form(st, mat, B(R_j), rb, charge, zero_b))
            del st, st_prev
        else:
            D = int(spec.get("D", 3))
            check(D in (1, 3, 5), "stage dimension")
            check((D == 5) == (k3_of[idx - 1] is not None), "k3 iff D=5")
            check(D != 1 or (spec["row"][6] == 0), "D=1 has no k=2 moment")
            by_tier = {0: [], 1: [], 2: []}
            for nd in spec["nodes"]:
                pt_s, rho_s, sh_s = nd[:3]
                t_id = nd[3] if len(nd) == 4 else 0
                check(t_id in (0, 1, 2), "tier id")
                by_tier[t_id].append((pt_s, rho_s, sh_s))
            bounds = {}
            diff_checked = False
            for t_id in (0, 1, 2):
                tnodes = by_tier[t_id]
                if not tnodes and (diff_checked or t_id < 2):
                    continue
                H_t = forms_tiers[t_id]
                light = PrevSummaryX(H_t, chain[idx - 3]["row"], k3_of[idx - 3]) if idx >= 3 else None
                st_prev = StageX(H_t, R_j, light, prev_row, k3=k3_of[idx - 2])
                st = StageX(H_t, R_j, st_prev, spec["row"], k3=k3_of[idx - 1])
                if is_last:
                    H_in_t = build_H_in(H_t, basin["modes"])
                    direct_entry(st, H_in_t, radius_f)
                    del H_in_t
                if not diff_checked:
                    pd(reduce_form(st, st.E, zero_b, zero_b, zero_b, zero_b))
                    diff_checked = True
                if tnodes:
                    certify_nodes_x(st, st_prev, tnodes, bounds, D)
                del st, st_prev, light
            check(diff_checked, "diffusion check missing")
            if "tree" in spec:
                leaves = check_cover_tree(D, bounds, spec["tree"])
            else:
                check(D == 3, "implicit cover only in 3D")
                leaves = check_moment_cover(bounds)
            count += len(bounds)
            log(f"Stage {idx} ({'direct_entry' if is_last else 'absorb'}, D={D}, R_j={R_j}): {len(bounds)} nodes, {leaves} leaves, "
                f"tiers={[len(by_tier[k]) for k in (0, 1, 2)]} ({time.time() - t0:.2f}s)")
            del bounds
    log(f"Total {count} nodes verified in {time.time() - t0:.2f}s")
    return R

# ====================================================================================================
# Driver.
# ====================================================================================================
def main():
    data = json.loads(lzma.decompress(base64.b64decode(PAYLOAD)))
    R = verify_all_x(data)
    print(json.dumps({"interval": ["0", str(F(1, R))]}))

PAYLOAD = """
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
"""

if __name__ == "__main__":
    main()
