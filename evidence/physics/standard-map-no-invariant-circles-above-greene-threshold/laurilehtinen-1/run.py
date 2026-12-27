#!/usr/bin/env python3
"""Certified upper bound K* <= 0.9717 for the Chirikov-Taylor standard map.

Standard map on T x R (T = R / 2*pi*Z):
    T_K(theta, p) = (theta + p', p'),   p' = p + K * sin(theta).

Certifies that for EVERY K in [0.9717, 63/64], T_K has NO rotational invariant
circle (RIC), yielding K* in [0.9716, 0.9717] using the published lower bound
K* >= 0.9716 (Figueras-Haro-Luque 2017, arXiv:1601.00084) and published upper
bound K* <= 63/64 = 0.984375 (MacKay-Percival 1985, doi:10.1007/BF01209326).

Method: reduction to the theta = pi symmetry line, MacKay-Percival uniform slope
cone bound r_n >= r_*(K) = (2 + K - sqrt((2+K)^2 - 4)) / 2, and division-free
linear Jacobi recursion v_0 = 1, v_1 = 1 - K/2, v_{n+1} = (2 + K cos theta_n) v_n - v_{n-1}
with exclusion whenever v_{n+1} - r_*(K) v_n < 0, verified over continuous (p, K)
rectangles via vectorized outward-rounded TM2/TM4 Taylor models (double-double
center orbits for TM4) with 2D Lohner remainder frames and zero-trust split trees.
"""
import base64
import json
import os
import sys
import zlib
from collections import deque

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[_v] = "1"

FALLBACK_LO = "0.9716"
FALLBACK_HI = "63/64"

"""Vectorized NumPy outward-rounded TM2/TM4 linear-Jacobi converse-KAM engine."""
import math
from fractions import Fraction
import numpy as np

NA = np.nextafter
PINF = np.inf
NINF = -np.inf
U = 2.220446049250313e-16         # 2^-52
UP_MUL = 1.0 + 4.0 * U            # strictly > 1 / (1 - u)^2
U_SAFE = 1.1102230246251565e-15   # 5 * 2^-52
GAM12 = 1.35e-15                  # strictly > 12*u / (1 - 12*u)
U_DD = 1e-29                      # strictly >> 100 * u^2
ETA = 1e-300                      # subnormal safety floor
SPLIT = 134217729.0               # 2^27 + 1 (Veltkamp-Dekker)


def _compute_pi_td():
    scale = 1 << 224

    def atan_iv(m):
        m2 = m * m
        p_lo = scale // m
        p_hi = (scale + m - 1) // m
        s_lo, s_hi, k = p_lo, p_hi, 1
        while p_hi > 0:
            p_lo //= m2
            p_hi = (p_hi + m2 - 1) // m2
            d = 2 * k + 1
            t_lo = p_lo // d
            t_hi = (p_hi + d - 1) // d
            if k & 1:
                s_lo -= t_hi
                s_hi -= t_lo
            else:
                s_lo += t_lo
                s_hi += t_hi
            k += 1
            if p_hi <= 2 * k + 1:
                if k & 1:
                    s_lo -= 1
                else:
                    s_hi += 1
                break
        return s_lo, s_hi

    a5_lo, a5_hi = atan_iv(5)
    a239_lo, a239_hi = atan_iv(239)
    pi_lo_i = 4 * (4 * a5_lo - a239_hi)
    pi_hi_i = 4 * (4 * a5_hi - a239_lo)
    inv = 1.0 / scale
    pi_h = float((pi_lo_i + pi_hi_i) // 2) * inv
    r1_lo = pi_lo_i - int(Fraction(pi_h) * scale)
    r1_hi = pi_hi_i - int(Fraction(pi_h) * scale)
    pi_t = float((r1_lo + r1_hi) // 2) * inv
    r2_lo = r1_lo - int(Fraction(pi_t) * scale)
    r2_hi = r1_hi - int(Fraction(pi_t) * scale)
    pi_l = float((r2_lo + r2_hi) // 2) * inv
    l_i = int(Fraction(pi_l) * scale)
    err_i = max(abs(r2_lo - l_i), abs(r2_hi - l_i)) + 2
    pi_err = math.nextafter(float(err_i) * inv, math.inf)
    pi_hi_f = math.nextafter(float(pi_hi_i) * inv, math.inf)
    pi_dd_err = math.nextafter(abs(pi_l) + pi_err, math.inf)
    s_f = Fraction(pi_h) + Fraction(pi_t) + Fraction(pi_l)
    assert s_f - Fraction(pi_err) <= Fraction(pi_lo_i, scale)
    assert s_f + Fraction(pi_err) >= Fraction(pi_hi_i, scale)
    assert Fraction(pi_hi_f) >= Fraction(pi_hi_i, scale)
    assert Fraction(pi_h) + Fraction(pi_t) - Fraction(pi_dd_err) <= Fraction(pi_lo_i, scale)
    assert Fraction(pi_h) + Fraction(pi_t) + Fraction(pi_dd_err) >= Fraction(pi_hi_i, scale)
    return pi_h, pi_t, pi_l, pi_err, pi_dd_err, pi_hi_f


PI_H, PI_T, PI_L, PI_ERR, PI_DD_ERR, PI_HI = _compute_pi_td()
PI2_H, PI2_T, PI2_L, PI2_ERR, PI2_DD_ERR = 0.5 * PI_H, 0.5 * PI_T, 0.5 * PI_L, 0.5 * PI_ERR, 0.5 * PI_DD_ERR
TWOPI_H, TWOPI_T, TWOPI_L, TWOPI_ERR, TWOPI_DD_ERR = 2.0 * PI_H, 2.0 * PI_T, 2.0 * PI_L, 2.0 * PI_ERR, 2.0 * PI_DD_ERR


def _two_sum_s(a, b):
    s = a + b
    v = s - a
    return s, (a - (s - v)) + (b - v)


def _exact_float_iv(frac):
    q = float(frac)
    lo, hi = math.nextafter(q, -math.inf), math.nextafter(q, math.inf)
    while Fraction(lo) > frac:
        lo = math.nextafter(lo, -math.inf)
    while Fraction(hi) < frac:
        hi = math.nextafter(hi, math.inf)
    return lo, hi


def _frac_to_dd_iv(ex):
    q = float(ex)
    ql = float(ex - Fraction(q))
    sh, sl = _two_sum_s(q, ql)
    err = abs((Fraction(sh) + Fraction(sl)) - ex)
    return sh, sl, math.nextafter(float(err), math.inf)


def _pow_up(x, n):
    r, b, k = 1.0, x, n
    while k:
        if k & 1:
            r = math.nextafter(r * b, math.inf)
        k >>= 1
        if k:
            b = math.nextafter(b * b, math.inf)
    return r


def _inv_fact_iv(k):
    ex = Fraction(1, math.factorial(k))
    q = 1.0 / math.factorial(k)
    lo, hi = math.nextafter(q, -math.inf), math.nextafter(q, math.inf)
    while Fraction(lo) > ex:
        lo = math.nextafter(lo, -math.inf)
    while Fraction(hi) < ex:
        hi = math.nextafter(hi, math.inf)
    return lo, hi


def _build_trig_f64():
    sc, sc_ce = [], []
    for j in range(8):
        lo, hi = _inv_fact_iv(2 * j + 1)
        ex = Fraction((-1) ** j, math.factorial(2 * j + 1))
        c = lo if j % 2 == 0 else -hi
        sc.append(c)
        sc_ce.append(math.nextafter(float(abs(Fraction(c) - ex)), math.inf))
    cc, cc_ce = [], []
    for j in range(9):
        lo, hi = _inv_fact_iv(2 * j)
        ex = Fraction((-1) ** j, math.factorial(2 * j))
        c = lo if j % 2 == 0 else -hi
        cc.append(c)
        cc_ce.append(math.nextafter(float(abs(Fraction(c) - ex)), math.inf))
    rmax = 0.85
    r2m = math.nextafter(rmax * rmax, math.inf)
    r2_e = math.nextafter(U * r2m, math.inf)
    pm, pe = abs(sc[7]), sc_ce[7]
    for j in range(6, -1, -1):
        prod_m = math.nextafter(pm * r2m, math.inf)
        prod_e = math.nextafter(math.nextafter(pm * r2_e + pe * (r2m + r2_e), math.inf) + U * prod_m, math.inf)
        pm = math.nextafter(prod_m + abs(sc[j]), math.inf)
        pe = math.nextafter(math.nextafter(prod_e + sc_ce[j], math.inf) + U * pm, math.inf)
    s_err = math.nextafter(math.nextafter(rmax * pe, math.inf) + U * math.nextafter(rmax * pm, math.inf), math.inf)
    pm, pe = abs(cc[8]), cc_ce[8]
    for j in range(7, -1, -1):
        prod_m = math.nextafter(pm * r2m, math.inf)
        prod_e = math.nextafter(math.nextafter(pm * r2_e + pe * (r2m + r2_e), math.inf) + U * prod_m, math.inf)
        pm = math.nextafter(prod_m + abs(cc[j]), math.inf)
        pe = math.nextafter(math.nextafter(prod_e + cc_ce[j], math.inf) + U * pm, math.inf)
    return sc, cc, s_err, math.nextafter(pe, math.inf)


def _build_trig_dd():
    sdd, sce = [], []
    for j in range(11):
        ch, cl, ce = _frac_to_dd_iv(Fraction((-1) ** j, math.factorial(2 * j + 1)))
        sdd.append((ch, cl))
        sce.append(ce)
    cdd, cce = [], []
    for j in range(12):
        ch, cl, ce = _frac_to_dd_iv(Fraction((-1) ** j, math.factorial(2 * j)))
        cdd.append((ch, cl))
        cce.append(ce)
    rmax = 0.85
    r2m = math.nextafter(rmax * rmax, math.inf)
    r2_e = math.nextafter(U_DD * r2m, math.inf)
    pm, pe = abs(sdd[10][0]) + abs(sdd[10][1]), sce[10]
    for j in range(9, -1, -1):
        prod_m = math.nextafter(pm * r2m, math.inf)
        prod_e = math.nextafter(math.nextafter(pm * r2_e + pe * (r2m + r2_e), math.inf) + U_DD * prod_m, math.inf)
        pm = math.nextafter(prod_m + abs(sdd[j][0]) + abs(sdd[j][1]), math.inf)
        pe = math.nextafter(math.nextafter(prod_e + sce[j], math.inf) + U_DD * pm, math.inf)
    s_err = math.nextafter(math.nextafter(rmax * pe, math.inf) + U_DD * math.nextafter(rmax * pm, math.inf), math.inf)
    pm, pe = abs(cdd[11][0]) + abs(cdd[11][1]), cce[11]
    for j in range(10, -1, -1):
        prod_m = math.nextafter(pm * r2m, math.inf)
        prod_e = math.nextafter(math.nextafter(pm * r2_e + pe * (r2m + r2_e), math.inf) + U_DD * prod_m, math.inf)
        pm = math.nextafter(prod_m + abs(cdd[j][0]) + abs(cdd[j][1]), math.inf)
        pe = math.nextafter(math.nextafter(prod_e + cce[j], math.inf) + U_DD * pm, math.inf)
    s_lag = math.nextafter(_pow_up(rmax, 23) * _inv_fact_iv(23)[1], math.inf)
    c_lag = math.nextafter(_pow_up(rmax, 24) * _inv_fact_iv(24)[1], math.inf)
    s_tot = math.nextafter(math.nextafter(s_err + s_lag, math.inf) + U_DD, math.inf) * UP_MUL
    c_tot = math.nextafter(math.nextafter(pe + c_lag, math.inf) + U_DD, math.inf) * UP_MUL
    return sdd, cdd, s_tot, c_tot


_SC, _CC, _SIN_HORNER_ERR, _COS_HORNER_ERR = _build_trig_f64()
_INV_17F = _inv_fact_iv(17)[1]
_INV_18F = _inv_fact_iv(18)[1]
_SDD, _CDD, _SIN_DD_REM, _COS_DD_REM = _build_trig_dd()
_ALPHA_FRAC = Fraction(1206072, 10000000)
ALPHA_LO, ALPHA_HI = _exact_float_iv(_ALPHA_FRAC)
ALPHA_MID = 0.5 * (ALPHA_LO + ALPHA_HI)
ALPHA_ERR = max(math.nextafter(ALPHA_HI - ALPHA_MID, math.inf), math.nextafter(ALPHA_MID - ALPHA_LO, math.inf))
ALPHA_DD_H, ALPHA_DD_T, ALPHA_DD_E = _frac_to_dd_iv(_ALPHA_FRAC)


def dd_add_v(ah, al, bh, bl):
    s = ah + bh
    v = s - ah
    e = (ah - (s - v)) + (bh - v) + al + bl
    sh = s + e
    return sh, e - (sh - s)


def dd_mul_v(ah, al, bh, bl):
    p = ah * bh
    ca = SPLIT * ah
    a1 = ca - (ca - ah)
    a2 = ah - a1
    cb = SPLIT * bh
    b1 = cb - (cb - bh)
    b2 = bh - b1
    e = ((a1 * b1 - p) + a1 * b2 + a2 * b1) + a2 * b2 + ah * bl + al * bh
    sh = p + e
    return sh, e - (sh - p)


def _pow_up_v(x, n):
    r = np.ones_like(x)
    b = x
    k = n
    while k:
        if k & 1:
            r = NA(r * b, PINF)
        k >>= 1
        if k:
            b = NA(b * b, PINF)
    return r


def sincos_v(x):
    kf = np.rint(x / PI2_H)
    kh = kf * PI2_H
    kt = kf * PI2_T
    t1 = x - kh
    r = t1 - kt
    er = np.abs(kf) * PI2_DD_ERR + U_SAFE * (np.abs(x) + np.abs(kh) + np.abs(kt) + np.abs(t1) + np.abs(r))
    ar = NA(np.abs(r) + er, PINF)
    r2 = r * r
    ps = ((((((_SC[7] * r2 + _SC[6]) * r2 + _SC[5]) * r2 + _SC[4]) * r2 + _SC[3]) * r2 + _SC[2]) * r2 + _SC[1]) * r2 + _SC[0]
    sh = r * ps
    pc = (((((((_CC[8] * r2 + _CC[7]) * r2 + _CC[6]) * r2 + _CC[5]) * r2 + _CC[4]) * r2 + _CC[3]) * r2 + _CC[2]) * r2 + _CC[1]) * r2 + _CC[0]
    ar17 = _pow_up_v(ar, 17)
    ar18 = NA(ar17 * ar, PINF)
    es = (er + ar17 * _INV_17F * UP_MUL + _SIN_HORNER_ERR) * UP_MUL
    ec = (er + ar18 * _INV_18F * UP_MUL + _COS_HORNER_ERR) * UP_MUL
    bad = ~(ar <= 0.85)
    if np.any(bad):
        es = np.where(bad, 2.0, es)
        ec = np.where(bad, 2.0, ec)
    q = (kf.astype(np.int64)) & 3
    q1, q2, q3 = (q == 1), (q == 2), (q == 3)
    os_ = np.where(q1, pc, np.where(q2, -sh, np.where(q3, -pc, sh)))
    oc_ = np.where(q1, -sh, np.where(q2, -pc, np.where(q3, sh, pc)))
    oes = np.where(q1 | q3, ec, es)
    oec = np.where(q1 | q3, es, ec)
    return os_, oc_, oes, oec


def dd_sincos_v(xh, xt):
    kf = np.rint(xh / PI2_H)
    ph, pe = dd_mul_v(kf, 0.0, PI2_H, 0.0)
    th, te = dd_mul_v(kf, 0.0, PI2_T, 0.0)
    lh = kf * PI2_L
    rh, rt = dd_add_v(xh, xt, -ph, -pe)
    rh, rt = dd_add_v(rh, rt, -th, -te)
    rh, rt = dd_add_v(rh, rt, -lh, 0.0)
    er = (np.abs(kf) * PI2_ERR + U_DD * (np.abs(xh) + np.abs(ph) + np.abs(th) + np.abs(lh) + np.abs(rh) + 1.0)) * UP_MUL
    ar = NA(NA(np.abs(rh) + np.abs(rt), PINF) + er, PINF)
    r2h, r2t = dd_mul_v(rh, rt, rh, rt)
    # Pre-split r2h once (saves 21 Veltkamp-Dekker splits per step!)
    cr2 = SPLIT * r2h
    r2_1 = cr2 - (cr2 - r2h)
    r2_2 = r2h - r2_1
    sh = np.full_like(xh, _SDD[10][0])
    st = np.full_like(xh, _SDD[10][1])
    for j in range(9, -1, -1):
        p = sh * r2h
        ca = SPLIT * sh
        a1 = ca - (ca - sh)
        a2 = sh - a1
        e = ((a1 * r2_1 - p) + a1 * r2_2 + a2 * r2_1) + a2 * r2_2 + sh * r2t + st * r2h
        ph_ = p + e
        pt_ = e - (ph_ - p)
        cjh, cjt = _SDD[j]
        s = ph_ + cjh
        v = s - ph_
        e = (ph_ - (s - v)) + (cjh - v) + pt_ + cjt
        sh = s + e
        st = e - (sh - s)
    sh, st = dd_mul_v(sh, st, rh, rt)
    ch = np.full_like(xh, _CDD[11][0])
    ct = np.full_like(xh, _CDD[11][1])
    for j in range(10, -1, -1):
        p = ch * r2h
        ca = SPLIT * ch
        a1 = ca - (ca - ch)
        a2 = ch - a1
        e = ((a1 * r2_1 - p) + a1 * r2_2 + a2 * r2_1) + a2 * r2_2 + ch * r2t + ct * r2h
        ph_ = p + e
        pt_ = e - (ph_ - p)
        cjh, cjt = _CDD[j]
        s = ph_ + cjh
        v = s - ph_
        e = (ph_ - (s - v)) + (cjh - v) + pt_ + cjt
        ch = s + e
        ct = e - (ch - s)
    es = (er + _SIN_DD_REM) * UP_MUL
    ec = (er + _COS_DD_REM) * UP_MUL
    bad = ~(ar <= 0.85)
    if np.any(bad):
        es = np.where(bad, 2.0, es)
        ec = np.where(bad, 2.0, ec)
    q = (kf.astype(np.int64)) & 3
    q1, q2, q3 = (q == 1), (q == 2), (q == 3)
    osh = np.where(q1, ch, np.where(q2, -sh, np.where(q3, -ch, sh)))
    ost = np.where(q1, ct, np.where(q2, -st, np.where(q3, -ct, st)))
    och = np.where(q1, -sh, np.where(q2, -ch, np.where(q3, sh, ch)))
    oct_ = np.where(q1, -st, np.where(q2, -ct, np.where(q3, st, ct)))
    oes = np.where(q1 | q3, ec, es)
    oec = np.where(q1 | q3, es, ec)
    return osh, ost, och, oct_, oes, oec


def r_star_iv(k_lo, k_hi):
    """Outward-rounded r_*(K) interval for K in [k_lo, k_hi] subset (0, 1], zero trust in sqrt."""
    # f_K(r) = r^2 - (2+K) r + 1 is > 0 on [0, r_*(K)) and < 0 on (r_*(K), 1].
    # r_*(K) is strictly decreasing in K, so r_*(k_hi) <= r_*(K) <= r_*(k_lo).
    r_lo = NA(2.0 / NA(NA(2.0 + k_hi, PINF) + NA(np.sqrt(NA(NA(2.0 + k_hi, PINF) ** 2 - 4.0, PINF)), PINF), PINF), NINF)
    r_hi = NA(2.0 / NA(NA(2.0 + k_lo, NINF) + NA(np.sqrt(np.maximum(0.0, NA(NA(2.0 + k_lo, NINF) ** 2 - 4.0, NINF))), NINF), NINF), PINF)
    # Outward-verified quadratic guard: adjust any entry violating f_{k_hi}(r_lo) >= 0 or f_{k_lo}(r_hi) <= 0.
    while True:
        lhs = NA(NA(r_lo * r_lo, NINF) - NA(NA(2.0 + k_hi, PINF) * r_lo, PINF), NINF)
        bad = NA(lhs + 1.0, NINF) < 0.0
        if not np.any(bad):
            break
        r_lo = np.where(bad, NA(r_lo, NINF), r_lo)
    while True:
        lhs = NA(NA(r_hi * r_hi, PINF) - NA(NA(2.0 + k_lo, NINF) * r_hi, NINF), PINF)
        bad = NA(lhs + 1.0, PINF) > 0.0
        if not np.any(bad):
            break
        r_hi = np.where(bad, NA(r_hi, PINF), r_hi)
    r_m = 0.5 * (r_lo + r_hi)
    r_r = np.maximum(NA(r_m - r_lo, PINF), NA(r_hi - r_m, PINF))
    return r_m, r_r


def _iv_mul_up_s(xl, xh, yl, yh):
    p1, p2, p3, p4 = xl * yl, xl * yh, xh * yl, xh * yh
    return math.nextafter(min(p1, p2, p3, p4), -math.inf), math.nextafter(max(p1, p2, p3, p4), math.inf)


def _iv_div_neg_denom(bl, bh, dl, dh):
    q1, q2, q3, q4 = bl / dl, bl / dh, bh / dl, bh / dh
    return math.nextafter(min(q1, q2, q3, q4), -math.inf), math.nextafter(max(q1, q2, q3, q4), math.inf)


def _quad_eval_hi(a0, au, av, auu, auv, avv, ul, uh, vl, vh):
    na = math.nextafter
    if ul <= 0.0 <= uh:
        u2l, u2h = 0.0, na(max(ul * ul, uh * uh), math.inf)
    else:
        p1, p2 = ul * ul, uh * uh
        u2l, u2h = na(min(p1, p2), -math.inf), na(max(p1, p2), math.inf)
    if vl <= 0.0 <= vh:
        v2l, v2h = 0.0, na(max(vl * vl, vh * vh), math.inf)
    else:
        p1, p2 = vl * vl, vh * vh
        v2l, v2h = na(min(p1, p2), -math.inf), na(max(p1, p2), math.inf)
    uvl, uvh = _iv_mul_up_s(ul, uh, vl, vh)
    t1 = na(au * (uh if au >= 0.0 else ul), math.inf)
    t2 = na(av * (vh if av >= 0.0 else vl), math.inf)
    t3 = na(auu * (u2h if auu >= 0.0 else u2l), math.inf)
    t4 = na(auv * (uvh if auv >= 0.0 else uvl), math.inf)
    t5 = na(avv * (v2h if avv >= 0.0 else v2l), math.inf)
    return na(na(na(a0 + t1, math.inf) + na(t2 + t3, math.inf), math.inf) + na(t4 + t5, math.inf), math.inf)


def tm2_upper(a0, au, av, auu, auv, avv, ae):
    na = math.nextafter
    mag = abs(a0) + abs(au) + abs(av) + abs(auu) + abs(auv) + abs(avv) + 1.0
    pad = (ae + U_SAFE * mag) * UP_MUL
    crude = a0 + abs(au) + abs(av) + (auu if auu > 0.0 else 0.0) + (avv if avv > 0.0 else 0.0) + abs(auv) + pad
    if crude <= 0.0:
        return crude
    best = max(
        a0 + au + av + auu + auv + avv,
        a0 + au - av + auu - auv + avv,
        a0 - au + av + auu - auv + avv,
        a0 - au - av + auu + auv + avv,
    )
    if avv < 0.0:
        dl, dh = na(2.0 * avv, -math.inf), na(2.0 * avv, math.inf)
        if dh < 0.0:
            for us in (1.0, -1.0):
                p_l, p_h = na(auv * us, -math.inf), na(auv * us, math.inf)
                bl, bh = na(na(-av, -math.inf) - p_h, -math.inf), na(na(-av, math.inf) - p_l, math.inf)
                vl, vh = _iv_div_neg_denom(bl, bh, dl, dh)
                if vh > -1.0 and vl < 1.0:
                    val = _quad_eval_hi(a0, au, av, auu, auv, avv, us, us, max(vl, -1.0), min(vh, 1.0))
                    if val > best:
                        best = val
    if auu < 0.0:
        dl, dh = na(2.0 * auu, -math.inf), na(2.0 * auu, math.inf)
        if dh < 0.0:
            for vs in (1.0, -1.0):
                p_l, p_h = na(auv * vs, -math.inf), na(auv * vs, math.inf)
                bl, bh = na(na(-au, -math.inf) - p_h, -math.inf), na(na(-au, math.inf) - p_l, math.inf)
                ul, uh = _iv_div_neg_denom(bl, bh, dl, dh)
                if uh > -1.0 and ul < 1.0:
                    val = _quad_eval_hi(a0, au, av, auu, auv, avv, max(ul, -1.0), min(uh, 1.0), vs, vs)
                    if val > best:
                        best = val
    p1, p2 = 4.0 * auu * avv, auv * auv
    det_pad = U_SAFE * (abs(p1) + abs(p2) + ETA)
    det_l, det_h = (p1 - p2) - det_pad, (p1 - p2) + det_pad
    if det_l > 0.0 or det_h < 0.0:
        nu = -2.0 * avv * au + auv * av
        nu_e = U_SAFE * (2.0 * abs(avv * au) + abs(auv * av) + ETA)
        nv = auv * au - 2.0 * auu * av
        nv_e = U_SAFE * (abs(auv * au) + 2.0 * abs(auu * av) + ETA)
        inv_dl, inv_dh = na(1.0 / det_h, -math.inf), na(1.0 / det_l, math.inf)
        if inv_dl > inv_dh:
            inv_dl, inv_dh = inv_dh, inv_dl
        ul, uh = _iv_mul_up_s(nu - nu_e, nu + nu_e, inv_dl, inv_dh)
        vl, vh = _iv_mul_up_s(nv - nv_e, nv + nv_e, inv_dl, inv_dh)
        if uh > -1.0 and ul < 1.0 and vh > -1.0 and vl < 1.0:
            val = _quad_eval_hi(a0, au, av, auu, auv, avv, max(ul, -1.0), min(uh, 1.0), max(vl, -1.0), min(vh, 1.0))
            if val > best:
                best = val
    else:
        return crude
    return na(best + pad, math.inf)


_TM4_BASIS = (
    (0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3),
    (4, 0), (3, 1), (2, 2), (1, 3), (0, 4),
)


def _tm4_pow_iv(xl, xh, d):
    na = math.nextafter
    if d == 0:
        return 1.0, 1.0
    if d == 1:
        return xl, xh
    if d == 2:
        if xl <= 0.0 <= xh:
            return 0.0, na(max(xl * xl, xh * xh), math.inf)
        p1, p2 = xl * xl, xh * xh
        return na(min(p1, p2), -math.inf), na(max(p1, p2), math.inf)
    if d == 3:
        if xl >= 0.0:
            return na(na(xl * xl, -math.inf) * xl, -math.inf), na(na(xh * xh, math.inf) * xh, math.inf)
        if xh <= 0.0:
            return na(na(xl * xl, math.inf) * xl, -math.inf), (0.0 if xh == 0.0 else na(na(xh * xh, -math.inf) * xh, math.inf))
        return na(na(xl * xl, math.inf) * xl, -math.inf), na(na(xh * xh, math.inf) * xh, math.inf)
    l2, h2 = _tm4_pow_iv(xl, xh, 2)
    return na(l2 * l2, -math.inf), na(h2 * h2, math.inf)


def _tm4_eval_hi(c0h, c0l, cs, rem, ul, uh, vl, vh):
    na = math.nextafter
    up = [_tm4_pow_iv(ul, uh, d) for d in range(5)]
    vp = [_tm4_pow_iv(vl, vh, d) for d in range(5)]
    hi = na(na(na(c0h, math.inf) + na(c0l, math.inf), math.inf) + na(rem, math.inf), math.inf)
    for k in range(1, 15):
        ck = cs[k - 1]
        if ck == 0.0:
            continue
        i, j = _TM4_BASIS[k]
        ml, mh = _iv_mul_up_s(up[i][0], up[i][1], vp[j][0], vp[j][1])
        hi = na(hi + na(ck * (mh if ck >= 0.0 else ml), math.inf), math.inf)
    return hi


def _tm4_neg_rec(c0h, c0l, cs, rem, ul=-1.0, uh=1.0, vl=-1.0, vh=1.0, depth=0):
    if _tm4_eval_hi(c0h, c0l, cs, rem, ul, uh, vl, vh) < 0.0:
        return True
    um, vm = 0.5 * (ul + uh), 0.5 * (vl + vh)
    val = c0h + c0l
    mag = abs(c0h) + abs(c0l) + 1.0
    for k in range(1, 15):
        ck = cs[k - 1]
        if ck == 0.0:
            continue
        i, j = _TM4_BASIS[k]
        t = ck * (um ** i) * (vm ** j)
        val += t
        mag += abs(t)
    if val - rem - U_SAFE * mag >= 0.0 or depth >= 6:
        return False
    if uh - ul >= vh - vl:
        return (_tm4_neg_rec(c0h, c0l, cs, rem, ul, um, vl, vh, depth + 1)
                and _tm4_neg_rec(c0h, c0l, cs, rem, um, uh, vl, vh, depth + 1))
    return (_tm4_neg_rec(c0h, c0l, cs, rem, ul, uh, vl, vm, depth + 1)
            and _tm4_neg_rec(c0h, c0l, cs, rem, ul, uh, vm, vh, depth + 1))


def batch_tm2(boxes, k_ref, max_n):
    """Vectorized TM2 linear-Jacobi converse-KAM check. Returns (status, kill_n)."""
    B = len(boxes)
    if B == 0:
        return np.empty(0, dtype=np.int8), np.empty(0, dtype=np.int32)
    arr = np.asarray(boxes, dtype=np.float64)
    pt_lo, pt_hi, k_lo, k_hi = arr[:, 0], arr[:, 1], arr[:, 2], arr[:, 3]
    status = np.zeros(B, dtype=np.int8)
    kill_n = np.zeros(B, dtype=np.int32)
    valid = (k_lo > 0.0) & (k_lo <= k_hi) & (k_hi <= 1.0)
    if not np.all(valid):
        status[~valid] = -1
    orig = np.flatnonzero(valid).astype(np.int32)
    if orig.size == 0:
        return status, kill_n
    pt_lo, pt_hi, k_lo, k_hi = pt_lo[orig], pt_hi[orig], k_lo[orig], k_hi[orig]
    Km = 0.5 * (k_lo + k_hi)
    Kr = np.maximum(0.0, np.maximum(NA(Km - k_lo, PINF), NA(k_hi - Km, PINF)))
    ptm = 0.5 * (pt_lo + pt_hi)
    ptr = np.maximum(0.0, np.maximum(NA(ptm - pt_lo, PINF), NA(pt_hi - ptm, PINF)))
    rs_m, rs_r = r_star_iv(k_lo, k_hi)

    dk = Km - k_ref
    ak_dk = ALPHA_MID * dk
    p_c = ptm + ak_dk
    e_pc = np.abs(dk) * ALPHA_ERR + U_SAFE * (np.abs(ptm) + np.abs(ak_dk) + np.abs(p_c) + np.abs(Km) + abs(k_ref))
    ak = ALPHA_MID * Kr
    e_ak = Kr * ALPHA_ERR + U_SAFE * (np.abs(ak) + Kr)
    th_c = p_c + PI_H
    e_th0 = abs(PI_T) + abs(PI_L) + PI_ERR + e_pc + U_SAFE * (np.abs(th_c) + np.abs(p_c) + PI_H)

    Z = lambda: np.zeros(orig.size, dtype=np.float64)
    a1, b1, a2, b2 = ptr.copy(), ak.copy(), ptr.copy(), ak.copy()
    tuu, tuv, tvv, puu, puv, pvv = Z(), Z(), Z(), Z(), Z(), Z()
    u0, u1 = np.ones(orig.size), Z()
    q0 = (e_th0 + e_ak) * UP_MUL
    q1 = q0.copy()

    # v_prev = 1, v_curr = 1 - K/2
    va0, vau, vav, vauu, vauv, vavv = np.ones(orig.size), Z(), Z(), Z(), Z(), Z()
    vb0, vbu, vbv, vbuu, vbuv, vbvv = 1.0 - 0.5 * Km, Z(), -0.5 * Kr, Z(), Z(), Z()
    w0, w1 = np.ones(orig.size), Z()
    r0 = U_SAFE * 4.0 * UP_MUL * np.ones(orig.size)
    r1 = Z()

    for n in range(1, max_n + 1):
        rm = (np.abs(u0) * q0 + np.abs(u1) * q1) * UP_MUL
        Lm = (np.abs(a1) + np.abs(b1)) * UP_MUL
        Qm = (np.abs(tuu) + np.abs(tuv) + np.abs(tvv)) * UP_MUL
        dm = (Lm + Qm + rm) * UP_MUL
        bad = ~((dm <= 0.35) & (np.abs(p_c) < 1e12) & (np.abs(a2) < 1e12) & (np.abs(th_c) < 10.0))
        if np.any(bad):
            status[orig[bad]] = -1
            kill_n[orig[bad]] = n - 1
            keep = ~bad
            if not np.any(keep):
                break
            orig, Km, Kr, rs_m, rs_r = orig[keep], Km[keep], Kr[keep], rs_m[keep], rs_r[keep]
            p_c, th_c = p_c[keep], th_c[keep]
            a1, b1, a2, b2 = a1[keep], b1[keep], a2[keep], b2[keep]
            tuu, tuv, tvv, puu, puv, pvv = tuu[keep], tuv[keep], tvv[keep], puu[keep], puv[keep], pvv[keep]
            u0, u1, q0, q1 = u0[keep], u1[keep], q0[keep], q1[keep]
            va0, vau, vav, vauu, vauv, vavv = va0[keep], vau[keep], vav[keep], vauu[keep], vauv[keep], vavv[keep]
            vb0, vbu, vbv, vbuu, vbuv, vbvv = vb0[keep], vbu[keep], vbv[keep], vbuu[keep], vbuv[keep], vbvv[keep]
            w0, w1, r0, r1 = w0[keep], w1[keep], r0[keep], r1[keep]
            rm, Lm, Qm, dm = rm[keep], Lm[keep], Qm[keep], dm[keep]

        s0, c0, es0, ec0 = sincos_v(th_c)
        as0, ac0, hc0 = np.abs(s0) + es0, np.abs(c0) + ec0, -0.5 * c0
        qr = Qm + rm
        cc0 = 2.0 + Km * c0
        ccu = -Km * s0 * a1
        ccv = -Km * s0 * b1 + Kr * c0
        ccuu = Km * (-s0 * tuu + hc0 * a1 * a1)
        ccuv = Km * (-s0 * tuv + hc0 * 2.0 * a1 * b1) - Kr * s0 * a1
        ccvv = Km * (-s0 * tvv + hc0 * b1 * b1) - Kr * s0 * b1
        cce = ((Km * (ec0 + es0 * (Lm + Qm) + 0.5 * ec0 * Lm * Lm + as0 * rm + 0.5 * ac0 * qr * (2.0 * Lm + qr) + (dm * dm * dm) / 6.0)
                + Kr * (ec0 + es0 * Lm + as0 * qr + 0.5 * dm * dm)) * UP_MUL
               + U_SAFE * (np.abs(cc0) + np.abs(ccu) + np.abs(ccv) + np.abs(ccuu) + np.abs(ccuv) + np.abs(ccvv) + 4.0))

        # v_new = cc * vb - va with 2D Lohner remainder frame
        b_rem = (np.abs(w0) * r0 + np.abs(w1) * r1) * UP_MUL
        n0 = cc0 * vb0 - va0
        nu = cc0 * vbu + ccu * vb0 - vau
        nv = cc0 * vbv + ccv * vb0 - vav
        nuu = cc0 * vbuu + ccu * vbu + ccuu * vb0 - vauu
        nuv = cc0 * vbuv + ccu * vbv + ccv * vbu + ccuv * vb0 - vauv
        nvv = cc0 * vbvv + ccv * vbv + ccvv * vb0 - vavv
        lc, qc = (np.abs(ccu) + np.abs(ccv)) * UP_MUL, (np.abs(ccuu) + np.abs(ccuv) + np.abs(ccvv)) * UP_MUL
        lb, qb = (np.abs(vbu) + np.abs(vbv)) * UP_MUL, (np.abs(vbuu) + np.abs(vbuv) + np.abs(vbvv)) * UP_MUL
        m_va = np.abs(vau) + np.abs(vav) + np.abs(vauu) + np.abs(vauv) + np.abs(vavv)
        e_v = ((lc * qb + qc * lb + qc * qb + (lc + qc + cce) * b_rem + (np.abs(vb0) + lb + qb) * cce) * UP_MUL
               + U_SAFE * (np.abs(cc0 * vb0) + np.abs(va0) + np.abs(cc0) * (lb + qb) + np.abs(vb0) * (lc + qc) + lc * lb + m_va + 4.0) + 16.0 * ETA)
        va00 = cc0 * w0 - w1
        va10 = w0
        va01 = -cc0 * w1 - w0
        va11 = -w1
        vn0 = np.hypot(va00, va10)
        vbad = ~((vn0 > 0.0) & np.isfinite(vn0))
        if np.any(vbad):
            vn0 = np.where(vbad, 1.0, vn0)
        nw0, nw1 = va00 / vn0, va10 / vn0
        vdq = NA(NA(nw0 * nw0, NINF) + NA(nw1 * nw1, NINF), NINF)
        vbad |= ~((vdq >= 0.5) & (vdq <= 2.0))
        vidq = np.where(vbad, 1.0, NA(1.0 / np.where(vbad, 1.0, vdq), PINF))
        vb00 = (np.abs(nw0 * va00 + nw1 * va10) * vidq) * UP_MUL
        vb01 = (np.abs(nw0 * va01 + nw1 * va11) * vidq) * UP_MUL
        vb10 = (np.abs(-nw1 * va00 + nw0 * va10) * vidq) * UP_MUL
        vb11 = (np.abs(-nw1 * va01 + nw0 * va11) * vidq) * UP_MUL
        ve0 = (np.abs(nw0) * vidq * e_v) * UP_MUL
        ve1 = (np.abs(-nw1) * vidq * e_v) * UP_MUL
        vrsum = (r0 + r1) * vidq * U_SAFE * (8.0 + 4.0 * np.abs(cc0))
        nr0 = (vb00 * r0 + vb01 * r1 + ve0 + vrsum) * UP_MUL
        nr1 = (vb10 * r0 + vb11 * r1 + ve1 + vrsum) * UP_MUL
        w0, w1, r0, r1 = nw0, nw1, nr0, nr1
        va0, vau, vav, vauu, vauv, vavv = vb0, vbu, vbv, vbuu, vbuv, vbvv
        vb0, vbu, vbv, vbuu, vbuv, vbvv = n0, nu, nv, nuu, nuv, nvv

        # Check kill: vb - rs * va < 0
        m0 = vb0 - rs_m * va0
        mu, mv = vbu - rs_m * vau, vbv - rs_m * vav
        muu, muv, mvv = vbuu - rs_m * vauu, vbuv - rs_m * vauv, vbvv - rs_m * vavv
        e_w = U_SAFE * (np.abs(w0) + np.abs(w1))
        a_rem_new = (np.abs(w1) * r0 + np.abs(w0) * r1) * UP_MUL
        m_rem = ((np.abs(w0 - rs_m * w1) + e_w) * r0 + (np.abs(-w1 - rs_m * w0) + e_w) * r1) * UP_MUL
        a_mag = np.abs(va0) + np.abs(vau) + np.abs(vav) + np.abs(vauu) + np.abs(vauv) + np.abs(vavv) + a_rem_new
        mb_mag = np.abs(vb0) + np.abs(vbu) + np.abs(vbv) + np.abs(vbuu) + np.abs(vbuv) + np.abs(vbvv)
        m_e = (m_rem + rs_r * a_mag + U_SAFE * (mb_mag + rs_m * a_mag + 4.0) + 16.0 * ETA) * UP_MUL
        msum = np.abs(mu) + np.abs(mv) + np.abs(muu) + np.abs(muv) + np.abs(mvv)
        killed = (~vbad) & (m0 + (msum + m_e) * UP_MUL < 0.0)
        cand = np.flatnonzero((~vbad) & (~killed) & (m0 <= (msum + m_e) * UP_MUL) & (m0 <= 0.0))
        if cand.size:
            for ci in cand:
                if tm2_upper(float(m0[ci]), float(mu[ci]), float(mv[ci]), float(muu[ci]), float(muv[ci]), float(mvv[ci]), float(m_e[ci])) < 0.0:
                    killed[ci] = True
        b_rem_new = (np.abs(w0) * r0 + np.abs(w1) * r1) * UP_MUL
        bad2 = vbad | (~np.isfinite(b_rem_new)) | (~np.isfinite(vb0)) | (np.abs(vb0) > 1e100) | (b_rem_new > 1e5 * np.maximum(np.abs(vb0), 1e-100))
        if np.any(killed) or np.any(bad2):
            bad_k = bad2 & (~killed)
            status[orig[killed]] = 1
            kill_n[orig[killed]] = n
            status[orig[bad_k]] = -1
            kill_n[orig[bad_k]] = n
            keep = (~killed) & (~bad2)
            if not np.any(keep):
                break
            orig, Km, Kr, rs_m, rs_r = orig[keep], Km[keep], Kr[keep], rs_m[keep], rs_r[keep]
            p_c, th_c = p_c[keep], th_c[keep]
            a1, b1, a2, b2 = a1[keep], b1[keep], a2[keep], b2[keep]
            tuu, tuv, tvv, puu, puv, pvv = tuu[keep], tuv[keep], tvv[keep], puu[keep], puv[keep], pvv[keep]
            u0, u1, q0, q1 = u0[keep], u1[keep], q0[keep], q1[keep]
            va0, vau, vav, vauu, vauv, vavv = va0[keep], vau[keep], vav[keep], vauu[keep], vauv[keep], vavv[keep]
            vb0, vbu, vbv, vbuu, vbuv, vbvv = vb0[keep], vbu[keep], vbv[keep], vbuu[keep], vbuv[keep], vbvv[keep]
            w0, w1, r0, r1 = w0[keep], w1[keep], r0[keep], r1[keep]
            s0, c0, es0, ec0, as0, ac0 = s0[keep], c0[keep], es0[keep], ec0[keep], as0[keep], ac0[keep]
            Lm, Qm, rm, dm, qr = Lm[keep], Qm[keep], rm[keep], dm[keep], qr[keep]

        # Exact power-of-2 rescale of (va, vb, r0, r1)
        sc = (np.abs(vb0) > 1024.0) | ((np.abs(vb0) > 1e-200) & (np.abs(vb0) < 1.0 / 1024.0))
        if np.any(sc):
            ex = np.zeros(vb0.size, dtype=np.int32)
            ex[sc] = np.clip((-np.floor(np.log2(np.abs(vb0[sc])))).astype(np.int32), -100, 100)
            fac = np.ldexp(1.0, ex)
            va0 *= fac; vau *= fac; vav *= fac; vauu *= fac; vauv *= fac; vavv *= fac
            vb0 *= fac; vbu *= fac; vbv *= fac; vbuu *= fac; vbuv *= fac; vbvv *= fac
            r0 = r0 * fac + np.where(sc, 4.0 * ETA, 0.0)
            r1 = r1 * fac + np.where(sc, 4.0 * ETA, 0.0)

        if n == max_n:
            break

        k0, hs0 = Km * c0, -0.5 * s0
        quu = k0 * tuu + Km * hs0 * a1 * a1
        quv = k0 * tuv + Km * hs0 * (2.0 * a1 * b1) + Kr * c0 * a1
        qvv = k0 * tvv + Km * hs0 * b1 * b1 + Kr * c0 * b1
        e = (Km * (es0 + ec0 * (Lm + Qm) + 0.5 * es0 * Lm * Lm + 0.5 * as0 * qr * (2.0 * Lm + qr) + (dm * dm * dm) / 6.0)
             + Kr * (es0 + ec0 * Lm + ac0 * qr + 0.5 * dm * dm) + Km * ec0 * rm) * UP_MUL
        p_c_new = p_c + Km * s0
        th_raw = th_c + p_c_new
        mf = np.rint(th_raw / TWOPI_H)
        th_t1 = th_raw - mf * TWOPI_H
        th_c_new = th_t1 - mf * TWOPI_T
        e += np.abs(mf) * TWOPI_DD_ERR + 2.0 * U_SAFE * (
            np.abs(th_raw) + np.abs(th_t1) + np.abs(mf * TWOPI_H) + np.abs(th_c_new)
            + np.abs(p_c_new) + np.abs(p_c) + Lm + Qm + np.abs(a2) + np.abs(b2)
            + np.abs(puu) + np.abs(puv) + np.abs(pvv) + np.abs(quu) + np.abs(quv) + np.abs(qvv) + 1.0
        )
        p_c, th_c = p_c_new, th_c_new
        na1, nb1 = a1 + a2 + k0 * a1, b1 + b2 + k0 * b1 + Kr * s0
        na2, nb2 = a2 + k0 * a1, b2 + k0 * b1 + Kr * s0
        puu, puv, pvv = puu + quu, puv + quv, pvv + qvv
        tuu, tuv, tvv = tuu + puu, tuv + puv, tvv + pvv
        a1, b1, a2, b2 = na1, nb1, na2, nb2
        ma00, ma10 = (1.0 + k0) * u0 + u1, k0 * u0 + u1
        ma01, ma11 = -(1.0 + k0) * u1 + u0, -k0 * u1 + u0
        n0_app = np.hypot(ma00, ma10)
        obad = ~((n0_app > 0.0) & np.isfinite(n0_app))
        if np.any(obad):
            status[orig[obad]] = -1
            kill_n[orig[obad]] = n
            keep = ~obad
            if not np.any(keep):
                break
            orig, Km, Kr, rs_m, rs_r = orig[keep], Km[keep], Kr[keep], rs_m[keep], rs_r[keep]
            p_c, th_c = p_c[keep], th_c[keep]
            a1, b1, a2, b2 = a1[keep], b1[keep], a2[keep], b2[keep]
            tuu, tuv, tvv, puu, puv, pvv = tuu[keep], tuv[keep], tvv[keep], puu[keep], puv[keep], pvv[keep]
            u0, u1, q0, q1 = u0[keep], u1[keep], q0[keep], q1[keep]
            va0, vau, vav, vauu, vauv, vavv = va0[keep], vau[keep], vav[keep], vauu[keep], vauv[keep], vavv[keep]
            vb0, vbu, vbv, vbuu, vbuv, vbvv = vb0[keep], vbu[keep], vbv[keep], vbuu[keep], vbuv[keep], vbvv[keep]
            w0, w1, r0, r1 = w0[keep], w1[keep], r0[keep], r1[keep]
            ma00, ma10, ma01, ma11, n0_app, e = ma00[keep], ma10[keep], ma01[keep], ma11[keep], n0_app[keep], e[keep]
        nu0, nu1 = ma00 / n0_app, ma10 / n0_app
        det_q = NA(NA(nu0 * nu0, NINF) + NA(nu1 * nu1, NINF), NINF)
        dbad = ~((det_q >= 0.5) & (det_q <= 2.0))
        if np.any(dbad):
            status[orig[dbad]] = -1
            kill_n[orig[dbad]] = n
            keep = ~dbad
            if not np.any(keep):
                break
            orig, Km, Kr, rs_m, rs_r = orig[keep], Km[keep], Kr[keep], rs_m[keep], rs_r[keep]
            p_c, th_c = p_c[keep], th_c[keep]
            a1, b1, a2, b2 = a1[keep], b1[keep], a2[keep], b2[keep]
            tuu, tuv, tvv, puu, puv, pvv = tuu[keep], tuv[keep], tvv[keep], puu[keep], puv[keep], pvv[keep]
            u0, u1, q0, q1 = u0[keep], u1[keep], q0[keep], q1[keep]
            va0, vau, vav, vauu, vauv, vavv = va0[keep], vau[keep], vav[keep], vauu[keep], vauv[keep], vavv[keep]
            vb0, vbu, vbv, vbuu, vbuv, vbvv = vb0[keep], vbu[keep], vbv[keep], vbuu[keep], vbuv[keep], vbvv[keep]
            w0, w1, r0, r1 = w0[keep], w1[keep], r0[keep], r1[keep]
            ma00, ma10, ma01, ma11, nu0, nu1, det_q, e = ma00[keep], ma10[keep], ma01[keep], ma11[keep], nu0[keep], nu1[keep], det_q[keep], e[keep]
        inv_dq = NA(1.0 / det_q, PINF)
        mb00 = (np.abs(nu0 * ma00 + nu1 * ma10) * inv_dq) * UP_MUL
        mb01 = (np.abs(nu0 * ma01 + nu1 * ma11) * inv_dq) * UP_MUL
        mb10 = (np.abs(-nu1 * ma00 + nu0 * ma10) * inv_dq) * UP_MUL
        mb11 = (np.abs(-nu1 * ma01 + nu0 * ma11) * inv_dq) * UP_MUL
        eu = (np.abs(nu0 + nu1) * inv_dq * e) * UP_MUL
        ev = (np.abs(-nu1 + nu0) * inv_dq * e) * UP_MUL
        qsum = (q0 + q1) * inv_dq * U_SAFE * 8.0
        nq0 = (mb00 * q0 + mb01 * q1 + eu + qsum) * UP_MUL
        nq1 = (mb10 * q0 + mb11 * q1 + ev + qsum) * UP_MUL
        u0, u1, q0, q1 = nu0, nu1, nq0, nq1
    return status, kill_n


def batch_tm4(boxes, k_ref, max_n, use_neg_rec=True):
    """Vectorized TM4 (double-double center) linear-Jacobi converse-KAM check."""
    B = len(boxes)
    if B == 0:
        return np.empty(0, dtype=np.int8), np.empty(0, dtype=np.int32)
    arr = np.asarray(boxes, dtype=np.float64)
    pt_lo, pt_hi, k_lo, k_hi = arr[:, 0], arr[:, 1], arr[:, 2], arr[:, 3]
    status = np.zeros(B, dtype=np.int8)
    kill_n = np.zeros(B, dtype=np.int32)
    valid = (k_lo > 0.0) & (k_lo <= k_hi) & (k_hi <= 1.0)
    if not np.all(valid):
        status[~valid] = -1
    orig = np.flatnonzero(valid).astype(np.int32)
    if orig.size == 0:
        return status, kill_n
    pt_lo, pt_hi, k_lo, k_hi = pt_lo[orig], pt_hi[orig], k_lo[orig], k_hi[orig]
    Km = 0.5 * (k_lo + k_hi)
    Kr = np.maximum(0.0, np.maximum(NA(Km - k_lo, PINF), NA(k_hi - Km, PINF)))
    ptm = 0.5 * (pt_lo + pt_hi)
    ptr = np.maximum(0.0, np.maximum(NA(ptm - pt_lo, PINF), NA(pt_hi - ptm, PINF)))
    rs_m, rs_r = r_star_iv(k_lo, k_hi)

    dkh, dkt = dd_add_v(Km, 0.0, -k_ref, 0.0)
    akh, akt = dd_mul_v(ALPHA_DD_H, ALPHA_DD_T, dkh, dkt)
    p0h, p0l = dd_add_v(ptm, 0.0, akh, akt)
    e_pc = ((np.abs(dkh) + np.abs(dkt)) * ALPHA_DD_E + U_DD * (np.abs(ptm) + np.abs(akh) + np.abs(p0h) + 1.0)) * UP_MUL
    ak = ALPHA_MID * Kr
    e_ak = (Kr * ALPHA_ERR + U_SAFE * (np.abs(ak) + Kr)) * UP_MUL
    x0h, x0l = dd_add_v(p0h, p0l, PI_H, PI_T)
    x0h, x0l = dd_add_v(x0h, x0l, PI_L, 0.0)
    e_th0 = (PI_ERR + e_pc + U_DD * (np.abs(x0h) + np.abs(p0h) + PI_H + 1.0)) * UP_MUL

    Z = lambda: np.zeros(orig.size, dtype=np.float64)
    x1, x2, p1, p2 = ptr.copy(), ak.copy(), ptr.copy(), ak.copy()
    x3=Z(); x4=Z(); x5=Z(); x6=Z(); x7=Z(); x8=Z(); x9=Z(); x10=Z(); x11=Z(); x12=Z(); x13=Z(); x14=Z()
    p3=Z(); p4=Z(); p5=Z(); p6=Z(); p7=Z(); p8=Z(); p9=Z(); p10=Z(); p11=Z(); p12=Z(); p13=Z(); p14=Z()
    u0, u1 = np.ones(orig.size), Z()
    q0 = (e_th0 + e_ak) * UP_MUL
    q1 = q0.copy()

    a0h, a0l = np.ones(orig.size), Z()
    a1=Z(); a2=Z(); a3=Z(); a4=Z(); a5=Z(); a6=Z(); a7=Z(); a8=Z(); a9=Z(); a10=Z(); a11=Z(); a12=Z(); a13=Z(); a14=Z()
    b0h, b0l = dd_add_v(1.0, 0.0, -0.5 * Km, 0.0)
    b1=Z(); b2 = -0.5 * Kr; b3=Z(); b4=Z(); b5=Z(); b6=Z(); b7=Z(); b8=Z(); b9=Z(); b10=Z(); b11=Z(); b12=Z(); b13=Z(); b14=Z()
    w0, w1 = np.ones(orig.size), Z()
    r0 = (U_DD * 2.0) * UP_MUL * np.ones(orig.size)
    r1 = Z()

    for n in range(1, max_n + 1):
        rm = (np.abs(u0) * q0 + np.abs(u1) * q1) * UP_MUL
        L1 = np.abs(x1) + np.abs(x2)
        L2 = np.abs(x3) + np.abs(x4) + np.abs(x5)
        L3 = np.abs(x6) + np.abs(x7) + np.abs(x8) + np.abs(x9)
        L4 = np.abs(x10) + np.abs(x11) + np.abs(x12) + np.abs(x13) + np.abs(x14)
        L = (L1 + L2 + L3 + L4) * UP_MUL
        bad = ~((L + rm <= 0.35) & (np.abs(p0h) < 1e12) & (np.abs(x0h) < 10.0))
        if np.any(bad):
            status[orig[bad]] = -1
            kill_n[orig[bad]] = n - 1
            keep = ~bad
            if not np.any(keep):
                break
            orig, Km, Kr, rs_m, rs_r = orig[keep], Km[keep], Kr[keep], rs_m[keep], rs_r[keep]
            x0h, x0l, p0h, p0l = x0h[keep], x0l[keep], p0h[keep], p0l[keep]
            x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14 = x1[keep], x2[keep], x3[keep], x4[keep], x5[keep], x6[keep], x7[keep], x8[keep], x9[keep], x10[keep], x11[keep], x12[keep], x13[keep], x14[keep]
            p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14 = p1[keep], p2[keep], p3[keep], p4[keep], p5[keep], p6[keep], p7[keep], p8[keep], p9[keep], p10[keep], p11[keep], p12[keep], p13[keep], p14[keep]
            u0, u1, q0, q1 = u0[keep], u1[keep], q0[keep], q1[keep]
            a0h, a0l, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14 = a0h[keep], a0l[keep], a1[keep], a2[keep], a3[keep], a4[keep], a5[keep], a6[keep], a7[keep], a8[keep], a9[keep], a10[keep], a11[keep], a12[keep], a13[keep], a14[keep]
            b0h, b0l, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14 = b0h[keep], b0l[keep], b1[keep], b2[keep], b3[keep], b4[keep], b5[keep], b6[keep], b7[keep], b8[keep], b9[keep], b10[keep], b11[keep], b12[keep], b13[keep], b14[keep]
            w0, w1, r0, r1 = w0[keep], w1[keep], r0[keep], r1[keep]
            rm, L1, L2, L3, L4, L = rm[keep], L1[keep], L2[keep], L3[keep], L4[keep], L[keep]

        s0h, s0l, c0h, c0l, es0, ec0 = dd_sincos_v(x0h, x0l)
        k0 = Km * c0h
        q3=x1*x1; q4=2.0*x1*x2; q5=x2*x2
        q6=2.0*x1*x3; q7=2.0*x1*x4+2.0*x2*x3; q8=2.0*x1*x5+2.0*x2*x4; q9=2.0*x2*x5
        q10=2.0*x1*x6+x3*x3; q11=2.0*x1*x7+2.0*x2*x6+2.0*x3*x4
        q12=2.0*x1*x8+2.0*x2*x7+2.0*x3*x5+x4*x4
        q13=2.0*x1*x9+2.0*x2*x8+2.0*x4*x5; q14=2.0*x2*x9+x5*x5
        t6=q3*x1; t7=q3*x2+q4*x1; t8=q4*x2+q5*x1; t9=q5*x2
        t10=q3*x3+q6*x1; t11=q3*x4+q4*x3+q6*x2+q7*x1
        t12=q3*x5+q4*x4+q5*x3+q7*x2+q8*x1
        t13=q4*x5+q5*x4+q8*x2+q9*x1; t14=q5*x5+q9*x2
        w10=t6*x1; w11=t6*x2+t7*x1; w12=t7*x2+t8*x1; w13=t8*x2+t9*x1; w14=t9*x2
        tr2 = (L1*L4 + L2*(L3+L4) + L3*(L2+L3+L4) + L4*L) * UP_MUL
        L2q = (L*L) * UP_MUL
        Q2 = (np.abs(q3)+np.abs(q4)+np.abs(q5)) * UP_MUL
        Q3 = (np.abs(q6)+np.abs(q7)+np.abs(q8)+np.abs(q9)) * UP_MUL
        Q4 = (np.abs(q10)+np.abs(q11)+np.abs(q12)+np.abs(q13)+np.abs(q14)) * UP_MUL
        T3 = (np.abs(t6)+np.abs(t7)+np.abs(t8)+np.abs(t9)) * UP_MUL
        T4 = (np.abs(t10)+np.abs(t11)+np.abs(t12)+np.abs(t13)+np.abs(t14)) * UP_MUL
        tr3 = (Q2*(L3+L4)+Q3*(L2+L3+L4)+Q4*L+tr2*L) * UP_MUL
        tr4 = (T3*(L2+L3+L4)+T4*L+tr3*L) * UP_MUL
        er_q = GAM12 * L2q + 64.0 * ETA
        er_t = GAM12 * ((Q2+Q3+Q4)*L) + 64.0 * ETA
        er_w = GAM12 * ((T3+T4)*L) + 32.0 * ETA
        sc_tail = (0.5*(tr2+er_q)+(tr3+er_t)*(1.0/6.0)+(tr4+er_w)*(1.0/24.0)+(L2q*L2q*L)*(1.0/120.0)) * UP_MUL
        hs0, hc0 = -0.5*s0h, -0.5*c0h
        ts0, tc0 = (-1.0/6.0)*c0h, (1.0/6.0)*s0h
        fs0, fc0 = (1.0/24.0)*s0h, (1.0/24.0)*c0h
        s1=c0h*x1; s2=c0h*x2
        s3=c0h*x3+hs0*q3; s4=c0h*x4+hs0*q4; s5=c0h*x5+hs0*q5
        s6=c0h*x6+hs0*q6+ts0*t6; s7=c0h*x7+hs0*q7+ts0*t7; s8=c0h*x8+hs0*q8+ts0*t8; s9=c0h*x9+hs0*q9+ts0*t9
        s10=c0h*x10+hs0*q10+ts0*t10+fs0*w10; s11=c0h*x11+hs0*q11+ts0*t11+fs0*w11
        s12=c0h*x12+hs0*q12+ts0*t12+fs0*w12; s13=c0h*x13+hs0*q13+ts0*t13+fs0*w13; s14=c0h*x14+hs0*q14+ts0*t14+fs0*w14
        ms0 = -s0h
        c1=ms0*x1; c2=ms0*x2
        c3=ms0*x3+hc0*q3; c4=ms0*x4+hc0*q4; c5=ms0*x5+hc0*q5
        c6=ms0*x6+hc0*q6+tc0*t6; c7=ms0*x7+hc0*q7+tc0*t7; c8=ms0*x8+hc0*q8+tc0*t8; c9=ms0*x9+hc0*q9+tc0*t9
        c10=ms0*x10+hc0*q10+tc0*t10+fc0*w10; c11=ms0*x11+hc0*q11+tc0*t11+fc0*w11
        c12=ms0*x12+hc0*q12+tc0*t12+fc0*w12; c13=ms0*x13+hc0*q13+tc0*t13+fc0*w13; c14=ms0*x14+hc0*q14+tc0*t14+fc0*w14
        e_base0 = np.maximum(es0, ec0)
        as0l, ac0l = np.abs(s0l), np.abs(c0l)
        e_tail = np.maximum(as0l, ac0l)
        Pmag = L + 0.5*(Q2+Q3+Q4) + (T3+T4)*(1.0/6.0) + (np.abs(w10)+np.abs(w11)+np.abs(w12)+np.abs(w13)+np.abs(w14))*(1.0/24.0)
        sc_err = (sc_tail + e_base0 + (e_base0 + e_tail)*Pmag + GAM12*Pmag + 128.0*ETA) * UP_MUL

        cc0h, cc0l = dd_mul_v(Km, 0.0, c0h, c0l)
        cc0h, cc0l = dd_add_v(2.0, 0.0, cc0h, cc0l)
        cc1=Km*c1; cc2=Km*c2+Kr*c0h; cc3=Km*c3; cc4=Km*c4+Kr*c1; cc5=Km*c5+Kr*c2
        cc6=Km*c6; cc7=Km*c7+Kr*c3; cc8=Km*c8+Kr*c4; cc9=Km*c9+Kr*c5
        cc10=Km*c10; cc11=Km*c11+Kr*c6; cc12=Km*c12+Kr*c7; cc13=Km*c13+Kr*c8; cc14=Km*c14+Kr*c9
        c_d4 = np.abs(c10)+np.abs(c11)+np.abs(c12)+np.abs(c13)+np.abs(c14)
        c_p = np.abs(c1)+np.abs(c2)+np.abs(c3)+np.abs(c4)+np.abs(c5)+np.abs(c6)+np.abs(c7)+np.abs(c8)+np.abs(c9)+c_d4
        s_d4 = np.abs(s10)+np.abs(s11)+np.abs(s12)+np.abs(s13)+np.abs(s14)
        s_p = np.abs(s1)+np.abs(s2)+np.abs(s3)+np.abs(s4)+np.abs(s5)+np.abs(s6)+np.abs(s7)+np.abs(s8)+np.abs(s9)+s_d4
        dc_rm = (np.abs(s0h)+as0l+es0+s_p+sc_err)*rm + 0.5*rm*rm
        cc_r = ((Km+Kr)*(sc_err+dc_rm) + Kr*(c_d4+ac0l) + U_DD*(4.0+Km) + GAM12*(Km*c_p+Kr*(np.abs(c0h)+c_p)) + 64.0*ETA) * UP_MUL

        b_rem = (np.abs(w0) * r0 + np.abs(w1) * r1) * UP_MUL
        n0h, n0l = dd_mul_v(cc0h, cc0l, b0h, b0l)
        n0h, n0l = dd_add_v(n0h, n0l, -a0h, -a0l)
        n1 = cc0h*b1 + cc1*b0h - a1
        n2 = cc0h*b2 + cc2*b0h - a2
        n3 = cc0h*b3 + cc1*b1 + cc3*b0h - a3
        n4 = cc0h*b4 + cc1*b2 + cc2*b1 + cc4*b0h - a4
        n5 = cc0h*b5 + cc2*b2 + cc5*b0h - a5
        n6 = cc0h*b6 + cc1*b3 + cc3*b1 + cc6*b0h - a6
        n7 = cc0h*b7 + cc1*b4 + cc2*b3 + cc3*b2 + cc4*b1 + cc7*b0h - a7
        n8 = cc0h*b8 + cc1*b5 + cc2*b4 + cc4*b2 + cc5*b1 + cc8*b0h - a8
        n9 = cc0h*b9 + cc2*b5 + cc5*b2 + cc9*b0h - a9
        n10 = cc0h*b10 + cc1*b6 + cc3*b3 + cc6*b1 + cc10*b0h - a10
        n11 = cc0h*b11 + cc1*b7 + cc2*b6 + cc3*b4 + cc4*b3 + cc6*b2 + cc7*b1 + cc11*b0h - a11
        n12 = cc0h*b12 + cc1*b8 + cc2*b7 + cc3*b5 + cc4*b4 + cc5*b3 + cc7*b2 + cc8*b1 + cc12*b0h - a12
        n13 = cc0h*b13 + cc1*b9 + cc2*b8 + cc4*b5 + cc5*b4 + cc8*b2 + cc9*b1 + cc13*b0h - a13
        n14 = cc0h*b14 + cc2*b9 + cc5*b5 + cc9*b2 + cc14*b0h - a14
        A1=np.abs(cc1)+np.abs(cc2); A2=np.abs(cc3)+np.abs(cc4)+np.abs(cc5)
        A3=np.abs(cc6)+np.abs(cc7)+np.abs(cc8)+np.abs(cc9); A4=np.abs(cc10)+np.abs(cc11)+np.abs(cc12)+np.abs(cc13)+np.abs(cc14)
        Ap=(A1+A2+A3+A4)*UP_MUL
        B1=np.abs(b1)+np.abs(b2); B2=np.abs(b3)+np.abs(b4)+np.abs(b5)
        B3=np.abs(b6)+np.abs(b7)+np.abs(b8)+np.abs(b9); B4=np.abs(b10)+np.abs(b11)+np.abs(b12)+np.abs(b13)+np.abs(b14)
        Bp=(B1+B2+B3+B4)*UP_MUL
        am = np.abs(a1)+np.abs(a2)+np.abs(a3)+np.abs(a4)+np.abs(a5)+np.abs(a6)+np.abs(a7)+np.abs(a8)+np.abs(a9)+np.abs(a10)+np.abs(a11)+np.abs(a12)+np.abs(a13)+np.abs(a14)
        ntr = (A1*B4 + A2*(B3+B4) + A3*(B2+B3+B4) + A4*Bp) * UP_MUL
        e_v = (ntr + (np.abs(cc0l)+Ap+cc_r)*b_rem + (np.abs(b0h)+Bp)*cc_r
               + np.abs(cc0l)*Bp + np.abs(b0l)*Ap + U_DD*(np.abs(cc0h*b0h)+np.abs(a0h)+ETA)
               + GAM12*(np.abs(cc0h)*Bp + np.abs(b0h)*Ap + Ap*Bp + am) + 200.0*ETA) * UP_MUL

        va00 = cc0h*w0 - w1; va10 = w0
        va01 = -cc0h*w1 - w0; va11 = -w1
        vn0 = np.hypot(va00, va10)
        vbad = ~((vn0 > 0.0) & np.isfinite(vn0))
        if np.any(vbad):
            vn0 = np.where(vbad, 1.0, vn0)
        nw0, nw1 = va00/vn0, va10/vn0
        vdq = NA(NA(nw0*nw0, NINF)+NA(nw1*nw1, NINF), NINF)
        vbad |= ~((vdq >= 0.5) & (vdq <= 2.0))
        vidq = np.where(vbad, 1.0, NA(1.0/np.where(vbad, 1.0, vdq), PINF))
        vb00=(np.abs(nw0*va00+nw1*va10)*vidq)*UP_MUL; vb01=(np.abs(nw0*va01+nw1*va11)*vidq)*UP_MUL
        vb10=(np.abs(-nw1*va00+nw0*va10)*vidq)*UP_MUL; vb11=(np.abs(-nw1*va01+nw0*va11)*vidq)*UP_MUL
        ve0=(np.abs(nw0)*vidq*e_v)*UP_MUL; ve1=(np.abs(-nw1)*vidq*e_v)*UP_MUL
        vrsum=(r0+r1)*vidq*U_SAFE*(8.0 + 4.0*np.abs(cc0h))
        nr0=(vb00*r0+vb01*r1+ve0+vrsum)*UP_MUL; nr1=(vb10*r0+vb11*r1+ve1+vrsum)*UP_MUL
        w0, w1, r0, r1 = nw0, nw1, nr0, nr1
        a0h,a0l,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14 = b0h,b0l,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14
        b0h,b0l,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14 = n0h,n0l,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14

        # Check kill: b - rs * a < 0 (pre-cancellation Higham rounding bound!)
        rba0h, rba0l = dd_mul_v(rs_m, 0.0, a0h, a0l)
        m0h, m0l = dd_add_v(b0h, b0l, -rba0h, -rba0l)
        b_abs = np.abs(b1)+np.abs(b2)+np.abs(b3)+np.abs(b4)+np.abs(b5)+np.abs(b6)+np.abs(b7)+np.abs(b8)+np.abs(b9)+np.abs(b10)+np.abs(b11)+np.abs(b12)+np.abs(b13)+np.abs(b14)
        a_abs = np.abs(a1)+np.abs(a2)+np.abs(a3)+np.abs(a4)+np.abs(a5)+np.abs(a6)+np.abs(a7)+np.abs(a8)+np.abs(a9)+np.abs(a10)+np.abs(a11)+np.abs(a12)+np.abs(a13)+np.abs(a14)
        msum = (np.abs(b1-rs_m*a1)+np.abs(b2-rs_m*a2)+np.abs(b3-rs_m*a3)+np.abs(b4-rs_m*a4)+np.abs(b5-rs_m*a5)
                +np.abs(b6-rs_m*a6)+np.abs(b7-rs_m*a7)+np.abs(b8-rs_m*a8)+np.abs(b9-rs_m*a9)
                +np.abs(b10-rs_m*a10)+np.abs(b11-rs_m*a11)+np.abs(b12-rs_m*a12)+np.abs(b13-rs_m*a13)+np.abs(b14-rs_m*a14))
        e_w = U_SAFE * (np.abs(w0) + np.abs(w1))
        a_rem_new = (np.abs(w1)*r0 + np.abs(w0)*r1) * UP_MUL
        m_rem = ((np.abs(w0 - rs_m*w1) + e_w)*r0 + (np.abs(-w1 - rs_m*w0) + e_w)*r1) * UP_MUL
        a_tot = np.abs(a0h) + np.abs(a0l) + a_abs + a_rem_new
        m_r = (m_rem + rs_r*a_tot + U_DD*(np.abs(b0h)+np.abs(a0h)+ETA) + GAM12*(b_abs + rs_m*a_abs) + 64.0*ETA) * UP_MUL
        m0_hi = NA(NA(m0h, PINF) + NA(m0l, PINF), PINF)
        killed = (~vbad) & (m0_hi + (msum + m_r)*UP_MUL < 0.0)
        if use_neg_rec and ((n & 7) == 0 or n >= max_n - 8):
            cand = np.flatnonzero((~vbad) & (~killed) & (m0_hi < (msum + m_r)*UP_MUL) & (m0_hi < 0.0))
            if cand.size:
                for ci in cand:
                    rsm = float(rs_m[ci])
                    cs = (
                        float(b1[ci] - rsm*a1[ci]), float(b2[ci] - rsm*a2[ci]), float(b3[ci] - rsm*a3[ci]),
                        float(b4[ci] - rsm*a4[ci]), float(b5[ci] - rsm*a5[ci]), float(b6[ci] - rsm*a6[ci]),
                        float(b7[ci] - rsm*a7[ci]), float(b8[ci] - rsm*a8[ci]), float(b9[ci] - rsm*a9[ci]),
                        float(b10[ci] - rsm*a10[ci]), float(b11[ci] - rsm*a11[ci]), float(b12[ci] - rsm*a12[ci]),
                        float(b13[ci] - rsm*a13[ci]), float(b14[ci] - rsm*a14[ci]),
                    )
                    if _tm4_neg_rec(float(m0h[ci]), float(m0l[ci]), cs, float(m_r[ci])):
                        killed[ci] = True
        b_rem_new = (np.abs(w0)*r0 + np.abs(w1)*r1) * UP_MUL
        bad2 = vbad | (~np.isfinite(b_rem_new)) | (~np.isfinite(b0h)) | (np.abs(b0h) > 1e100) | (b_rem_new > 1e5 * np.maximum(np.abs(b0h), 1e-100))
        if np.any(killed) or np.any(bad2):
            bad_k = bad2 & (~killed)
            status[orig[killed]] = 1
            kill_n[orig[killed]] = n
            status[orig[bad_k]] = -1
            kill_n[orig[bad_k]] = n
            keep = (~killed) & (~bad2)
            if not np.any(keep):
                break
            orig, Km, Kr, rs_m, rs_r = orig[keep], Km[keep], Kr[keep], rs_m[keep], rs_r[keep]
            x0h, x0l, p0h, p0l = x0h[keep], x0l[keep], p0h[keep], p0l[keep]
            x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14 = x1[keep], x2[keep], x3[keep], x4[keep], x5[keep], x6[keep], x7[keep], x8[keep], x9[keep], x10[keep], x11[keep], x12[keep], x13[keep], x14[keep]
            p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14 = p1[keep], p2[keep], p3[keep], p4[keep], p5[keep], p6[keep], p7[keep], p8[keep], p9[keep], p10[keep], p11[keep], p12[keep], p13[keep], p14[keep]
            u0, u1, q0, q1 = u0[keep], u1[keep], q0[keep], q1[keep]
            a0h, a0l, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14 = a0h[keep], a0l[keep], a1[keep], a2[keep], a3[keep], a4[keep], a5[keep], a6[keep], a7[keep], a8[keep], a9[keep], a10[keep], a11[keep], a12[keep], a13[keep], a14[keep]
            b0h, b0l, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14 = b0h[keep], b0l[keep], b1[keep], b2[keep], b3[keep], b4[keep], b5[keep], b6[keep], b7[keep], b8[keep], b9[keep], b10[keep], b11[keep], b12[keep], b13[keep], b14[keep]
            w0, w1, r0, r1 = w0[keep], w1[keep], r0[keep], r1[keep]
            s0h, s0l, c0h, c0l, es0, ec0 = s0h[keep], s0l[keep], c0h[keep], c0l[keep], es0[keep], ec0[keep]
            s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14 = s1[keep], s2[keep], s3[keep], s4[keep], s5[keep], s6[keep], s7[keep], s8[keep], s9[keep], s10[keep], s11[keep], s12[keep], s13[keep], s14[keep]
            k0, rm, sc_err, s_d4, s_p, c_p, as0l, ac0l = k0[keep], rm[keep], sc_err[keep], s_d4[keep], s_p[keep], c_p[keep], as0l[keep], ac0l[keep]

        sc = (np.abs(b0h) > 1024.0) | ((np.abs(b0h) > 1e-200) & (np.abs(b0h) < 1.0 / 1024.0))
        if np.any(sc):
            ex = np.zeros(b0h.size, dtype=np.int32)
            ex[sc] = np.clip((-np.floor(np.log2(np.abs(b0h[sc])))).astype(np.int32), -100, 100)
            fac = np.ldexp(1.0, ex)
            a0h*=fac; a0l*=fac; a1*=fac; a2*=fac; a3*=fac; a4*=fac; a5*=fac; a6*=fac; a7*=fac; a8*=fac; a9*=fac; a10*=fac; a11*=fac; a12*=fac; a13*=fac; a14*=fac
            b0h*=fac; b0l*=fac; b1*=fac; b2*=fac; b3*=fac; b4*=fac; b5*=fac; b6*=fac; b7*=fac; b8*=fac; b9*=fac; b10*=fac; b11*=fac; b12*=fac; b13*=fac; b14*=fac
            r0 = r0 * fac + np.where(sc, 4.0 * ETA, 0.0)
            r1 = r1 * fac + np.where(sc, 4.0 * ETA, 0.0)

        if n == max_n:
            break

        ks0h, ks0l = dd_mul_v(Km, 0.0, s0h, s0l)
        ks1=Km*s1; ks2=Km*s2+Kr*s0h; ks3=Km*s3; ks4=Km*s4+Kr*s1; ks5=Km*s5+Kr*s2
        ks6=Km*s6; ks7=Km*s7+Kr*s3; ks8=Km*s8+Kr*s4; ks9=Km*s9+Kr*s5
        ks10=Km*s10; ks11=Km*s11+Kr*s6; ks12=Km*s12+Kr*s7; ks13=Km*s13+Kr*s8; ks14=Km*s14+Kr*s9
        ks_r = ((Km+Kr)*sc_err + Kr*(s_d4+as0l) + U_DD*(Km+1.0) + GAM12*(Km*s_p+Kr*(np.abs(s0h)+s_p)) + 64.0*ETA) * UP_MUL
        e_nl = (ks_r + Km*((c_p+sc_err+ac0l+ec0)*rm + 0.5*rm*rm) + Kr*rm) * UP_MUL
        p0h, p0l = dd_add_v(p0h, p0l, ks0h, ks0l)
        p1+=ks1; p2+=ks2; p3+=ks3; p4+=ks4; p5+=ks5; p6+=ks6; p7+=ks7; p8+=ks8; p9+=ks9; p10+=ks10; p11+=ks11; p12+=ks12; p13+=ks13; p14+=ks14
        x0h, x0l = dd_add_v(x0h, x0l, p0h, p0l)
        mf = np.rint(x0h / TWOPI_H)
        if np.any(mf != 0.0):
            tph, tpe = dd_mul_v(mf, 0.0, TWOPI_H, 0.0)
            tth, tte = dd_mul_v(mf, 0.0, TWOPI_T, 0.0)
            tlh = mf * TWOPI_L
            x0h, x0l = dd_add_v(x0h, x0l, -tph, -tpe)
            x0h, x0l = dd_add_v(x0h, x0l, -tth, -tte)
            x0h, x0l = dd_add_v(x0h, x0l, -tlh, 0.0)
            e_nl = (e_nl + np.abs(mf)*TWOPI_ERR + U_DD*(np.abs(tph)+np.abs(x0h)+1.0)) * UP_MUL
        x1+=p1; x2+=p2; x3+=p3; x4+=p4; x5+=p5; x6+=p6; x7+=p7; x8+=p8; x9+=p9; x10+=p10; x11+=p11; x12+=p12; x13+=p13; x14+=p14
        xm = np.abs(p1)+np.abs(x1)+np.abs(p2)+np.abs(x2)+np.abs(p3)+np.abs(x3)+np.abs(p4)+np.abs(x4)+np.abs(p5)+np.abs(x5)+np.abs(p6)+np.abs(x6)+np.abs(p7)+np.abs(x7)+np.abs(p8)+np.abs(x8)+np.abs(p9)+np.abs(x9)+np.abs(p10)+np.abs(x10)+np.abs(p11)+np.abs(x11)+np.abs(p12)+np.abs(x12)+np.abs(p13)+np.abs(x13)+np.abs(p14)+np.abs(x14)
        e_nl = (e_nl + GAM12*xm + U_DD*(np.abs(x0h)+np.abs(p0h)+1.0) + 64.0*ETA) * UP_MUL

        ma00 = (1.0+k0)*u0 + u1; ma10 = k0*u0 + u1
        ma01 = -(1.0+k0)*u1 + u0; ma11 = -k0*u1 + u0
        n0_app = np.hypot(ma00, ma10)
        obad = ~((n0_app > 0.0) & np.isfinite(n0_app))
        if np.any(obad):
            status[orig[obad]] = -1
            kill_n[orig[obad]] = n
            keep = ~obad
            if not np.any(keep):
                break
            orig, Km, Kr, rs_m, rs_r = orig[keep], Km[keep], Kr[keep], rs_m[keep], rs_r[keep]
            x0h, x0l, p0h, p0l = x0h[keep], x0l[keep], p0h[keep], p0l[keep]
            x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14 = x1[keep], x2[keep], x3[keep], x4[keep], x5[keep], x6[keep], x7[keep], x8[keep], x9[keep], x10[keep], x11[keep], x12[keep], x13[keep], x14[keep]
            p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14 = p1[keep], p2[keep], p3[keep], p4[keep], p5[keep], p6[keep], p7[keep], p8[keep], p9[keep], p10[keep], p11[keep], p12[keep], p13[keep], p14[keep]
            u0, u1, q0, q1 = u0[keep], u1[keep], q0[keep], q1[keep]
            a0h, a0l, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14 = a0h[keep], a0l[keep], a1[keep], a2[keep], a3[keep], a4[keep], a5[keep], a6[keep], a7[keep], a8[keep], a9[keep], a10[keep], a11[keep], a12[keep], a13[keep], a14[keep]
            b0h, b0l, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14 = b0h[keep], b0l[keep], b1[keep], b2[keep], b3[keep], b4[keep], b5[keep], b6[keep], b7[keep], b8[keep], b9[keep], b10[keep], b11[keep], b12[keep], b13[keep], b14[keep]
            w0, w1, r0, r1 = w0[keep], w1[keep], r0[keep], r1[keep]
            ma00, ma10, ma01, ma11, n0_app, e_nl = ma00[keep], ma10[keep], ma01[keep], ma11[keep], n0_app[keep], e_nl[keep]
        nu0, nu1 = ma00/n0_app, ma10/n0_app
        det_q = NA(NA(nu0*nu0, NINF)+NA(nu1*nu1, NINF), NINF)
        dbad = ~((det_q >= 0.5) & (det_q <= 2.0))
        if np.any(dbad):
            status[orig[dbad]] = -1
            kill_n[orig[dbad]] = n
            keep = ~dbad
            if not np.any(keep):
                break
            orig, Km, Kr, rs_m, rs_r = orig[keep], Km[keep], Kr[keep], rs_m[keep], rs_r[keep]
            x0h, x0l, p0h, p0l = x0h[keep], x0l[keep], p0h[keep], p0l[keep]
            x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14 = x1[keep], x2[keep], x3[keep], x4[keep], x5[keep], x6[keep], x7[keep], x8[keep], x9[keep], x10[keep], x11[keep], x12[keep], x13[keep], x14[keep]
            p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14 = p1[keep], p2[keep], p3[keep], p4[keep], p5[keep], p6[keep], p7[keep], p8[keep], p9[keep], p10[keep], p11[keep], p12[keep], p13[keep], p14[keep]
            u0, u1, q0, q1 = u0[keep], u1[keep], q0[keep], q1[keep]
            a0h, a0l, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14 = a0h[keep], a0l[keep], a1[keep], a2[keep], a3[keep], a4[keep], a5[keep], a6[keep], a7[keep], a8[keep], a9[keep], a10[keep], a11[keep], a12[keep], a13[keep], a14[keep]
            b0h, b0l, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14 = b0h[keep], b0l[keep], b1[keep], b2[keep], b3[keep], b4[keep], b5[keep], b6[keep], b7[keep], b8[keep], b9[keep], b10[keep], b11[keep], b12[keep], b13[keep], b14[keep]
            w0, w1, r0, r1 = w0[keep], w1[keep], r0[keep], r1[keep]
            ma00, ma10, ma01, ma11, nu0, nu1, det_q, e_nl = ma00[keep], ma10[keep], ma01[keep], ma11[keep], nu0[keep], nu1[keep], det_q[keep], e_nl[keep]
        inv_dq = NA(1.0/det_q, PINF)
        mb00=(np.abs(nu0*ma00+nu1*ma10)*inv_dq)*UP_MUL; mb01=(np.abs(nu0*ma01+nu1*ma11)*inv_dq)*UP_MUL
        mb10=(np.abs(-nu1*ma00+nu0*ma10)*inv_dq)*UP_MUL; mb11=(np.abs(-nu1*ma01+nu0*ma11)*inv_dq)*UP_MUL
        eu=(np.abs(nu0+nu1)*inv_dq*e_nl)*UP_MUL; ev=(np.abs(-nu1+nu0)*inv_dq*e_nl)*UP_MUL
        qsum=(q0+q1)*inv_dq*U_SAFE*8.0
        nq0=(mb00*q0+mb01*q1+eu+qsum)*UP_MUL; nq1=(mb10*q0+mb11*q1+ev+qsum)*UP_MUL
        u0, u1, q0, q1 = nu0, nu1, nq0, nq1
    return status, kill_n

_TREES = json.loads(r"""{"b9800":["c-nnZ0TO^92pjzW(TOmc*i~7`1~I|RfOyt7?`^`$B)Hz75!ef#wDw~!Cbh;%t>u6xQWhOh9>W9Nh?5r%C)ce!1qChWUfISr>*;uxf7T(e7zq>8PJo(Q=q<eSomwR<j897I9c^L3g}rWRtRA6BlF>SLjnmLWk#YVbVC*NX9!LfExLgIr^#B@g0h9","c-muN7zI=Y00C0~0R"],"b9760":["c-oCr0TRO?2m}8A=uM3wi0-!TT16lM1a~(Z|L=D_b7_vHQ8w1&=Q!sJYH3RYdVt*KA%GOES%g`*#e$2uol3I&iXnnI_o@;`rHK$`8!jV*vthbG)yMn}Pap+$&{hVpfh+i1i*=fsF09gzxZdba7Y=o12f;d(<C=nmvBT_-to9fg&S9SU-ZbC&iCUQ7u=i>|oX3$`(^w0yUWh8+{80Sd$xWTN2qo7Nv;we@QL9|G<QP(O3Bpd7McCVb5yq_rBoKC;E8ljTm$nky=n}0qFyOpg{OhH=$y1r|XkIrNNdQDZ>}Z`|7;gIMVJ2UVMMhjxY@#3w#gf_h!g_IeAG01hUJfNIlhx{Q*P+a}W){=lKAq+S76","c-muN7zLwX6u<!h0}%iL"],"b9740":["c-qZZ337ul43zZ$M>p6yRtFT4bf#$s3_8488Chm#qT~N{-+yaJtV0tXqvOXa^@}Q@tr`>$>pht&%#^2Ldln*D@8qyr7aW>gA&FY3Y&+B&K8C|BLdXV$Ii_--3Qw}L4MGAKAO}?mp^6ZnELDp~%m6)6Rz~ThoMLyP1o_)ENtSoI)FxaN+@vgo)uy;$v59qV$W{U3EFm=sU7mf0t&daK(nZBbNlQw%$Jpo<qWj1$<@d~uO<z+Nls)#3Y;|>58YoN&La(r_NA<4!l^{mcUrNsvJ-J*le4+Q8w_5W4dgoN4{(#gc=GW7cR~Jyr-_=<FSgE+w!dl#<Rk2p?^jUphadD3guaCa(jI|;h(ErX9w_V{;wm5dJ!5%4}H&7Ws)%}%iOSx0$o13XxJtPsUbZZmxiuf!^=&{mDr{2hS?&)m`!1r|W3p8oiQ<a)%ZN^xMdkW4PD|%=7-zu}v7D0LLANkZCWpJFj(bT)9a%2qFRu@}uTgKiVo3E2LnDgw|kyGo7f9<AEfUihn4aAYaLQ0^yogT_9p9*3S9XK)s>Ux9#UwBl>CyCVGcQ#ABW5^|E7F-5|Y{%EJem{P02<Q","c-rlcTM7Um2n5^vUpiqm1;2XywG+f(qT3ik>;gM>BMXb7sMY96E3a)lHz0P<-7ce_<DaH6c4kL7T54~7lV6B`nOA23ng"],"b9730":["c-pmCiFU*w2xR>Kk8a|{;h?6k-FCB4Q3e>YumD8f|L3#))muTo9gFYX`$Auxmo5Y+JtX5Pbzb`EaQb8p0J{<uO$cr5Csj&OTkU-4F4G{f4pEHW8e)1ImFN1rOPzafs&u`UzVNJ!Tj(sR7@Z!kkGtxi%??2~M4X801)nhf2A-dvj*{uV=FS<U;rkgZ4Y(!mhyuF5t2RBlYV^joEzBb_f|r>Wou;eBh>i~@K7<=dq;D8X!M3Sa7qDhO$O#6%Dp%PEAj1rABV&)mgXe+X8^wqCKu1T|NUn|XkQf){<O$TC-(8e$;sH%K#Avq+Gl<50jl%m-<DjWz$sOTvcb*a@4|ARaECVtM9`q+m-}0LVuk0yIE!)SN0ir(G#55+Y@ccY8BJmq83HAS$UPO4$yuV4$atFO+p8Aj;NVLQZF<F0<WmL~LXV4T_=UjMp@pOu04POpbP!X7&zFJYMmzqrLyHOy_a?Dy`!n1r~)2BRtUan7%+;Kjc4${n{2WBV5*XMor%0fwd>w;V~Wa?0o6(>T=;;fcks*$xo7b*%-0=fcUe3xVj75EN;^acp-iNnpZ$8(MUppQUe4G*cjFRftc{<4v9ZNy5@vz)>Uelg0##67g6z9S9%K-MtBcHy$`T$5JTv`2=Ct|Lmi=(QnUTHain9yjKEJHPyvKrFTGcj(~la{pby;74Kt2tn7DKg7?hi$7gpeglyog_8@e","c-rlhfewHm2nD(S|LLZsKw4{yT5a5%!>1r_h)D7cU{LC4Hst{8Y@DjXW)zd|#{qhu(KM2VHmi^qx}^6R;S-7=I9&2a<YpQ4!kyICYrUcM0H@8=^BuQ0xamjaN<gw_Cl9g!b7uo6"],"b9725_L":["c-o~>ixPt{2ut|?k9Orftetn$Q=o(dP!b^cxt3jy8JG`q;#tWI>fEu&G#Lj<&<fbmh8(&q<!B?g53nQyM#rWqMkNMylVPY((2(NTEYeig-f2QcD@E@jfxDvzdFm;{WBx_D4O#A;ew$_+Lf$lc-qhU5sE*|q8eh`S;wkAgHd&7~gunjUDdji8=G$%7>pki3X3hoUdIC!","c-muN7zM)t0005V009"],"b9725_R":["c-oCp0S<&P2y6NOqeTLvpgC_b455~Glhg%Y9z3ZSJB?8{ng>s7iw3eA)dQ>~Tl19)us6sJF#O`k;W4&}nQD*Bo+uU`g88BN)6o9}skqcLL#nUyM`zg*#DO=O7>&(D8J2)?&EwNKT(x0?q;`ImMF?o?!MuG#&9Uu?2#yn(2AAe4$}vKp3)!>*z5","c-muN7zG0f00Dpi0R"],"b9725_I":["c-n<g(H1}<1e^Z<qwmcca*oqOGKM8HnBhNeK+8+e0}EIioLjKto_-QIi&JInQbP`lciv5P@AxQWQo>pyHai&)XJ_XUD=9aNN+<VXd~&s2Jv-4P{I$ac^pA^`g4$!3eP*rFGh6Z^m^uarAG;m_bN","c-muN00TzK0IC^Gj7(?<43Pm;j0C_4#*EZ(C=otJsAB*CzWV_~"],"b9722_L":["c-pN}fenB#2rK-5w1z>)2<nU`ij1}(FcCoPHERw$hKM;MKpv1Z03neGm^hIOe{iP^Ouce)@RDSuSSvMhBZ-g>=ltkE^)x!e6F0slw<?WY`OEPE?&Z5;kz7CFUH-`Z;?G>=3ALTc(t%!$;6syL;jOX$zn5)!vlh+}Zt8e>Pbn=6<8uH}b^>J","c-muN7zM)}0005x009"],"b9722_R":["c-nnZixR*v1jGM-^r~K=Zo3Xelhl<NJ|a5*@z+8qT2iCSeQcR$Cbx2ohGG~?8@X9aHxL?Zk}8edgx-WSbw%ymM&_ynNPx@t#kb#$d|aV~Ba_O|Gt{&BnRP>ISOMgv|AWvAx(FKrxFihda#$Rac)xW%9Z-ovxXq*vRKt^mK@zSHQU3vt","c-muN7zH#000CbB0R"],"b9722_I":["c-oax3l7B~2y1u$LvQjeYVz_Dr?x<00!e_r!H$G}HXMeuuiIn}hf-;e#0aj`vkn6f@U1*{C=N@>HtJnz3BH$F#a52edrYP%Qx5G=wYA8?YN~>Nc!b%F=)lZ&gc%>+j2{+Aagbd15;*>_Q%1me$i0u_LG$Z2{nMp8f6&=1eSfcqQWHYeK@8TIwEM_n4*%G7?7{s3l6nD%X95)","c-oziiw*!F1Vx4a|K{9Ytj$(Vxn?Rs1X`7FoA)XsA~2|`Z4+a9)fjs;Vu)nelN@Z<n2uLLB%%J9yHoz??i@}A_C9h7bgi)i6#"],"b9720_L":["c-pN}2@ZfD4BPtuN9zutFo-4^qjYOmtDq{Pe*4pbv|d!Url!$UOv)_MFI!>213VS_KGCsA@g6A;5>~gwd3B2Cmbiuy?R$aCU@$<8fnedL@_|-;Z$Q+>XQAi?)qfITn-%-CCV_nT-XDKgW*;P-j&V3?e=lw)0lo","c-muN7zG%B5sYXC00J)n0{"],"b9720_R":["c-rMw0S?0;2n7EB=&eIJK&`E5w=`S2L`Cl83RLF!Bif$&C)ozfqU(ae$MSx#P^NB==z4)kuA*>_zn@Ob9rq<y8F5R4d<2&?T&f{X0=!&<Gwwg8|M&3uR025DQEE-ZOI}08;=zHgQ`{F&+#dPbjj3SoDc9V_zSG&3-Q~u_Uue81bN<;?57Q%B9c7}jDSxkM4JPynm=g!rlGLjQO3Zi7Nrn-TU1Z8l#^7{d*BqV2Dd)O2T8TZ%caWIk7C0yXZpRtX>_%6_K<5jBMM{cvP7^kXoFsiUM$140Do}d7SqeLB6i3nOD8D<022<kLKcvFujW{fK#H@k^X``EaUZNfcSp","c-muNzyyqp42%#4h&>8M!6+EP09Xv5@<+kI003xu1Qq"],"b9720_I":["c-oy*ix!0-2xI*JN0*8?5WSDiDQPgkNdfOA5J9`!($`@*oL)mPv4m221b~8Nui_b~%rrvblJ0~BXoucsGukq$s6paJ1z`nZ;h^9I*Lg)^8zhD7TL}v1u4nF^bF$SOxyNp4?3G<(dx#$Ec6XSBHD1ClbyZ?wb?cd-fpsgovGu2(Bi&9ZrRb4<3K!j2wR{ANt+G#P4@hqAFQmDQr|&eEx(A%xJmQCv12pAWAs&3;8K)lwZrlH)&$sgZNk2u<Pb+@e)AL>ra3BMs","c-pm+Ne+N82t`o_?|)<aDWtWcapM!2#fT-^ZtO{&o$vyI=bnUdK|(bIlB&>Gd_p-n1`0+w%&N_(xM{Og;dvz8razp8rKxib4Vh>&Q;4S<$6=O_;6|J|STNNQWMaI?i~WN_^EbqID7g^kR~!H0X*l*<9EkmA)>BDz0s$llK>"],"b9719_L":["c-o~<TMob=2*ck0(3`w0Xy(VVFoCvE9YbVj=wB0wo>lX7PQX+YrWZcXTQ-0NtTH|;+Uhz#o$jPnWUZlJyA(~MAP{c`qa#$U?(hvq@qf4i4%*q9Dcl(pQl2=Nq&R-smhz(eJEiAka^Jw~KMh=9k`tEj0~_}NoB","c-muN7*2qZfsqkRpaGB=C1!$*V8Aq%2mk;S0{~J"],"b9719_R":["c-rMviw?se2n7HCqZd&gchz?5l5NSFCd%<Dhf-C1MEYxsZ6?%Q(Q@ybW}pF680fG%il?SUxCnKf=^ghkr&mP+I$hmpE(AN9L7-b69YHqn<7B1smBcsQHtafA#FSg#Y9rr^GZpvu{|@*Mm7huqzC1H_JhG!=6B34{gE2{EXe1z>u;EccqBkmAot9%N<HgTWzWK&y@)3r?WL+$ks<}WA=ValX`x<c*Xi;7*8w)NSVD90!=PJrU8GxanQx8qoB~|fdqzIUd?R@~P>jcR","c-muNKn08-03k=gC>RjHFbXII09Zu=ga"],"b9719_I":["c-pO02@=B~2xR&HqgzF}HIr$bWE5DCOMvep5V?)!zt2L_#3?D#0~U%lmi+migjd>`XCfZd+Q+usnY$2jOfa#L7+L-x-fJ;57ZeHPgdn;)9OUV(8Dbv*O|UXT;8>g}IItr;f>Y!!SaEE*6|9z9k{FK&2^~B5#V)?GX_Io<l6a3fImJ!ZG}#vsT!G@T*9k@QC1{L*L(16+4|+Za7p0u;R|;?KbJI86rNnpOdIB0!#MeoX8TP<-=Xmd2_rUjcDo%NFMSPO0ve~T@=;!%kV^&5d^lJySpE7@%bX=y|u?F4zMhypH^TtcT$NB(lX9Q#","c-ozl2@b>{2t@}iAMStRK?rWO$#kAo$!AHbNaU0SqLb?K$2dA`a>Z!hTP&}$*N%eBZNgT7VUx{p*g&_@ZA^BW9?QPHXA~1aMB3)4sHzE?h)Tp@XgZmxOy~hwA|z8*^&fDM{BMRgk4^lzr&E|N?N0ZxU)U81nHZ&(efT}cGap+dN8Or**0v2t{h9LA&{m{mq3wZCK8Y_IwGSW"],"b9718_L":["c-rk&0S?0;2o(PR=&gcsFxrxJ$!69jRZ%$Zz$PVXjr!ZizG!1ltZi1GaSX;h5laIVQMUvFLokE*V?;=f=*_t9ISm$r89`zUGjfFEIA>Yt6wUt3J$??`lDnf?GNHMTn({N7F|k3g2+*vr$jt~Ii(w>UOBT|(`cuehLwlMN8mdl16CJ9ex~@8a??qA{fJpOm%77gM*DoK)6{<j@S^`(mYRGxbOi6*jhmuyWLiEc*VogdN_BS)@-^KfSE&R*r|6KkG?JuTTrJZlcxj)bQ^IZ5o|6()4A7g~ijvuYa2q6","c-rk!(F(vI2+aQfqh~GaY!QtVdgutX)H{(vI2Qzl+Dox3?WvLqYB0yntRS(d=7GqdbaJG?Nhs2pFAp$CnENFbtsir}OqG3F-8EjAVfZy7x#^(y&@o(t8u#SCH`;0Q=4<Zx`2GOp_z39"],"b9718_R":["c-q}o2@b<B2s8Zu(OsJhOs+|hI&G@d1_%Miz(o8HxS!|sd`MYpQfaaH2&zb%+<tb{XhQbrmkafY?Ju6cb$l1qjkwa{#`;Vey6uZhd!)$7|2p<S3VU)`X7;;u^6BK59T%MFRPLs-PgG;-CN+UmyzTUy6@S0n;xC>GmRq2yjRRbvqnHFrAnB~jSTE!uR!%s_(IBvJs}tidS~+s@3|SsBO|unt^4bXuH<67wXhuuhJM_Z}otNV%<+Rg=-cl)XEFvH|IkPgt2tZZT*8sJyI6_#ASMD&l56-MY!*}EUSQXU(5x;gw3nWC=LY8nLIdY?@VlsZ73lC5RY5","c-muNKnIKrjH6%_jDo=lfcbM2P#*vQY)1p2"],"b9718_I":["c-qBS2XX^32n7EB=-8)5S&+`YB+g_`mAW7y=Jq2Ze*Mway#9OdYLfrxanjA!SX<d`GfO?IHZMf-?)R^}7fahQJ3`k?U-BNBP0q%J`_L4|jWpt#b?^GVpJpv&Z??%w8Z7*c^@I52Jmr}_84e|DV(kspoXSB1b7TZYC0KR15sY_JAvf^QFHWwmM6)zNO7ypAY1zn&4NibcBT}r7(>bw@9HXP6lK{7KNQ^>L%SdWKrZA`t3h#@0qtaZIH#`P{vkF58zmjpGq^RNqSGF6V%?mqLm57_+xh+0x88YneH~$Xvo7*c3p7`m+OT8;P0RK<#08E^2MjqH@#t~&O;eV^;w*+AFe+GHU5toU*KPoWIlpH?MaPEEpFDe7yr&5Tp)Ua9h%!F3&{9G;c0!Phq@k2ogbhPItJnD=;;k0b#OPrqV%bA8t$Wg#(e&#B67L!gFd@D(AaK-S}955_DwERvq7YBPb829Bh%-pgR>?ccbom<OQp)s$3q!WZtQjqlPyl?2@Y>b$CWmQdlc)2mA7L-L!YOKR`r{tcdCuOAOL^m*3#nzood-N&nr8R~-tJ!CAgT7r|yO~d?#|r_`z$fX)1=Q^L)iw2p%)gX<#ifoq0&gJhi*)!iB~~WTb^m&-v2Qr9-w*g&46O","c-pmAi*~~x2yNHK2b%o<=Z=>Md2H!9+l{eGKrWbIpHIfu1?1@iai#VWyyc?yA6WRJj{4<BFX{uxjd4PqIg?3R5?Un&IZ8TAV|0RyE!#v9=Ovdi<a8HA6;Y)@ksj4d1trzXy`EDm0(IhC?0B4Dxrrocz~5|vvMcpmil!hFW2gX7t47!wGy+N+K<};fPQ6GgU_7XfbD*(gi7X|`(iM#j#dt_$A%U*Z3^MG$pzYAr%>Z($#1E98#YEm32z6s1YP4x&cIIzg`|7=W4uKQ)>jW9Cd=G5cw)KFxc1Tx?(H`=}bI^dP)%v40m^SywW+Ny)#gXB5!JLB(+37Pc%~RJv*O;yS&dY#!%FZBJzfl@4SQHF?aR>MvoaPeh5%N{aaH7tiTKt0@a`_bU)k)zPPMGW<P;KdKgAkSMu)NnkChvvcVy!eINtP_1ulOWp##Yd^iL|8>AnG2hbCEX6*hn@_$}DY5-d8d!_Yv+Kp~B8L8(KA#8lOkSACsJNDE3#fPY~;JK08zL>C#6z1+Yx<EbXz*zkQbEth)(4)?f4Rd>X>>|F<~%gYn@C?s~;PGls|G8{wKllm"],"b97175_L":["c-rk)?H0ly2nF8%p=$~ggeERKt+Rg2DZ+)z@S_j`uso$L9S~U^ZEx0*X*DpKJYYN)RRC>ZJyZ*2<J~iMg_CFlHBkaoG0Q6gv;Zv+&OJTb=R;M4HuKVOcM}unL<k+|kp!M9f+%udMBUI$gXLnspwF2L0HI~2g)tcf4~0STB&qNi)VwGm?pD1f8O0!=NWn}Vk)g&rZ!!$$1g2s;a-Ip`&G<*z<~0Bm>3dpL&8j57?B|$hbLJzjPOO9NX<9D|!a#Zt7x;)Hg<}GH!7i*Sy_dAEccH?{ubRNFit9eQFmnNicg#r6l*^XNLc%|>G(Nm3eV_i>^NZGPJ(oGkbG+t`@a3p8WfL7^*dKdcCTGg(;4+7ZNLRVU+<lRM`3jjo>ig-L^rqqG!2iX2JNjMWnp@-iMY7%N0+@3v>0gWYq@RNT-5Hs*x{R$e_8CX7LOl3&VDQvmTMv454ax","c-muN7-WDEgcup23?PdUw@OA3!VQSEkdcOf2@2p01YiU~Ml3RfO+zvQYzo}GQ7{VV4;Udy7Di*FS_1O4$#=v%Y7~ruQ7{TdKq(C&ut+iCX=Pw<S`bl~gWFdC#}E;8"],"b97175_R":["c-qBO2@=B~2weRCqnjuqhs2uBRL3!L!v-Pp3jnp<Kg5(i%XOBfP{yShIPzW#ot29p&A+iPO1P8POS6-B{4cx`)ka{T_e^KMbLyh?+OieozEy7Vs$559M9Z`<j=qDP&Xdv>ak*G7R36ib*K9dFdY&d)r#jgPx!?Rg!N%<Kz9IvOqNUN9Fd9DUL!u!K<tons7KE%SGwz3u$pKoG@`w`%kl+W2D^eR)ivprEpbcWxI^?E7hX+(u1qw!Ee*j4t1aS","c-muNzycUY!6=|IU>F7D0|1=o0#y"],"b97175_I":["c-p;LiME6w2nGNDqi4!gR>h^>nbS)VK|s19A_4*+-VZ2^>v?xnVk6a|?MX)d{}RCeSN_T7h&;*O<mNZ7H6<G)y3VG+w+m40)`;c?$j-<Qx<XKH!R$0Vq}6zeOR4*DzhZ9O;!_!Q^`$Z@vlqTP;(1G&tMZf?ZmEfDBAQJtWOKTMr9g;?FcgJFHvC#%$buNNp>{oLKR#0Bq>PUR6QL=g*<gxJ16E}+&>60E)NZkzNf;4{EG+9FGmvY{CnwD4?jf^0CS)e56LX_Uf04lO%sa5W3K$kkd`ViBrud9(D%p(4<i<qhA5H@u#k_!I&EY;EwhK?$p$Eu2{JZS<jshyUoETUY7u-<qEbX{sc{V!gUY&+$&I%Zysb<U}mzi8k1Uy!fXmWG(2}jZo=#G}wSNwpQc53XH{76{GJ}NG*ivtZ0tfe<MD-1~IjmbR6^U*ZYOEVDBC2xK-nJ!;tbi;Z}vLq~ufRmvohxT6g*A%<4i$0RPwQzE#m^+!g6mHC(of&#y!vKz-`9l~;cLsKe2%r!*2mb`evom9d6m?yNsw-<l&?v$<k{XK6VQ%X%gQgE1EIz<;2GZ(=he5Ys;2EfDS3op=aWLK>0k7orPmZx$Uy65&MowDLr5G2%bq^M}lZuB2$5N&!QLG9@Ad5q)HiV*N%u23i9kt2rl--(YmdA-<LYM|d)sWSCWTb#Mm2;-}O+}VK#V$MIMn#t!kVgoEDY~?e*2RWf#cY=Z^=^iSt70)PM&y{%7P~^~rLTjmx!p@9wC5K;vi#Z!KWDQO7y","c-qZZ>z1P+3~oEK9Z+s!-~U-RSAvSRbN0`EJxT~k2nj-ZyWQ@H#};3RZ^NJc?_+$Q;!^E-`2B81TEJjII4%}X@T0#2oP&qo&U*)hpXdi2U`+rI&y1}{iJ55Ra0{$ya()I7TUs3O+#HA4X3y)#6#JR}b!^L@(KUW_n4R{@Ldtmz3jt!|=;b(O42$t0+ZOv4Xtc&*2J^IJ?1njn0KFJv2r1?SEwVT+)07D*rj!*arvSn+#SrraP$@<fPbe!B!8_nwK+UJBC5sx(nv%|5b~DgW;x?nzNb4Zr<oHN8j5Jv>ONRhTk)fW(uFr<Ia%WI^B&}!mKG8HHhWA=gB%9|aI+PI8Gwt3vrdwDN(-=C9p#*Sbog)+}NRYJxAf06?%TnPDJfypn7tC(S6|k=GEPz@U=pdw7U(!~Rt3;tWlqLf}BL|0RG5|W6lWeJIyD8DEq|!D8?~K=LeIZtzwE=16s!t=CBi3`&el_Yn56C1{WEgwHWB10`yF)tX(i=DT9<$eVyc~n&hqi$v7PDWL7W>rp6bAsM3XSjkw)>1)FIVuoT-{~B#tEpFpjrnjh7_%D@^CSkg!N<47qwi3Etk@Nw9?SGvFMkXmm=qDYNsQ7Edvh^L0AX=(jErC)FV!OI|p)NsoMFlbYAA}P>!3995+E*IU@7^_zs(sbXE#)AiVJ9HX=-V|Ie*Jpqto_VOMbv;(KQz1I=j?qgIMAO+JV-;z;LbXue9d0&Tk<K#b37k`h5GG<a##cC;PzVOE<a+ODWJZ|{{l*O(SRt8+Sw!vbgnzv*l$A`6+OgNhd&fQkmHMJ$niv>u{5=((#{t?sruxD`iS9U;M1oa0)_IjNes+&WNNQwh=9{}WGnKQ&5?E5*6KIeyRge>5nzkH=kL{|9y<H(^2l-(e{HH3F*KH~0&EJfFb"],"b97172_L":["c-rk(?GD2r2t?oip*IBz2)1@{DarPuAHZ=OT1i?8K<QV%_ZMIvTJ1>~4lBbT$sj&*A%RY?6);2P`0~V!bgVXjF$jv%%#VoB639CE@}dx&dXP?a*Me~zK0B%iQ8}0vC?K7N$&T9#tQe>msp#mps+=8f%@(c_)b5k4X5LNdN-nho`iG2Vidnb1UwU2Ww;?HEvCQW(cchbEQ9Jg`+bAFlNz%rX3UqlDjOeG~<njS`JIj}Aro<8T>@M_eT|1V=p2zdydUt>4s?3~Tu3dL7>19cRg)^!gA4QU*^xP=?)%J62|1c^iuD{Imhbcq<O9L_fOL|`~+lC1c","c-muN7;J!%5llcRTuRUYu_luRm>8KL2uPp-kR(*mC>RCA0@MV<NG-qwO^r;Wsc{sHW-=zE41o=R>jVJlD+_`"],"b97172_R":["c-qZW2@ZrX2pstTqc>foob|{?T~i}4+(n4;1Aye{hc-@S<7ENa2vKGu$5ZjZ9>BkvpR(sc@|j#NsJ>b^zuorG0K=<)ff~ooX?v|@=49S@ZxpVU&h1p2zDoYH?YC#(Z|EBs(kSl?5C6>wavW|n<&+g>(nGGB%r;>5RRvfm`Z!P#0-j^mG*>B9w26<{fK^3l;j2ztz`mnYo*MSO!;Cx87}i56R*jOcRUDVxe9Ms=>Z$@2BRd~22Lx;","c-muNzyyq=U=&arFpL6n0RWrL0#*"],"b97172_I":["c-rk6S(d{f2)zHHr;UjLSp;LIoj3VuV-RIm2#5#>fVlnakMG}Y*gyxMz9X}G-1oau!LPsf)Be{FN8sxV2qxNNV+i)G<W%c<A0m;6zL7OF!IUsLp!*`<d%QHNY|?240_yVJsV$qTU&9^rhH^C&+~!t<w$Szx>uc=hcCRa<fV4#&&}Knt%zisUU1x5BQwAS^=kOIV_C#uuO-X#$d=f<`#+F!xHo21psi7I(8}P6bc8o;WIJP~FmvX^bX0LryrTDu2ox=ebiPlZguh_)!kpS{xDq#vroQ5z9m4K$l^RehteZN~s7&6Kt8~!eRn&4JhP#hiaF=1qZzB`nT2{Z8<I;GCCeJ9sZv9H<QGSNb;3}m#7g+J{wf&3!EEok8V^TAFW!tQDz`O=6*Pj_90A%ta&?lMf?%Txmzsifa9B#rCrnRYeBoW<Hw7mvA4`EYER)@UXtu+ID7O59bowH8S+mFMWNS)(>ACl{A)GZ6f+nSO<r<TG0wrk9Hn4}bYbaru%&UTy4z8edNrWu4P!>sJ`Y{n>;p4p}%E<te#^1_mWz4CZ)b#jo+2I}}6fd2`#cs+N}}{+awfNuE=p`>>Bf%G*jvi<WzgeX-1W<F}n%|K;d@Zk_*|{YU)|`+r9O<*|UJ+lzAJ+;z<^ye^AQcAa@p@;&F=UcOnMW2zkkWg;W9J~p4{|7~|L|AUic*GcXIADTe_met>vA#{CBY1RC&Z+<AQEhE>OdICK`=EYC17Kf^)eNV*r8&kOc3|75$Rh?FgC5nSx3yFz<==Yw)a#q222{+V8F~`XZ5vT2wMhg?SsunRmE%fdl#eCd~sLnBu&Jdw0TOu%uahDspt}ZZ-&f3VNsE){0fObv+?>Gb&p3e@$+DN6eJGKT-VpFsu(9gYf57apLm|%UeN}F{X5HB~eUTvZc;!|@$_Y{vvhPTuK>k>U~Im~AI3x(_j);J+{45^M=@(0brWuI-2jKjWS-dn7-*E)^1`l8?v0Pq76;vc&","c-qZa*@Bxo44rm1l7Lyl4*CDzthL#afgx${!#zpBHnNc9<AC(`_V&x;x5c~12jUa)_4z4{gU{3WRQS+{!!K$fMPRaVfK;ON_tVJW<8irUm+QrUul{(u-mrZ`z}Su9TcNF5|3~C}%ISC7wmy-cR{$Lm5F$W!$p{$3y#<nGU^zcSBJ0)p`{ji{_>OahE1k=WvUDW?`zUbBp<h)v>bPA2P_RN-SKw3!(~H~{RRD|E{#)x&g2O3J-2sPd2Fk+JrmmZYhv--uJwY$suWS@VS>0?vTJa{e7)xz!?9sfV@n|Fgnn(JAX|)2IQ0)T!tF`|0dWc6E5m&1uiCws)?Y1ZiISW+t5Juib4MCr}l{E<aPI-jEsq46Ib!l0Ejpp7ocLI_Jy6yemc5Mq|{?GyXu7e?HqAX6ba_QZ0*@AE_Jm`nM?+1iGfnpdL#$gyeVAvm~X`JT89|02#j|0PZs2%KT!LF9n^q{rJD}C25%eu_VyaJ#-c`VC3(FhIl!2o3a#Dy<I7Y&){=5U;5ugZ%|vs}TMkErDFfZyY>{)~l%3F{+H)L757fW_b`H5M?>dp=Eak0q7%w$C$98zM%v5VS~PwKgH}iv$=MgGCrXo&b;x9n;8nTVzjz1R<uhOhu$cPpkuw8E6P!!etNaLz<Fk%XpkXB5jvT_n$*5zdi*f7_Q8+CE)%NlN_91wCz>r)@R-L(N<#Oa^yZ><`c3N_(Tlz{GFDCxJCRjq)Z8i;&T*7b(5ZM<<ou|FlNV#c&uv@H}O(J!tp?d!Dk+sXEIhcD+}?pNd!bl&J)FJoV1J7H`@}UFs4wkh&y)B0;5DK?&i%N9|qZ$1OBgfJ&x>24L$xXcf3jEZ-D!}%jK~^`bc}whkZnMhE_tbb$k;D{*93s>S<&D&~}H1UWJ0p(^q<hPHY!9jywsoxPR=jiKP7ZwW&}z%k}nWoJaUX|Hejp{S42_wftOBO?r+zF)0YE=Z*kvZvPExIokNpdl`4*Uwb!pA0d^0b$+K7%<j~LXa|dy$|Kk5fo_Sb0(7AG{?7r>{qvdlCL-H!z&$H(n(_}M??tqQ`)yQG@4}l@*w|f+g;LZ@WK1-Po=62{<q3u5r5@kG;q{8sC?!Gf=OMwOB#Y8A?a<EML&_j(so`fv%|Roo^hp{fo1C|mbxgA;eS*O%BvdMmayBc<0d$mdfRs8o=ieY?{~@=}tiYANP&nZNLQ<80{2nU+H@JC7$j}Tpa&`_Wp5%};1TviY#Z26pOgtw4SRWweB~LCwnr+1Esy1gy|E03v*bpvI6p~g;GOTCS_L8+K*i}?oT~M=4t#?fe>S$@bUu-G3xYa>-O~)cFkOxGGnCauiLgWHnXnBf+K(cT`qcE7`isv`WEeo!xAyq=nNmZSWagnMN5tR#6S0X9!@;l=K6&D}h1yX?g;zAXc46}^BSPoRbl;376{MA{j$Y?`ROW~WX{|^!TBmIZ?rrMr0g`%VJMIT$G{n!Q7YJV}L<g6A$i@vMc?w(AXsg)A`0AVDP#{"],"b97170_L":["c-rk(OBTZ*2n6qc=)Ul&3^7r=F?n^-L}6xtVraum#PX4=EXZxTJMM;Ych~^ZHl}AL6^I0kpp3vdhp+mMy8{u2jQs{k^)m=?M;%NkM3kIfcXc%sGL6phpf9zs3wg$38Um+pt5sytb*Z3|ZMYS;yJSHfh7c<E7B~{TBk()j!b`42wgK57HQkGAi1d^nU_+5h)3u(j@A}e){cri!e$q1<MU!cL7Y5^u9s4IdcHdbLr#XVNYwEO2=+4UO@XGUy_B7ek<Sq3F*F;!~i<gv|a-O94f71O>Ke+r(82sTOz~pzFWAOos?g?@","c-muN7<_;ch`<2M#HIip5Nj~`fC(KiG9d{9IZUHq6wn7SQW=bf=qMNk*s~h6U}t1P<P>;ek0mQX>KOnPhzv0"],"b97170_R":["c-o~@2@b>{2pstTqj!~Z2&|@VV^WUc8f=O31NhOG%4QSmaPU`R!Lh=Vp4}&Zac}W_EEh8j!I53i7zixbzY14BG%p~$;ekzy=$AtppwFU9j60=?jw_z(j>f4uJ@2N!9O#<-%*ES#r&nBfGV&s2)Die73)&gisBRn7Bws;Y7qPwag>GA{*8v$?P*9W)@&nlPA7tm}m?({>fjx7uy5?QW((?N%P89RP*o-c{Maq#04O4+ike?5d;sZA","c-muNzy=s;2ABx&i7|qSY^{SEFpL5+0RZY*0ek"],"b97170_I":["c-rk<iMHb)2vz_8qi0^47z6~grcK*B=S*G`cXn|h=bUm%Id6~s=ihUCtw~2hlbPfuSw)(aTt7X&S{04e%hS&>s9mU?pt;)N(f^|RUVoJCoNpzivh{C!{(qD`rEE!mFI$%V<@i&x*Kdzc`SCHIS+{>Ou@*OyCW`GnKYrJ)@!ng>*~{RSf3kR|0s`x-0^5e>fz*oDM1HbT#lt>p!X0p@a+Y0IEqZK{frM}~beYc(0Yvhs@}}jj()6u@w`Hk{#C=p0GbaABUi(qq!F^^)zv2;!;@Dr?@<{PFH=oDGUoL|H=O|8Gl6DqSPCyg%<+(0)LP96p@veYb1^QiBD0;C&uL{JhVk@Y;#1yu!A<7dvyd&%jL1IWHeW(;6g<B2Yv0wr^tt3U2p5LV!&5U6PJ_r}z5#E;3Q?qFHX#<$KLB3nJysrJ8tSvKI&eRe_A%q32VkzaAt<)GuVS+4CnjKT}=S!eRA%JsBll7{_Z-oV|+ATS2WL}|f^Qkfl*IQA`*)ULUU``eVWja$XHQfdb{_^V<KZYN-;)~~z(B`wAy6;-|1;lFD{ezQwIiI|vz$_Uk{^{WZ{TMy~0QLv^f0_Mf-2)LDbswVRmG(XA3;pTCAQX#v-pYWq!I}3$%=Fhd2d1Z^5CIF_0Fe5S`kx{7<sONESbN2iXY1sMxR#wA6vjxv2$LHZ+%@xShBxfn0D>{S0s7(H0RF-LK>yF7|3e_qUxou2EFpu)7SH~+?Imt0Yg2o0j*~;X%9l|-pQptqg2owx05GO^#CzLSVGcnb!W_E30|f+dTLAzO01*K6!vX;Q!Tvx$93mh9@ITNG^$+}m{qH&ciSw&V+G&mz3*TqYN162Vv*Z|Y8M|ghoLL5kf<xam{{E?Q!ILL9ylzme6OzrE!|d#QJJjP(44+*W5h^!I^-*AlX!DEZ#!aQhpv<@}>>bEcsE@&%E$ABj(6gG%i$(6ZL0YWjLoSZUMPkebY*-8YUnd)()#3C2{^9fh`Y*a+GJ3|-@x^$1_spB7ihlt1+H*-Cb?Zu=JC*F*yz;TE>0B}Qic3(9<9n;m2j(=5|IpRT{JeSOx*l)eDwbDaY5@J1X#oGLPlk(67aVL5i*a9!O687Z4|(BG0YT>u80B5<kKZ0mnw!;jqM`u@YKWHGCalZB(=fnB+E*4G9XEF;YZQ*>CWV=cuNfzYLVn~5!`fcz#LQ{K!l*a%D;M*|?yT+|mdr+gkdYbW%9}gO<*O9Ycr>qw<`C=7U4n|dS-V_M8qOKYHlW0%Ua(OI#6aAqq2i1<7epEGH-jx>0L^$S&hEIJ=y20>u{Q=GP4>PyOq+~QO$6AwgpuJrvSQ@Y$W)2Mt;!;1RU5pHd^yrvrB*?c_~Iu~OXDEml=f6{)5eie+}iiljn5Yg?^hHfqJdl&Zkn%CqXGT9$@@M*)sGCh5=s&VEeKBP)4`W0`8DwhY0Sbt^t%|6B?Ph*B+96a?U-1dDg6USlufz","c-q}tiF)HG4BqK<rb(NlNgW#>v2*nOpK%eAKwPn%bawjf-^Sq-0we*B_~)M=fG5DuC&Ev_GvJrT?;H4qcy_>q-y`_tDneUNvSpy5i@c0sVX#~-maog#SN(Z=eS6b^HvmLdZ>!Y`A}bSuFa;p&g7e`>e*uur%JPa07_8ST8(42PHo95suucH1)>sZ>YkIENGI^a&Un3DtHH1wXxASHL%q9%5fgW@{^ad|4-kkF6(ex~rW^Pt6A?wv<s~I-E+#)s`{dj+e4?GcugYCwIHt!Z&7u<<d09WNgoVe2kce|Y}zO(StJ>mkp0Q<fE*T6_jC#1g*@bRJl0T@F<K-4vWfE0Ls2o(0=k_Z_7C=Q20f8goTZDl9`DFt)lxRQW$cpl2bp)BEvG|Q^gfQN~dqLo6nUfA?XqBMYtnutx2d0Ya)L~I<0`+fTOD3W8s>2ZuZhylwQGY75P@WF@Rr*N^N5akSiGOut`#7q<^K8v6W3G7K`_C=7&!o+ez(kT=7EUZF2{g{(qBe$`hv5vByZ3Q-{$g^O~nTW30cHIP;i!Fso<99o>Af*1>w|Aj}Fi<-f8`3z_FOg5`yobp;;JlFFq5PX5%~oMm%m_TFMO7(PDHdm?QP--5FQuBcZo95)ySk}$sBIMk%IMq%N<k*H1(Jx`rGv`Qsuj}G07+Glraxxx9lKhojoKO(iF1(018XknnQ5Zp?t$Q${*YdBmya6VvFna0=-%i&k<b&4J%tDTuVI2iKVTuq^~*yIKzD4hG5EAyV`8##3KDq^yWBoxaTrBENDd>M^#2K-6eVDI0`&l4d)#vzjbk5|e~kZHi&YCUr_r`L*wHX{ay&a6Wj%iI#bU^!39{PZOn{Vv2#3RLyCG*rwh+uz+)pPc{UF66QC86JQbK7yo@91e24aSfNrq1r!zqP~+zg@I<dK)N?|{=puwDfHnq2=D-N!p2`-42qC(>v2Txz>3ov|x(Tb+oU!Z05>{>JDI-yCE8dla=<!WAv)XiH%^COhdb_5d=eJuPKmL9La|ST1L)ycG{kb|VZq?j(*(u45bCVuFU*eN@D+UG$}42j+1>(7+u@!#k3Sx}p~ky9i_rC|UpG2&RaxT+?$F|HjBgIo%Cz#yOtO`8blMAxOVhwG(|i-WtiV83@5L<wn$rve=wucZuP)j7nLZAjxhW!QN}7^S6KxpigXAg7o7A;p%hw-EE<pfzub@d_J9Bn1R8u^8WHYz8rhY>8#~`$nZWD(~4d$`u_sYvk9aN391i{-=qA0&6X|Rz72P8d%oLtb2yF3TW0=Fx%rdQKXwe9&i@_yqj5>#dc9oZ)bk}>mVv>~&+Di8rd0hMk_@Y`+Bg;Ro6M<MTwd~(>VQ*EiBAn=7&$l5tKW^Q>rM<?!vv7lXH<9+scT%wkhG+8BtAcxi!5R8Wu|$YjKm~euGh;bL~)K^CRF2jnQp~U-^T48PWCLi3BAr9pL6R-DxR?d9_(NQLOr<yQ1mi)HApRlUVQqA`J8*#kXR({K9>&Z_gnl@XDX#f&b@Os;&bSJv-52~X?%uR?+>$wlPQOTn}?4XhbKI!+&cFC9rS-4I4;R^%MAW=@iC0ON1L(<J%#Vx{)B#H<agQ&y`<{=N&WAwiFE2cVt?Wn311*u$3O+6v+aK^?4jnz^6TrvU($a&PLJ@?2eE!eo&E+T_dcTQ+%`D5MU`3J_VSwAuAi^L2JzzWT~3Lekvmz%$C`6kKC`hpSvo|KPIg0hlH!feDf1H<^WoL&BW)Z;wDRb*2gjabQXsg=A^17Vy)z93%8}srcENmh;c)Pg-X4VA(RkvXVu+1R!U%GACmXXFzgI-c7N|lmUSisj<~N(Z0`&1u)9}@%^n+e5wi;b)zFMyurL~RzgRiEkZTZgSHSjjxJk2iwA>hrq3R2*=fq-&YGo;M4=s{%3BLH#Bo<`y}`pPqB)%r|YfBV%a|3<-Ya@~8~mY{oTp0yd~)}k>((a7QLQ}1OvH=kUe(psNh)9~P8tf||k38t(zzj`!vJaIJcah8~B`W2|IYb8M58UUWWFuU?myJ}%pML+MviN*y5{g&)^nSk*y2~tYm&ncoCR7lcChm`|6u8{Z1UAVX2{}#Sy&Uo>7zJ!QW6^j75@Yymvsb9{%6TL%OX6TDla(YteNL2}EDbg|FJ*D-Dbi%1eq+zat)p1oPKxOPBFb$!tZwQdqG)<Et=~;N?8c@NH#>(rMQeLMcCIXt0j?95)Rh7cgvZRrM!F2<t{24lwVI`FW)>fI^xe)Ug+B-Xo#JCdk&Bm}X3rS-k?7o+d6Xzx`EDvSz<HyG^I{70&p7QZAc>LP_G|d#wn>rp3S%7yWGuW8}T3|=>ReeKz0@I*;of}73eqQZZjH9?SQc5bJG+c?5KJcEN&Jne!{LO;D@u;d`hfziwii%c>Dh-`gSx;$p3%Bmi&0PZHEM(F&Ck;Cr2Q_uHxc4d?AsPkfl*;wAA~$i}#h`jg4z@60JS>ItStq~k13AnKM|SYs<%Vocd~p53)-QZ=Ok!_+#H~y7`|h2o@7-;M?aug0!`%qHDDh4n)mwLiWG!KDfXLe)H^HS|-|#jL-I%fD;IavLe4A$J#>v|ADtBJz7~Wu6-}T%&dZXVuT$d1+GlUmAQ$de!=hN<A&Dc2t`!HuGJjzp-LMC80f<IlKZ<@%fEJ1u0oa1~<NXElqme*(Yal`hW!d?&)vuVa(-2F+63_ADgTH^Ksi<G>wKoU;^f~hEHLJ8<=MQT9eyNd2b`M0^I0WPVbme@;Gq*-vO>IJV<J<}aIcO%c-wt@>*=8DyFvAh$|7=LbILHE2gQ;U~zEM6>c7SN;R6iyf7DU-}iGSk@wvh(6I!xzw=Q!p0{e=zI~$Dd+YWnsRNn9Y8Y<PiS?+QP7;"]}""")
_SCHEDULE = json.loads(r"""[["tm2", "0.9800", "63/64", 220, 0.04, "b9800"], ["tm2", "0.9760", "0.9800", 320, 0.04, "b9760"], ["tm2", "0.9740", "0.9760", 500, 0.04, "b9740"], ["tm2", "0.9730", "0.9740", 750, 0.005, "b9730"], ["hybrid", "0.9725", "0.9730", 2.545, 2.5456, 600, 0.04, 1100, 0.001, "b9725"], ["hybrid", "0.9722", "0.9725", 2.545, 2.5456, 600, 0.04, 1500, 0.0005, "b9722"], ["hybrid", "0.9720", "0.9722", 2.54516, 2.5453, 600, 0.04, 2400, 0.0005, "b9720"], ["hybrid", "0.9719", "0.9720", 2.54516, 2.54528, 600, 0.04, 3000, 0.0003, "b9719"], ["hybrid", "0.9718", "0.9719", 2.54516, 2.54526, 900, 0.04, 4200, 0.00025, "b9718"], ["hybrid", "0.97175", "0.9718", 2.545175, 2.545235, 1500, 0.04, 6000, 0.0002, "b97175"], ["hybrid", "0.97172", "0.97175", 2.54517, 2.54523, 1500, 0.04, 8500, 0.0002, "b97172"], ["hybrid", "0.9717", "0.97172", 2.545168, 2.545225, 1500, 0.04, 10500, 0.00018, "b97170"]]""")


def _verify_tree_batched(engine, tree_pair, pt_lo, pt_hi, k_lo, k_hi, k_ref, max_n, ratio, bs=2048, max_leaves=200000):
    """Zero-trust verification of a preorder ternary split tree ('0'=leaf, '1'=split p, '2'=split K).

    Every split uses exact binary midpoints from the root box (verifying a < mid < b).
    Quantized 256-step bucket hints only order batches; any unkilled or malformed leaf
    falls back to exact adaptive BFS subdivision up to max_n.
    """
    ops = zlib.decompress(base64.b85decode(tree_pair[0]))
    h8 = np.frombuffer(zlib.decompress(base64.b85decode(tree_pair[1])), dtype=np.uint8)
    stack = [(pt_lo, pt_hi, k_lo, k_hi)]
    leaves = []
    li = 0
    for op in ops:
        if not stack:
            break
        pl, ph, kl, kh = stack.pop()
        if op == 1:
            mid = 0.5 * (pl + ph)
            if not (pl < mid < ph):
                return False, len(leaves), 0
            stack.append((mid, ph, kl, kh))
            stack.append((pl, mid, kl, kh))
        elif op == 2:
            mid = 0.5 * (kl + kh)
            if not (kl < mid < kh):
                return False, len(leaves), 0
            stack.append((pl, ph, mid, kh))
            stack.append((pl, ph, kl, mid))
        elif op == 0:
            hb = int(h8[li]) if li < h8.size else 255
            li += 1
            leaves.append((hb, (pl, ph, kl, kh)))
            if len(leaves) > max_leaves:
                return False, len(leaves), 0
        else:
            stack.append((pl, ph, kl, kh))
            break

    # Verify all tree leaves sorted by bucket hint (zero trust in hint)
    leaves.sort(key=lambda x: x[0])
    q_fail = deque(stack)
    ok_leaves = 0
    mx = 0
    for i in range(0, len(leaves), bs):
        sub = leaves[i:i + bs]
        mn_hint = min(max_n, (max(x[0] for x in sub) + 1) * 256 + 64)
        st, kn = engine([x[1] for x in sub], k_ref, mn_hint)
        retry = []
        for (_, box), s, n in zip(sub, st, kn):
            if s == 1:
                ok_leaves += 1
                if n > mx:
                    mx = int(n)
            elif mn_hint < max_n:
                retry.append(box)
            else:
                q_fail.append(box)
        if retry:
            st2, kn2 = engine(retry, k_ref, max_n)
            for box, s, n in zip(retry, st2, kn2):
                if s == 1:
                    ok_leaves += 1
                    if n > mx:
                        mx = int(n)
                else:
                    q_fail.append(box)

    # Zero-trust adaptive BFS fallback for any failing leaf or unconsumed remainder
    while q_fail:
        batch = []
        while q_fail and len(batch) < bs:
            batch.append(q_fail.popleft())
        st, kn = engine(batch, k_ref, max_n)
        for box, s, n in zip(batch, st, kn):
            if s == 1:
                ok_leaves += 1
                if n > mx:
                    mx = int(n)
                if ok_leaves > max_leaves:
                    return False, ok_leaves, mx
            else:
                pl, ph, kl, kh = box
                if (ph - pl) >= ratio * (kh - kl) or (kh - kl) <= 1e-13:
                    mid = 0.5 * (pl + ph)
                    if not (pl < mid < ph):
                        return False, ok_leaves, mx
                    q_fail.append((pl, mid, kl, kh))
                    q_fail.append((mid, ph, kl, kh))
                else:
                    mid = 0.5 * (kl + kh)
                    if not (kl < mid < kh):
                        return False, ok_leaves, mx
                    q_fail.append((pl, ph, kl, mid))
                    q_fail.append((pl, ph, mid, kh))
    return True, ok_leaves, mx


def _startup_checks():
    if not (math.nextafter(0.0, math.inf) > 0.0 and math.nextafter(0.0, -math.inf) < 0.0 and math.nextafter(1.0, math.inf) - 1.0 == U):
        return False
    # Exactness of Veltkamp-Dekker TwoProd (guarantees zero FMA contraction on this CPU/NumPy build)
    for a, b in (
        (1.0 + 2.0 ** -30, 1.0 + 2.0 ** -31),
        (PI_H, 3.0 / 7.0),
        (1.0 / 3.0, 1.0 / 7.0),
        (1.2345678901234567, 0.9876543210987654),
    ):
        ph, pl = dd_mul_v(np.array([a]), np.array([0.0]), np.array([b]), np.array([0.0]))
        if Fraction(float(ph[0])) + Fraction(float(pl[0])) != Fraction(a) * Fraction(b):
            return False
    # Verify sincos_v and dd_sincos_v identities at sample angles
    xs = np.array([0.0, 0.5, PI2_H, PI_H, 5.0])
    s, c, es, ec = sincos_v(xs)
    if not np.all(np.abs(s * s + c * c - 1.0) <= 4.0 * (es + ec)):
        return False
    sh, st, ch, ct, des, dec = dd_sincos_v(xs, np.zeros_like(xs))
    s2h, s2t = dd_mul_v(sh, st, sh, st)
    c2h, c2t = dd_mul_v(ch, ct, ch, ct)
    sumh, sumt = dd_add_v(s2h, s2t, c2h, c2t)
    if not np.all(np.abs((sumh - 1.0) + sumt) <= 8.0 * (des + dec + U_DD)):
        return False
    # Exactness of r_star_iv quadratic brackets
    kl = np.array([0.9716, 0.97166, 0.9718, 0.98])
    kh = np.array([0.97166, 0.9718, 0.972, 0.984375])
    rm, rr = r_star_iv(kl, kh)
    for kv, m, r in zip(kh, rm, rr):
        rl = Fraction(float(m - r))
        if rl <= 0 or rl >= 1 or rl * rl - (2 + Fraction(float(kv))) * rl + 1 < 0:
            return False
    for kv, m, r in zip(kl, rm, rr):
        rh = Fraction(float(m + r))
        if rh <= 0 or rh >= 1 or rh * rh - (2 + Fraction(float(kv))) * rh + 1 > 0:
            return False
    return True


def _prove_band(item):
    kind, k_lo_s, k_hi_s = item[0], item[1], item[2]
    f_lo, f_hi = Fraction(k_lo_s), Fraction(k_hi_s)
    k_lo, k_hi = _exact_float_iv(f_lo)[0], _exact_float_iv(f_hi)[1]
    assert Fraction(k_lo) <= f_lo and f_hi <= Fraction(k_hi)
    k_ref = 0.5 * (k_lo + k_hi)
    pad_l = math.nextafter(ALPHA_HI * math.nextafter(k_hi - k_ref, math.inf), math.inf)
    pad_r = math.nextafter(ALPHA_HI * math.nextafter(k_ref - k_lo, math.inf), math.inf)
    pt_lo, pt_hi = math.nextafter(-pad_l, -math.inf), math.nextafter(PI_HI + pad_r, math.inf)
    if kind == "tm2":
        return _verify_tree_batched(batch_tm2, _TREES[item[5]], pt_lo, pt_hi, k_lo, k_hi, k_ref, item[3], item[4])
    sl, sh, max_n_out, ratio_out, max_n_in, ratio_in, key = item[3:]
    assert pt_lo < sl < sh < pt_hi
    ok1, l1, m1 = _verify_tree_batched(batch_tm2, _TREES[key + "_L"], pt_lo, sl, k_lo, k_hi, k_ref, max_n_out, ratio_out)
    if not ok1:
        return False, l1, m1
    ok2, l2, m2 = _verify_tree_batched(batch_tm2, _TREES[key + "_R"], sh, pt_hi, k_lo, k_hi, k_ref, max_n_out, ratio_out)
    if not ok2:
        return False, l1 + l2, max(m1, m2)
    ok3, l3, m3 = _verify_tree_batched(batch_tm4, _TREES[key + "_I"], sl, sh, k_lo, k_hi, k_ref, max_n_in, ratio_in)
    return ok3, l1 + l2 + l3, max(m1, m2, m3)


def main():
    if not _startup_checks():
        print("startup check failed; emitting fallback", file=sys.stderr, flush=True)
        print(json.dumps({"interval": [FALLBACK_LO, FALLBACK_HI]}))
        return 0
    current_hi = FALLBACK_HI
    for item in _SCHEDULE:
        k_lo, k_hi = item[1], item[2]
        assert Fraction(k_hi) == Fraction(current_hi)
        ok, leaves, mx = _prove_band(item)
        print(f"band [{k_lo}, {k_hi}] ({item[0]}): ok={ok} leaves={leaves} max_n={mx}", file=sys.stderr, flush=True)
        if not ok:
            break
        current_hi = k_lo
    print(json.dumps({"interval": [FALLBACK_LO, current_hi]}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
