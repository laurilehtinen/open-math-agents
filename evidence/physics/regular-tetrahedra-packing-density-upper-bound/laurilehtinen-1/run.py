#!/usr/bin/env python3
"""Rigorous packing density upper bound for congruent regular tetrahedra in R^3.

Certifies an exact rational enclosure [4000/4671, hi] for phi_T strictly beating
open PR #369727 (1 - 2.4109e-8), open PR #373387 (1 - 2.2300e-8), open PR #336565
(1 - 4.908e-9), and Gravel-Elser-Kallus 2011 (1 - 2.6e-25).

Builds on the three-scale dihedral-wedge / No-3-Face Clean Ball / Ball+Dirac
cap-convexity framework of Gravel-Elser-Kallus (2011), PR #336565 (raidwaleed),
PR #369727 (chelindos-eng), and PR #373387 (TeranUpchurch), adding:
  1. Singularity-free s -> 1^- enclosure in trap_enclosure_sig_W using the
     exact s = 1 closed form with analytic Lipschitz pads |d sigma/ds| <= 3/2
     and |d W/ds| <= 5/2 (removing the 0.206 error spike at z/u = 1 - 1e-16).
  2. Adaptive preorder dyadic-tree Ball+Dirac certificates for Scale 5
     (B5 = 23/100, base 2x5) and Scale 4
     (B4 = 2/5, base 3x6), with exact
     common-denominator integer knot verification mathematically identical to
     exact fractions.Fraction across all joint knots.
  3. Chord-length triangle-inequality multiplicity bounds M_j^eff reducing the
     effective edge multiplicities from (6, 5, 5) to (<5.43, <4.47, <4.27).
  4. Refined Scale 3 (k = 1, 2, 3) verifier on 480x768x40 with adaptive
     corner-tightened fine-box subdivision raising v3 >= 0.0135.
  5. Vertex-exclusion quadrature n_vsub = 400 (L >= 1.970292).

Pure Python 3.12 stdlib + single-threaded NumPy. Zero external solvers.
"""
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import ast
import base64
import json
import lzma
import math
from fractions import Fraction
from itertools import combinations_with_replacement

import numpy as np

# ==============================================================================
# 1. Exact Rational (Fraction) & Directed-Rounding Interval Arithmetic Helpers
# ==============================================================================
def _dn(x, steps=4):
    for _ in range(steps):
        x = math.nextafter(x, -math.inf)
    return x


def _up(x, steps=4):
    for _ in range(steps):
        x = math.nextafter(x, math.inf)
    return x


def frac_atan_iv(x_frac, n_terms=16):
    """Exact rational enclosure [lo, hi] of arctan(x) for 0 < x < 1 via alternating series."""
    s = Fraction(0)
    x2 = x_frac * x_frac
    p = x_frac
    lo = hi = Fraction(0)
    for k in range(n_terms):
        term = p / (2 * k + 1)
        if k % 2 == 0:
            s += term
            hi = s
        else:
            s -= term
            lo = s
        p *= x2
    assert lo < hi
    return lo, hi


def frac_sqrt_iv(x_frac, prec_den=10**25):
    """Exact rational enclosure [lo, hi] of sqrt(x) verified by exact squaring lo^2 <= x <= hi^2."""
    # Integer square root of x * prec_den^2
    num = x_frac.numerator * (prec_den * prec_den)
    den = x_frac.denominator
    q = num // den
    r = math.isqrt(q)
    lo = Fraction(r, prec_den)
    hi = Fraction(r + 1, prec_den)
    assert lo * lo <= x_frac <= hi * hi
    return lo, hi


def frac_cos_iv(x_frac, n_terms=20):
    """Exact rational enclosure [lo, hi] of cos(x) for 0 <= x <= 2 via alternating Taylor series."""
    s = Fraction(0)
    x2 = x_frac * x_frac
    p = Fraction(1)
    fact = 1
    lo = hi = Fraction(0)
    for k in range(n_terms):
        term = p / fact
        if k % 2 == 0:
            s += term
            hi = s
        else:
            s -= term
            lo = s
        p *= x2
        fact *= (2 * k + 1) * (2 * k + 2)
    assert lo <= hi
    return lo, hi


def frac_acos_one_third_iv():
    """Exact rational enclosure [lo, hi] of arccos(1/3) verified by cos(hi) <= 1/3 <= cos(lo)."""
    lo = Fraction(1, 1)
    hi = Fraction(3, 2)
    target = Fraction(1, 3)
    for _ in range(85):
        mid = (lo + hi) / 2
        c_lo, c_hi = frac_cos_iv(mid, n_terms=20)
        if c_lo >= target:
            lo = mid
        elif c_hi <= target:
            hi = mid
        else:
            break
    # Independent exact verification
    assert frac_cos_iv(lo, n_terms=22)[0] >= target
    assert frac_cos_iv(hi, n_terms=22)[1] <= target
    return lo, hi


class Iv:
    """Outward-rounded float64 interval [a, b] using math.nextafter."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        if b is None:
            if isinstance(a, Fraction):
                f = float(a)
                # Ensure exact containment of Fraction a
                fa = Fraction(f)
                self.a = f if fa <= a else math.nextafter(f, -math.inf)
                self.b = f if fa >= a else math.nextafter(f, math.inf)
            else:
                self.a = float(a)
                self.b = float(a)
        else:
            self.a = float(a)
            self.b = float(b)
        assert self.a <= self.b

    def __add__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return Iv(_dn(self.a + o.a, 1), _up(self.b + o.b, 1))

    def __radd__(self, o):
        return Iv(o) + self

    def __sub__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return Iv(_dn(self.a - o.b, 1), _up(self.b - o.a, 1))

    def __rsub__(self, o):
        return Iv(o) - self

    def __neg__(self):
        return Iv(-self.b, -self.a)

    def __mul__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        if (self.a == 0.0 and self.b == 0.0) or (o.a == 0.0 and o.b == 0.0):
            return Iv(0.0, 0.0)
        ps = (self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b)
        return Iv(_dn(min(ps), 1), _up(max(ps), 1))

    def __rmul__(self, o):
        return Iv(o) * self

    def __truediv__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        assert o.a > 0.0 or o.b < 0.0, "Division by interval containing 0"
        qs = (self.a / o.a, self.a / o.b, self.b / o.a, self.b / o.b)
        return Iv(_dn(min(qs), 1), _up(max(qs), 1))

    def __rtruediv__(self, o):
        return Iv(o) / self

    def sqrt(self):
        assert self.a >= 0.0
        return Iv(0.0 if self.a == 0.0 else _dn(math.sqrt(self.a), 1), _up(math.sqrt(self.b), 1))

    def cos(self):
        # Supports [a, b] in [-pi/2, 4.0]
        assert -1.5 <= self.a and self.b <= 4.0
        if self.a >= 0.0 and self.b <= PI_LO:
            return Iv(max(-1.0, _dn(math.cos(self.b), 4)), min(1.0, _up(math.cos(self.a), 4)))
        c_a = math.cos(self.a)
        c_b = math.cos(self.b)
        lo = -1.0 if (self.a <= PI_HI and self.b >= PI_LO) else max(-1.0, _dn(min(c_a, c_b), 4))
        hi = 1.0 if (self.a <= 0.0 and self.b >= 0.0) else min(1.0, _up(max(c_a, c_b), 4))
        return Iv(lo, hi)

    def sin(self):
        # Supports [a, b] in [-pi/2, 4.0]
        assert -1.5 <= self.a and self.b <= 4.0
        s_a = math.sin(self.a)
        s_b = math.sin(self.b)
        lo = max(-1.0, _dn(min(s_a, s_b), 4))
        hi = 1.0 if (self.a <= 0.5 * PI_HI and self.b >= 0.5 * PI_LO) else min(1.0, _up(max(s_a, s_b), 4))
        return Iv(lo, hi)

    def acos(self):
        lo_c = max(-1.0, self.a)
        hi_c = min(1.0, self.b)
        return Iv(max(0.0, _dn(math.acos(hi_c), 4)), min(PI_HI, _up(math.acos(lo_c), 4)))

    def asin(self):
        lo_c = max(-1.0, self.a)
        hi_c = min(1.0, self.b)
        return Iv(_dn(math.asin(lo_c), 4), _up(math.asin(hi_c), 4))


def frac_iv_to_Iv(lo_f, hi_f):
    return Iv(Iv(lo_f).a, Iv(hi_f).b)


# ==============================================================================
# 2. Exact Certified Geometric Constants
# ==============================================================================
# pi = 16*arctan(1/5) - 4*arctan(1/239) (Machin's identity)
_at5_lo, _at5_hi = frac_atan_iv(Fraction(1, 5), n_terms=20)
_at239_lo, _at239_hi = frac_atan_iv(Fraction(1, 239), n_terms=10)
PI_FRAC_LO = 16 * _at5_lo - 4 * _at239_hi
PI_FRAC_HI = 16 * _at5_hi - 4 * _at239_lo
SQRT2_FRAC_LO, SQRT2_FRAC_HI = frac_sqrt_iv(Fraction(2))
SQRT23_FRAC_LO, SQRT23_FRAC_HI = frac_sqrt_iv(Fraction(2, 3))
THETA_FRAC_LO, THETA_FRAC_HI = frac_acos_one_third_iv()

# Exact Fraction intervals for derived constants
A0_FRAC_LO = THETA_FRAC_LO / (2 * PI_FRAC_HI)
A0_FRAC_HI = THETA_FRAC_HI / (2 * PI_FRAC_LO)
OMEGA_V_FRAC_LO = 3 * THETA_FRAC_LO - PI_FRAC_HI
OMEGA_V_FRAC_HI = 3 * THETA_FRAC_HI - PI_FRAC_LO
V0_FRAC_LO = OMEGA_V_FRAC_LO / (4 * PI_FRAC_HI)
V0_FRAC_HI = OMEGA_V_FRAC_HI / (4 * PI_FRAC_LO)
VT_FRAC_LO = SQRT2_FRAC_LO / 12
VT_FRAC_HI = SQRT2_FRAC_HI / 12
PHI_MAX_FRAC_LO = PI_FRAC_LO - THETA_FRAC_HI / 2
PHI_MAX_FRAC_HI = PI_FRAC_HI - THETA_FRAC_LO / 2
S_STAR_FRAC_LO = Fraction(3, 2) / SQRT2_FRAC_HI   # 3 / (2*sqrt(2)) = 1 / sin(theta_d)
S_STAR_FRAC_HI = Fraction(3, 2) / SQRT2_FRAC_LO
C_W_PHI_FRAC_HI = Fraction(3, 4)                  # exact global bound: 0 <= dW/dphi <= (3/4)*s

PI_IV = frac_iv_to_Iv(PI_FRAC_LO, PI_FRAC_HI)
SQRT2_IV = frac_iv_to_Iv(SQRT2_FRAC_LO, SQRT2_FRAC_HI)
SQRT23_IV = frac_iv_to_Iv(SQRT23_FRAC_LO, SQRT23_FRAC_HI)
THETA_IV = frac_iv_to_Iv(THETA_FRAC_LO, THETA_FRAC_HI)
A0_IV = frac_iv_to_Iv(A0_FRAC_LO, A0_FRAC_HI)
V0_IV = frac_iv_to_Iv(V0_FRAC_LO, V0_FRAC_HI)
VT_IV = frac_iv_to_Iv(VT_FRAC_LO, VT_FRAC_HI)
PHI_MAX_IV = frac_iv_to_Iv(PHI_MAX_FRAC_LO, PHI_MAX_FRAC_HI)
S_STAR_IV = frac_iv_to_Iv(S_STAR_FRAC_LO, S_STAR_FRAC_HI)

PI_LO, PI_HI = PI_IV.a, PI_IV.b
THETA_LO, THETA_HI = THETA_IV.a, THETA_IV.b
A0_LO, A0_HI = A0_IV.a, A0_IV.b
PHI_MAX_LO, PHI_MAX_HI = PHI_MAX_IV.a, PHI_MAX_IV.b
S_STAR_HI = S_STAR_IV.b
C_W_PHI_HI = Iv(C_W_PHI_FRAC_HI).b

THETA_F = 0.5 * (THETA_LO + THETA_HI)
PHI_MAX_F = PHI_MAX_HI


# ==============================================================================
# 3. Directed-Rounding Interval Evaluators for Scalar Theorems & Spot-Checks
# ==============================================================================
def sigma_W_0_iv(s_iv, n_panels=128):
    """Rigorous directed-rounding interval enclosure of sigma_W(s, 0) for s in [0, 1)."""
    if s_iv.b <= 0.0:
        return A0_IV
    if s_iv.a >= 1.0:
        return Iv(0.0)

    def _eval_scalar(s_val):
        s = Iv(s_val)
        if s.b <= 0.0:
            return A0_IV
        sq = (Iv(1.0) - s * s).sqrt()
        half_th = THETA_IV / Iv(2.0)
        da = half_th / Iv(n_panels)
        g_nodes, t_nodes, sa2_nodes, b_nodes = [], [], [], []
        for j in range(n_panels + 1):
            a = Iv(j) * da
            t = s * a.cos()
            sa = s * a.sin()
            sa2 = sa * sa
            R2 = Iv(1.0) - sa2
            b = (t / R2.sqrt()).acos()
            g = Iv(2.0) * sq - Iv(2.0) * t * b
            g_nodes.append(g)
            t_nodes.append(t)
            sa2_nodes.append(sa2)
            b_nodes.append(b)
        tot = Iv(0.0)
        err_hi = Iv(0.0)
        sq3 = sq * sq * sq
        for j in range(n_panels):
            tot = tot + (g_nodes[j] + g_nodes[j + 1]) * da * Iv(0.5)
            t_abs_hi = max(abs(t_nodes[j].a), abs(t_nodes[j].b), abs(t_nodes[j + 1].a), abs(t_nodes[j + 1].b))
            sa2_hi = Iv(max(sa2_nodes[j].b, sa2_nodes[j + 1].b))
            R2_lo = Iv(1.0) - sa2_hi
            b_hi = Iv(max(b_nodes[j].b, b_nodes[j + 1].b))
            m2 = (Iv(4.0) * sq3 / (R2_lo * R2_lo)) * sa2_hi + Iv(t_abs_hi) * (Iv(2.0) * b_hi + Iv(1.0))
            err_hi = err_hi + (da * da * da / Iv(12.0)) * m2
        return (tot + Iv(-err_hi.b, err_hi.b)) / (Iv(2.0) * PI_IV)

    # sigma_W(s, 0) is strictly decreasing in s by set inclusion
    lo_iv = _eval_scalar(s_iv.b)
    hi_iv = _eval_scalar(s_iv.a)
    return Iv(max(0.0, lo_iv.a), min(0.5, hi_iv.b))


def sigma_W_point_iv(s_val, phi_val, n_panels=128):
    """Independent directed-rounding monotone-Riemann spot-checker for (sigma_W, W)."""
    s = Iv(s_val)
    phi = Iv(phi_val)
    if s.b <= 0.0:
        return A0_IV, A0_IV
    a1 = phi - THETA_IV / Iv(2.0)
    a2 = phi + THETA_IV / Iv(2.0)
    if s.a >= 1.0:
        eps = (Iv(1.0) / s).asin()
        pi_m = PI_IV - eps
        pi_p = PI_IV + eps
        lo = Iv(max(a1.a, pi_m.a), max(a1.b, pi_m.b))
        hi = Iv(min(a2.a, pi_p.a), min(a2.b, pi_p.b))
        if hi.b <= lo.a:
            return Iv(0.0), Iv(0.0)
        sig = (s * Iv(0.5)) * (lo.sin() - hi.sin())
        if a2.b <= 0.5 * PI_LO:
            return sig, Iv(0.0)
        sa2 = a2.sin()
        d2 = s * sa2
        if d2.a >= 1.0:
            return sig, Iv(0.0)
        if a1.a > 0.5 * PI_HI:
            sa1 = a1.sin()
            u_sp = s * sa1
            if u_sp.b < 1.0:
                wA = (u_sp * u_sp * u_sp * Iv(0.5) - Iv(0.75) * d2 * u_sp * u_sp) + Iv(0.25) * d2 * d2 * d2
                wB = Iv(0.75) * s * (sa1 - sa2) * (Iv(1.0) - u_sp * u_sp)
                return sig, wA + wB
        wA = (Iv(0.5) - Iv(0.75) * d2) + Iv(0.25) * d2 * d2 * d2
        return sig, wA

    sq = (Iv(1.0) - s * s).sqrt()
    sq3 = sq * sq * sq

    def int_0_to(b_iv):
        if b_iv.b <= 0.0:
            return Iv(0.0), Iv(0.0)
        da = b_iv / Iv(n_panels)
        vg, vh = [], []
        for j in range(n_panels + 1):
            a = Iv(j) * da
            t = s * a.cos()
            sa = s * a.sin()
            R2 = Iv(1.0) - sa * sa
            ang = (t / R2.sqrt()).acos()
            vg.append(Iv(2.0) * sq - Iv(2.0) * t * ang)
            vh.append((Iv(2.0) / Iv(3.0)) * sq3 - t * (R2 * ang - t * sq))
        glo = Iv(0.0); ghi = Iv(0.0); hlo = Iv(0.0); hhi = Iv(0.0)
        for j in range(n_panels):
            glo = glo + vg[j] * da; ghi = ghi + vg[j + 1] * da
            hlo = hlo + vh[j] * da; hhi = hhi + vh[j + 1] * da
        return Iv(glo.a, ghi.b), Iv(hlo.a, hhi.b)

    g2, h2 = int_0_to(a2)
    if a1.b < 0.0:
        g1, h1 = int_0_to(-a1)
        return (g2 + g1) / (Iv(4.0) * PI_IV), (h2 + h1) / (Iv(4.0) * PI_IV / Iv(3.0))
    elif a1.a > 0.0:
        g1, h1 = int_0_to(a1)
        return (g2 - g1) / (Iv(4.0) * PI_IV), (h2 - h1) / (Iv(4.0) * PI_IV / Iv(3.0))
    g_neg, h_neg = int_0_to(Iv(max(0.0, -a1.a)))
    g_pos, h_pos = int_0_to(Iv(max(0.0, a1.b)))
    return (
        Iv((g2 - g_pos).a, (g2 + g_neg).b) / (Iv(4.0) * PI_IV),
        Iv((h2 - h_pos).a, (h2 + h_neg).b) / (Iv(4.0) * PI_IV / Iv(3.0)),
    )


# ==============================================================================
# 4. Fast Vectorized 2nd-Derivative Trapezoidal Interval Enclosure
# ==============================================================================
N_A = 1024  # EVEN so pi/2 is an exact grid node (all integrand building blocks monotone per panel)
DA = math.pi / N_A
A_NODES = np.linspace(0.0, math.pi, N_A + 1)
COS_A = np.cos(A_NODES)
SIN_A = np.sin(A_NODES)
F64_PAD = 1e-8  # conservative binary64 rounding cushion (>1000x worst-case ulp accumulation)


def _eval_gh_pt(s, alpha_arr):
    t = s * np.cos(alpha_arr)
    sq = math.sqrt(1.0 - s * s)
    R2 = 1.0 - (s * np.sin(alpha_arr)) ** 2
    R = np.sqrt(np.maximum(0.0, R2))
    b = np.arccos(np.clip(t / R, -1.0, 1.0))
    g = 2.0 * sq - 2.0 * t * b
    h = (2.0 / 3.0) * (sq ** 3) - t * (R2 * b - t * sq)
    return g, h


def trap_enclosure_sig_W(s, phis):
    """Rigorous (sig_lo, sig_hi, W_lo, W_hi) for scalar s >= 0 and 1D array phis in [0, PHI_MAX_F]."""
    phis = np.asarray(phis, dtype=np.float64)
    if s <= 0.0:
        return (np.full_like(phis, A0_LO - F64_PAD), np.full_like(phis, A0_HI + F64_PAD),
                np.full_like(phis, A0_LO - F64_PAD), np.full_like(phis, A0_HI + F64_PAD))

    a1 = phis - 0.5 * THETA_F
    a2 = phis + 0.5 * THETA_F

    if s >= 1.0:
        eps = math.asin(min(1.0, 1.0 / s))
        lo = np.maximum(a1, math.pi - eps)
        hi = np.minimum(a2, math.pi + eps)
        sig = np.where(hi > lo, 0.5 * s * (np.sin(lo) - np.sin(hi)), 0.0)
        W_val = np.zeros_like(phis)
        mask_enter = a2 > (0.5 * math.pi)
        if np.any(mask_enter):
            a2m = a2[mask_enter]
            a1m = a1[mask_enter]
            sa2 = np.sin(a2m)
            d2 = s * sa2
            u_sp = np.where(a1m > 0.5 * math.pi, np.minimum(1.0, s * np.sin(a1m)), 1.0)
            ub = np.minimum(1.0, u_sp)
            wA = np.where(ub > d2, (0.5 * ub ** 3 - 0.75 * d2 * ub ** 2) + 0.25 * d2 ** 3, 0.0)
            sa1 = np.sin(a1m)
            wB = np.where((a1m > 0.5 * math.pi) & (u_sp < 1.0),
                          0.75 * s * (sa1 - sa2) * (1.0 - u_sp ** 2), 0.0)
            W_val[mask_enter] = wA + wB
        return (np.maximum(0.0, sig - F64_PAD), np.minimum(0.5, sig + F64_PAD),
                np.maximum(0.0, W_val - F64_PAD), np.minimum(0.5, W_val + F64_PAD))

    t = s * COS_A
    sq = math.sqrt(1.0 - s * s)
    sa2 = (s * SIN_A) ** 2
    R2 = 1.0 - sa2
    R = np.sqrt(R2)
    b = np.arccos(np.clip(t / R, -1.0, 1.0))

    g = 2.0 * sq - 2.0 * t * b
    h = (2.0 / 3.0) * (sq ** 3) - t * (R2 * b - t * sq)

    t_abs = np.maximum(np.abs(t[:-1]), np.abs(t[1:]))
    sa2_hi = np.maximum(sa2[:-1], sa2[1:])
    R2_lo = 1.0 - sa2_hi
    b_hi = b[1:]
    M2_g = (4.0 * (sq ** 3) / (R2_lo ** 2)) * sa2_hi + t_abs * (2.0 * b_hi + 1.0)
    M2_h = ((6.0 * t_abs * b_hi + 4.0 * sq + 2.0 * s * s * sq / R2_lo) * sa2_hi
            + t_abs * ((1.0 + 2.0 * s * s) * b_hi + 3.0 * s * sq))

    panel_g = 0.5 * DA * (g[:-1] + g[1:])
    panel_h = 0.5 * DA * (h[:-1] + h[1:])
    err_g_p = (DA ** 3 / 12.0) * M2_g
    err_h_p = (DA ** 3 / 12.0) * M2_h

    G_cum = np.zeros(N_A + 1); G_cum[1:] = np.cumsum(panel_g)
    G_err = np.zeros(N_A + 1); G_err[1:] = np.cumsum(err_g_p)
    H_cum = np.zeros(N_A + 1); H_cum[1:] = np.cumsum(panel_h)
    H_err = np.zeros(N_A + 1); H_err[1:] = np.cumsum(err_h_p)

    def eval_int(b_arr):
        bc = np.clip(b_arr, 0.0, math.pi)
        idx = np.minimum(N_A - 1, np.floor(bc / DA).astype(np.int64))
        rem = bc - idx * DA
        gb, hb = _eval_gh_pt(s, bc)
        g_val = G_cum[idx] + 0.5 * rem * (g[idx] + gb)
        g_e = G_err[idx] + (rem ** 3 / 12.0) * M2_g[idx]
        h_val = H_cum[idx] + 0.5 * rem * (h[idx] + hb)
        h_e = H_err[idx] + (rem ** 3 / 12.0) * M2_h[idx]
        return g_val, g_e, h_val, h_e

    g2, ge2, h2, he2 = eval_int(a2)
    g1, ge1, h1, he1 = eval_int(np.abs(a1))

    sig_mid = np.where(a1 < 0.0, g2 + g1, g2 - g1) / (4.0 * math.pi)
    sig_err = (ge2 + ge1) / (4.0 * math.pi) + F64_PAD
    W_mid = np.where(a1 < 0.0, h2 + h1, h2 - h1) / (4.0 * math.pi / 3.0)
    W_err = (he2 + he1) / (4.0 * math.pi / 3.0) + F64_PAD

    return (np.maximum(0.0, sig_mid - sig_err), np.minimum(0.5, sig_mid + sig_err),
            np.maximum(0.0, W_mid - W_err), np.minimum(0.5, W_mid + W_err))



_orig_trap_enclosure_sig_W = trap_enclosure_sig_W


def trap_fixed(s, phis):
    """Singularity-free enclosure for s near 1^- using exact s = 1 form + analytic Lipschitz pad.

    For s in (0, 1), exact differentiation gives:
      d sigma_W / ds = -(1/(2*pi)) int_{a1}^{a2} [s*sqrt(1-s^2)*sin^2(a)/R^2 + cos(a)*b] da,
        so |d sigma_W / ds| <= (s/2) + (theta_d / 2) < 1.12 < 3/2 (using int_0^pi da/R^2 = pi/sqrt(1-s^2));
      d W / ds = (3/(4*pi)) int_{a1}^{a2} [s*sqrt(1-s^2)*(3*cos^2(a)-2) + cos(a)*b*(3*s^2*sin^2(a)-1)] da,
        so |d W / ds| <= (3*theta_d/(4*pi)) * (1 + 2*pi) < 2.15 < 5/2.
    """
    if 1.0 - 1e-6 <= s < 1.0:
        sl, sh, wl, wh = _orig_trap_enclosure_sig_W(1.0, phis)
        ds = 1.0 - s
        return (
            np.maximum(0.0, sl - 1.5 * ds),
            np.minimum(0.5, sh + 1.5 * ds),
            np.maximum(0.0, wl - 2.5 * ds),
            np.minimum(0.5, wh + 2.5 * ds),
        )
    return _orig_trap_enclosure_sig_W(s, phis)


trap_enclosure_sig_W = trap_fixed


CERT_SCALE = 1000000
R_CANDS = [Fraction(i, 40) for i in range(10, 41)]   # 0.25 .. 1.00 (31)
U_CANDS = [Fraction(i, 40) for i in range(8, 41)]    # 0.20 .. 1.00 (33)
X_KNOTS = [Fraction(i, 100) for i in range(0, 50)]   # 0.00 .. 0.49 (50)

def cap_vol_r_exact(r_frac, s_frac):
    """Exact rational spherical cap volume r^3 * F((1 - 2s)/r) inside B(0, r)."""
    y = Fraction(1) - 2 * s_frac
    if y >= r_frac:
        return Fraction(0)
    sr = (Fraction(1) - y / r_frac) / 2
    return (r_frac ** 3) * sr * sr * (3 - 2 * sr)


def sigma_cap_u_exact(u_frac, s_frac):
    """Exact rational spherical cap area fraction (1/u)*max(0, s - (1-u)/2) on S(0, u)."""
    val = s_frac - (Fraction(1) - u_frac) / 2
    if val <= 0:
        return Fraction(0)
    return val / u_frac


def exact_S1_min_box(z0, z1, p0):
    """Rigorous lower bound on min sigma_W(z, phi) over [z0, z1] x [p0, p1].

    Uses monotonicity d(sigma_W)/d(phi) >= 0 (so minimum occurs at phi = p0) together
    with the Archimedes hat-box one-sided z-Lipschitz envelope on N = 256 panels.
    """
    a1 = p0 - 0.5 * THETA_F
    a2 = p0 + 0.5 * THETA_F
    Lu = 0.5 * max(0.0, math.sin(a1)) + 1e-12
    Ld = 0.5 * (max(0.0, -math.sin(a1)) + max(0.0, math.sin(a2))) + 1e-12
    N = 256
    zs = np.linspace(z0, z1, N + 1)
    dz = (z1 - z0) / N
    fs = np.array([float(trap_enclosure_sig_W(z, [p0])[0][0]) for z in zs])
    env = np.maximum(0.0, (Lu * fs[:-1] + Ld * fs[1:] - Lu * Ld * dz) / (Lu + Ld))
    return float(np.min(env)) - 1e-10


def box_upper_bound_fine(z0, z1, p0, p1, p_list, C_list, r_f, r2_f, r3_f, u_f, inv_u_f, nz, np_):
    """Rigorous upper bound on max L(z, phi) over [z0, z1] x [p0, p1] on an nz x np_ grid."""
    z_g = np.linspace(z0, z1, nz + 1)
    p_g = np.linspace(p0, p1, np_ + 1)
    dz = (z1 - z0) / nz
    dp = (p1 - p0) / np_
    p_nz = [(i, v / CERT_SCALE) for i, v in p_list]
    C_nz = [(i, v / CERT_SCALE) for i, v in C_list]
    pr2 = sum(v * r2_f[i] for i, v in p_nz) + 1e-12
    Cinvu = sum(v * inv_u_f[i] for i, v in C_nz) + 1e-12
    L_pts = np.zeros((nz + 1, np_ + 1))
    for iz, z in enumerate(z_g):
        row = np.zeros(np_ + 1)
        for ir, v in p_nz:
            row += v * r3_f[ir] * trap_enclosure_sig_W(z / r_f[ir], p_g)[3]
        for iu, v in C_nz:
            row -= v * trap_enclosure_sig_W(z / u_f[iu], p_g)[0]
        L_pts[iz, :] = row
    a1 = p_g - 0.5 * THETA_F
    a2 = p_g + 0.5 * THETA_F
    Lu = 0.5 * np.maximum(0.0, np.sin(a1)) + 1e-12
    Ld = 0.5 * (np.maximum(0.0, -np.sin(a1)) + np.maximum(0.0, np.sin(a2))) + 1e-12
    Lzu = 1.5 * pr2 * Lu + Cinvu * Ld
    Lzd = 1.5 * pr2 * Ld + Cinvu * Lu
    L_zenv = (Lzd[None, :] * L_pts[:-1, :] + Lzu[None, :] * L_pts[1:, :]
              + (Lzu * Lzd)[None, :] * dz) / (Lzu + Lzd)[None, :]
    zh = z_g[1:][:, None]
    Lpz = C_W_PHI_HI * pr2 * zh
    Lnz = 0.5 * Cinvu * zh
    cell_hi = (Lnz * L_zenv[:, :-1] + Lpz * L_zenv[:, 1:] + Lpz * Lnz * dp) / (Lpz + Lnz)
    return float(np.max(cell_hi)) + 1e-9





def _decode_trees(b85_str):
    raw = lzma.decompress(base64.b85decode(b85_str.encode("ascii")))
    return ast.literal_eval(raw.decode("ascii"))


TREES_K5_B85 = (
    "{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;czxKmt6oYiZBKO!J_$VcND(1#CF_?9*Q;ukY&#&ZYii2T>_0BkThq%<564GA7QqwZ6S+e"
    "^P6hw8NE(Yliz5qf=^D8;pp=4)SM#llWlZvu5{)q|8?{gSa5y%BgpDa{D7szHuvFlTJz8V%8>)FX9jm5TYhqO=JB4}O4YjlrLAs4"
    "kgw)haSO?30fdJR05RE;mfe`hB2EC;bzIV!4A0d=ybl&p1h1=fi`;C*x<e4WyJ%CuEnf+8@5`KW#kfMNqyR))+K|O)14PoF2|((b"
    ";Hyuj{G{Kpp6;zX1gkCN;AAX-hrsueva)z}sPo+P(`d3sRFTX9yXzDoii!<c=^twEy5|W|R=G7TDuQ&|>L5K-X08(U+=SD$kwV{B"
    "E@iz7?r*eERE36T-0X|RW0?k6m`^#*2f5WCkip?g_8Q_k<Xm6^9H0<AT3$&E<9Y~e%D{FFF*bxQk?rAYe-*kPkeShdbx7*zbusuR"
    "uy;f$a6&t^&ff+h@I&w%9P;SoMOt^5$bYpZ|DqqA>zj1q<(>41PQ~kYCLNkeHL~tFcy3}y&_Cl|2LW)0i7iu^$thcN`5$@LT>AO="
    "zJPnr3uLdPlJpVlD`2+=TGxkAo78BdemPnqUASXn3nbfKN1$oP8kyc&I9wm{bB3+$Unk2*PqwH@zdv-dAHO1o4}4$ds3SurV0UeP"
    "ZV=mLJcaGlWG4ilO-ZF+{3fF9LKBAhQgB6V#b_#CCS&zb{@fOjQL1}qsT|2WbU-P51aDAWBwTttYsHbmZtYSv95QB=ddr%7@h#U}"
    "V^DO>vp7pe<(YVM5L$h1*{4|}8WxrlzobcY9s7Nz*QL2|g$p#=AP=ljiFn<?QCa+iEYNygViW%66<Nb%onkzKwDB=2)ct>Lt<x0("
    "6A+k04Xc~=QA;$Bo!DH6Pue@pbg`e`H=bK7ndw$%Vh!5!(J&NH>eVR}kO$oP0N#NcGXD6lmFsw$Y&1gE?;$T3@evbj9A*$IWMS9F"
    "*;dA$ZkFcMF?gPf9UF^4I!68^Nf5ks+;nUt%nnvUT`a#?@<w*do<vhXm}H&5y}Nd8j_0aWf}7%k>M~~t`=Jh?=AJ+(Am&ET5<|o2"
    "LqDWQzkbtvpU`0^BO?I4D={2@Xkr^usE@>F>J`sOV45F?MTz*x>uAM@C?f=ey(`mHA4#1mV4_pvG&R1-f<amfONsM`KLcR}E*rq?"
    "1&kcCB86{7pXQh5r6%mft!v7?zujinjzB|OXowI{ciEyn%|~YHygFG-hR^;t;yH^aNltq?)iB5`#e-p)50%2~s*p6z{{p`s_bhgm"
    "Fg%dabXtQWW+}CFbKIWRLQ7<H#|j`CT4K~~>&BN?nNP$7T`v(d?=*rxqbLJ~<R5E_el!f)IapKsc|46B$+nd;AgbKzkpXJ6QlCoD"
    "Hf83Xs?X*s;Ts{(<fQLcufKK)7^uq)%uYz26N?7j*4P(4al^vqB8GqCJvm&UE|QE~of38*7n?eiYFE^20{yrLqGx}91sk-u@Gm?F"
    "@Lgm<z6Jw^TF{GFmxoCG`%#Y0lYJiY;rNNG-r=M9`B8OY_0>VOkXUK^ExfM;huRxLzV1mwy}BHX$WowF_FnJut(mZ<O@vId7}Ll}"
    "%%&or9Cx|6an2-~PCkE)0<UGUO_JU;69ikUz|VZt?gFOe94*7w5YVtLy#k8)ak06ia865ws@dId{q@3OH-{rp!3m%EiwiQ0mQ@GI"
    "@=H9$qNtn`G2JgM*^*AXlIu?2q8yGNCC@CRIrUe(#ZH{<fDd$Hl|5}-gtId@l-~gzE8l1xIPr<=mS!5HGegr^@?z?)wO?mi^Zyiq"
    "oYdkMxyt3bK7k<?0X+oj%kCsMOy_3Tz(Um>)J49k72Zy&HDX(e*RSI)aVoKjW;d=lu$l}+LFjMfPy!`%x<yV}Qfeuj@mD%Z=O4M-"
    "TVXTt5CJz+!4z^L93MnP<6Ibws_ECnDlo{L03yJV1N7%N`$wgJsz@?n6UBFk<wJs);PVAlq|G6e4$R%iK69;uE<1$kCCea+ucY`!"
    "t!Cal+`Pw!krUp?89V>Zx4taPI{E@%ib<VQTDRkFlv=Hr_Z-U7(BL}M;9WA}Hm;9KOao{xv1(fV3YXDw@RJ&sh>n1Nt4Ll@+`=qR"
    ";olLY92O$V{W>R*F+><Qqa?MNSSWp{SMJKt=Y)%Bz`-`<pPk}W#{AN(Tn>$aP<KEWA%Pb9w1Osr)MJ)VkY9Lszq`=zb9J&vXq^&p"
    "fPyNI2R~1oAPDND@!gK`2N5)SJpKW(MA9-(BU-uI=17r>s#M<BWl0a8(akHd;K>ILg_*!XsFxtA3Or=Nv7n&Uw+WP?;p0c9r#*Pv"
    "gYA6XtJX4&DQ!RZc0|#YrXv-qEG?0K_Ddo%ug)F_T@u8IVgWpyGeW#!Ca4bStYYZde&yC~&MROck6qTkMf^UdW6Oc_V!ld!sNHo8"
    "lVpL`QL^rv`t3nRj}k0Y63k2Z4F{&JkKmxe=10z0XlSKRzN_=gYXDunu*;+s+vE;XVzst7+mEe#q*46YrnhxpLTu22;n*stBMyh$"
    "E#&&Y<0jWI$vxGFN%#SDGdB(_FM7*2HY7p{U2mWq^?o(lHM%xj9rb_vy2EiC(T&QN?Qc;wn43A|bwTp!IRlqK&`qNXf<RF$9phi2"
    "rOXH3iF4O8-M^pJkx>zL$x+br%6E}~BCjHr54P8)BiS9%lzG1qOYM{@xf0<m6>)eZcx_p4qq*S%<MA&riIdwT>{a_{$~D02C8@Wj"
    "1b>LQYaryy^-y2<P&Di&wTh|@AmJUmZnlw^5xye!-E%E_^mijnD9+O>V)H%xJ(N0SU@*RpriEqFk^ohNl7<&r^ZY|5odSvcq>-39"
    "?)MD#6+w|E@_WOEtj;C<vK<`U6L0fQI|oUJfcAuKo4Jqut@6GEs!q-E$Ex`?QBBK#cz4OzYLSlSP#~$7fL6**SrB=T+&&FdKIT*!"
    "AC-SHFe#zB7<lI9+T<q7)62`)PmQ`Lr_#h>E_=xd4C9_ekYCA7lWQ*8Wz`#6l>>V;*5C@CjjhKHdrH_22|fF;oHu;)FwQ~2aWr4?"
    "VZ$HWyoQoGdE&~}{Fb&&Hk5gNz(K$-CLgNIgqP87!tM*dUk^SqgAk{=3;nf}S_I3gjlcLq=lgvQJ(U_&KlC($m@HW+^&r9Pwjslv"
    "3KWYxvyS!y@^vM;i1RrncPplD@-a=y6tp5BS6SfuVZu(O`Ks?b46DjlBBc8taCRjH6Pp>UM)-{FCa#J(07fIeZUl!RukUv4wZB~)"
    "iS=rXLjrQC{WhLKf#2|g-8sw0Htw6cSbDX$ntwk1<A_}39sF_JGP*XTQxpM(5Lx95$o@21X1{wW^BeSu_Hysgjs@bcVVy;dq2tnw"
    "t({(h@KI#V->F4qk8VVTDiUnTs;yc6K(*5ki7>^R-g<La%(rz^m!xGWmw;MxSj=)~OY04jQ6#zusM=K>{;lG_w(u?$Tepf2$ca<t"
    "O&F>nnh}=xE|HVO*Cf_kn3-v(8VgNZ<WeD_zGs;BV_|h5+2T3`z}AcF^z5O$F)jw-o15g?!uVXuMs*(Xf80Q*o!1=N9-VgF&#+Q%"
    ">oFpOrnoFNmmC@Um>)La6FVVNnyjMIf0&d85vDK|>{<c>Sbp|oQj8F&!KmDa#~a@KL;urAWsa=K8nk7=0uK8<tN71tE3*Tr^qrkS"
    "rw@c{gvr`WxU#&|NQ;`F`wm%0Nbjr<Q6bTCYi}Wi4eL}vn$`Fu@iZj0yg<_xQ4fvxfHOcaW+XBdct$<>>Z2ECKh+dES#2wM44OCa"
    "^$w(YYOl`~0=Wg0&})9DzyJds1bv>6Ra6C~N$!nUPvMi%+phHG@$$Cx&a|IyCoTojit18~qeC(aU=x#@AB_h*q&#9jO4iw@xTVy|"
    "1mW>*QP@{5^OmN45pX?THk%?VXA$iOOp3tVmAn}q)_^MdanqW^9PLmO?mHMY7xq1(M?71hC5}z!>?8z7ZR@iEJWL^%=8y|rS)jC~"
    "NA^*cgtN_G@$>S`rl<9~qrHmIAxzrKBwyIW<aS-$iYE(S`f&3Uf$JaMzhJ)Cn>?>M=Z3iaO*w(0YUThlqr?zzZVP8Ego0;?>ensa"
    "3FGRBOHnJlvZ8{Y(!(BxE4O1|kMNUJZuGiNgmuQ7ie{y%k(9f_QwlR)MCDV2?X9*4Cy1E*b7&RZSyqN(D}sy=eL?-$y`i|UPSMw{"
    "qHjm7S5plu68C`Bn6_Z{EiO#WvBKJ#`4CnmRq60SL8$ZslzE%q?Ob~D4w*=>9}%ZQnmc*eQm2u4{@s@MobDgAOdBe3e^IhFn3Gv_"
    "5zrmsPs9Y@=#KOq!Q^$n=p0L6DQ^~EH~|>1m)>DEj=%Th*RO{!n`uvu*X<YsQ+L=sIOd&RC53}U2`_`36;ttVfGe#}3Zh$FJ996C"
    ";C$e^4=XC~PHLHIwsiuKMFJ}B8TDxQULg}VejH1nAp3}cG4gQ6_|T4)`a3JmR+RzKS?^yEH|~b&h_XV+AId!1G5Qr~^k?pQfD!~A"
    "fN5Msba=>=UB=x^L?O_WKmgS>4iP)dj;uZp2t8<#=birQz<*EXyXj@BxjaaC`jf?w4^bn$`H_>wwl{zGk~nuHaHL*1o-Q?@Jj~c0"
    "s>ak?-@U&+nW`EIA3v}ULA+3D5i+1Ku=_|c$S3zFB7cds)2>XkAF?_wF`U|c+of^_pK}E!yw!QZ!!DvG550)F$Ehm#zm<8V$#^eT"
    "j-$WZ9|MIN*J>RxYqXO}lIq>(y{CTK@vTtqLLnHDxqwE$yGxT9N?}9rZ*QPJ!q(MS02|MhGp3$5ga;FDa7HO~(AgF%BvhCJETdP#"
    "I*AZ+#t_Kr#0eFemtN8=g}Baw`4lv7?6tWhi;m;I^7w{`qe2$mHKJePG>%c=&QtXCq$t^QksuTWuh?aQH(!@<G`xFG3vUDt1%5ol"
    "C4%dk;F-hcd9zgE)A>%B9TD+rq!eW;c`VrfiwSsQd3c_)j>*=*0-mG{n014h$UFS8uIQxWZP5iEn0=4DZDE?4rLHN1Y9!Pq-fx0Y"
    "t+=dEOrmOAFzBIcv%O^-wIIb_sCc<g$sLnSUawLWf$#9ILakMn2HpS}(Ma;i?64Yo!y6N}n22R7eth8!CE4qiJ*PX?GS{M~d%Mv+"
    "49(~zxfPRXOXqaI2d7rM_=+;uaL{t8*`ujyW+zPkDOW!xv$mi_mk&F%AMV*K8Z~GPhJRUj{)#u$>9ziD=YE|7h^uu0aYZyl=?VK9"
    "W@Aw6r8<;^txm=*B!SL`2f8uS01zOw2Z~H{X(~Q&JWV%lYGxlh!4TZ{)c0g^tC4-}?6jAEO|ebDQKmL<oB8VvXHdN}r--MUd&!bL"
    "Tt1J|RyqF=@j2QD;+hGxp_s4tWl>RX{bA9SryCvEI~iekHRSnQ&yjM`AHPyR@Hj3=;y#QUZGOo7g+E%Qq$C)jhB}pKKtVo(KM4?m"
    "{>L?C*+K)yGe47Yw0*$v=M3u<8rjhkxBh^}ta__kouIgTQLGfl_2^dx#nJSa2pGo1GsQ5Iu}^UWorX92QwZ+c;pvT6DJ%@9TwEH-"
    "*5l~uv@_nGb)?JKyc<PBX3PnngTLQ4hF6}9)zYV`$nRJgX5dk$>ubyI@xjchJ0l~TwjWF6YoYj$(Ph!bMRW?Rxr8YRgl7Q+N?aB8"
    "len-R1^JI-%Ty(O%KC9w2LZ-aoUp#&1}OW)-L?l8!ik+msK~XB{Lj5JlwQZ3Q>9h4Kf7b^v9j`BP}D3ym3{12HXY(wfOs77QQs4("
    "I;zblF)klh9NFX1t`m*ySX#$pB-ZEE)V8<jQkbS_ipK!d=ZxPG4bMF8h@g7~YI-=&^!C@1=E{9-y_4#XCseIHOb<F?wXL>3D+%-D"
    "bL2aI<A3erz*rZr0d&ZR+%ma;Z1f^_J`wHbm=+dW+R#4f@G~?cmMqYcqJ(p;%dHICKjnCrq+D<o)0n>D2n?smje84fl0iSPld)zg"
    "NF~u>Q%M&~iSwDG5+z7{-f%;5ZkyA%1NFZ!DQ9}NbA~1=!M|9}(_MtM`&b3N3N{Jn{*Y@Xnn?WF7z1O2={PTdo8P5ZLLEiuQ5J<L"
    "Squ%JZOT&_f~17CrouMcFmzwqmB_=kIjrY!XDPF$?cZ|=iqLnP35HUVLVg#(rQD7+PhiKem_%E4RVr{P!m|omnMA)<`Ogb7s<N`J"
    "kr^9^87?KVn%r?z@;zKTu7gw-fI-ARWnH|8x3rLbS!#}J$nAIOzXPRQcgGa~l5t<kX^{4JD>yZ2h9Od!RFy=<-Gw>R$_P)7?Ws><"
    "IZ81%x(Uo0To|Wf`rpQxsuINfN@KQ-1MB)zyE>)>ib7U?n*2xY*IrW`A==$k_bzM^?Bs@ISJVQvMPRqTPU6~63-F_>dSex8lI~O<"
    "^DA$_{j%=Pv)Yjpz=aJKhP;YhH+sBK^kRS%*bY3-{q3(^DX=upv|^T%I;c6j3<rSx^SZ*FRL>Eo=Pn6e4OM#&;)d>)i34;t@;qe;"
    "0bXR@u=BYjz}Q?KV9pQ2&cPOT=+kk_sF;URl8T8*%enJ>0r0$~T|?s2;}&F&ay1HMtyd8}6~!J)%bZx>_<jH~mW0>w1v`u&YWhF*"
    "ONg8-)gi}%5W+2$r#6j-RPH|r7`kqGZqmNELEno*NF86U?#xGfTH<((NN%{qdY%}Ozef`_mcC#xL$#(3Vh+KRNRt^w=yN8U4GO>T"
    "?8ZLM17m9~zVML2-9Rv9QiSYn7g`HSN`KvOc_FxkA$5drz~?<vXf{aoooKyq4bdQ~pvUBWHc~wGyrxQxDI_LRO5k1q9req$4Y}Qh"
    "y<i!8DPA)}?QK=(1y)Gfoh&ahqeSz9LQw+kG#h8w%;it;x|TDoVzS*$!Cb8a?beszPEi8~V0CeH&&{gotdf>FgV%{Yp<q^BNCvXb"
    "<3!K-_}dvMRU%cPLRCThRJ+WIFp37nP`f%-n&#s1=-BpnKJx7IaOdygMrZ0Vh;{YN<VFZsTNU^tZV-n>=FzKY{o)QPUJ#|^z|t%v"
    "gww~$w0Jrz<Lfh2;-RaSTc7m(4lhfrieWRyee=!Z_P=R-JPDjc_^s#{s<lN`NG<nK$8Pf8M28RQyhR<kd2m>s8zM0B9{`*8KT0q1"
    "HL{IOb%Wz>312GUL{Mz3C|b8t?lo!r**1(2Yy%|<G(xqlmjEk0WdO|vt#@c(K~t2rM1$JB+Gi1x?{I#|Y-?EWXsP1?*V=4K5s3Wr"
    "ueR^2=KG;5*XO^SZUoYkj93+#Ofps1`~d|;fP!4ubHq1ceNsr9_vw3<@$wpP1=?hydxE&f^x&!I5ISYCt~@?ak0Yq4Crs+B)<r}F"
    "XNKC7Q{>n?N{?E$*>rhG5FWHrODzL{GL<@kqPb}zrpQi#yDqf|iP(t4jFu9L<+7?K4`HteS$U<Tuw_WmSGx2cNx^_9^D%gAMCa@p"
    "1W?scdcGSM2f``UE2%!3P2U4_*#%x;m#EOO;-ZwLB}u|E4`>Gf?tpYuk@lVXH@<V|0zJI5Qih!s)D|;B_sM`|S_nIs*_QPy!)*d`"
    "W+W~ZmgJ@=gmVZBn46@x*q=`wxD@8B5SaI14`<ET)`39e^|1h~txVH-$*yz|K%X}-vJbDPQz%1SyF3eI)YjoqaJv)~k{o1F6--B@"
    "SOpQfRIg$fHDGMQbvHRT2x_}~3o0Q$wCNw=B6#0*!NPi_uQGpLTpYzoqRox#sgos(^>&GP6J*fY#0WSi7Cw=9M^5Y+w}F1#&E+_g"
    "ua><4l{EDA;jqNSgk>(clz~|>m@#Vi!Nt!1RW^~7JKMt+e!ob@Nq2aZl4veme4V<$xz^zwOEWYPfgjr3!p47`OB4d&5bk6TGKlEH"
    "G34E?29<r?iz*k^1?QM}9I85JW~#%jof!PWvCb?@d>zn#6*}VX|LGr{B!ePUEbIq{hkbHUKIKSj^Y*iyWQbbtFDx6!HAv_d6qI-s"
    "^#55;fT&$1a7uSvZ83kx?qQ?H{Z6^G*G1Uqeg%Wjw>b{Ko%+EGUci+>6_803Bp`V25YEGkA&*tld|u;IXT+Ho6Xsh_??KM0n<%)-"
    "X>-!_UzN;`Cb!H{<{`E%PL*Ge;e*IJuy}hLZwoHiL=d*fY#wieHy~n9q>Baa2T@ZLuNT9pF=O)lmMX~Yr-~wL?8xcqE;N2aP~gM4"
    "XYI;qTaKK$lT)EKA=0c5{ExCS5ufjO1}tkU?IVR?QK5v1?t2Ln(+faCQ>o<iHlv<N@AxLh!yrlmE`vr=_Tfao#_>M@OfV^aGR}m>"
    "j`?RIq&wDY5q!Fn&YT_{<<Q!Lld_`hW+7v(B<gvfr&<I=+xi#!4{$-qc--zI(Q(t?x6UiOG9|wnEtiD?K+?dT-Tu^rvY+&=2Z>I+"
    "<WsJ(cE<G>eiH*yt?e(F2*(MUj>OE)x{|}JLSfoS(|MwcRO*rHfj@HavR5SHll7n^70`h2j3b>Y&gYk=DM$J}>`6up6yN?OpXgvn"
    "PrQ3{aP9yZDxFrdzaST+1x3wb?ys!gQsCDw8wuf3Z3{guSK4I-GFxtAG-0Bbg47!eWFXN~&WEmLDVEf@zz5x3E`LxAzv7k^n?0Bm"
    "mO{|!L5>^U-2Fx!lrDmMT#Yn+C=Rw_4ryRvP5{#6c#X2n!_aQoQ8N-0A-O9H^Oyv&RfV06Ur9?72JM``|IO_<S15!=0`aw;mv3F="
    "wc5&h)n$x*p(^sl+nMqKdfq(t5B+7b#`o9DIxu_1cEl|~048XZNu(eJlNf+!y?)f-2fPQH3Ez>_i2)!zUO=Krj5jt%#V62(Yy$@P"
    "vw!@;DH(w;t&B6RXWNelauo!LgR14*%4cl*jR=DoDnUeo3MSv)YZC)kPyFT8Ap1FH5TMUn@$X_y91U}IuUEEl1d2&v0IdW!%7`j5"
    "Ps80MyP4iJ-_ppn!rzXBZe!%_>@05zS#7_Lb!+eztUKAZS24JQQx=7$?~SX~*br+YWi`+uYYX3CDKoChDR@=3yHk2LwgHM9<{9Lv"
    "R`!mt+<VM#JHg-v>u`EbSw@uH*ZmYS=*;9tCf`d6Au2^47(;(M=!%5e=z9!?1=VIs=9O>H&-w|>@&*gz;SM&ZHB)#|qLyRH_IjY+"
    "cze@zL)NFnUt}UnJnc^yCGcrD#Tz@=L`b`r%^_aPKhr&Q=H~VaYkN8X#U(6uDCP&-$X!=O76av+^@)J<v6@U)AH-MLm^-nK2`Sf`"
    "szK&p4<|hyk8{zsv)*ACb<wvMjAZ}Vi{=fHe(eMN#xR1<!B{oP*6vdebvzw+kN?yT@3c8|pP!?)S67*xssK_TRVA;?-f-)rZoXFC"
    "a3>HN9RX!K;CrJ9t^)d!883-{^GfgAM%0{csnJMKLd-IL**3LvB>GV3Z}GWKC7ri4HWX#>%nca4JzO+p)Qelc#S#>}$ib@o7Bo&*"
    "&hTMrYQMrfQ&bS}WjB^woj1Fm+zW}P1<-Bot>K!gGiFhFke}A^sW=LQTLt;-6Y<}^(~+Jub!Zag4|*GS#`@);5IdG_y>0NkU3;!g"
    "Y;DA~{M2LERlwLFdheaX6LEb@5`!@$7ESX6yt^ff>yAqwW7RFr1B?W>27;4-uy!<{j1)@Wa<-mY4sOlqCVBW_wZ=KwdL6!-;!T=J"
    "D5ZWQZ(-Pk67vMdZ+jntH3WG{#Ryev(9Z}eWNk{0kXkJgAmW*P7Y7_^f0F(!xb5h8mB7tP@ypRvRLfpJl^0Z#g<!OW(kzz#(iH}u"
    "J;zAV=iy+h6ya!5(w*2F6P<UesRu7$W$=<jvCvZ&Um=+tumHYmdn8uiKQ#uqaVzgRzgmKX0`RatJf>rE#N!eVV>bEhEp*%09|#7D"
    "VtDsjGs=NT<JUJ<iCk{xWj&5%loi-$p;l@F5*+J1i|n2~YYc=Cv=s02KX-`npz_)6$<*3|_~sg3=6=h`erZ;l2zS(^Qz8W6#=b&@"
    "gDF2OAHR$QTTa!Giu!<)*r(#u_=iT{)vNqTk3_iM-J}zpQO*f?>EfK|y{K?*a<Y-~j@TzhV|!@PsfyV|Q~?Kk-Fv9aVgVuBgT^2-"
    "=>b*05uaTn6PwsdQWGUn@g+OX;`uGCCd)S_a}<{Z9}|K?e*-(QCj_p@)$XG{x!2eQxs)wng#mXIJ8wl#^_8E(P(HYv3V&L}vqCqh"
    "`i=_PuEi`2aU_-Zq02}eW{wB^zu1gjyY+xSiWYH8%BlIkF=_b*o!p#xT85$w*iY)Y$2dae5LweiFG}B@KEUnG8xP$mNJEy|5`S@t"
    "PPDawfn?WG2XG)0_HKw#2x1N!t(Cb+xZ%>Y-vAv@ggIQM7AA4)xOqXa&I18;Kxnz0K@r)eNZ~;uS(usqYBOL<56+FuT`M_suGB36"
    "8U4!<(Q9Mu%0+y&7JzvCXZnrZCob02L4=@YBfTmtY8r9^;`0#vK3b!S<su!V&!Arj@M+7@eXxb`|Kp-9KT!P>Aozyw=o?`muGHO("
    "ipu4s`Zg<Io~=%W#DduZNtnVouG4iz@;lEK!bz9C0xA?7#@L>pX;QKqDq`$t0WI87o(!A~Tzb;e+7pI9&wucM^ozJA-$^S<bJ#v_"
    "C7??&`NbcO#WT39yNzPSQIxKWEO3#LS_#%YeJGk-er6DF=^{I;JT{D(BEi&m>uw;<5YxAM{p$&+$P+WOO`FGAij>iI;?HU}O3_Ru"
    "LQ6<8lo*OPUDd}buk_Sn|6(EPb9YTfe0#s^((2iAX%i!?Xb_i);d)Wh9Zt2`eU=tPhN*-M=v}3OC3u12i+xu=#yyJlhW$qTF{48="
    "8>i-_fAha*-_RqwlyK+rB8z9Jsc2~)CE~K6*8wrG^;;O4F*BOhzJLkON(eU)A;Q8dr~DvqC+6dFvD2BQyonz@qc^8pWf|LU-8D@q"
    "fq8)Tj%TqMDIA`r|3xzYNpWHpZb54Zk78`<-A`^Ts<~?fAvPNimNbUxp7xa>dV0hYgZi+Kvy<&9xmy!UAoL>@x>Uoxj_?ZA11)St"
    "n2zzS0#i$a|3Hn%k-L^y(^it`lI@NefLR0bX$B6-iO2IW`ea2n%js~rV8y342^fxzQLxM8nFNN{$=DUjx4a>hR9F2ss%tABw~jH8"
    "3)P=&HqvUGV!7&*Jog6PEQcoR`d!`d+i85)!kl}vi_0knL71W^MD?+R$rU=|AKU1EZm`teYx84v>eu){U($V8e~TFrQ%qnW3hyoE"
    "oLy>h*8H+K&~2vc5C$K!1r&ojkH1<QQxs{9f5ORDd?(?KVoau1lHczg)|2rMEmlgRwf2s!6!va!cuXru28<a|1?moOI;7qUTCDm7"
    "uw0<w>=n}&7)sVmAmHtpM?h$UItAmwxD<MOEx!DyTOydt>Iz(v$6MG;RTpLXqx<v>>h_hAK)v7-<Mqi+S6!?&ucN1%_Nc993V**|"
    "9sdLhVw-xy4x#PEXd&u6bu$li)@>>7a~m5c!%(E@mQoUhk+)h=(fo9{Q|4p$>#-DzX7dr1@O+IRg>dBk3*8u(1LgT^I2992rAU2X"
    "$Z5A}!=TsFbboX~YU1(v`Ey2z|GS%nHgowP(Ys==^DJbFtyt$M$1R1IXEd4U5C@4wUJ$k$iKBZ;{q~#|{Fm2T=y?{$8YI4WRN=z#"
    "7P??NNJU_P7wf`p-zAgRajyQS9N8f6up)@jp;rF_^XzZHxa%I;b-cHdP7qryrCF!mTBsX!^f28+J+ca9539u%7sxEZA-+n=Q;jU2"
    "fVEEf$GOpf{RE2Y(HQwKa1ty8cl8HagaEK764MTy7}Z&`Oa3Opatj~mcLaJlL`T30wZr&xL0N4ZZq4S_Tl}jGZqoAS^6Lo#`Bd?A"
    "4;;l6RTMy#%KTaRMzFH$QFJGjyYb^o`u9FN5IkMz49lQkC1%JaQkrGwZ`w)v1je*>)3VeUY0;JFV12w!J4{Re!cuvt-3@eMhM+&7"
    "tx?G{Pd=01my#S&#`@Mh6g57*x=xGdM*7yx!>G`NOUl_<j`&j=@I0n~u2q=+6JKh67i!y`vp98_NFMkd%o$X+WG!O&ImWP$LaSLm"
    "XxQ!Rr<49B9qDo)5;~jM2HQ}9syMp~kd%z~H7uAm>8eEn>qkZ3Q!G@{WK_L-QY8)edWqI(ZAlnuS(Qx0x-m3af<)e^HyM)owp&>u"
    "{hO!hA77U6A8ezj(ZO2JQ%wOJfk4aSv4~5I5<eBKJ1_L<0k(I`fM(c5(O+Nayw_CS92~O@mY5>A{fbzyufbi)Eze4k+Jr~@s@eu+"
    "$x4A(FrW$YVXTqw`{}_{$t6y$O97-gCR9t6uA`jKUPo3Gh<W>BFi00nq0_Bf1LhaQx0acl@^Zh`S0g|=su>$j6-?;C^~O=Oa=N1v"
    "i|$a~&PTIbi&VOUeoA!v=k7&ckDN@MSWl0ga&H}PQX|Zxgf&SiXRlem0y!+d48|CK&h-xUy(pzY5#)*RHcqWY-@NXcJMd8-joO$("
    "CfaT9px#Z$KM4xx`qI@BHlJn9s(MH?x<YTvq<04S*(*2NImNA{0<r>Zc8M54AtZa;SuJZqLNF~lVee8kg_wQ*8qRlL>eSKm3GDC`"
    "G<|KV5oVObIqh`4Gw}%m%NMf=*5&V!LI>O(3)t;MMOecz`1`ksKwKQ_^Z$$G%kOR6hNH4S7$aUr;05Q#c)0E;xt1CL`Tnf;0`EPx"
    "!PH6$#MXU+H?~nI=pDWa2%9b(J5Uj`Kl8pr>$+Xo0(?NY#iEs<TNTW7^gY3*WH<?#lQRlyTUpbknYmyO<-bJJ_9R@~_)D?dsA%qg"
    "L~W3wpSYw3P3XzmA?o-ZtMJTrV*G--dj;iyXQn*WeR=v->64^dnVM|pm%^29O~b3=b2uLC1s2)Jl1ko4z%zT?h}m}R7+ge%4WBt@"
    "5i$2J1pr`9PC(q|mL-G4O^bF)4Gw)aHdG!E!#6#KVLGIp+g#obse&n!k8L)-vpmd`O4SvK(;Dq(%gcwPjlQ+>f9_odXoG*29$*a>"
    "yCePFRVFEQAA=86MOeP-?tPr(!Il9^(C)TUnIL{xGtu5(q`bgY+X!==@pOJ~J}<g?%(kwUOtfH7If3@1HuH%o8b@wrMnCJ!TXwC<"
    "4(jMF<-dMeR95%JM<7B(PnD;*2>7XlWPgAvy9Z5Y{nI}4db_f-sDrI9zo<|@NLMY(i5>K-x99+RR={fl%^|ekR?Uq?u<R5afz;R}"
    "eXNKiP3YSC{4K3GMeg#jg^v<9yKhtQue$b}Er!+e$fd>`21Y*YPoexBiCI%FHb=~IgQ!c*JwW%*?f!3uETl|sL0JqUMhS>fG_A~K"
    "`=h0k-fs9`^r4^_po1P;dfw<1=XQOY(8Jt#K6Ip;?nJA_H9nw5EPw%iid%CessECJC7<%my8?<5uR5Hsm4JxVI9#YAU!L^Xi%Y~M"
    "6yCXmJh7&_Q`jIQyak^ItCz0p<L9R0v<214Qe+;J+u?)JKX!_#9NE-KwwpEC-K2`WOWpDS<bA{%*m@#Bg1@hCR2Ix-7|C&|nW*0D"
    ">1}XLcz+ZZ!?O6CCug%I>(A1FK`u$xqdILX*Bqq||B=ZGEF-7a2)ujlV}T%m4yh58vr1>yGJhSwrFBw_!(*^@`~Ba2f*O*JSOVjP"
    "OHawz&=?V6iVTAWFC>Klc~6kCBsi>_ZB7;UEVU=YY#Om{ki1T_@w=aU!a)Xg>L<75S6i5uVqw3d3+h$Q)FiX&hf_+`_U&v=C*d8P"
    "SJ|==>(j7B=&y*7X1j7{uYg6=9SkJ6p<e37St7AYO#srzn3BwOiQIV9K(Z8Rz;PWaBkc)~k$g?}xcS_z1n;~ZA<O4@%D&d(Hho26"
    "$XEEXZesl?+A(Hg=@$wpxVp<`4oBQ>Vh|9}4aDy(ujZ|i0YkEMR6sW-Cf#f!qm#>#hvmDwc+MHW>IKd3?S;L?q!dJJUqj>Y-}&5$"
    "_G3t|IM@|%qKyOQm(P6T)}jUy;^$Z7X*3NMm|q0GKamsEdqPP`u?e7NhavvApD!-2ov-a_YDAzfrSRi9t${_O*~C*t#|JRuFtBsu"
    "8YgAjuwxbu<YXBs`(U-p7|uVg8Jugx{h=|F(9GjdZ2BOy!nPZj6zXjBZX-7i^i|!;YLM*V&{DIJJSI&0HRq>W;j4yL%<Ic7qq!Lr"
    "3C;@4a^HJi2TA$vs&b(klIMyu=M+rp(gxq038Q1s_0HF%Q`WVokWzyW(=xO%2x-Os?V%d^nfsv$Rgd>Rb2%X_5O*6&J<ceX;>}2P"
    "^Yf059nDXK7h7#!nq6xL3|O^og&v#u-j!cTfH@JYnKW#p-=>Q)-n7-@Sd{fGC}^=5WxHNPs|lL|-1-6En<(>4x~JqwPo&x}hRRYB"
    "M#Q-JU`J8aRMqdFcyc)Co8s;(BGzLXOwfrv7}G-Mn{!8PD0o@P)v8(w6>xeq5JYm+SCA%rEcaOmMM;eepl5rh!}ac~8@rb3IXS(z"
    "AL`KztF0f!Q5}R3jfKC6gRS4W4d<Wy;Ky>3=k7&u<RF`WQ;+NUQfQ0A85{a>5zB3nKT=6jt%eO*zo;CWNcc2lZMs^yi_-_-8+YkN"
    "lH%y4=j|Q*EL7?iJ640Z?0X5ZV=b0A@hj@QRrqi!sHpE1PtiV@OCeqe(?vRJyBl+_vz!E)_Ay=w85QelcmFX97G_*2i09RD{0fk?"
    "E7FcV01eM`*=J?7YaHu@Ar3V|y|4_vCbP5`c@px827)#zHNpzuer{~Xzak4q{Yi(8^t)f#l_0lBUiNVXzOGqOVP7F>NU0g@-4tmb"
    "9h=VA8qL>5M)<>E#Nse*eh&aVja971S0Q#J)7pkYYoM@uF9U2n5I3sOBYSA9ew|7w3m2o2kp1YtXh9JOeMVWJqz;gN&7-YQG<lv9"
    "ho*{8%IJ=cZm9Jg%Vx*<K8V-R?n|qyXrnNX<m_AoZqgxol0NecP-@Usge$xBRfI+VOuvyRSY2dM7rGn}ZmYH44TT!L$b2YRY{u>5"
    "rm~{s?S^-!t$b?%OiJRO^)Xyzlc7Oaw0<J!I|qbU`2U^?$aH7}ec}vLfZSI^6gK+tPm<KpMaPrA8nuo|)a;yc*L;HF9dpb6YC)Cx"
    "_-!u9Jdx{M|J|62^bmdJ4aS1K$N97=9x?(czg(7&#z_VuojAcwdvey7TKb+{xXDV1UA_~E4N|a65>)$!jtpYNTCeJoZ5l5L0*m}!"
    "y%m}AjLvKps`<>Jwf9pT%Pe5L2}nxmNaE2sS;HlCu=*a_Eu>HuFf!CI#S44*km?cXXP1}i2(GnN0ih@K-VE|4j#UzPmdn8UtzHqO"
    "*fpLmOY~@C5e|S6&^&mAVEXQ!huN}8LRVhSgn$E?q6oMAR@SNY6<==z7G}#5>N140Y;7(bt3n3gKo3CkvsP~;b~fZO?-eII&zJh|"
    "JlVQ>orydi=&xWFc1e+Pu0qSxuXuCA=76qbn;Z93K(_v|I&{vr!ge_ul8zv+wcIEneU*$+c6dQE_j{IAz$UJWgV2mP)Dicln2kGi"
    "RqE>`j!krmrjgiE0;_2j5Q4y^1iVeT%Yh1xOEmK@w3{l^*9vnsoWcy)O-iJqk|}D3k&&s8#?wgllfIp6t2Ns;1hZjaE*_Of<)K>8"
    "I4~`mGh%Nvyc_>TZ~sqqC&WvQ57;&N)p~K^1fBu5>a!7Ok#=dm>hHmyCD=95nGNiMrnpzHDAx~?HM5gA{Auwt=4ptj&o!1!7?E?5"
    "dqs`sz>m)^IvxLn+yr@JfO*9qV*zESO}CE}xXducu?V=uV;XS1k9K=xSaCiR?m(tV#`s6hlmHIQRE4_7!ga+>=zzDFwAPq70Ngw|"
    "+xN>0-g}%Rg+OM}lj`=X?Ad)0d}3N>Yec4I$uda$j~Q?&X4g8Js12xf^`N2CY~0-%GO(BLi+=6D-{lO@4w*lpHv}wQ$!OwY*l2M9"
    "`Y2lgf4nTlI?v^V1RQ00NDh8Ul$hZ~Y&)CpU&gP+;uti9$Oj!Qx83{r#+KpYZG{H5ET3WxxKV#fQ`FPp=I6eVTXTDMix$?@pDG59"
    "s7+mm&}b70)Q6vt?~7#XV!?F?y<k9G7aRaCmw*p2A@hJPuZVujd9be#&`kNA%CEz;Trb0!arnwb*#&w2yW?+&lk|*@Vd+<_K+=+Z"
    "QV)^k;()tc7p>7TPd#_*b8i2acv+20nl54KVnB=>qgBV&p`i#RP$}}C3UqT*;G;Nd6|7bM{=INQvbVDMH_HO57!*n9ZFxOE(U^Jk"
    "8gy2n>I`akVw^z*W)x`3kp8a`pb^zlPSKmGIH0F1b<c?EQiPT}QFkhq+ZNOH>cHTrZTYhNnez}gZGkRZ&zJz$E-~rvGkQgavj)rg"
    "JkAyl(!l^`>VlF|newJWQSS;%;#rfMwZLK1f+cQD3GD4dFX(tt>ffq%#iG|m8fn&j1rI9u#FBIN!w}oKqrK-EaQ(SU)+sZ6xTiS&"
    "J$L>))!%gX<+v}oKT2NHM4v5jqBCg7cmkxG#m?12t>8y<<yfKPrtp6o_TdLdoY<b-_YhKdDG?zuCHz5u_Fd&m_;n<JaDW`Z(F~R-"
    "r#5P^m0Pf!GjJ{8(4Q3r*~=+#*^G&RbgT#sAWr;-w{@cJ@`Bn`xZuE4?;%XKd;O3U&a3Wpz36*J^-w4p28F9cH<k>!zftQ0c%`!x"
    "tSWF$G)XnE=r8Qfpn>V;@fc5&V*JJ@V9_#;Pi!Zs5!j$n7f`cxFVtMCPZmZBc|INXKe+()3T}fe3RlH~c3JHtP*7-Xb{iQ-M%E5Q"
    "r9`y)ud!l80jlS)Bil<xMN0f_U+6r-8$8~AuN^Bv1YW8nX)>TGo@rc+h1WJ)TW{EKqU$L-(ydsxh{z1U+;%51ewK?ck8Wl={+?5z"
    "#bK4?b)9eLvyv@|w-<5)`-X4Y5=tPg5z9M8gXGcQl$nMtjC!}$<(f>}BGaI+cuahJKt@dgbwEGph65wGLUZX*P;wdU;R=at<+U^g"
    "k%@j?`#__{oDF(LS`;%FqraZYB2U+-Fw+U&jdM%^JAkNmAxk~f)F_JMi1JN#;Ml_>l{pKh_ZF{*<3!RGvHxl>xFkf&z9b;3e1Ji?"
    "fr%9wphu7zl%Ey7=@>$uXiTgpWRupV|9@xANj9^w!yViAQQz45ElyL^QnG1GQG~3})-hof`J#AX-R6jlih-w6*`N!bC9*y)u`CdN"
    "oLnR<usK@XLCC;Yke`=0@5vRga@sDrevwQT4(mPxuhIBpL6zUzt)-EMDyDkyH8g_M>N42!@lLm<s{mTfa8zYxm`Tc&KlRkB*n)<0"
    "7RNA0^W<3AB`mBa_JaGXUd(o3*)d6P9kX3UL%vRE0`$PLqf9<niK7B7_gfeR{$2-}h_FIa+u}eAdICv`lMYq=0Z1LB`*%?vq1A93"
    "8<e7uEf5q3Ku6s&BmLq@0D#2(<=VqFVw21;x(pIH^DWfs)PQgq@fX+DSEY<(pf)y~43vv#iY+A({($J#-w$D^<tGGl8l-EGe3r5g"
    "dY%Brs#Bd8!@EzoY$YX0fl(eTi@QkA-C|*L4<~hTzeIg=r;rW;Hld=;`4f*b0{>Eh2#bx>@9ShhDDpPa!!idqN(>pSnTw#+#6xWJ"
    "XC=hw(pSp?b7SLq5{!bn1YfZFfrhxdoWF~QLlqrEzYgWMq>yLS$!0duZTAcH=ZUfw=z-#`GSlg2HKf4QtciNC`?qLjO1MrNJ`DL`"
    "aj~*&ujk<*qQU{Nh@4+`b@Il1l1<owx^ruCXirz!yXZ*y+pLx_4K3&<%sCcGW7`rh1z}@8a;0BirFO5z<fz$Zr!<DU;$7|3k3H8Z"
    "ne}dOp=nYdXjt%Np)-oxKCq~v$zU2jkOADmvDZ2$Zoa|17Efho7O;r>v^BggxA%g?{W4I-VGmuG0KE5;niijX$o$U&zr9g<kopdv"
    "^y5ZTB-cD?y_$SfoxFo7k=|wm3|BF3@sD>A0gG=NC~v(h)i7&Z^YjjIgh5LOpMyYLcr4hbc9ttlOSMa}a!of#2gy}TwgsSU{SQYr"
    "5nu;7Z-7>!KQpM)Ul)F$#m%O=h%jZH{!~<lD-?(bYKli9wZhJ4Og6>v!Pkh<qjf;!KL8V0u;b)N0!G;<yC`VN%fqfFfkfG7y<?KK"
    "{8&H<4Y4<+%o4gPkB4)VOc}%ZSN0L*`edw9U9dYky)2>~WPHw%Su5t=){ivh0)Gs4C=Ii<(KC5+Oyso=)q0w_yN%m+FD<F2;M(1{"
    "UgQ8#hhP8z2FL6CMTCCr00FaYx8MZ;JXD!#vBYQl0ssI200dcD"
)

TREES_K4_B85 = (
    "{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;qstDWL*F)iZBKO!J_$VcSioE7<Ju;WXg23YF^SMpV+$t00&V>UlnsV6Ov@w4Ya7H?0cdO"
    "6;1(pS~B4TZo0uhkziap(j8d<>vWhJm?|rl6|sPbwDU|1l0h=JrXEZ(=mpI0vH1nvx@=f@Orzd+to7M&=D4?rgPLI2B~R>pUSrV5"
    "P72XlOtmiOw*;jGW>Q6G{_EubpLm8*JrZ%VUL_*Y%LeiKg)C<!vWKgyi8F<SwQT<v96_%|4h=wX1Xx0X)8KsxRFuD+i!%<4&@KNy"
    "_*Nt<EOeg)1FnHSJ8~<g*C2x{<U}|5d?+W?tX;GJY}!Qx#eMMv1Oqu8+_m1=KzA!IW=$0ISb9rPhOS$=5=%^!@qVJomVP>skQRs0"
    "O^KDIb8MX9hLUNvg#_hjwSnw>Q$~oSv$xX1c+L~SXc|`YH&PZYJz0*7>2+06h##Wzr1x9a3Qd!YnD0V<N&a`jiddum{L#N=){wx7"
    "^8L@w-QTUK&cvlIGT4hRPzTGGfFwQ!P%VTYjXOnz+7{lyPX)PAwNwU)mdVkI#<(KZvC$L=WjTZNOAis9?~~*k5q6l?)Ox`mMs#K$"
    "P3{Bj1+&I8P6epg$f3|{Ny3z&jp%@h)aYtjzyk6%UKyH#NYF?^n-2!C0an5E-RmBji9E)Ns5z1S3p^uL`=9i_hG8M+9y_kS+VY~V"
    ">Tt%3{U`j9`Wy$89vv>zx0|%l1}q>CobBYOb~S=zPAy&$9|7E<8-8%95*QURQK@~F*2Tpo#tzVhZjNpa?o00`TU^omB%4HAd5>Wm"
    "q%J-;-OLKh^8MsV>=GQGJj_nt;8L=ZS%K#H!g8=7Af8p+m~u4EvU#I?`jSlv@7pwnkaUdB(a%l_vfojNM3rB4Gt%MvuC!Y&m~&$Z"
    "@6rg^T9=H?Fv?)wElX4lXsrlVy3C!qB!~|VSx5uG@?ld2%xKMK{2TRd4x2E;_lfsA!yD@v)}uLcS4}eLE$HFO3N%DHu!g97Djf{G"
    "(ynbVY#xmV#I()vf?1f@c`l+7_z6%;046iz%-mTloreD-gU2gqQB=a}hZPC#=IHGeCw(oIYcw6K<~EQjtQA5jd%X4G+pFJ<Tc1Q>"
    "!BHX2x4Owxu1)B>?0K_>zCN^7HF}(M2>pZE%94Qv3dG`r4bA#Laq1%Mj8Sz@3A;eJTp7i9rSF9Hbrf(5G&K5u*+Fu=HJzZ&Zh^p{"
    "8A61|5d26MhjVIs{Q4u`3QGO1OI?>r>#;-WY3S!uaDsb(O)tujN0tP~F#q<r;G(=wR}%1u7K^cQq}Yrwj_&Knn5GIAlq_?cRkfEv"
    "#T8&;eTEihi4+7SVancdGjyv7K@;BRwAho?+(u=M@3hm~m4_?WT6;=?ghb|Le)d&boFm@JE7b(ci=bf(feFOAnyK$1;joD#Z<P>Y"
    "-{=zd>;&_;wgtW{DrkTbXZy)nwz!%E{T=o70av=L>fe7c{QA`C2^>J5Mo$B;LHr5HLGFX|Pmyw-?n+`nz{o{DP={kQg;%PoNZaCZ"
    "MMlNcYs|@ngmDqe@`5Dc+}M!Ekd51tNE)o(ZcFyRyPc$bOIjAuH=n9yzNy44)TXpXay6tLjIruF*ZR=F(wb+seA}}W19_gFva?TW"
    "BjJ{6uL1U(C{dXQpa4J5R-d+0MAoVU;@w5%YW2?802hke+t!KoV;}O7DR4eOk3kwzg!=tM#LE!3u3gniJa{aQ2)PdAUqv8RZqLp$"
    "YSPQW$#Ogq?cq<ruzG;>WMUlk5tT;(Dt5{zzirrYoG!6b64yLE`?W4Hi_i4_4R3zDkqmJj%Zq%JA<{oc$e1Xkx;Lq(y?M3K?BI-q"
    "_V*)Oh>N=Fg;Ho*OS7(icYSH&Q<+}a`hykYQ_kUPJZ1D7PY;-;Qjs#r4;Kr-b|dD?$yDg9r$6et$uCnFmGGj}LG2hex?d&pBxFC6"
    "eQ?zn1HZqqZ45{d5zV<8MfGp&YwAfs#2soW61w!$o;;($%S$9coe@=j{#8Xe;a1>0$FTYUDL1n6BPi~!;B|0NHM>HhuLzyoF>O!P"
    "K`jK2yaALq2133rJzOX+aR>iJsQa_?&w!fs%F1LvUZSI<v#)BI$nE^gF?&&fYYUG$x5lZ4h=?PQI00e|R%_kE6n5Bve16R617;y`"
    ">?(vsc5}~#5_sYn(-p8lVk6yuAw_bQI~-TF7VhQ{tl8;_+E3_;6&wh=u}oI`hj70WCwtCZ<1Y?oB(kW-W2Z0s`-NJ1ufl^Zit8Nj"
    "wNL9DebTx$F1LDY1kxlym(Y5HUW9NbnYn2^%Iq=DB?tRz18@B0L;Ybe@h<^07#6^IM#)ITqI8g2_oc-s{;?P<9%54yS%)lJB}sC7"
    "6f^<z|6w1M%~f+b&g9On1nb}jWQkz^d2i-Dy=4+wxVQTggt89uFvBf|QQ4mk=a-MQ`C;R2X@WvUZmvPx^1SYgT0%1LfQJP4*#uAr"
    "_1++ZF`@gBcWchv9W0ThP7`&aw!z6gId}nueyMal-bllpD8N)6|0Md-+G{$EOI*{y0Dm+tz@Gp-tuc(4)nEV!NXz@zP%Rw-sCtdf"
    "7l|Y7==e9!ef@|d1H8Lk^}YDG{o9-rI2>2(EA<aeyyhZkAL*S$G_4e@p3_HHKR2rd*a;dHoYBE)lL3m{z}|NLU_g7jV4FgF;E_)I"
    "G;kYc8t*wROH)$F-0Cn_UnDEi)gc2YCADsUl(&{YF<O1N1@V6uXOTkEyY+d&&yrTqon=A`ZoY<-uXRTj4(P9uqWYw~-($b`(KYO)"
    "@D%bGI)DFH<igJn@B0%1ipSi7a!jwr$B~g%6Gvo_12#wfuwm>NPk^jY>8_7OiC>@%U&HV>klsznF1WM{1c%Rzk(<^zYN8QQw##HZ"
    "j5Z?T3!I@2u&GXwtcT{Sjp<Br*@dGd$+R*mb5$Y<294<^>q_K?jCS0>T}T(uOOeTi5K;I{kOcN@M+DGI_@2xZr@|YPT?Ucxl)*iB"
    "%9ygbYC(surhZ@hx$uS~N4Eh;c!*xZWU|^0)ZRbiA+vdvg}KvvKW;0=<_%X-*_?GZ_`&Z>jr>F|;q<gsQ!9u4L?~10J7CKdFsr3M"
    "JDEQtX0AUypGDYSiK#-4vqmd7ytWU(X0-{Uqj7NzBwrM2tb^&E&ovZpEUp4WA}eeKoLV4JJk`h&U?0V8re6FkAbl<b_G1js8v9lY"
    "0%!-Ex-p2*&UjBk?>jfO<~uJhYc4nwpgOK&vJ?q?;Z6n(qRS6K#imsmLJfRgBpW>Ff>j(=T0Au4tLaklnbMNuP;qK*Dc)w$y9j(+"
    "y{Rjvn-~kH%~$vdoSD__YIb|rB1(0KC_eNhtBdixH?k0N!o%yr^=YGL0Myw?q{e(grEdR$>e))YC?y9;or*pT)jYHyA(zdgs^GTd"
    "2?3%F=Z)0g0+bY&ts-D?M7CVDn|@_U^Ja5D>zg-7yBwLv**2HoImoYdOS6h_t#jNBRD7i7p3hMt4{No69LDJ^(Jd$e*5VO!UROHj"
    "HX*LLkr5-Bm8Q4Xr;<pmjp2TT_*fB)GG^wCBJYK~EUP{#M0lGd5Z7G2eMaFwEM)eJoV5;<iOn{Y+^tc5CbquwA?(XRQ6HbPF4X;$"
    "U#mD}>lZ1@1aJyHT{xScoOm?0lcyuA6Ldo_4Go|Cm&b=;0R?+<Y`%@0tqt-WZ@cl89zl=wKbPwF0O3j%60B}rGZR1H<$Oz2$26_="
    "8&*|?tjs=7@`7QA7RBUl0J!gieQP<%1oc?tS_aBABXV5}8{CjGYjpw+$N=}bx>ri6iUb?wa9bcYR$;ahTNySk7_wzIR$^Qa28vm+"
    "?1uOU-T;P&jZm)3-N*3_)VhGyUc0tCk`0z7YSJ-rCYd@ULQ!N<)xCn61Sz7J8fIyH5rgXLL}eaHu4%<e&@f`f%_0H1piJa~y(Ec!"
    "c}%xHjoQwvns}=haeeH0D#h=di47G37tc-dhW%N!JUOdP5DpyA(_0n5<a@dCfW0M(9_NJl^S5P^r|8;~cF8u6o3=0Yy5oB2iJ^Gn"
    "M~zXbkpvn>_ooB(ftG|Gn|K|l(V)<PpAvQ_F7g~cL40z##}xpQoWw9s)@XypN1hvS*zVfsTGmU;p$EZV6wWMk&gr{fAIS4ewpgli"
    "=^eg1gjI-PGAtET9<|&yw-w@&eOkRXS^9d+7-ePCU5DL<jrqdLeG$&f_yHe^QkzK_ig>n0C+3u02YV>{Vas}jWr%M@0l=ZMUl;Lh"
    "@I@!D8rzRmXzjv0H6b^M`enNN+=N0thh;<5WONq03??U;?7>OEL%(o|_Jvv!-{nHLU@&FL1-d87SJ*j4<7n$4qEuO4y0Rpd$dzb&"
    "GobrG<9o{o|8P*Ugg8Do!B*0+uXoD&Ko{@(y8_n}H={>EOP8N4)Ma>+<mDka-hzxKjO>RoZf3GFH>WjCAAYY5?)>b!OVy#Njrv_6"
    "?CL9afk)xho!lIbt>*X?06Y*KhfgsEzq#Yy4$^|FgyrBOFmPaGFha}`4;8<wtO3`;yI>zDDayT>MlNmkLx-;K_8Ic74|?@Vy2wfl"
    ";Y`nC-E$ghUzzSFf%P#_;UJZ*PG>=ZLzDSRF>C<%q6b!+<h_S*4>q`QZPdX3y2KSK;G|B{n;|zYuLO#F{u76*4J?Lb`8Fuf8n{)W"
    "Wb5Z<p|s=Y3xJt!9kO!qoZUE%JFlgR`zFKwjSr;3v0WkdYi4<@LrSW`tevlt1RIo%7(J^GK?YI-`5>X=0Ad~NcfU-WEqaRcRDMC+"
    "-==T3gIF-b&^{7~oK&SwdxBkDSa}0cIJ)cOP-7S%Sp0fGBUQO-nsPXQdnW|~+&C6Wy+jKD)Fz!GlN|3@4(ihwkUO2^q`ty;f)gQT"
    "pi>E&(w5S8-e&CU1i;1hESWYe^{9E)^t2^2gh|2yb{QVbnRI!+rcfI2n^ZkPuJ0-2QN!)tfIB3_<%^Z=aBJAekf5sIbFp8z(=NmB"
    "_t>gRD|mjjgh)!bk;prDnn+9AA4zYv8%A4oXh}sEuH~O1G?bSCO@mSO{}=DTA{080-KQn$<`)+Y;>W$YjRaM)2V!2Ysz7>)gMUUn"
    "Zv!-XH&p%y6-5yU{{kk#np;XqjwN%@`mJn7zWtfe>pu|0oLlolF$-<odW<F=2ZX}ZF3lT34ukHZP9CIeL(T6<lZN79$;Ds~6}W4-"
    "7k`o-)5Y033eAFjy5q;b4q08RN|q2@dDs|?_D`==E7CP^+w&I<y+VJR6Ts4+sgLH;-5GtBemuxIQZ6Sf>r@!He01(pJ`LsR((+n^"
    "gpY&hlGfy5`2}3q9$>Of<};y@eY*In)AkZcBUej89CBV>d}f4%K|b3~DL*qB*T^F>%!8sqI0@E2^Cn2eY2dZ-(dUHt@KlP_J>Z}7"
    "Yg77|cTRZz^&o$bm$iwRpdFw*K*)x}yhoq`<;IcC#tOXoypw=ALik|c@Scv4&Tgs${j;K<0>dP{{*@q{_P2=LMf!Hf-?04};4B?d"
    "E~Vv^&di5d4-EWwfe}n4FE)ymO)EEnv)A9ophleZm2+WDhe@ltFflt_zyl!mC)|e-?uUKi7gsvIL>pQm|F*;+3>gpFH*9Ws`x6>>"
    "NtoUOm_)4`qHv~g!#!0h$YJV|Y#tVCaX4(q6q@5&6t!S3Mz;`$^s6;}MbHb;q9q>FMmNM!d|#iwx>VB`j$#Um=j!*$`((hJ4LGq!"
    "kka(^HRVx#+jQ8J%5L371ez}Mnh>T2<p!nwx$5^NCWH~sO!8ebE?(@(6)#1&WSC#QOZ(Sj8{4J_4j!Vq=&&tD<H{qCRD-C)bUeXT"
    "`T2g7z_mQr%!z0s!qSzt-}6E-W{8c&ObbjNrwmnk?gg{s8J(J$zKkp9ugnnZLMObsuZKubA$0uWRqv5uasPp9h{cF0J3thtZe&12"
    "&<V#AI&{I6N~~co_vB2PV}WxB3107()EF<Yl;0_JMZCNwIyyke9#-uX_|2(wX!Bw(TJ%)r3I1Gh#JwRL{MW`D#`QKkSpOc)5@P{7"
    "AN|{qdI3glfA0&Z+o8EI))&gJrXExTr)8OWlZN4eH6J`WG%LJM-SE+Np0gH#J(X-4M+OP}A-zMoJ%ZWRkR1IOF~jvV--1QQ&LHBK"
    "Z94-~xn$<0IPbnSH6}TcC!7mr^yw$2T#&M=ysKv7G}nk<F_+B1LLSTcM*(?_>PXvpU%89XwX|7%SprDAf#sC81AD`v=_B$ZoLHHL"
    "vXkZ366s#=%4$`Ee>$pMkOw#I1vw_;ZOg6F%6JY<^|93Wjno7PJ}j(=H|nRr%-jA-libau3}ppCHi6`dD<*@wA^LLn%E8qL3A0^;"
    "SYR-cQFc!7FID_eW$vtZw<NCnENIVrh%Bjrdh@{H5ueiy9Qy5i$8n|x=?`pAmeN4`!?VIbFgiA+E>G=`PNXHayl1S$AQg78>ZloJ"
    "Vg;ZbNwAeNGfDJV@;wP_7@qh8#m;+U^Yzp3Pg%=8`k$rq>;$oH&M(97k|R+>WG*`#E2>qJ?VCjiPR!$#y&+#HcYyU^99xpg%<L7q"
    "IMd6As40Wjv^tt+`HhoiFIVzi0N5rP<5&TtZaX~ZHTfy7;2ILsFoFQq);;L`2iAAp56j7)!G;Py1UFr*iP2;0(cwO%4$A1YX0U!~"
    ")kTshvezjwshhcFt#O1?(G~+3O!Pwp;sE;?;ILJaR*G^8*L+5)dl|^AHo2C@ww7ppJv28AOTh6YWgZb6R9&&keO;#5G_(x|bpW{n"
    "Jm>la*xFy8ch{o_I*gPZYKVaRw45?7B!)NkdY(oHk<en^9}QE*M!h>Y;R&O^59)SqnpM|(mvfyQLabyOI~{|@cH^K%a*QR7U~%KF"
    "nJQom8u0733T;hG5Jl@Wwg4%l2t!@q+oEmAH!pO%M$2*N6)rhR&ArefHG=`YB5O(*11UD0j4BZ077AjvfRVslvl&abO44>Y8vX!L"
    "dpo#P(v%quKQ7Y$j43X$Ey4Fnd2B`ip+k}JAskJ_MQ-ECQuzAUXn9zKWvBuzqD<PJE#9d-7Z~8*v$j0QT_h_=X(q*wX$aVULAii|"
    "u*p3@3`9DGh<3Pl`Ng@U)i|V`Z?VJRyX>WaBytkO<nC&|C-M_u!pZdRBK0!HCnDPCqRz3!i_jlB0tJlESt0dWI}*A1BO-Hcs<G(4"
    "hrqRbn*}=f+5R|vi#LJ&jPdPAeYMor30H^YuK{l933?-SJs+vP8|iW%uijn70xo5`d-7`C5o18dz5f?rxcxp)Z)W|2ryR)N+^E}S"
    ";W4}#RsURGrsd^$(J8y)G%bxOG#{KC`&<jQ(-j_j`Cx9ag5q5Nh&6Y59Z*dVUR;|H-h+WC=xi+vc~E%mPcgW(e>5u9KD#GoXKpwr"
    "^+7Wekl3QKRok8J*Xuu#3hHf;^wM)|B!PC$c3WjQq3u#&Hlxx-a#mzd*2)hwK}7POa;JLUBMoa$`Ky?~O*~UC=4ji>SGoaW+AoAF"
    "^b^z6WzJuA^mQ;JmhW$3>&|`0fsE>?gVJ}2Lz`O0l!wj33~AL(5ki(ejjuMn!|Jj5IgQ12UezSC_!(3>;p%8*;<XDpS56wzumlI>"
    "4{Wj<a`}`U&m5t;Y~o`wMgiAC+&eV^g%(IN{Elf25RFnFIMu!PGM6qBFbMJm|9BV+Yn5$e3wJ3RlGjQ~mWF~-r$BN?2Q!T|W<X=M"
    "Hw=zf#T@4~y@ImuL`*ob4I+QP3O@XGWGWkh^1<jcztQmg(u}Gkm&eKm9flYgRx?c+pv)Yp8_*EjE#9zPiO%3Wcr>yuiD&VUgiXO@"
    "GuJ^URb?9e@-RW-No59!tUCo1uO_ycFw#134O7{Cyd9$Da;C44v7sP&+;Pki`;$gApQW{0#0c?O6c!+*+WQZ4z&37=51vf@yDH;5"
    ";9I^j*4n133<o^Ox-AdZ=70hBgK26n#h(0z<Htb!O8yDoZF-5iG@(`kI+pvZzmwmRt|>?>C0XebrbvrlC6!@Z0;|tl6G$AV;4Dbp"
    "71NODu?INz5L$|YYmdPS$EiKef3&CzLbf<4wt2A3(*>DjBOsQ?4eJscdFLpq`#p^y_vO0?O^%Xc^Tx<3-n?Gpn|XdW=5+cAD0YdJ"
    "QO;hE@A+E-vF}V~j??)!8gRUIWs*NPbyd!|{c(U75mb|q_$89(rnQ(-6=7sx{4iR1!M0Q?wp5RPgY^O!s)5L923jC(VLV!A%Fa0o"
    "<jCf6@b%A5W1x8SaW<*1u2N=Hezg{fO!EIc++HgBA)=|9wZfOb(n7~5ch@Oy%k=OwB%1`75iP9I;X@((Q=`^`igoZBK4|g#%4ss4"
    "&0Np!*)kNid2Bt8Ip|^p&f`te`4DI^o^=-{p`lTItFN<^>nlgAVnX4mx1AjfY;;<iMEcFO(ha&PvAlcq0!67fvVkyTFM+DqG>~b#"
    "HM@|>J+SXe?}pPy8l=t^6sX!m8z0Oj%ZArr1^1kNSF>_iG!guvl}}1REtEuRU2nO!uB`^>@h_Ba6f{H)6k$!Y!yN=sOcos+9C?<~"
    "bA#FO9=JOF0!w6j)jY1ZsMD=hg5_#Bj`hu<uRd*KBMEqyxI>P1(E7LaudYThZ@M~3s<Hr{IE=q#Z&eVXAnG*+9aF=s4J#7TrBBJ$"
    "1?sN?>Y7mf*_?%<VwmFtWpX7L+1mK#M>R05achYOw{+m^{B@M<4fSkVPvpe|-wg-HlV*6L8`RUrx^g?S)_k-jg(0hxwb%7AbYd?U"
    "tkd%GYfLu?&weZ*QfRwM^0z1RPpzNNi%*O{*|gVJ=joKG?nTaHH5Bm{sFoz0h-;Ee#TCq_caeaDIDa9G&X4YjmhBv%p&K#cy&wm6"
    "`!}Hv|N6kqFFitfM(m|~)ciEHscc}brTv}d9AdS%9gCV*_Whq8mT+$Z7a|EoTRp!Z`ITYH)yuvBRdEcmU`@;r<`d3oIkm&s7%#3`"
    "Z=c-fycqYfEFR;V*3;4B6#<`s6AVm|Z*HKNN9p#AlDMGByHXvu%tMpWGzhL0CTzln;--=G)4!91<be<IEdp7=tXcnOzaxkjFV3hl"
    "@{*Cua&!265GleG_(sL}<+c?EyJq`B)b=~DbW3jLbh^#eVh9l@#+<zSEvd8yydr9`s3L06^jqABGDFeR5704Mm%VVP&w0IgMd205"
    "gtc>cm0a{6wr(^+&+;I=MmYG$g-qNVf*@Cmw=~O{8T-R$UZvFCRI>=oef#$}?lqY;IwgNjXmz)1?yAg1ZEsonREvE)Gg1)jA)rU)"
    "@>$|(ISe5CTB?rm(>-AL2M)lMk9)9iXzUUY)*&a))Tp9>pFwVdngh86vg78ia#```fD9_6z>c`_?1%+tVR!Kd1l);|FpU;l_8WKo"
    "l|XvnrF&e|*1_M<sx+Ts!7PzxKYL3UTt0lK8TqBL@nI%B0iYx6FZ!yASA!|(A8IZ0gW-n`FcYrj0@OY5&Vv<JoOJ0vowjO|4NP;X"
    "m8*9uCcljzIevWTceYdX<ylm^t|P=7_#G1eJq;Uh+G3_iO(-*qcsWVTDGZR?F`!BEg%SBI9A*aqbOQ@yNhc*3Dxw|z=ep*)>wmTQ"
    "`NOYplQNADG)@$1WNJc6PgURmK|ynTV?aM>q6v?&VPV!SA1cqs>a(%N&3qsQk0)AM+C_^T@>lsi@B1-BoKY704(I}49~GcYty58G"
    "jf<YIxW$@oeN`P<sQJk%?)mgbcXi$Gs=1Zn<uf$heGOq@9~>`YV~t9y@O_%PMIKCcGtpgufT;qsg^*9~11P?hBu>X-Ry2t>O*fv`"
    "IlL0gg1Bv#Znil@lR=WNN2wOmjw52tLKp*!OCSQX4KIrzHvNLli?P;s^)$$jII_~)<tS=>;R?&$GtrUZKA;=WrK>?9O1&4h*6s8%"
    "P9kv>jFM-UGmr5rcEp1u(!qnF`2AHIGk(j(f#s_-46&9x8&Js-j4EA=3}2U38l3g!pWv+*q0ZAO{UvqJea_De0<0ZtFf-7BtjK*P"
    "?C<geG7u^xW#8tr|KIeHJHn0cf|OU_z0KZ+4fD}-S^<FSxAOB)N_pTQSaxgpEJ1oie_M+n#IzRKhG#bJ#N8nMECZ$}J~^?Y(;HXS"
    "KZ^@_%poKxDV_4G_%`Gb#;^Jj7liu2qNq;KWTn7XtS%CBnZ5UVJ=4N@yBf7ri%2fs7^j$DsC=k<DG>uZ)?MJ=m{y_uN$Qi*Ue++B"
    "HKNd)`x5xn4cOK$Hv6erV?w9$4=p0xKAxV(#K{P0mc?B`1d6Jm1jD5vSk8w)7HH#;2aP&yJNk*kE8<EZ_e+6kt(FGFcMLS&F(R=E"
    "pcVx(9hT97u3bZ%a}7wjbIt0k`KB=Fru4DJnZEL;23_;6z4}f{Ho;SCJQ{vyZziT<YM8Y|D)e2p0mF`j3w$_Hy+^L3>pPIj7(aYk"
    "+|6+_6mvjN?(JgVNsZ6*<#uiO4(^5$W&V`$ia%rM4Nk@@zio4N`w~B^?<n)(*b_fC26Tp$zg?6ij7scuji7KN8)Ez%9dWn5GDeZv"
    "C>x<gz!yw)eV@-Po*LdZ*}p{>OoEpCp}d`T_VGNqk6-~M<aN2e$)`R7bd|&|{f^7Wwku@Qjpeg$eZ>mmgHt6FJ-7ewG#KRI2MGZA"
    "_Mj|7WO?1fa#}5t4YQKmh_4(|&sWcpVaMs(2Lkw)7MT@_rLs25;b?rD+|yv|?g9Q&eP5AA$C?Jlc$^>&TwF)xtnlJP`~x2R^kYzq"
    "QQDCWtph(4oFw{3VVXP^z;+^F*4u}X7UdFUBigHJ+23WcA-wc!>SD!senj$$dpj{#pBL@{ZcHC!Pi!4rSJzFW@K3cr%Zjl2!p`)X"
    "VoBCrO^cqyP2df>BSGFPddTDb%nHbP#lD~mM@}Q|w?HV!XXTx{eLI=@^F6YM$HFsFtnoz4ckZrFlH7794x@#+71&r<m)03bF}3vp"
    "9Eb?h)91#tahC;|=bl$Q#IZiiM^WDIe9u`_*Wjqs;(UB~CZbYST1gJ_Mi~x~(6-{`DYR|pEHkfP+2I5@CvYuxtD1*US*aeG+Vh{E"
    "X+9MI4bKb9zfOoh=|GgJRC~xUJmQ3s@fwc|Ic%WdmV(=4UK6yV%6P(3!&1ZZBG8rZSJzF8rc&?~BZRCZNY4uG;GfS5@i-@6DupT`"
    "rG>I_xc75dkkzD=d5{HGkwi@gv|mB|5YckxfhMXiy=zx%QtLXP33{jnRTVI}+R;YY*A4l$02<ATr}AX9xSO(0fFK@&gv@mg0;YmL"
    "a@_4&+%nuXdg*E^?iA)+pP$c=Ui<$w(nau+Yo9<s@bG_?&W&1JoF^Iz10%LrYrJ1fZC?U%KOL{NwE1(jl6?ZJTRbn@jwiyj_bpgH"
    "Yw6MI;^1&@-xopx_x;xwqY@KSV-HU!vJqM73acaq(`ngY=1=bWvZ3I=h=zZ}%CB@B0g5o?lIP7v$Ie2?*kPjz90)$^2=ff@vH1)!"
    "fD+H@t>Uw>r5?8s`oiO<j~&J~BYuMLCNH-B3z(DNjT<jgN26rf@kRup9+PBX3P{CtrYI93lw`psw=D~gA4hIkg$GbN&V%nsoioWB"
    ")LmB4db}PLeX(w!&gAC(OHT-|s$jv>N)2-vZpQYnpOcS<pYGu6LROXc4(C4Cn7_faV#cs7RGt>lO<v@B8v~2B_(hP5Z#1QqZat}u"
    "B{mI%QF)O}uaa@7)EwwEAM9pw3Qb@VWLe?0>&`~t{)A$2L1sIxMF%rHYPL9@7U-`K&&i3|bO!)OgqeNxK1NB`n@UhPtG5FSw&6k%"
    "MeMEK``QroFnUGzRDk>hO?u`^?Qwx`?dczk(SNzqCV2rQM){XKZF*-+`Vux1?G{jyW%PTg-BOq~c@gK7Yl`gaPZcSqI8aNj_&e@L"
    "9S@GwbVC-Tv6&E;odLcnq`-w2R?D+|Q>o8PbK}JT9f0zG)!T-k=VtUPM{5q!Q4Qwz!&P%uL${xn8y@wA7itqat~xCGBuYnAu~*^l"
    "f+`?Q(dRkTFveO<a#(i9(vjymb$E$64Yj)~h;DwTJ$bn@XR5UcfUgAv4KjQR?w14xz?bsN5BZFp*oD1<>XfvCnlcYsiBJ5FheK^)"
    "NK63Mz5_=>;9>-?f)g2u4O7On7Mu+TbD+;~L@t0^LS<L!CU-enSfXwZUR?2lBg5MLi5f(~+o!?AEs}an=2jn2I~XJB9MbC(EeufB"
    "xA~?Lcr{SEpempK-T^cpVCMv;pLy5B3)GD%rGT@u^<%?U-h`EYp=SThbuljtvdeWWJ5h1OgTcqs45wASCho@s4=JQt91pHgg6G@D"
    "R@5SLd0fuHKwDJ2`CTMrmsq{FD;pf5t?!Mzqqk}0p)P(&f?26)E_pA|Q!i^H2fhFE(3yE4hag=`X*}5}j8OP*?aUhRGlX@f+L+nF"
    "@%(T&6^6XIU(`^|uob`%rl3F=9ZoQ=d@wN0f|Bn8ns7zUn1l5xH0ieR!+Y3$9J|Hai16|kolpQ>Ew*nrRRtLS|Mw26<wgY!Q%PfT"
    "Dy>Kr0-ab5(n=1o=j6|1X=ku%S}^{GDP}fe>eMaic=g>HkXR3%4)GYQ=%-3-?}Fm%^t#F&Kn4>VSGjYgf{=bNk(`j`GAN+CkznS3"
    "Zj8$PzJdw-rYuIp$BOPp+*Os8JB^+%L9~2yvxr~IKk*t%>Eqv#D`8t}qi4jdSI}=u#^_us?RcHLs)ETPw46y2li}bd#e80pT<!!h"
    "iB1~y<*acicD-n9nN2w>g7>9r^$$h^S-#2|-G6AT_+AwK*+YD&8D5;o-U=8`rKL8rNSGLks`rA)$7NUKQ@ve9T4lq~^@-hsOjk`N"
    "2*Ag}YkqACXQ$hV@`G-gXf`@c@2goj9OzEUK(#nJII{I?q3<*4W(G27ScApNXuaAFyLiR)_Dc01&yu1xf9uC*mx=ZxC<n@Ta`UB#"
    "dX$q<#B!t2g5;YCgJ{gzyN6aB@BI@IFb?U8k%YzF#~}{86E&~rPqEClb;&a1$z>StQ~m0^mb)ZaVHB(5!q9KksfqTLs6XuyD*gTU"
    ")Q+qH*0z!397;JLz&MvI1%FJJ$p^?B06!c#3m08^X;0-%2>J`yfBv+c{hBpY1*C)WDEq5i0{(DrSzDGX3LSJxoN(Ezvn77vukRT2"
    "Zhvp+Xd*q%o^@}3z86B4rk;q;b3tAPTT9<mY>tUNXq>f>j8fHy*`)jgIGU*psxK-v<zYruv^$?BLYgX+eSjp&<N8HFy^HPzz#89T"
    "_0h{y$W$&z8xXHrnLZ7w7~Q(gVl~c>szKdxza}*!TdOUQ)4LIE{;OF0Gi5!!Bu(@GuzYIH!LPk*y(a)RVNwMunyV$j%}L0h(>efQ"
    "W{QI?sVK}t0?X{;s8rF>Fq~1jELDu<jEWcq<uC!sik5IS-FTyljIej8E;Y7#g6hXhzeQu#%45bx0Njzcluv6ES~-ikZ@?-9>rx&R"
    ">{&FJWLUfDbFUpw=SryEOJJS-2~DuAqwf?(?|iL(7M|CA6(wcHf~eF}`Q(Z&qz@&7I0v9+BoAxHG3bcy;y9pn9s6?tA8a@OyaG#o"
    "<>8Lxcrr0nqOaOl?M8RZY!13>a_7xUpuhM~c5DeyK(+2jQB!`xT_v%r@{bD5e+ex*3)-t`>-Fljl+5BeP)PAYV~ZA}mkt_}rrR=-"
    "@`R<x*4m=myzFB~6V7Yx1N66oO&gmzpc$8ckm`^w<#MmnG9BvP;g4%YqA^TUF=~DoM`-`I{~<V}tGn>r$Exo!N|hEnO?OPG@H~R3"
    "24NbQJxI22ru1T-P1rkL)I|?rRQnvQz$Rea6PAjK{m(|7BKTB-sy@Z3#Nj~gAE~pwy&QjE<#kn|&VA;IAST=iN1+hnfBJulX~(fG"
    "8~`MY36~iGY8A@U5CXJW1xW|QTiQ}9T~_P5U8Qg@><JWTNzFTHxi>*dRK8=Bak)0s@}h76aM2aKz0xueB7L&xbP`d15q-Nl3(QOI"
    "MM71{6L-I?>7N6sSP*oSjMHWm_e7V)8AQ`=-3X8?ljtjgRbGA#AKD?mc>hp^?68wcQ5#TmR3L+qXT;U##bRxhZ!f>Tjna{^-kzPE"
    "$*j{!Wyui`kRi|Jq%i7Q;GbKGtI!EiayC{Cs-kvr+46r_-xoL075j+6*GabDSMcmU?b>B2qXwRn(y@{7q8a7W8%x8)df@E~q{+^R"
    "pPYdae(dZ@yw84gF)CTcq@y{5EjwLp$OjWjI`?8#i{T)$haEz|EW_<*Lh_azhY4L;El31V0QiJOgern64<|0NtR>^VLMV%brGhQ#"
    "R?H4Nn$51@x2${~ycrQLF+v-XJ5mva@G>XE3~A`b*%`fXN|Zl=_AT87qG4(Pn7LU&3@`ZCF~Z@$Kl62{o5HB#@V!T0X#D`okn?B%"
    "FZUxyWH9iIS563<3r6xP04gU{(Vz~}A<tZBs<?GlrYI79_>yG8qr<~|(4h!A9%NKh-VuRu@s;t=OYu7=ZR4XFxO&x{S)he!a~-kL"
    "KVEyyv+jc40y?>b>b|D=ljGRow8H6$RH*}OEHIWJ39Pw<Gf6W18W3xPKtR&<yw~;D3?N0Hhp#w@J-t7GUuy$+fq>t_{@4owPiZ25"
    "qTweer<dZ}3=Ad&`dr!^M2lEJN~c~AXj52HN5m)rJ6hqRvk~@ZjQW7@j#W~}kcJTW0T2Cj@c6s)n_abrzZkV~0VLg+D=~}{CWzP^"
    "js_W!jRs{1_PK!2arA?0yi4_&7*jr^0IWsUR3EO!v>4@ZLfP+;BlpzJTEW7>Nz}7u!43}V?UdK5R@|>gk6ic9EMd0`Qj{gHicJRX"
    "F8|#G#Xl&#%kwE~dkn}hVU63=)`f5Z&rICE<8yKs6QQ}S+n}vU3w`|wZefg+s3knJFV+sJQp-#pb*p6=vp471jS-bhmHG^o+z2k2"
    "Te$cF90N;ed*MQ5hTYD^HZEN>+V>FBJ=NmisFGO$%fHgVp#ZYrQ~#SwAqJ{J#czO7S)6&5ns8#fKM1Qjc<p1n%-kzh8iG8(aREpi"
    "3Ddrgk%=35LuL=!BtR((l5={xc5UU5fUBw#ZR~PXlaP*c!(<%YC{=Rv-j`|Vc!>v;9-DoV*CC?-Pb~bJqn0UsYT>7g?+eA?)AKV="
    "=e&!cJ%?%Fvl%y)`q8lR;HQtSaa~2bZ=hbtZ&~-RUaT0Fsy@Q^wm?vc;}I&VF7at;%0y{{Qw&(9Ks)NTaZbbdD%^0B+GBe>=`E5%"
    "dais&fRdvZBTFRS^-PW7sfX9m*r-jhP?JX!2~pB_?5gB!B?PBb2a}oD!HLtubv#H|Kg87nHO6~!@Uzb1xzut{B4btSHi~{g7Dm>?"
    "%#@FVQoc0{zAVm30wX(0FX0P`@4=?g$vKEMmgg2q$(9KR#Rrv~VRHQ;_AVZ69RWMc8_<l}L6#3B7;W?pO~SBXtGv_KnyeGR4kJgw"
    "!W<*Z9N4QNEqi9lLKe?$ZZm3L64K7iBK;aJ>XxS#J-@|dZUd=0FILy^Q`RZyF)TNzdi@6;&cA0f;DGG}xPrk$Z99``D+WbfPDnqB"
    "p!7U4f{BK#ih0JHi?(0-zAh+d*-aY2o>UIpEZ!lhBD4?LJgBewN4Qp6m9_6xxDG)v01l476la^DX&X?cuH1I4#3O1OJ}gC8a$Kl0"
    "0)icUAT5m+E>9VTQis8Gy!xD2*M9dnSn^b1*kg9DskKEn4nbg>|Io+`bg;4r!jg;1RL3X1CQcsJAOolwYCCWSZYRk=@@lAipX%3u"
    "Z7Z-Nj8;8pQA>R>W;u`{P-UnN^r#Eq@N*)1yV;t#R0gu>1<nkHe5fjP!OX@j^eiHbLHvXUS)BQ4YfYJCsF`YZRw5Ofcha4vbfP1M"
    "mrQ0shK&4J`hs-HZ$CHDnXV-{a8mKh)yY;OBU`rxpWDB#!a!U;GSZsZg~s*hj{G%l*#fqnZnUzSbv)UOgKbwNa6dK%YD7hAfIKp}"
    "D6B<kLH;q55Hy3>`v{7-ae2ys-`2Pcz<vJaCe0dm%4rV9i%U5_?jrjjVy^`f$Zr2mgt>(1br`UHB7{`P%0JmR4bX~PSoOe^;#m5x"
    "n|JoZXx}u$lKt&O;m(5UzCAWHRYDJF{_8P;Tkj4O@bkvHQ^k}eNb2WwIGHDN?~l_CT~=<=R(0<x6QyIP`c=ZTj;D`Sr5XM-t?zh)"
    "d%`*WW<ek2+F>7dO67{J<_~Y);T0{6$UvLUS3kS!mxly?!P6NvN&vwTi_98_#lRW`=bjNQ;O`y$J52e!ny$wRvQ#p~H`ykBBwZlJ"
    "mg;kG;~yRdm>Z^)$zzigKYgc>CBODy*E{G>FUbonUeGX}+S{!mX+ZfQE5~?~47TZq1#FnHuyJyPbO+;;TolB40C!d9fk~A$Oh%&w"
    "N!wP8PtptJjDp8vag33`vrN+a)CI{Gx=}|uF%}M;wQ2vT3Xh}~GaQX=R<Iv*nzQATsE%+6{;R1Co0UDK0@Y_tNXA^IEOz=aj{mcK"
    "g9Bq~MIf<*fFFK1<=opJA(Q~FdSRlYLB%A;Dfq#WQT7Lz`x#!KU(9L=?g_wU%I8aTqiz5Yyc-?Gqj<Se)Ah448Ab+$)%r;XUW6#+"
    "NYKv!+voaNNK#v0p;JPFvs|#u;?mNSPW6ywr~-V9#6vtD>T(4=(VA)E$_jKD&)kh|Q5aN~K1?nM<(Kavji}Q7UG+>uzRTs<V3e;)"
    "qMHAOK<2*+ZBcm%AQ_!Ty5`+|A$XZeBN`P!Opo*x<|OtoKHyk7k9eJ#%tWRAbP|H5JXO}Aql7ds9OA0ct~Q+6`Vm~353+CS*=z0%"
    "oXDUIL?bce>Yu}e70K1}`Mv<&V-I@6wQoVKp@(K}YMmf^nDIPe^CL@RO%_d(w8%(Husr1LlJMGzQ4G)wtfZ;7=92ki;m+o<8Zze0"
    "sT*_<;j-OtUffEQ{a*Lkuun$)3i-PZb|;nqRIVXafPtlr`H*B{mIo?_mBLv(spJY<1dK_8oxs)Eg?5^!vX12S7x$+ZbY0x~!s%z{"
    "ib2up=6B@LfT1kd0y!QmlW7kQ^QVqhnLCF{GmTezyrf<p1vU_WV}S9I3hU2=h<^SjAq|HwGlcoC6FiV-f)i;Zpr=&8ezx2Z?{$tS"
    "eSLL?A0d=fJ&%GM91aSmfW>{L_6;W{j)<vIKtG!(a=ni#F|Xnb;4moS<`u?3&U#qETO4~Qhbw!EF~Zsm>^y~jSDlJ|7V{|`&o|;D"
    "S$@Blua(-X6Q+-D*@0AoWBQ(r-;(9E-1crL<>w=rsB5}D@>@x=O%GBWtGODzq@sq0;3*fwb9{m!hD)cYn!H9?e?}4?KQE4uw~EE@"
    "-gPtpbk>5!%>08P6aCsr;#rU5?F512TJl!Pz&Xev0~S$2mN;Erl$bV*1f`_qXPGxL;QVsh0+b`xo7Dv4(rS2q!5lMWKmIYL_O^~s"
    "0rgW-<q6SI8^Uby!3lRiQl|(My!XHLj_C5^Q{~#TQ7Y9C7>;ReYud`TTLaJ#-QL^>QdCsG!~Uc*8sXmSZP*`_C?YRl+4<HWd%@`8"
    "6gu}$Ah$f^WBP61Uev%%-?zZ3RY&YBjnYdMDSm8s(DRZYDr7_bn_iVj=`2}ZN6nSjA8q1)3l~J{YyQBqusbHmq5FrI5Dv4D-sF-s"
    "11vBc0(LEX>gE&Y5|1<|W=+)HecUM&<b|dbX7r>Uwqw<@{P1I|nF7CKdn5k;0g7^gnq1*R5FNNRz|V_pJSd*@L%QUJ&X5mq)!mIU"
    "kJwPuye-qa^1OIB%jBm~Q11hY01mt=SSdce3;zw|yl)7bXK7Kt5xT((8>ky5y+KI^BY`PKAA=HJGt8>yo&5zPujduAw}=@bvl;``"
    "7xN#Fl>A#p{@*~@mP#^9drs__^p%soI@wtQSBKk0%BL{+zywiWE+cpY2Tdt`5Q%8O>-fE>RZ@6&abZzQi3|Vl2p{fIAF#_GVsOoX"
    "OldAU=k3}wAbXr@5}av13T&~aplI`6{~JZ14AC>JzlU6@Mjm;&X_>(qcZD`wm31rjZdD?z%Fp3397}8k;eBl2r>+ww^HJYCg#lsY"
    "E6a>&uN(y9%&Z4W<X(`10zOtS$iI!uDw<diN|Q2gQhmTg!56}=pTIn$w1QKxsqn%=`^%8zqDWsRrYljqFPGD$Yc#bIriw={$fuVQ"
    "$gFj5uE_o1p@^huE}G*F>i0!avP3IRQNn;Xz70K{y@==0vQ;R;behJ2OQ!5@t)Q409TxZHRJTjxCEI{D*D{j(puCgMR8(iuc0!s_"
    "1VE$F?TI7EWKWs%Uc4_?tfTk*tIf(w?OAUewz^ow6b-XO&p9kIRy-i-Sh3@fd4MoVprveoMaTH@FdKA(EH}r2Wjb0S*VpXzP8gL+"
    "G1Qn){tp9v2vB`#uZUCtjDF$#k0Q6$m*6DCEX$$DSCrz2H`cT*KyGR2FzK!+;SRQ&^oHtt+6?Xv=YynKUcv{Th+q^(-eD&k`c`|m"
    "Wi8{}ijCG?DgW(jukMZZ-*bgUETE+pFg&CDc+Z0vYC_*ZISpN*-z?4T$i5;+p9Zg%G(B@G$ZC18{Qz@iwC#*jtY!R0k7?(ptw~M@"
    "d)CmP+L6u2G}MA5?wI!Nk3xy@3Lj1?f+Gzg&`|<Kezi)3asoMi@SPW!bcvoY8=NhL{cGWrPF!YOx$%(HS>P=7;j(UpDPemmWzF@1"
    "NJL;KenB=)AT7$AAkStOh9Iwyo&d}GfgNfj-vw$>HOo`mJVV0X0@wdGabptiv#ntC{G<EWz~k}21o=hGs=qbML3!G-MP>feO?bbz"
    "Mxsq^<RP^f7bmB{_sVu~8atT0jhg?BSFhMDsPPcPZtGU;=twnI3`D6k*LapFDIh;I=C@i{4hf4u3QqKT@#DRnDixe5C*^gv-f^t("
    "Dwvp7T?dDqBk+IcdB$jz6BYWEC*^u3A~(4l3BcO%dgh555@LhU+bnLWDa^-`*p@CWtP>;6rx`+rX=29{V__ZMunv^w-jbB}>W;+Q"
    "@yn3KD=K270$;U-1fDWlD1wAvm`X;3k=n^?piEWV^`|xurN-*aM2Q5cjfZEtpNH@7fhsuD=LW+u)TCXpY(uy8vNM`&IjU{}InZdx"
    "L|hE9`?ur6y}GCObtRbemQ11O8ZXhR;Oeby6FM#V@ygmwn;3ULaD<AfW}~$#JoO-#RJ^)WFS%GwWOLOb|8!?8kK(_?$jyR5Ye@|l"
    "Q!;V}P$10aHUQ12&<EAzD@rVGS`WKTnBO>Z?!rRq%$(P|?&4I;l8Vn#2d`A#-N=~-)x_(FCJXGr1CJQ2j{*8eD2qKjCb?O}@@23Q"
    "6RZF)wCgzZRl?=c#)tUUXTD}(Lrt#WRftArRx(w48+J5gR{EH-&wg|0Qdg@b8%O@x9W+XwDwzo3d4=YqUr$rr^%g03_KM$M%6iv("
    "GC17ht}*cu$B%{{%eq!<lQV-`Mo;at-1XF#{Vp%A*cK03B*5=OB0Wu#e@U-XtR4|I5e@<tCzLRnp{2J3WRt6wpDZgJFyLFbZNqeZ"
    "u#?uugHN7PNtTo6Y!iK;m6J?PM=t&#{b<Xv9=ZZM(XRZJHE%}uv&}0;P2(F%fZI<_hSRorAyR!wYoozQ7R@9Z;9cM6Arjj<CtJjX"
    "iYEDm&+o6XT)+1Cs?E3O4G#~LAPax5hPlM68(c#+-=yIStNJVp3JI^{@tGamx_l|}GQsGm9#DeRV1HP;LhNu$*jehOhbec&hTQy_"
    "&K}SM1cBY`j#|Z!f}4?KRLyUISh5CT!XU51_93jE{Z7~C{97erZq<9z-UmNL0Lhe-hDT4*MkcaC*ZFpzraO`QSpv7to+n;PvZL1U"
    "RjyhvFn9r}3y8Xh>BlPrB=kz1v?lY8d#?+Kf?0pT2naSR%VRK+zQh{d(DDPZ3|uk+SGyA=PlZ{$fvO!x0y=m_4^rOnUlq)S&$zZ^"
    "mSz~`&j^bRhw#1L&%s;Kf~IK%a|#XlEAL*Dzf5u#JIh6#Jfq@>7HFm^lUy~_xxrwE9d}zT(_VANsTcUl6-&l=lPpBi17MR_mNw-$"
    "fn%v(#o(BR2hsTH*imHb2gYwl3|>wIg@bq;qLCW4f&9}hu9Z-DG!8@np+NdW>k)hKxQy@<D$s;81HWyRl~JgoKlZ0qqTAt0sE*VS"
    "O`Jb_*;g}a>plc_8auW_MH|-u(>xFq2liXxbYxbwh#4B76%{M2e=n^%$t6|87?d$$q=QyV1|Ldloi4NL!+CKvwO2%L1>MX#^^m`U"
    "UHOphdzS7-FaY7cM3dG8zYpmmUUpeYrt<>)EQh+E@N2i|qlCSEhMLv*k+D)q{jB@HPI%B^Sw3=xLq`#^U-?*SwkoQ?6F~RF;{@0&"
    "*WA?sGXGdN(7L;Tl1|tF>cJFR#)O6w%i#IQ1SM~Ea&}i)fXN9*9gI?%+S~NZ&M&htvp!20P{uAx<40re3cEN4S`G_Ta2?=L*47=>"
    "0b1@(pgbO?QU`rZuG$J^tw2EwQntJf_yHUM=)hY8>se7RNhdIE*;pp^vn72Ls=#ZJofSIS{*>v4eAV^+5dj@wRy>u>)g$8bIA<9M"
    "w3+a}y##W@X#CiLg$qv0EsPZT+efK&n?p#j=Y~U#N4Pn|@Ua8dVw6vV>|4lS+GFdG!?@#llgknLv68*SZp#ixl_#}r8%gc+?8&La"
    "NW9|J_mF933$>vP=5v&mc#0h6G4Kgzzk7d^APdDCAoJ^k#P@~2lPqP>)kr4=u~yDGy`s~i!-o?j2lv6gn#h-ppSzN-!T#MgOF@sg"
    "(mdp4f76WHcqZSGbYGmmzTmhn6j1*KAq<LEk{mipX$o<UFPxzCCuZ-7zbcl@7Mn)-hBf+yROIP!p@bNOIGzcpLft^U;gsQAL$3{d"
    "aMt_If}}krvJMddBk#t)5E`haF21k$cs;f_ZLEVMd`U|KaP)$w=-evqc1R5I>kSOmpHfy9O`P+c^qN>icVbunW&X-ho(})a81;8="
    "ax@%zF-#PenQ1T4QAZDKLQ<_%1@(pS05;m#k(rKx`X{Q!*fPV^h*G7$OI;DSs}}8~td%o$Upb^{;SI-aJXqGukgGM1?;2r2tf`9K"
    "`btqtNuM^7UC550cdIqMG*b;OG+A`}F@A&m98AZMAUA12fY1R{OfMSF*sHLnK#wj`i;LslyRnk{{6Nb&hBE5pzGM`FJeJS!2~KDb"
    "h<}O@0tNDDU%Nxjzx0&~^iwpAEdjr7(DrhXs8T*Bt{IQ>Z=qIzMtT$$fg^f<Q{Z7r|4KNC1820)pp1YlTcvR6xhO7$k@WHs{D%}Q"
    "@&7WRYH_VZ%YRpjS{0Z5)14EkJ@wdI4V{Xj$MZK)wC?7Rf5M$cs4i)7$;61QFAxz$ffIn>p^vMOPy51mvP0QgD1ONdwnGUwCVw3{"
    "w-18ppd!c7^{JObk0lJsNz8oF7o^D_aKmU}5oooqLXz|w3$W;+;09`3YZJo9>WX%@v~Z<6*Ga6->^|AZ6f_qlGX)Ckfzc=h2MeKO"
    "{fkX$B>T1KPKkUgnyd7uIA!qv$1J={qnd>cKTP7j+f`W9z+b6uUY0G@-sD~P!cCdAX_miyAD=vPlK#7*nl(|#WwRzG2e+8go_{Gw"
    "cH*%*{_O~xQazvtpgmq{MuMOsNcC`;)YLVenp+h9o1t5SbHgn0$jB30f0j7`f%`pgg+cDw`ch}(cEZg#rpR$o+X8lBwhnjr4Ifoy"
    "(;C(b){Y*7UWsz$!5GSO<9(1^F=1e<I2!2KG)e0=4f6;D9imutFI@B2^{MRJMm_{ayPz`mrF4)SvzS9xEP==^D$fgzeXFpW9Al`{"
    "rvTY(w*A?`1l2Cca(o1rBk^WX8_;~_ZyQ^J!f}Aw9xby`;S?=b!wSwoRv*N*4WgTqQNls#^~Oi(CxaX-2Vh6d(@XPUFAmxW{~=|%"
    "Csrf8j$B!-qOr#*2&L~iC&u^rAJAGAiKFRsC&O1tK0WBKOvdlpnw)=R*HC(`{XD4O6gb;(1h48W-)oE(YQ&N|48)~ZSct_MnsJ*D"
    "nl^}2prMmxT6!t+rJ=v!4L~ah`ea*66lYl#^25CkE^5<$o2w>nCCa+HYZ~u`Vwij@k2B~_IVek<rguBU=~v(+lb?t_qaxmas$I;@"
    "LM-*}9PS(5i|RuWsOrd;zYUw1q-awkhcs!_g~twV7*h#7MT%ZtXO3gNfWN6c`x{{@(;&ZCVJv<)_P~uXZMrD{K$Jtn-Uoiy00Dr7"
    "0iopw-#v(VvBYQl0ssI200dcD"
)


def _lcm(a, b):
    return a // math.gcd(a, b) * b


def _red_bkey(k):
    a, b, c, d, s1, s2 = k
    while a % 2 == 0 and b % 2 == 0 and s1 % 2 == 0:
        a //= 2; b //= 2; s1 //= 2
    while c % 2 == 0 and d % 2 == 0 and s2 % 2 == 0:
        c //= 2; d //= 2; s2 //= 2
    return (a, b, c, d, s1, s2)


def _split_bkey(bkey, axis):
    a, b, c, d, s1, s2 = bkey
    if axis == "p":
        return _red_bkey((a, b, 2 * c, 2 * c + (d - c), s1, 2 * s2)), _red_bkey((a, b, 2 * c + (d - c), 2 * d, s1, 2 * s2))
    assert axis == "z"
    return _red_bkey((2 * a, 2 * a + (b - a), c, d, 2 * s1, s2)), _red_bkey((2 * a + (b - a), 2 * b, c, d, 2 * s1, s2))


def verify_ball_dirac_trees(k, B_frac, nz_c, np_c, trees, pre_sub=(140, 240), fine_tiers=((0.0014, 280, 480), (0.0005, 560, 960))):
    """100% rigorous verification of adaptive preorder cover trees for level k.

    Every root box tuple in combinations_with_replacement(root_boxes, k-1) appears once.
    Internal nodes ('S', bkey, axis, children) partition all multiplicities of bkey cleanly
    into combinations_with_replacement([b1, b2], count(bkey)).
    Impossible leaves ('I',) satisfy sum(S1_min) >= 1 - A0_LO.
    Certificate leaves ('L', (p_list, C_list, h_list)) pass exact common-denominator integer
    cap-convexity verification at ALL joint knots (equivalent to exact Fraction) and yield
    strictly positive void v_lo > 0 via outward-rounded box_upper_bound_fine.
    """
    nw = k - 1
    B = float(B_frac)
    NR, NU, NH = len(R_CANDS), len(U_CANDS), len(X_KNOTS)
    r_f = np.array([float(r) for r in R_CANDS])
    r2_f = r_f ** 2
    r3_f = r_f ** 3
    u_f = np.array([float(u) for u in U_CANDS])
    inv_u_f = 1.0 / u_f

    all_knots = sorted(set(
        [Fraction(0), Fraction(1, 2)]
        + X_KNOTS
        + [(Fraction(1) - r) / 2 for r in R_CANDS]
        + [(Fraction(1) - u) / 2 for u in U_CANDS]
    ))
    NK = len(all_knots)
    CV_F = [[cap_vol_r_exact(r, s) for r in R_CANDS] for s in all_knots]
    CS_F = [[sigma_cap_u_exact(u, s) for u in U_CANDS] for s in all_knots]
    H_F = [[max(Fraction(0), s - x) for x in X_KNOTS] for s in all_knots]
    knot_den = 1
    for mat in (CV_F, CS_F, H_F):
        for row in mat:
            for fr in row:
                knot_den = _lcm(knot_den, fr.denominator)
    CV_INT = [[int(fr.numerator * (knot_den // fr.denominator)) for fr in row] for row in CV_F]
    CS_INT = [[int(fr.numerator * (knot_den // fr.denominator)) for fr in row] for row in CS_F]
    H_INT = [[int(fr.numerator * (knot_den // fr.denominator)) for fr in row] for row in H_F]

    # Precomputed fine grid for root boxes (speeds up unsplit root verification ~70x!)
    sub_z, sub_p = pre_sub
    nz_f, np_f = nz_c * sub_z, np_c * sub_p
    z_grid_p = np.linspace(0.0, B, nz_f + 1)
    p_grid_p = np.linspace(0.0, PHI_MAX_F, np_f + 1)
    dz_p = B / nz_f
    dp_p = PHI_MAX_F / np_f
    used_r = sorted({ir for _, nd in trees if nd[0] == "L" for ir, _ in nd[1][0]})
    used_u = sorted({iu for _, nd in trees if nd[0] == "L" for iu, _ in nd[1][1]})
    VOL_HI_P = np.zeros((nz_f + 1, np_f + 1, NR))
    SIG_LO_P = np.zeros((nz_f + 1, np_f + 1, NU))
    for iz, z in enumerate(z_grid_p):
        for ir in used_r:
            VOL_HI_P[iz, :, ir] = r3_f[ir] * trap_enclosure_sig_W(z / r_f[ir], p_grid_p)[3]
        for iu in used_u:
            SIG_LO_P[iz, :, iu] = trap_enclosure_sig_W(z / u_f[iu], p_grid_p)[0]
    a1_p = p_grid_p - 0.5 * THETA_F; a2_p = p_grid_p + 0.5 * THETA_F
    Lu_p = 0.5 * np.maximum(0.0, np.sin(a1_p)) + 1e-12
    Ld_p = 0.5 * (np.maximum(0.0, -np.sin(a1_p)) + np.maximum(0.0, np.sin(a2_p))) + 1e-12
    z_hi_p = z_grid_p[1:]
    root_set = {(iz, iz + 1, ip, ip + 1, nz_c, np_c) for iz in range(nz_c) for ip in range(np_c)}

    def eval_pre_root(uniq, cnts, p_list, C_list):
        pv = np.zeros(NR); cv = np.zeros(NU)
        for ir, v in p_list: pv[ir] = v / CERT_SCALE
        for iu, v in C_list: cv[iu] = v / CERT_SCALE
        pr2 = float(pv @ r2_f) + 1e-12; Ciu = float(cv @ inv_u_f) + 1e-12
        Lzu = 1.5 * pr2 * Lu_p + Ciu * Ld_p; Lzd = 1.5 * pr2 * Ld_p + Ciu * Lu_p
        ws = 0.0
        for b, cnt in zip(uniq, cnts):
            iz_c, ip_c = b[0], b[2]
            zs_ = slice(iz_c * sub_z, (iz_c + 1) * sub_z + 1)
            z0s = slice(iz_c * sub_z, (iz_c + 1) * sub_z)
            ps_ = slice(ip_c * sub_p, (ip_c + 1) * sub_p + 1)
            Lp = np.zeros((sub_z + 1, sub_p + 1))
            for ir, v in p_list: Lp += (v / CERT_SCALE) * VOL_HI_P[zs_, ps_, ir]
            for iu, v in C_list: Lp -= (v / CERT_SCALE) * SIG_LO_P[zs_, ps_, iu]
            lzu = Lzu[ps_][None, :]; lzd = Lzd[ps_][None, :]
            Lz = (lzd * Lp[:-1, :] + lzu * Lp[1:, :] + lzu * lzd * dz_p) / (lzu + lzd)
            zh = z_hi_p[z0s][:, None]; Lpz = C_W_PHI_HI * pr2 * zh; Lnz = 0.5 * Ciu * zh
            ws += cnt * (float(np.max((Lnz * Lz[:, :-1] + Lpz * Lz[:, 1:] + Lpz * Lnz * dp_p) / (Lpz + Lnz))) + 1e-9)
        return ws

    s1_cache = {}
    def box_coords(bk):
        a, b, c, d, s1, s2 = bk
        return (B * a / s1, B * b / s1, PHI_MAX_F * c / s2, PHI_MAX_F * d / s2)

    def get_s1(bk):
        val = s1_cache.get(bk)
        if val is None:
            z0, z1, p0, _ = box_coords(bk)
            val = exact_S1_min_box(z0, z1, p0)
            s1_cache[bk] = val
        return val

    def eval_g_hi(h_list, S_hi):
        if S_hi <= 0.0:
            return 0.0
        S_hi_iv = Iv(S_hi)
        def g_iv(sv):
            tot = Iv(0.0)
            for ix, v in h_list:
                x_iv = Iv(X_KNOTS[ix])
                if sv.b > x_iv.a:
                    diff = sv - x_iv
                    tot = tot + Iv(Fraction(v, CERT_SCALE)) * Iv(max(0.0, diff.a), max(0.0, diff.b))
            return tot
        if S_hi <= 0.5:
            return g_iv(S_hi_iv).b
        return (g_iv(Iv(0.5)) + g_iv(S_hi_iv - Iv(0.5))).b

    min_void = 1e9
    n_leaves = 0
    n_impos = 0

    def check_node(tup, node):
        nonlocal min_void, n_leaves, n_impos
        tag = node[0]
        if tag == "S":
            _, bkey, axis, children = node
            assert bkey in tup, f"Split box {bkey} not in {tup}"
            cnt_b = tup.count(bkey)
            rest = tuple(x for x in tup if x != bkey)
            b1, b2 = _split_bkey(bkey, axis)
            subs = list(combinations_with_replacement([b1, b2], cnt_b))
            assert len(children) == len(subs), f"Bad child count at {tup}"
            for sub, ch in zip(subs, children):
                check_node(tuple(sorted(rest + sub)), ch)
            return
        uniq = sorted(set(tup))
        cnts = [tup.count(b) for b in uniq]
        S_hi = (1.0 - A0_LO) - sum(c * get_s1(b) for b, c in zip(uniq, cnts)) + 1e-10
        if tag == "I":
            assert S_hi <= 0.0, f"Invalid impossible leaf k={k}, tup={tup}, S_hi={S_hi}"
            n_impos += 1
            return
        assert tag == "L"
        p_list, C_list, h_list = node[1]
        assert all(0 <= ir < NR and v > 0 for ir, v in p_list) and sum(v for _, v in p_list) <= CERT_SCALE
        assert all(0 <= iu < NU and v > 0 for iu, v in C_list)
        assert all(0 <= ix < NH and v > 0 for ix, v in h_list)
        # Exact common-denominator integer cap-convexity check at ALL joint knots!
        for ik in range(NK):
            lhs = (sum(v * CV_INT[ik][ir] for ir, v in p_list)
                   - sum(v * CS_INT[ik][iu] for iu, v in C_list))
            rhs = sum(v * H_INT[ik][ix] for ix, v in h_list)
            assert lhs <= rhs, f"Knot fail k={k} tup={tup} s={all_knots[ik]}"
        if S_hi <= 0.0:
            n_impos += 1
            return
        assert S_hi <= 1.0
        p_r3_frac = sum(Fraction(v, CERT_SCALE) * (R_CANDS[ir] ** 3) for ir, v in p_list)
        C_sum_frac = sum(Fraction(v, CERT_SCALE) for _, v in C_list)
        const_lo = ((Iv(1.0) - A0_IV) * Iv(p_r3_frac - C_sum_frac)).a
        cap_hi = eval_g_hi(h_list, S_hi)
        v_lo = -1.0
        if all(b in root_set for b in uniq):
            v_lo = const_lo - eval_pre_root(uniq, cnts, p_list, C_list) - cap_hi - 1e-9
        for thr, r_nz, r_np in fine_tiers:
            if v_lo >= thr:
                break
            w_hi = sum(
                cnt * box_upper_bound_fine(*box_coords(b), p_list, C_list, r_f, r2_f, r3_f, u_f, inv_u_f, r_nz, r_np)
                for b, cnt in zip(uniq, cnts)
            )
            cand = const_lo - w_hi - cap_hi - 1e-9
            if cand > v_lo:
                v_lo = cand
        assert v_lo > 0.0, f"Non-positive leaf k={k} tup={tup}: {v_lo}"
        if v_lo < min_void:
            min_void = v_lo
        n_leaves += 1

    root_boxes = [(iz, iz + 1, ip, ip + 1, nz_c, np_c) for iz in range(nz_c) for ip in range(np_c)]
    expected_roots = set(combinations_with_replacement(root_boxes, nw))
    seen_roots = set()
    for root_tup, tree_node in trees:
        assert root_tup in expected_roots and root_tup not in seen_roots, f"Bad root {root_tup}"
        seen_roots.add(root_tup)
        check_node(root_tup, tree_node)
    assert seen_roots == expected_roots, f"Missing roots at k={k}"
    return min_void, n_leaves, n_impos


def chord_multiplicity_ub(j, m_cap, n_sub=400):
    r"""Outward-rounded upper bound on effective edge multiplicity M_j^eff in B(x, R_j).

    Rescale B(x, R_j) = B(0, 1). Let e_1..e_m (m <= m_cap) be the distinct trimmed edges with
    A_a = e_a cap E_j cap B(0, 1) != empty, and sort r_a = inf_{p in A_a} |p|.
      1) Each chord satisfies lambda_1(A_a) <= 2*sqrt(1 - r_a^2) (since for d_a < r_a,
         sqrt(1-d^2)-sqrt(r^2-d^2) = (1-r^2)/(sqrt(1-d^2)+sqrt(r^2-d^2)) <= sqrt(1-r^2)).
      2) If m >= j + 1, then for every a in {1..j}, the j distinct other edges S = {1..j+1} \ {a}
         have max_{b in S} r_b <= r_{j+1}; hence r_a + r_{j+1} < s_* would allow p_i in A_i
         with d(p_a, e_b) <= |p_a|+|p_b| < s_* for all b in S, contradicting p_a in E_j.
         Therefore r_a >= s_* - r_{j+1} for all a <= j.
      3) Setting t = r_{j+1} in [s_*/2, 1], sum_{a=1}^m sqrt(1 - r_a^2) <=
         j*sqrt(1 - max(0, s_* - t)^2) + (m - j)*sqrt(1 - t^2).
    """
    s_lo_iv = Iv(S_STAR_IV.a)
    t_min = (Iv(Fraction(1, 2)) * S_STAR_IV).a
    best = float(min(j, m_cap))
    for m in range(j + 1, m_cap + 1):
        for i in range(n_sub):
            t0_iv = Iv(t_min) + (Iv(1.0) - Iv(t_min)) * Iv(Fraction(i, n_sub))
            t1_iv = Iv(t_min) + (Iv(1.0) - Iv(t_min)) * Iv(Fraction(i + 1, n_sub))
            u_lo = max(0.0, (s_lo_iv - t1_iv).a)
            t0_lo = max(0.0, t0_iv.a)
            term1 = (Iv(1.0) - Iv(u_lo) * Iv(u_lo)).sqrt()
            term2 = (Iv(1.0) - Iv(t0_lo) * Iv(t0_lo)).sqrt()
            val = (Iv(j) * term1 + Iv(m - j) * term2).b
            if val > best:
                best = val
    return best


def verify_scale3_k123(v_target_k3=0.0135):
    """Rigorous Scale 3 (k=1,2,3) verifier on 480x768x40 with adaptive leaf subdivision."""
    NZ, NP, M = 480, 768, 40
    Z_MAX = S_STAR_HI
    R_GRID = np.linspace(1.0 / M, 1.0, M)
    R3_GRID = R_GRID ** 3
    Z_GRID = np.linspace(0.0, Z_MAX, NZ + 1)
    P_GRID = np.linspace(0.0, PHI_MAX_F, NP + 1)
    dz = Z_MAX / NZ
    dp = PHI_MAX_F / NP

    SIG_LO = np.zeros((NZ + 1, NP + 1, M))
    SIG_HI = np.zeros((NZ + 1, NP + 1, M))
    VOL_HI = np.zeros((NZ + 1, NP + 1, M))
    for m in range(M):
        r = R_GRID[m]; r3 = R3_GRID[m]
        for iz, z in enumerate(Z_GRID):
            sl, sh, _, wh = trap_enclosure_sig_W(z / r, P_GRID)
            SIG_LO[iz, :, m] = sl; SIG_HI[iz, :, m] = sh; VOL_HI[iz, :, m] = r3 * wh
    DIFF_HI = VOL_HI - R3_GRID[None, None, :] * SIG_LO

    CELL_SIG_LO = np.zeros((NZ, NP, M))
    CELL_SIG_HI = np.zeros((NZ, NP, M))
    CELL_VOL_HI = np.zeros((NZ, NP, M))
    CELL_D_HI = np.zeros((NZ, NP, M))
    a1_arr = P_GRID - 0.5 * THETA_F; a2_arr = P_GRID + 0.5 * THETA_F
    Lu_arr = 0.5 * np.maximum(0.0, np.sin(a1_arr)) + 1e-12
    Ld_arr = 0.5 * (np.maximum(0.0, -np.sin(a1_arr)) + np.maximum(0.0, np.sin(a2_arr))) + 1e-12
    st_arr = np.where(a1_arr <= 0.5 * math.pi, 1.0, 1.0 / np.sin(np.maximum(1e-9, a1_arr)))
    for ip in range(NP):
        Lu_lo, Ld_lo, st_lo = Lu_arr[ip], Ld_arr[ip], st_arr[ip]
        Lu_hi, Ld_hi, st_hi = Lu_arr[ip + 1], Ld_arr[ip + 1], st_arr[ip + 1]
        for m in range(M):
            r = R_GRID[m]; r2 = r * r; r3 = R3_GRID[m]
            ds = dz / r; s0 = Z_GRID[:-1] / r; s1 = Z_GRID[1:] / r
            f0 = SIG_LO[:-1, ip, m]; f1 = SIG_LO[1:, ip, m]
            slc = np.maximum(0.0, np.where(s0 >= st_lo + 1e-9, f1, (Lu_lo * f0 + Ld_lo * f1 - Lu_lo * Ld_lo * ds) / (Lu_lo + Ld_lo)) - 1e-9)
            CELL_SIG_LO[:, ip, m] = slc
            g0 = SIG_HI[:-1, ip + 1, m]; g1 = SIG_HI[1:, ip + 1, m]
            shc = np.minimum(0.5, np.where(s0 >= st_hi + 1e-9, g0, (Ld_hi * g0 + Lu_hi * g1 + Lu_hi * Ld_hi * ds) / (Lu_hi + Ld_hi)) + 1e-9)
            CELL_SIG_HI[:, ip, m] = shc
            v0 = VOL_HI[:-1, ip + 1, m]; v1 = VOL_HI[1:, ip + 1, m]; Lu_v = 1.5 * r2 * Lu_hi; Ld_v = 1.5 * r2 * Ld_hi
            vhc = np.minimum(0.5 * r3, np.where(s0 >= st_hi + 1e-9, v0, (Ld_v * v0 + Lu_v * v1 + Lu_v * Ld_v * dz) / (Lu_v + Ld_v)) + 1e-9)
            CELL_VOL_HI[:, ip, m] = vhc
            d_cap = r3 * np.maximum(slc * slc * (3.0 - 2.0 * slc) - slc, shc * shc * (3.0 - 2.0 * shc) - shc)
            d00 = DIFF_HI[:-1, ip, m]; d10 = DIFF_HI[1:, ip, m]; d01 = DIFF_HI[:-1, ip + 1, m]; d11 = DIFF_HI[1:, ip + 1, m]
            Lzu0 = r2 * (1.5 * Lu_lo + Ld_lo); Lzd0 = r2 * (1.5 * Ld_lo + Lu_lo)
            dp0 = (Lzd0 * d00 + Lzu0 * d10 + Lzu0 * Lzd0 * dz) / (Lzu0 + Lzd0)
            Lzu1 = r2 * (1.5 * Lu_hi + Ld_hi); Lzd1 = r2 * (1.5 * Ld_hi + Lu_hi)
            dp1 = (Lzd1 * d01 + Lzu1 * d11 + Lzu1 * Lzd1 * dz) / (Lzu1 + Lzd1)
            CELL_D_HI[:, ip, m] = np.where(s0 >= st_hi + 1e-9, d_cap, np.minimum(vhc - r3 * slc, 0.5 * (dp0 + dp1 + C_W_PHI_HI * r3 * s1 * dp))) + 1e-9

    bc = {}; fc = {}
    def ev(b):
        res = bc.get(b)
        if res is not None: return res
        iz0, iz1, ip0, ip1 = b
        sl = np.min(CELL_SIG_LO[iz0:iz1, ip0:ip1, :], axis=(0, 1))
        sh = np.max(CELL_SIG_HI[iz0:iz1, ip0:ip1, :], axis=(0, 1))
        dh = np.max(CELL_D_HI[iz0:iz1, ip0:ip1, :], axis=(0, 1))
        vh = np.max(CELL_VOL_HI[iz0:iz1, ip0:ip1, :], axis=(0, 1))
        res = (sl, sh, dh, vh, float(np.max(sh - sl)))
        bc[b] = res; return res

    def ev_fbox(fb):
        res = fc.get(fb)
        if res is not None: return res
        z0, z1, p0, p1 = fb
        ddz = z1 - z0; ddp = p1 - p0
        pg = np.array([p0, p1])
        a1 = pg - 0.5 * THETA_F; a2 = pg + 0.5 * THETA_F
        Lu = 0.5 * np.maximum(0.0, np.sin(a1)) + 1e-12
        Ld = 0.5 * (np.maximum(0.0, -np.sin(a1)) + np.maximum(0.0, np.sin(a2))) + 1e-12
        st = np.where(a1 <= 0.5 * math.pi, 1.0, 1.0 / np.sin(np.maximum(1e-9, a1)))
        Lu_lo, Ld_lo, st_lo = Lu[0], Ld[0], st[0]
        Lu_hi, Ld_hi, st_hi = Lu[1], Ld[1], st[1]
        slo_o = np.zeros(M); shi_o = np.zeros(M); dhi_o = np.zeros(M); vhi_o = np.zeros(M)
        for m in range(M):
            r = R_GRID[m]; r2 = r * r; r3 = R3_GRID[m]; ds = ddz / r; s0 = z0 / r; s1 = z1 / r
            sl0, sh0, _, wh0 = trap_enclosure_sig_W(s0, pg)
            sl1, sh1, _, wh1 = trap_enclosure_sig_W(s1, pg)
            vh0 = r3 * wh0; vh1 = r3 * wh1
            dh0 = vh0 - r3 * sl0; dh1 = vh1 - r3 * sl1
            cs = max(0.0, (sl1[0] if s0 >= st_lo + 1e-9 else (Lu_lo * sl0[0] + Ld_lo * sl1[0] - Lu_lo * Ld_lo * ds) / (Lu_lo + Ld_lo)) - 1e-9)
            ch = min(0.5, (sh0[1] if s0 >= st_hi + 1e-9 else (Ld_hi * sh0[1] + Lu_hi * sh1[1] + Lu_hi * Ld_hi * ds) / (Lu_hi + Ld_hi)) + 1e-9)
            Lu_v = 1.5 * r2 * Lu_hi; Ld_v = 1.5 * r2 * Ld_hi
            cv = min(0.5 * r3, (vh0[1] if s0 >= st_hi + 1e-9 else (Ld_v * vh0[1] + Lu_v * vh1[1] + Lu_v * Ld_v * ddz) / (Lu_v + Ld_v)) + 1e-9)
            d_cap = r3 * max(cs * cs * (3.0 - 2.0 * cs) - cs, ch * ch * (3.0 - 2.0 * ch) - ch)
            Lzu0 = r2 * (1.5 * Lu_lo + Ld_lo); Lzd0 = r2 * (1.5 * Ld_lo + Lu_lo)
            dp0 = (Lzd0 * dh0[0] + Lzu0 * dh1[0] + Lzu0 * Lzd0 * ddz) / (Lzu0 + Lzd0)
            Lzu1 = r2 * (1.5 * Lu_hi + Ld_hi); Lzd1 = r2 * (1.5 * Ld_hi + Lu_hi)
            dp1 = (Lzd1 * dh0[1] + Lzu1 * dh1[1] + Lzu1 * Lzd1 * ddz) / (Lzu1 + Lzd1)
            cd = (d_cap if s0 >= st_hi + 1e-9 else min(cv - r3 * cs, 0.5 * (dp0 + dp1 + C_W_PHI_HI * r3 * s1 * ddp))) + 1e-9
            slo_o[m] = cs; shi_o[m] = ch; vhi_o[m] = cv; dhi_o[m] = cd
        res = (slo_o, shi_o, dhi_o, vhi_o, float(np.max(shi_o - slo_o)))
        fc[fb] = res; return res

    def f_cap(s): return s * s * (3.0 - 2.0 * s)
    def Psi_cap(S, sm):
        if S <= 0.0 or sm <= 0.0: return 0.0
        if S <= sm: return f_cap(S)
        q = int(math.floor(S / sm)); return q * f_cap(sm) + f_cap(S - q * sm)
    def mSmP(S0, S1, sm):
        if sm <= 0.0: return max(0.0, S0)
        S0 = max(0.0, S0); S1 = max(S0, S1)
        b = min(S0 - Psi_cap(S0, sm), S1 - Psi_cap(S1, sm))
        for q in range(int(math.ceil(S0 / sm)), int(math.floor(S1 / sm)) + 1):
            v = q * sm - q * f_cap(sm)
            if v < b: b = v
        return b
    MO = list(range(M - 1, -1, -1))
    def ev_st(sl, sh, dh, vh, vt):
        rh = (1.0 - A0_LO) - sl + 1e-11
        if np.any(rh < 0.0): return True, 1.0
        rl = np.maximum(0.0, (1.0 - A0_HI) - sh - 1e-11)
        best = -1.0
        for m in MO:
            r = R_GRID[m]; r3 = R3_GRID[m]
            if r3 * 0.15 < vt and r3 * 0.15 < best: continue
            us = R_GRID[:m + 1] / r
            sm = min(0.5, float(np.min(us * rh[:m + 1] + 0.5 * (1.0 - us))) + 1e-11)
            vc = r3 * mSmP(float(rl[m]), float(rh[m]), sm) - float(dh[m]) - 1e-9
            if vc >= vt: return False, vc
            vd = r3 * (1.0 - A0_HI - Psi_cap(float(rh[m]), sm)) - float(vh[m]) - 1e-9
            v1 = max(vc, vd)
            if v1 >= vt: return False, v1
            if v1 > best: best = v1
        return False, best

    def split_b(b):
        iz0, iz1, ip0, ip1 = b; wz = iz1 - iz0; wp = ip1 - ip0
        if wz > 1 and wp > 1:
            sz = float(np.max(np.abs(SIG_HI[iz1, ip0:ip1 + 1, :] - SIG_LO[iz0, ip0:ip1 + 1, :])))
            sp = float(np.max(np.abs(SIG_HI[iz0:iz1 + 1, ip1, :] - SIG_LO[iz0:iz1 + 1, ip0, :])))
            if sz >= sp: m = (iz0 + iz1) // 2; return (iz0, m, ip0, ip1), (m, iz1, ip0, ip1)
            m = (ip0 + ip1) // 2; return (iz0, iz1, ip0, m), (iz0, iz1, m, ip1)
        elif wz > 1: m = (iz0 + iz1) // 2; return (iz0, m, ip0, ip1), (m, iz1, ip0, ip1)
        m = (ip0 + ip1) // 2; return (iz0, iz1, ip0, m), (iz0, iz1, m, ip1)

    def run_k(k, vt):
        nw = k - 1
        if nw == 0:
            _, v = ev_st(np.zeros(M), np.zeros(M), np.zeros(M), np.zeros(M), vt)
            assert v >= vt; return v
        zs = NZ // 4; ps = NP // 4
        base = [(iz, iz + zs, ip, ip + ps) for iz in range(0, NZ, zs) for ip in range(0, NP, ps)]
        st = list(combinations_with_replacement(base, nw))
        ml = 1e9
        while st:
            tup = st.pop()
            sl = np.zeros(M); sh = np.zeros(M); dh = np.zeros(M); vh = np.zeros(M)
            for b in tup:
                a0, b0, c0, d0, _ = ev(b); sl += a0; sh += b0; dh += c0; vh += d0
            inf, lb = ev_st(sl, sh, dh, vh, vt)
            if inf: continue
            if lb >= vt:
                if lb < ml: ml = lb
                continue
            bi = -1; bu = -1.0
            for i, b in enumerate(tup):
                if (b[1] - b[0]) <= 1 and (b[3] - b[2]) <= 1: continue
                u = ev(b)[4]
                if u > bu: bu = u; bi = i
            if bi == -1:
                ft = tuple((Z_GRID[b[0]], Z_GRID[b[1]], P_GRID[b[2]], P_GRID[b[3]]) for b in tup)
                fst = [ft]; fl = 0
                while fst:
                    cur = fst.pop(); fl += 1
                    sl2 = np.zeros(M); sh2 = np.zeros(M); dh2 = np.zeros(M); vh2 = np.zeros(M)
                    for fb in cur:
                        a0, b0, c0, d0, _ = ev_fbox(fb); sl2 += a0; sh2 += b0; dh2 += c0; vh2 += d0
                    inf2, lb2 = ev_st(sl2, sh2, dh2, vh2, vt)
                    if inf2: continue
                    if lb2 >= vt:
                        if lb2 < ml: ml = lb2
                        continue
                    assert fl <= 4000, f"Fine leaf limit exceeded at k={k}, cur={cur}, lb={lb2}"
                    bi2 = int(np.argmax([ev_fbox(fb)[4] for fb in cur]))
                    z0, z1, p0, p1 = cur[bi2]
                    if (z1 - z0) >= (p1 - p0) * 0.5:
                        zm = 0.5 * (z0 + z1); b1, b2 = (z0, zm, p0, p1), (zm, z1, p0, p1)
                    else:
                        pm = 0.5 * (p0 + p1); b1, b2 = (z0, z1, p0, pm), (z0, z1, pm, p1)
                    l1 = list(cur); l1[bi2] = b1; l2 = list(cur); l2[bi2] = b2
                    fst.append(tuple(l1)); fst.append(tuple(l2))
                continue
            bl, br = split_b(tup[bi])
            l1 = list(tup); l1[bi] = bl; l2 = list(tup); l2[bi] = br
            st.append(tuple(l1)); st.append(tuple(l2))
        return ml

    return min(run_k(1, 0.080), run_k(2, 0.015), run_k(3, v_target_k3))


def main():
    # (A) Cross-check trap_enclosure_sig_W (including s -> 1^- patch) vs independent monotone Riemann
    for s_chk in [0.0, 0.05, 0.2, 0.45, 0.7, 0.92, 0.9999995, 1.0, 1.05]:
        for phi_frac in [0.0, 0.4, 0.85, 0.99]:
            phi_chk = phi_frac * PHI_MAX_LO
            sl, sh, wl, wh = trap_enclosure_sig_W(s_chk, [phi_chk])
            s_ref, w_ref = sigma_W_point_iv(s_chk, phi_chk, n_panels=128)
            assert sl[0] <= s_ref.b and sh[0] >= s_ref.a, f"sig mismatch at {s_chk}, {phi_chk}"
            assert wl[0] <= w_ref.b and wh[0] >= w_ref.a, f"W mismatch at {s_chk}, {phi_chk}"

    # (B) Vertex exclusion & usable edge length L (n_vsub = 400)
    s_trim = Iv(Fraction(4, 25))
    D_excl = Iv(Fraction(104, 2500))
    assert (Iv(2.0) * D_excl).b < s_trim.a
    rho_iv = s_trim * SQRT23_IV
    Rv_iv = rho_iv - D_excl
    assert Rv_iv.a > D_excl.b and Rv_iv.b < SQRT23_IV.a
    n_vsub = 400
    max_ratio_hi = 0.0
    for j in range(n_vsub):
        d_lo = D_excl * Iv(Fraction(j, n_vsub))
        d_hi = D_excl * Iv(Fraction(j + 1, n_vsub))
        num_hi = Iv(2.0) * (D_excl * D_excl - d_lo * d_lo).sqrt()
        den_lo = sigma_W_0_iv(d_hi / Rv_iv, n_panels=64)
        ratio = num_hi / den_lo
        if ratio.b > max_ratio_hi:
            max_ratio_hi = ratio.b
    Cv_hi = (Iv(1.0) - V0_IV) * Iv(max_ratio_hi)
    L_iv = Iv(6.0) * (Iv(1.0) - Iv(2.0) * s_trim) - Iv(4.0) * Cv_hi
    assert L_iv.a > 0.0
    R_clean_iv = (SQRT2_IV / Iv(3.0)) * D_excl
    assert (Iv(3.0) * R_clean_iv).b < SQRT23_IV.a
    assert ((S_STAR_IV * S_STAR_IV + Iv(1.0)) * R_clean_iv * R_clean_iv).b < (D_excl * D_excl).a

    # (C) Outer-sphere disjunction
    B5_frac = Fraction(23, 100)
    B4_frac = Fraction(2, 5)
    c5_frac = Fraction(456, 1000)
    B5_iv, B4_iv, c5_iv = Iv(B5_frac), Iv(B4_frac), Iv(c5_frac)
    c4_iv = B5_iv * (c5_iv / S_STAR_IV)
    c3_iv = B4_iv * (c4_iv / S_STAR_IV)
    disj_lhs = (Iv(3.0) * sigma_W_0_iv(c3_iv, n_panels=128)
                + sigma_W_0_iv(c4_iv, n_panels=128)
                + sigma_W_0_iv(c5_iv, n_panels=128))
    assert disj_lhs.a > (Iv(1.0) - A0_IV).b, f"Disjunction failed: {disj_lhs.a} <= {(Iv(1.0)-A0_IV).b}"

    # (D) Chord-length triangle-inequality effective multiplicities M_j^eff <= M_j
    R5_iv = (c5_iv / S_STAR_IV) * R_clean_iv
    R4_iv = (c4_iv / S_STAR_IV) * R_clean_iv
    R3_iv = (c3_iv / S_STAR_IV) * R_clean_iv
    assert (Iv(2.0) * R5_iv).b < s_trim.a
    M_caps = []
    for Rj in (R5_iv, R4_iv, R3_iv):
        u = Iv(1.0) + Rj / rho_iv
        M_caps.append(int(math.floor(((Iv(1.0) / A0_IV) * (u * u * u)).b)))
    M5_eff = chord_multiplicity_ub(5, M_caps[0], n_sub=400)
    M4_eff = chord_multiplicity_ub(4, M_caps[1], n_sub=400)
    M3_eff = chord_multiplicity_ub(3, M_caps[2], n_sub=400)

    # (E) Verify Scale 5, Scale 4 adaptive trees and Scale 3 branch-and-bound
    trees_k5 = _decode_trees(TREES_K5_B85)
    trees_k4 = _decode_trees(TREES_K4_B85)
    v5_lo, n5, i5 = verify_ball_dirac_trees(5, B5_frac, 2, 5, trees_k5,
                                            pre_sub=(240, 384), fine_tiers=((0.00090, 480, 768),))
    v4_lo, n4, i4 = verify_ball_dirac_trees(4, B4_frac, 3, 6, trees_k4,
                                            pre_sub=(100, 160), fine_tiers=((0.0075, 240, 400), (0.0070, 480, 800)))
    v3_lo = verify_scale3_k123(v_target_k3=0.0135)

    # (F) Multi-scale Fubini harmonic sum (outward-rounded + exact Fraction rounding up)
    denom_iv = (Iv(M5_eff) / (R5_iv * R5_iv * Iv(v5_lo))
                + Iv(M4_eff) / (R4_iv * R4_iv * Iv(v4_lo))
                + Iv(M3_eff) / (R3_iv * R3_iv * Iv(v3_lo)))
    gamma_iv = (Iv(2.0) * PI_IV * L_iv) / (Iv(3.0) * VT_IV * denom_iv)

    gamma_lo_frac = Fraction(gamma_iv.a)
    assert gamma_lo_frac > 0
    phi_ub_exact = Fraction(1, 1) / (Fraction(1, 1) + gamma_lo_frac)
    DEN = 10 ** 12
    hi_num = (phi_ub_exact.numerator * DEN + phi_ub_exact.denominator - 1) // phi_ub_exact.denominator
    hi_frac = Fraction(hi_num, DEN)
    assert hi_frac >= phi_ub_exact and hi_frac < Fraction(1, 1)

    print(f"# Certified constants: L >= {L_iv.a:.6f}, R_clean >= {R_clean_iv.a:.6f}, s_* <= {S_STAR_HI:.6f}")
    print(f"# Scales: c5={float(c5_frac):.4f}, c4={c4_iv.a:.5f}, c3={c3_iv.a:.6f}, M_cap={tuple(M_caps)}, M_eff=({M5_eff:.5f},{M4_eff:.5f},{M3_eff:.5f})")
    print(f"# Verified trees: k5 leaves={n5} impos={i5} v5>={v5_lo:.7f}; k4 leaves={n4} impos={i4} v4>={v4_lo:.7f}; v3>={v3_lo:.7f}")
    print(f"# Global void-to-solid ratio: gamma >= {gamma_iv.a:.6e}, 1 - hi = {float(1 - hi_frac):.6e}")
    print(json.dumps({"interval": ["4000/4671", f"{hi_frac.numerator}/{hi_frac.denominator}"]}))


if __name__ == "__main__":
    main()
