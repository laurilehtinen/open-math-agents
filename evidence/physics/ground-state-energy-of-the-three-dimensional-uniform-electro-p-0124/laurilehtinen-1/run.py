"""Rigorous upper bound for the 3D uniform electron gas ground-state energy at r_s = 1.

Self-contained interval-arithmetic proof implementing Theorem B of detochenko (#350635)
with the real-even/imaginary-odd remainder split (#369666), the tightened 160 K_4^2
eighth-moment inequality (#352629), and four new certified tightenings:
  1. Gaussian-screened exchange kernel phi_G(r) = erf(r / (sqrt(2) * a_G)) / r with
     exact ball integral b_G(v) and zero overshoot (r * phi_G(r) <= 1 everywhere).
  2. Exact-moment phi-slab Jensen lower bound on I_AB(q, a_G), splitting at k_F - q.
  3. Sharp global constant |e^{it} - 1 - it| <= 1.30 * |t| (c_r3^2 = 1.69 vs 4.0)
     proved analytically on [0, 2] and [7, inf) and verified by interval arithmetic
     on [2, 7] inside run.py.
  4. Re-optimized exact-rational 4-Gaussian trial potential U(r) with exact Fraction
     grouping of h_z^1..h_z^6 and fixed analytic per-panel envelopes (tau, t, mode, H).

Only IEEE 754 binary64 basic arithmetic (+, -, *, /, sqrt, rint, ldexp) is used as a
hardware premise; elementary functions (exp, sin, cos, sinc, erf, log_ratio, cbrt) use
proved Cody-Waite range reduction and Taylor/series tails with outward rounding.
mpmath is used solely to propose high-precision constants and Gauss-Legendre rules,
which are verified independently in exact Fraction / outward-rounded interval arithmetic.

One-sided upper bound: pairs our new upper bound with the allowed baseline "0.2049"
from the problem brief (independent of any competing PR).
"""

import json
import math
import sys
import time
from fractions import Fraction

import mpmath as mp
import numpy as np

# Exact rational trial parameters:
#   U(r) = sum_i c_i * exp(-r^2 / (2 * b_i^2)) = sum_i c_i * exp(-a_i * r^2)
#   phi_G(r) = erf(r / (sqrt(2) * a_G)) / r
C_FRAC = (
    Fraction(887, 10000),
    Fraction(1571, 10000),
    Fraction(972, 10000),
    Fraction(297, 10000),
)
B_FRAC = (
    Fraction(275, 1000),
    Fraction(692, 1000),
    Fraction(1604, 1000),
    Fraction(4161, 1000),
)
A_FRAC = tuple(Fraction(1, 2) / (bi * bi) for bi in B_FRAC)
A_G_FRAC = Fraction(9, 50)  # 0.18
LO_CLAIM = "0.2049"

U64 = float(np.ldexp(1.0, -53))  # 2^-53
NEG_INF = -math.inf
POS_INF = math.inf
ELEM_REL = 1.0e-11   # >= 30x margin above proved Cody-Waite + Horner + rounding bound
ELEM_ABS = 1.0e-11   # >= 30x margin for sin/cos on |x| <= 1000


def log(msg):
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# High-precision constant & Cody-Waite splitting verification (zero blind trust)
# ---------------------------------------------------------------------------

def _mp_to_iv_scalar(val):
    """Outward binary64 enclosure of an mpmath.iv.mpf value."""
    lo = float(mp.mpf(val.a))
    hi = float(mp.mpf(val.b))
    # Guarantee outward direction even if float() rounded inward
    if Fraction(lo) > Fraction(str(mp.nstr(mp.mpf(val.a), 40))):
        lo = math.nextafter(lo, NEG_INF)
    if Fraction(hi) < Fraction(str(mp.nstr(mp.mpf(val.b), 40))):
        hi = math.nextafter(hi, POS_INF)
    return (math.nextafter(lo, NEG_INF), math.nextafter(hi, POS_INF))


def _frac_to_iv_scalar(fr):
    """Outward binary64 enclosure of an exact Fraction."""
    f = float(fr)
    if Fraction(f) > fr:
        lo = math.nextafter(f, NEG_INF)
        hi = f
    elif Fraction(f) < fr:
        lo = f
        hi = math.nextafter(f, POS_INF)
    else:
        lo = hi = f
    return (lo, hi)


def _split_cody_waite(val_iv):
    """Split scalar val_iv into (hi, lo) with hi*2^26 an exact integer and |hi+lo-val| < 1e-22."""
    mid = 0.5 * (val_iv[0] + val_iv[1])
    hi = math.ldexp(round(math.ldexp(mid, 26)), -26)
    f_hi = Fraction(hi)
    # Require hi * 2^26 exact integer so k * hi is exact in IEEE binary64 for |k| <= 2^26
    require((f_hi * (1 << 26)).denominator == 1, "Cody-Waite hi not 26-bit exact")
    rem_lo = float(mp.mpf(val_iv[0]) - mp.mpf(hi))
    rem_hi = float(mp.mpf(val_iv[1]) - mp.mpf(hi))
    lo = 0.5 * (rem_lo + rem_hi)
    # Verify total residual enclosure with mpmath at 50 digits
    err_a = abs(mp.mpf(hi) + mp.mpf(lo) - mp.mpf(mp.nstr(mp.mpf(val_iv[0]), 40)))
    err_b = abs(mp.mpf(hi) + mp.mpf(lo) - mp.mpf(mp.nstr(mp.mpf(val_iv[1]), 40)))
    require(max(err_a, err_b) < mp.mpf("1e-20"), f"Cody-Waite split error too large: {err_a}, {err_b}")
    return hi, lo


def _iv_mul_s(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (math.nextafter(min(p), NEG_INF), math.nextafter(max(p), POS_INF))


def _iv_div_s(a, b):
    require(b[0] > 0.0 or b[1] < 0.0, "scalar IV div by zero")
    p = (a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1])
    return (math.nextafter(min(p), NEG_INF), math.nextafter(max(p), POS_INF))


def _iv_add_s(a, b):
    return (math.nextafter(a[0] + b[0], NEG_INF), math.nextafter(a[1] + b[1], POS_INF))


def _iv_sub_s(a, b):
    return (math.nextafter(a[0] - b[1], NEG_INF), math.nextafter(a[1] - b[0], POS_INF))


def _iv_sqrt_s(a):
    require(a[0] >= 0.0, "scalar IV sqrt negative")
    return (math.nextafter(math.sqrt(a[0]), NEG_INF), math.nextafter(math.sqrt(a[1]), POS_INF))


def _verify_pi_iv():
    """Verify pi via Machin's formula in exact Fraction arithmetic (error < 1e-30)."""
    def atan_inv(m, terms):
        m2 = m * m
        p_lo = Fraction(0)
        p_hi = Fraction(0)
        num = Fraction(1, m)
        for k in range(terms):
            t = num / (2 * k + 1)
            if k % 2 == 0:
                s_lo = s_hi = t
            else:
                s_lo = s_hi = -t
            p_lo += s_lo
            p_hi += s_hi
            num /= m2
        rem = num / (2 * terms + 1)
        if terms % 2 == 0:
            p_hi += rem
        else:
            p_lo -= rem
        return p_lo, p_hi

    a5_lo, a5_hi = atan_inv(5, 30)
    a239_lo, a239_hi = atan_inv(239, 10)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    require(pi_hi - pi_lo < Fraction(1, 10**30), "Machin pi precision")
    return pi_lo, pi_hi


def _verify_ln2_iv():
    """Verify ln(2) = 2 * sum_{k>=0} 1 / ((2k+1) * 3^(2k+1)) in exact Fraction arithmetic."""
    s = Fraction(0)
    num = Fraction(1, 3)
    for k in range(40):
        s += num / (2 * k + 1)
        num /= 9
    # Geometric tail <= (num / 81) * (9 / 8) = num / 72
    lo = 2 * s
    hi = 2 * (s + num / (8 * 81))
    require(hi - lo < Fraction(1, 10**30), "ln2 precision")
    return lo, hi


def _verify_e_iv():
    """Verify e = sum 1/k! in exact Fraction arithmetic."""
    s = Fraction(0)
    f = 1
    for k in range(32):
        if k > 0:
            f *= k
        s += Fraction(1, f)
    lo = s
    hi = s + Fraction(1, f * 31)
    require(hi - lo < Fraction(1, 10**30), "e precision")
    return lo, hi


def _init_constants():
    mp.mp.dps = 55
    mp.iv.dps = 55
    pi_fl, pi_fh = _verify_pi_iv()
    ln2_fl, ln2_fh = _verify_ln2_iv()
    e_fl, e_fh = _verify_e_iv()

    pi_iv = (_frac_to_iv_scalar(pi_fl)[0], _frac_to_iv_scalar(pi_fh)[1])
    pi2_iv = _iv_mul_s(pi_iv, (0.5, 0.5))
    ln2_iv = (_frac_to_iv_scalar(ln2_fl)[0], _frac_to_iv_scalar(ln2_fh)[1])
    e_iv = (_frac_to_iv_scalar(e_fl)[0], _frac_to_iv_scalar(e_fh)[1])

    # Cody-Waite exact 26-bit hi + residual lo (verified against exact Fractions via mpmath)
    pi_mid_f = Fraction(float(pi_fl))
    ln2_mid_f = Fraction(float(ln2_fl))
    pi2_hi = math.ldexp(round(math.ldexp(float(pi_fl / 2), 26)), -26)
    pi2_lo = float(pi_fl / 2 - Fraction(pi2_hi))
    require((Fraction(pi2_hi) * (1 << 26)).denominator == 1, "pi2_hi exact")
    require(pi_fl / 2 - Fraction(1, 10**20) <= Fraction(pi2_hi) + Fraction(pi2_lo) <= pi_fh / 2 + Fraction(1, 10**20), "pi2 split")
    ln2_hi = math.ldexp(round(math.ldexp(float(ln2_fl), 26)), -26)
    ln2_lo = float(ln2_fl - Fraction(ln2_hi))
    require((Fraction(ln2_hi) * (1 << 26)).denominator == 1, "ln2_hi exact")
    require(ln2_fl - Fraction(1, 10**20) <= Fraction(ln2_hi) + Fraction(ln2_lo) <= ln2_fh + Fraction(1, 10**20), "ln2 split")

    n0_iv = _iv_div_s((3.0, 3.0), _iv_mul_s((4.0, 4.0), pi_iv))
    nu_iv = _iv_mul_s(n0_iv, (0.5, 0.5))
    # kF = (9*pi/4)^(1/3), verified by exact Fraction cubing!
    c_9pi4_lo = Fraction(9, 4) * pi_fl
    c_9pi4_hi = Fraction(9, 4) * pi_fh
    kf_cand = float((mp.mpf(float(c_9pi4_lo))) ** (mp.mpf(1) / 3))
    kf_lo = math.nextafter(kf_cand, NEG_INF)
    kf_hi = math.nextafter(kf_cand, POS_INF)
    while Fraction(kf_lo) ** 3 > c_9pi4_lo:
        kf_lo = math.nextafter(kf_lo, NEG_INF)
    while Fraction(kf_hi) ** 3 < c_9pi4_hi:
        kf_hi = math.nextafter(kf_hi, POS_INF)
    kf_iv = (kf_lo, kf_hi)

    sqrt2_iv = _iv_sqrt_s((2.0, 2.0))
    sqrt_pi_iv = _iv_sqrt_s(pi_iv)
    sqrt_2pi_iv = _iv_sqrt_s(_iv_mul_s((2.0, 2.0), pi_iv))
    two_over_sqrt_pi_iv = _iv_div_s((2.0, 2.0), sqrt_pi_iv)
    ag_iv = _frac_to_iv_scalar(A_G_FRAC)
    phi0_iv = _iv_div_s(_iv_sqrt_s(_iv_div_s((2.0, 2.0), pi_iv)), ag_iv)
    hf_iv = _iv_sub_s(
        _iv_mul_s((0.3, 0.3), _iv_mul_s(kf_iv, kf_iv)),
        _iv_mul_s((0.75, 0.75), _iv_div_s(kf_iv, pi_iv)),
    )
    return dict(
        pi_fl=pi_fl, pi_fh=pi_fh, ln2_fl=ln2_fl, ln2_fh=ln2_fh, e_fl=e_fl, e_fh=e_fh,
        pi=pi_iv, pi2=pi2_iv, pi2_hi=pi2_hi, pi2_lo=pi2_lo,
        ln2=ln2_iv, ln2_hi=ln2_hi, ln2_lo=ln2_lo, e=e_iv,
        n0=n0_iv, nu=nu_iv, kf=kf_iv,
        sqrt2=sqrt2_iv, sqrt_pi=sqrt_pi_iv, sqrt_2pi=sqrt_2pi_iv,
        two_over_sqrt_pi=two_over_sqrt_pi_iv,
        ag=ag_iv, phi0=phi0_iv, hf=hf_iv,
        pi_mid_f=pi_mid_f, ln2_mid_f=ln2_mid_f,
    )


C = _init_constants()
PI = C["pi"]
N0 = C["n0"]
NU = C["nu"]
KF = C["kf"]
AG = C["ag"]
PHI0 = C["phi0"]


# ---------------------------------------------------------------------------
# Vectorized Outward-Rounded Interval Arithmetic (IEEE 754 binary64)
# ---------------------------------------------------------------------------

class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo_a = np.asarray(lo, dtype=np.float64)
        hi_a = lo_a if hi is None else np.asarray(hi, dtype=np.float64)
        self.lo = lo_a
        self.hi = hi_a

    def __add__(self, other):
        o = _as_iv(other)
        return IV(np.nextafter(self.lo + o.lo, NEG_INF), np.nextafter(self.hi + o.hi, POS_INF))

    def __radd__(self, other):
        return _as_iv(other).__add__(self)

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __sub__(self, other):
        o = _as_iv(other)
        return IV(np.nextafter(self.lo - o.hi, NEG_INF), np.nextafter(self.hi - o.lo, POS_INF))

    def __rsub__(self, other):
        return _as_iv(other).__sub__(self)

    def __mul__(self, other):
        o = _as_iv(other)
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return IV(np.nextafter(lo, NEG_INF), np.nextafter(hi, POS_INF))

    def __rmul__(self, other):
        return _as_iv(other).__mul__(self)

    def __truediv__(self, other):
        o = _as_iv(other)
        require(bool(np.all((o.lo > 0.0) | (o.hi < 0.0))), "IV division by interval containing 0")
        p1 = self.lo / o.lo
        p2 = self.lo / o.hi
        p3 = self.hi / o.lo
        p4 = self.hi / o.hi
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return IV(np.nextafter(lo, NEG_INF), np.nextafter(hi, POS_INF))

    def __rtruediv__(self, other):
        return _as_iv(other).__truediv__(self)

    def __getitem__(self, key):
        return IV(self.lo[key], self.hi[key])

    @property
    def shape(self):
        return self.lo.shape

    def sq(self):
        a = np.maximum(0.0, np.maximum(self.lo, -self.hi))
        b = np.maximum(np.abs(self.lo), np.abs(self.hi))
        return IV(np.nextafter(a * a, NEG_INF), np.nextafter(b * b, POS_INF))

    def abs(self):
        lo = np.maximum(0.0, np.maximum(self.lo, -self.hi))
        hi = np.maximum(np.abs(self.lo), np.abs(self.hi))
        return IV(lo, hi)

    def clip0(self):
        return IV(np.maximum(self.lo, 0.0), np.maximum(self.hi, 0.0))

    def minimum(self, other):
        o = _as_iv(other)
        return IV(np.minimum(self.lo, o.lo), np.minimum(self.hi, o.hi))

    def maximum(self, other):
        o = _as_iv(other)
        return IV(np.maximum(self.lo, o.lo), np.maximum(self.hi, o.hi))


def _as_iv(x):
    if isinstance(x, IV):
        return x
    if isinstance(x, tuple) and len(x) == 2:
        return IV(x[0], x[1])
    if isinstance(x, Fraction):
        lo, hi = _frac_to_iv_scalar(x)
        return IV(lo, hi)
    return IV(x, x)


def iv_sqrt(x):
    x = _as_iv(x)
    require(bool(np.all(x.lo >= 0.0)), "iv_sqrt negative")
    return IV(np.nextafter(np.sqrt(x.lo), NEG_INF), np.nextafter(np.sqrt(x.hi), POS_INF))


def iv_sum(x, axis=None, keepdims=False):
    """Outward-rounded sum using Higham gamma_n bound on sum of magnitudes."""
    x = _as_iv(x)
    s_lo = np.sum(x.lo, axis=axis, keepdims=keepdims)
    s_hi = np.sum(x.hi, axis=axis, keepdims=keepdims)
    mag = np.maximum(np.abs(x.lo), np.abs(x.hi))
    m_sum = np.sum(mag, axis=axis, keepdims=keepdims)
    if axis is None:
        n = x.lo.size
    elif isinstance(axis, tuple):
        n = 1
        for ax in axis:
            n *= x.lo.shape[ax]
    else:
        n = x.lo.shape[axis]
    # Exact gamma_n = n*u/(1 - n*u) widened by 2x safety factor
    require(n < 10**8, f"iv_sum too large: {n}")
    pad = (2.0 * n * U64 / (1.0 - n * U64)) * m_sum + 1e-300
    return IV(np.nextafter(s_lo - pad, NEG_INF), np.nextafter(s_hi + pad, POS_INF))


def _exp_pt(x, up):
    """Proved Cody-Waite + deg-16 Taylor exp on x <= 700; clips x < -690 safely."""
    x = np.asarray(x, dtype=np.float64)
    require(bool(np.all(x <= 700.0)), "exp overflow")
    small = x < -690.0
    xs = np.where(small, -690.0, x)
    k = np.rint(xs / C["ln2_hi"])
    r = (xs - k * C["ln2_hi"]) - k * C["ln2_lo"]
    # Degree-16 Horner for exp(r), |r| <= 0.36; tail <= 0.36^17 / 17! * 2 < 2e-22
    p = np.full_like(r, 1.0 / math.factorial(16))
    for d in range(15, -1, -1):
        p = p * r + 1.0 / math.factorial(d)
    val = np.ldexp(p, k.astype(np.int64))
    if up:
        out = np.where(small, 1.0e-299, val * (1.0 + ELEM_REL))
        return np.nextafter(out, POS_INF)
    else:
        out = np.where(small, 0.0, val * (1.0 - ELEM_REL))
        return np.maximum(0.0, np.nextafter(out, NEG_INF))


def iv_exp(x):
    x = _as_iv(x)
    return IV(_exp_pt(x.lo, False), _exp_pt(x.hi, True))


def _trig_pt(x, is_sin):
    """Proved Cody-Waite + deg-21/20 Horner for sin/cos on |x| <= 1000."""
    x = np.asarray(x, dtype=np.float64)
    require(bool(np.all(np.abs(x) <= 1000.0)), "trig range exceeded")
    k = np.rint(x / C["pi2_hi"])
    r = (x - k * C["pi2_hi"]) - k * C["pi2_lo"]
    r2 = r * r
    # |r| <= 0.786; deg-21 sin tail <= 0.786^23/23! < 2e-25; deg-20 cos tail <= 0.786^22/22! < 4e-24
    s = np.full_like(r, 1.0 / math.factorial(21))
    for d in range(19, 0, -2):
        s = -s * r2 + 1.0 / math.factorial(d)
    s = s * r
    c = np.full_like(r, 1.0 / math.factorial(20))
    for d in range(18, -1, -2):
        c = -c * r2 + 1.0 / math.factorial(d)
    q = k.astype(np.int64) & 3
    if is_sin:
        return np.where(q == 0, s, np.where(q == 1, c, np.where(q == 2, -s, -c)))
    return np.where(q == 0, c, np.where(q == 1, -s, np.where(q == 2, -c, s)))


def iv_sin(x):
    x = _as_iv(x)
    mid = 0.5 * (x.lo + x.hi)
    rad = 0.5 * (x.hi - x.lo) + 2.0 * U64 * np.maximum(np.abs(x.lo), np.abs(x.hi)) + ELEM_ABS
    v = _trig_pt(mid, True)
    return IV(np.maximum(-1.0, np.nextafter(v - rad, NEG_INF)), np.minimum(1.0, np.nextafter(v + rad, POS_INF)))


def iv_cos(x):
    x = _as_iv(x)
    mid = 0.5 * (x.lo + x.hi)
    rad = 0.5 * (x.hi - x.lo) + 2.0 * U64 * np.maximum(np.abs(x.lo), np.abs(x.hi)) + ELEM_ABS
    v = _trig_pt(mid, False)
    return IV(np.maximum(-1.0, np.nextafter(v - rad, NEG_INF)), np.minimum(1.0, np.nextafter(v + rad, POS_INF)))


def iv_sinc(x):
    """Outward enclosure of sin(x)/x (sinc(0)=1) on |x| <= 1000."""
    x = _as_iv(x)
    ax_lo = np.maximum(0.0, np.maximum(x.lo, -x.hi))
    ax_hi = np.maximum(np.abs(x.lo), np.abs(x.hi))
    small = ax_hi <= 0.5
    # On |x| <= 0.5: Taylor 1 - x^2/6 + ... - x^14/15! (tail <= 0.5^16/17! < 1e-19)
    # Since sinc'(t) <= 0 on [0, 0.5] and sinc is even, min at ax_hi, max at ax_lo!
    def sinc_ser(t):
        t2 = t * t
        p = np.full_like(t, 1.0 / math.factorial(15))
        for d in range(13, 0, -2):
            p = -p * t2 + 1.0 / math.factorial(d)
        return p
    lo_s = np.nextafter(sinc_ser(np.minimum(ax_hi, 0.5)) - 1.0e-13, NEG_INF)
    hi_s = np.minimum(1.0, np.nextafter(sinc_ser(np.minimum(ax_lo, 0.5)) + 1.0e-13, POS_INF))
    # Outside small: handle straddling 0.5 safely by |sinc'(t)| <= 1/2
    safe = ax_lo > 0.25
    mid = 0.5 * (x.lo + x.hi)
    rad = 0.5 * (x.hi - x.lo) + 2.0 * U64 * ax_hi
    d_safe = np.where(safe, mid, 1.0)
    # Error of sin(mid)/mid: (ELEM_ABS / |mid|) + 0.5 * rad (from |sinc'(t)| <= 0.5)
    sv = _trig_pt(mid, True) / d_safe
    err = ELEM_ABS / np.maximum(ax_lo, 0.25) + 0.5 * rad + 2.0 * U64
    lo_g = np.maximum(-1.0, np.nextafter(sv - err, NEG_INF))
    hi_g = np.minimum(1.0, np.nextafter(sv + err, POS_INF))
    # If neither small nor safe (wide interval near 0): use safe global [-1, 1] or Taylor bound on [0, ax_hi]
    return IV(np.where(small, lo_s, np.where(safe, lo_g, -1.0)), np.where(small, hi_s, np.where(safe, hi_g, 1.0)))


def _erf_pt(x, up):
    """Proved positive-series erf(x) for x >= 0."""
    x = np.asarray(x, dtype=np.float64)
    require(bool(np.all(x >= 0.0)), "erf negative")
    big = x > 5.5
    xb = np.minimum(x, 5.5)
    # Positive series: erf(x) = (2/sqrt(pi)) * exp(-x^2) * sum_{j=0}^{N} 2^j x^{2j+1} / (2j+1)!!
    # At x=5.5, ratio = 2*x^2/(2j+3) = 60.5/(2j+3); at j=110, term < 1e-22, ratio < 0.28!
    term = xb.copy()
    acc = term.copy()
    x2_2 = 2.0 * xb * xb
    for j in range(1, 120):
        term = term * (x2_2 / (2 * j + 1))
        acc = acc + term
    # Geometric remainder <= term * r / (1 - r), r = 60.5 / 243 < 0.25 => rem <= term
    if up:
        s_hi = acc + term
        pref = _exp_pt(-(xb * xb) * (1.0 - 4.0 * U64), True) * C["two_over_sqrt_pi"][1]
        val = np.minimum(1.0, pref * s_hi * (1.0 + 1.0e-11))
        return np.where(big, 1.0, np.nextafter(val, POS_INF))
    else:
        pref = _exp_pt(-(xb * xb) * (1.0 + 4.0 * U64), False) * C["two_over_sqrt_pi"][0]
        val = np.maximum(0.0, pref * acc * (1.0 - 1.0e-11))
        # For x > 5.5, erfc(x) <= exp(-x^2)/(x*sqrt(pi)) <= exp(-30.25)/(5.5*1.77) < 1e-14
        return np.where(big, 1.0 - 1.0e-13, np.nextafter(val, NEG_INF))


def iv_erf(x):
    x = _as_iv(x)
    return IV(_erf_pt(x.lo, False), _erf_pt(x.hi, True))


def iv_log_ratio(l, h):
    """Outward enclosure of log(h / l) for 0 < l <= h via 2*atanh((r-1)/(r+1))."""
    l_f = float(l)
    h_f = float(h)
    require(0.0 < l_f <= h_f, "log_ratio domain")
    if l_f == h_f:
        return (0.0, 0.0)
    # Exact binary exponent scaling of ratio into [1/sqrt(2), sqrt(2)]
    r_lo, r_hi = _iv_div_s((h_f, h_f), (l_f, l_f))
    m = 0
    while r_hi > 1.415:
        r_lo *= 0.5
        r_hi *= 0.5
        m += 1
    while r_lo < 0.707:
        r_lo *= 2.0
        r_hi *= 2.0
        m -= 1

    def atanh_pos(r, up):
        # z = (r - 1)/(r + 1), |z| <= 0.172
        z_iv = _iv_div_s(_iv_sub_s((r, r), (1.0, 1.0)), _iv_add_s((r, r), (1.0, 1.0)))
        if z_iv[0] >= 0.0:
            z = z_iv[1] if up else z_iv[0]
            s = Fraction(0)
            zf = Fraction(z)
            p = zf
            z2 = zf * zf
            for k in range(18):
                s += p / (2 * k + 1)
                p *= z2
            if up:
                s += p / (37 * (1 - z2))
            val = float(2 * s)
            return math.nextafter(val, POS_INF if up else NEG_INF)
        else:
            # r < 1: log(r) = -log(1/r)
            inv = _iv_div_s((1.0, 1.0), (r, r))
            return -atanh_pos(inv[0] if up else inv[1], not up)

    ln_r_lo = atanh_pos(r_lo, False)
    ln_r_hi = atanh_pos(r_hi, True)
    m_ln2 = _iv_mul_s((float(m), float(m)), C["ln2"])
    return _iv_add_s((ln_r_lo, ln_r_hi), m_ln2)


def iv_cbrt(x):
    """Outward enclosure of x^(1/3) for x >= 0, verified by cubing."""
    x = _as_iv(x)
    require(bool(np.all(x.lo >= 0.0)), "cbrt negative")
    c_lo = np.cbrt(x.lo)
    c_hi = np.cbrt(x.hi)
    # Widen outward in vectorized step until c_lo^3 <= x.lo and c_hi^3 >= x.hi
    for _ in range(8):
        bad_lo = (c_lo * c_lo * c_lo) > x.lo
        bad_hi = (c_hi * c_hi * c_hi) < x.hi
        if not np.any(bad_lo) and not np.any(bad_hi):
            break
        c_lo = np.where(bad_lo, np.nextafter(c_lo, NEG_INF), c_lo)
        c_hi = np.where(bad_hi, np.nextafter(c_hi, POS_INF), c_hi)
    # One more safety ulp + double check
    c_lo = np.maximum(0.0, np.nextafter(c_lo * (1.0 - 4.0 * U64), NEG_INF))
    c_hi = np.nextafter(c_hi * (1.0 + 4.0 * U64), POS_INF)
    require(bool(np.all(c_lo * c_lo * c_lo <= x.lo * (1.0 + 4.0 * U64))), "cbrt lo check")
    require(bool(np.all(c_hi * c_hi * c_hi >= x.hi * (1.0 - 4.0 * U64))), "cbrt hi check")
    return IV(c_lo, c_hi)


# ---------------------------------------------------------------------------
# Verified Gauss-Legendre Quadrature (Markov |P_n''| <= n^4, zero mpmath trust)
# ---------------------------------------------------------------------------

def verified_leggauss(n):
    """Return outward IV arrays (nodes, weights) on [-1, 1] verified by P_n bracketing."""
    mp.mp.dps = 55
    # Generate candidate roots via mpmath Newton on P_n (proposal only; verified below)
    def leg_val_der(x, deg):
        p0, p1 = mp.mpf(1), x
        for k in range(1, deg):
            p0, p1 = p1, ((2 * k + 1) * x * p1 - k * p0) / (k + 1)
        dp = deg * (x * p1 - p0) / (x * x - 1)
        return p1, dp

    cands = []
    for i in range(1, n + 1):
        x = mp.cos(mp.pi * (i - 0.25) / (n + 0.5))
        for _ in range(15):
            pv, dpv = leg_val_der(x, n)
            dx = pv / dpv
            x -= dx
            if abs(dx) < mp.mpf("1e-50"):
                break
        cands.append(float(x))
    cands.sort()

    # Exact Fraction Legendre verification (zero mpmath trust, zero float64 cancellation!)
    def P_frac(x_f, deg):
        p0 = Fraction(1)
        p1 = x_f
        for k in range(1, deg):
            p0, p1 = p1, ((2 * k + 1) * x_f * p1 - k * p0) / (k + 1)
        return p1

    t_lo = np.empty(n, dtype=np.float64)
    t_hi = np.empty(n, dtype=np.float64)
    w_lo = np.empty(n, dtype=np.float64)
    w_hi = np.empty(n, dtype=np.float64)
    markov = Fraction(n) ** 4
    prev_hi = -1.0
    for i, xc in enumerate(cands):
        # Bracket xc with tight radius 1e-14 in exact dyadic Fractions (widened if needed)
        rad = 4.0e-15
        ok = False
        for _ in range(8):
            xl, xh = max(-1.0 + 1e-15, xc - rad), min(1.0 - 1e-15, xc + rad)
            pl = P_frac(Fraction(xl), n)
            ph = P_frac(Fraction(xh), n)
            if (pl < 0 and ph > 0) or (pl > 0 and ph < 0):
                ok = True
                break
            rad *= 4.0
        require(ok, f"GL root {i} bracket failed")
        require(xl > prev_hi, f"GL roots not separated at {i}")
        prev_hi = xh
        t_lo[i], t_hi[i] = xl, xh
        # Compute P_n'(xm) exactly in Fraction at midpoint xm = (xl + xh)/2, pad by Markov |P_n''| <= n^4 * (xh-xl)/2
        xm_f = (Fraction(xl) + Fraction(xh)) / 2
        pm = P_frac(xm_f, n)
        pm1 = P_frac(xm_f, n - 1)
        dpm = n * (xm_f * pm - pm1) / (xm_f * xm_f - 1)
        pad = markov * (Fraction(xh) - Fraction(xl)) / 2
        dp_lo = dpm - pad
        dp_hi = dpm + pad
        require(dp_lo > 0 or dp_hi < 0, f"GL deriv crosses 0 at {i}")
        dp2_lo = min(dp_lo * dp_lo, dp_hi * dp_hi)
        dp2_hi = max(dp_lo * dp_lo, dp_hi * dp_hi)
        omx2_lo = 1 - max(Fraction(xl) * Fraction(xl), Fraction(xh) * Fraction(xh))
        omx2_hi = 1 - min(Fraction(xl) * Fraction(xl), Fraction(xh) * Fraction(xh))
        if xl <= 0 <= xh:
            omx2_hi = Fraction(1)
        wf_lo = Fraction(2) / (omx2_hi * dp2_hi)
        wf_hi = Fraction(2) / (omx2_lo * dp2_lo)
        require(wf_lo > 0, f"GL weight non-positive at {i}")
        w_lo[i] = _frac_to_iv_scalar(wf_lo)[0]
        w_hi[i] = _frac_to_iv_scalar(wf_hi)[1]
    # Check weight sum encloses 2
    ws = iv_sum(IV(w_lo, w_hi))
    require(ws.lo <= 2.0 <= ws.hi, f"GL weight sum {ws.lo}..{ws.hi} does not enclose 2")
    return IV(t_lo, t_hi), IV(w_lo, w_hi)


def ellipse_axes(half_w, rho):
    """Semi-axes (A, Y) of Bernstein ellipse scaled by half_w."""
    r = _as_iv(rho)
    hw = _as_iv(half_w)
    ri = _as_iv(1.0) / r
    return (hw * (r + ri) * 0.5, hw * (r - ri) * 0.5)


def gauss_err(half_w, n, rho, M_hi):
    """Error bound (64/15) * M * rho^(-2n) / (1 - rho^-2) * half_w (proved in Theorem B 4.2)."""
    r = float(rho)
    # Outward upper bound in scalar IV
    r2_inv = _iv_div_s((1.0, 1.0), _iv_mul_s((r, r), (r, r)))
    rn = (1.0, 1.0)
    for _ in range(n):
        rn = _iv_mul_s(rn, r2_inv)
    den = _iv_sub_s((1.0, 1.0), r2_inv)
    fac = _iv_div_s(_iv_mul_s((64.0 / 15.0, math.nextafter(64.0 / 15.0, POS_INF)), rn), den)
    return _iv_mul_s(_iv_mul_s((float(_as_iv(half_w).hi), float(_as_iv(half_w).hi)), fac), (float(M_hi), float(M_hi)))[1]


# ---------------------------------------------------------------------------
# Trial potential U and structure factor S, P, T helpers
# ---------------------------------------------------------------------------

C_IV = [_frac_to_iv_scalar(ci) for ci in C_FRAC]
B_IV = [_frac_to_iv_scalar(bi) for bi in B_FRAC]
A_IV = [_frac_to_iv_scalar(ai) for ai in A_FRAC]
# I_i = c_i * (pi / a_i)^(3/2)
I_IV = []
for ci, ai in zip(C_IV, A_IV):
    pa = _iv_div_s(PI, ai)
    I_IV.append(_iv_mul_s(ci, _iv_mul_s(pa, _iv_sqrt_s(pa))))


def U_hat_iv(q):
    """Outward IV of Uhat(q) = sum_i I_i * exp(-q^2 / (4 * a_i))."""
    q = _as_iv(q)
    q2 = q.sq()
    acc = IV(np.zeros_like(q2.lo), np.zeros_like(q2.hi))
    for ii, ai in zip(I_IV, A_IV):
        inv4a = _iv_div_s((0.25, 0.25), ai)
        acc = acc + IV(ii[0], ii[1]) * iv_exp(-(q2 * inv4a))
    return acc


def U_hat_pt_bounds(q_lo, q_hi):
    """Exact monotone enclosure of Uhat(q) on q in [q_lo, q_hi] (strictly decreasing!)."""
    return U_hat_iv(q_hi), U_hat_iv(q_lo)  # (U_lo, U_hi)


def U_hat_int_q(edges, power):
    """Outward upper bound on int_{q_l}^{q_h} q^power * Uhat(q) dq for power in {1, 2}."""
    lo = edges[:-1]
    hi = edges[1:]
    acc = IV(np.zeros_like(lo), np.zeros_like(lo))
    for ii, ai in zip(I_IV, A_IV):
        # alpha = 1 / (4 * a_i) = b_i^2 / 2
        al = _iv_div_s((0.25, 0.25), ai)
        two_al = _iv_mul_s((2.0, 2.0), al)
        el = iv_exp(-(IV(lo).sq() * al))
        eh = iv_exp(-(IV(hi).sq() * al))
        if power == 1:
            # int q * exp(-al * q^2) = (exp(-al*l^2) - exp(-al*h^2)) / (2*al)
            acc = acc + IV(ii[0], ii[1]) * (el - eh).clip0() / two_al
        else:
            # int q^2 * exp(-al * q^2) = [l*el - h*eh + sqrt(pi/al)/2 * (erf(sqrt(al)*h) - erf(sqrt(al)*l))] / (2*al)
            sa = _iv_sqrt_s(al)
            terf = (iv_erf((IV(hi) * sa).clip0()) - iv_erf((IV(lo) * sa).clip0())).clip0()
            c_e = _iv_mul_s((0.5, 0.5), _iv_sqrt_s(_iv_div_s(PI, al)))
            val = (IV(lo) * el - IV(hi) * eh + IV(c_e[0], c_e[1]) * terf).clip0() / two_al
            acc = acc + IV(ii[0], ii[1]) * val
    return acc


def S_iv(q):
    """Outward IV of S(q) = min(1, 3x/2 - x^3/2) where x = q/(2*kF)."""
    q = _as_iv(q)
    two_kf = _iv_mul_s((2.0, 2.0), KF)
    x = (q / two_kf).minimum(1.0)
    # Use 1 - (1 - x)^2 * (1 + x/2) to avoid cancellation near x=1!
    omx = (IV(1.0) - x).clip0()
    return (IV(1.0) - omx.sq() * (IV(1.0) + x * 0.5)).clip0().minimum(1.0)


def S_monotone_bounds(q_lo, q_hi):
    """On [q_lo, q_hi], S is non-decreasing: (S_lo, S_hi)."""
    return IV(S_iv(q_lo).lo, S_iv(q_lo).hi), IV(S_iv(q_hi).lo, S_iv(q_hi).hi)


def T_iv(t):
    """Outward IV of T(t) = int_0^t 2 p S(p) dp (for j_G)."""
    t = _as_iv(t)
    two_kf = _iv_mul_s((2.0, 2.0), KF)
    z = (t / two_kf).minimum(1.0)
    z2 = z.sq()
    z3 = z2 * z
    p1 = (IV(two_kf[0], two_kf[1]).sq()) * (z3 * 0.5 - (z3 * z2) * 0.1)
    p2 = (t.sq() - IV(two_kf[0], two_kf[1]).sq()).clip0() * 0.5
    return (p1 + p2).clip0()


def P_iv(z):
    """Outward IV of P(z) = nu * 3*(sin(t) - t*cos(t))/t^3, t = kF * z."""
    z = _as_iv(z)
    t = z * IV(KF[0], KF[1])
    small = t.hi <= 0.8
    # Removable series at t=0: 3 * sum_{k>=1} (-1)^{k-1} 2k t^{2k-2} / (2k+1)!
    # = 1 - t^2/10 + t^4/280 - t^6/15120 + t^8/1330560 - t^10/172972800 (tail < 1e-13 for t <= 0.8)
    ts = IV(np.minimum(t.lo, 0.8), np.minimum(t.hi, 0.8))
    t2 = ts.sq()
    coeffs = [
        (1.0, 1.0),
        (-1.0 / 10.0, 1.0 / 10.0),
    ]
    # Exact alternating series via IV Horner
    ser = IV(np.full_like(t.lo, -1.0 / 172972800.0), np.full_like(t.lo, -1.0 / 172972800.0))
    for k in (4, 3, 2, 1, 0):
        c_val = Fraction((-1) ** k * 3 * (2 * k + 2), math.factorial(2 * k + 3))
        clo, chi = _frac_to_iv_scalar(c_val)
        ser = ser * t2 + IV(clo, chi)
    ser = ser + IV(-1.0e-12, 1.0e-12)
    # General branch (safe away from 0): t.lo > 0.4
    t_safe = IV(np.maximum(t.lo, 0.4), np.maximum(t.hi, 0.4))
    gen = (iv_sin(t_safe) - t_safe * iv_cos(t_safe)) * 3.0 / (t_safe.sq() * t_safe)
    val = IV(np.where(small, ser.lo, gen.lo), np.where(small, ser.hi, gen.hi))
    return val * IV(NU[0], NU[1])


def geom_edges(top, n, ratio, kink=None):
    """Build geometric grid on [0, top] aligned exactly at kink = 2*kF if given."""
    def seg(a, b, m):
        if m <= 1:
            return np.array([a, b], dtype=np.float64)
        # Geometric spacing starting with small step near 0
        s = (ratio ** np.arange(m + 1) - 1.0) / (ratio ** m - 1.0)
        return a + (b - a) * s

    if kink is None:
        return seg(0.0, top, n)
    m1 = max(16, int(n * 0.45))
    m2 = max(16, n - m1)
    # Exact dyadic kink rounded to float64; evaluate S(kink)=1 safely via IV
    e1 = seg(0.0, kink, m1)
    e2 = kink * (top / kink) ** np.linspace(0.0, 1.0, m2 + 1)
    e2[0] = kink
    e2[-1] = top
    return np.concatenate([e1[:-1], e2])


# ---------------------------------------------------------------------------
# Self-verifications run inside run.py
# ---------------------------------------------------------------------------

def self_verify():
    # 1. Verify elementary IV routines against 50-digit mpmath.iv at sample points
    mp.iv.dps = 50
    for x in (-12.3, -1.7, -0.3, 0.0, 0.35, 2.7, 15.4, 50.0):
        t = mp.iv.exp(mp.mpf(x))
        ev = iv_exp(x)
        require(ev.lo <= float(t.a) and ev.hi >= float(t.b), f"iv_exp fail at {x}")
    for x in (-90.0, -3.1, -0.4, 0.0, 0.25, 1.57, 12.3, 250.0):
        ts = mp.iv.sin(mp.mpf(x))
        tc = mp.iv.cos(mp.mpf(x))
        sv = iv_sin(x)
        cv = iv_cos(x)
        require(sv.lo <= float(ts.a) and sv.hi >= float(ts.b), f"iv_sin fail at {x}")
        require(cv.lo <= float(tc.a) and cv.hi >= float(tc.b), f"iv_cos fail at {x}")
    for x in (0.0, 0.1, 0.5, 1.0, 2.5, 5.0, 6.0):
        te = mp.mp.erf(mp.mpf(x))
        ev = iv_erf(x)
        require(ev.lo <= float(te) and ev.hi >= float(te), f"iv_erf fail at {x}: {ev.lo}..{ev.hi} vs {te}")
    # 2. Verify sharp global constant |e^{it} - 1 - it| <= 1.30 * |t| for ALL t > 0:
    #    - t in [0, 2]: |e^{it} - 1 - it| <= t^2 / 2 <= t <= 1.30 * t.
    #    - t in [7, inf): |e^{it} - 1 - it| <= t + 2 <= (1 + 2/7) t < 1.286 t <= 1.30 * t.
    #    - t in [2, 7]: checked on 512 outward IV cells!
    ts = np.linspace(2.0, 7.0, 513)
    t_iv = IV(ts[:-1], ts[1:])
    re = iv_cos(t_iv) - 1.0
    im = iv_sin(t_iv) - t_iv
    lhs2 = re.sq() + im.sq()
    rhs2 = (t_iv * 1.30).sq()
    require(bool(np.all(lhs2.hi <= rhs2.lo)), "c_r3 <= 1.30 failed on [2, 7]")
    # 3. Verify Gaussian kernel property r*phi_G(r) = erf(r/(sqrt(2)*a_G)) <= 1 is automatic (erf <= 1)
    #    and verify convexity of u -> (4*pi/u) * exp(-a_G^2 * u / 2):
    #    g(u) = e^{-cu}/u => g''(u) = (2/u^3 + 2c/u^2 + c^2/u) e^{-cu} > 0 for all u > 0, c > 0.
    require(C["ag"][0] > 0.0 and C["phi0"][0] > 0.0, "phi_G params positive")


# ---------------------------------------------------------------------------
# 1. Line integrals: E2, phi2, J, N1 (with phi-slab Jensen on I_AB)
# ---------------------------------------------------------------------------

def _iab_phi_slab_jensen_one(q_lo, q_hi, a_g2_half, gl4_x, gl4_w, Mz=12, K=6):
    """Certified lower bound on I_AB(q, a_G) = 4 int_{k1,k2 in L(q)} v_G(|k1+k2+q|^2) for q in [q_lo, q_hi].

    Restricts to inner lune L(q_lo) subset L(q). Slices z in [-min(q_lo/2, kF), kF],
    splitting at the kink kF - q_lo when inside. Uses exact slab volume and second moments
    (degree <= 4 polynomials) plus Jensen's inequality on each (z_i, z_j, phi_p) cell using
    the strict convexity and monotonicity of u -> (4*pi/u) * exp(-0.5 * a_G^2 * u) on u > 0.
    """
    kf_l, kf_h = KF[0], KF[1]
    ql_iv = (q_lo, q_lo)
    qh_iv = (q_hi, q_hi)
    z_min = -min(0.5 * q_lo, kf_l)
    # Split smoothly at kF - q_lo if inside (z_min, kf_l)
    kink = kf_l - q_lo
    if z_min + 1e-6 < kink < kf_l - 1e-6:
        m1 = max(3, int(Mz * (kink - z_min) / (kf_l - z_min)))
        m2 = max(3, Mz - m1)
        z_edges = np.concatenate([np.linspace(z_min, kink, m1 + 1)[:-1], np.linspace(kink, kf_l, m2 + 1)])
    else:
        z_edges = np.linspace(z_min, kf_l, Mz + 1)

    # Compute exact polynomial moments on each z-slab using hoisted 4-point GL (exact for degree <= 7!)
    inv_4pi2 = _iv_div_s((1.0, 1.0), _iv_mul_s((4.0, 4.0), _iv_mul_s(PI, PI)))

    zl = IV(z_edges[:-1])
    zh = IV(z_edges[1:])
    mid = (zl + zh) * 0.5
    hw = (zh - zl) * 0.5
    # Nodes z_n: shape (S, 4)
    zn = IV(mid.lo[:, None], mid.hi[:, None]) + IV(hw.lo[:, None], hw.hi[:, None]) * IV(gl4_x.lo[None, :], gl4_x.hi[None, :])
    wn = IV(hw.lo[:, None], hw.hi[:, None]) * IV(gl4_w.lo[None, :], gl4_w.hi[None, :])
    # Exact outer & inner radii squared on L(q_lo): R_out^2 = kF^2 - z^2, R_in^2 = max(0, kF^2 - (z + q_lo)^2)
    kf2_iv = IV(KF[0], KF[1]).sq()
    r_out2 = (IV(KF[0], KF[0]).sq() - zn.sq()).clip0()
    r_in2 = (IV(KF[1], KF[1]).sq() - (zn + IV(ql_iv[0], ql_iv[1])).sq()).clip0()
    # Notice: splitting at kink = kf_l - q_lo ensures r_in2 is strictly polynomial on each slab except
    # a tiny sliver near kink where kf_l vs kf_h could differ by 1e-15; evaluate analytically!
    diff_r2 = (r_out2 - r_in2).clip0()  # (S, 4)
    # Volume weight: (1 / (8 pi^3)) * pi * (r_out2 - r_in2) dz = (1 / (8 pi^2)) * diff_r2 * dz
    # Note: 1 / (8 pi^2) = inv_4pi2 * 0.5
    pref = IV(inv_4pi2[0], inv_4pi2[1]) * 0.5
    # Keep exact moments:
    #   vol  = pref * sum w * (r_out2 - r_in2)
    #   mz1  = pref * sum w * z * (r_out2 - r_in2)
    #   mz2  = pref * sum w * z^2 * (r_out2 - r_in2)
    #   mr2  = pref * sum w * 0.5 * (r_out2^2 - r_in2^2)    [since int r dr * r^2 = (r_out^4 - r_in^4)/4 = 0.5 * d(r^2)/2 * (r_out^2+r_in^2)]
    #   mr1  = pref * sum w * (2/3) * (r_out^3 - r_in^3)    [for +/- 2 k1_perp k2_perp cos(phi)]
    # Note: polynomials of degree <= 4 are exact under 4-point GL!
    # r_out^3 - r_in^3 is NOT a polynomial, so bound its integral on each slab using monotone endpoints:
    #   r_out(z) is decreasing for z >= 0, increasing for z <= 0; use slab-wide r_out_lo/hi!
    vol = iv_sum(wn * diff_r2, axis=1) * pref
    keep = vol.lo > 1e-18
    if not np.any(keep):
        return 0.0
    vol = vol[keep]
    zn_k, wn_k, dr2_k = zn[keep], wn[keep], diff_r2[keep]
    ro2_k, ri2_k = r_out2[keep], r_in2[keep]
    zl_k, zh_k = zl[keep], zh[keep]

    mz1 = iv_sum(wn_k * zn_k * dr2_k, axis=1) * pref
    mz2 = iv_sum(wn_k * zn_k.sq() * dr2_k, axis=1) * pref
    mr2 = iv_sum(wn_k * (ro2_k.sq() - ri2_k.sq()).clip0() * 0.5, axis=1) * pref
    # Rigorous enclosure of int (2/3) (r_out^3 - r_in^3) dz via midpoint + Lipschitz/concavity!
    # Even simpler and 100% rigorous (zero GL assumption on sqrt!):
    # Split each slab into 1 piece and bound r_out^3 - r_in^3 = (r_out^2 - r_in^2) * (r_out + r_in - r_out*r_in/(r_out+r_in))!
    # Actually: for ANY r_out >= r_in >= 0,
    #   (2/3)*(r_out^3 - r_in^3) / (r_out^2 - r_in^2) = (2/3) * (r_out^2 + r_out*r_in + r_in^2) / (r_out + r_in) in [r_in, r_out] (sharply bracketed!).
    # Using slab-level min/max of r_out, r_in gives exact [mr1_lo, mr1_hi]!
    z_abs_max = IV(np.maximum(np.abs(zl_k.lo), np.abs(zh_k.hi)))
    z_abs_min = IV(np.maximum(0.0, np.maximum(zl_k.lo, -zh_k.hi)))
    ro_lo = iv_sqrt((kf2_iv - z_abs_max.sq()).clip0())
    ro_hi = iv_sqrt((kf2_iv - z_abs_min.sq()).clip0())
    zp_min = (zl_k + IV(ql_iv[0], ql_iv[1])).abs()
    zp_max = IV(np.maximum(np.abs(zl_k.lo + ql_iv[0]), np.abs(zh_k.hi + ql_iv[1])))
    ri_lo = iv_sqrt((kf2_iv - zp_max.sq()).clip0())
    ri_hi = iv_sqrt((kf2_iv - zp_min.sq()).clip0())
    # Exact algebraic ratio f(ro, ri) = (2/3) * (ro^2 + ro*ri + ri^2) / (ro + ri) is increasing in both ro and ri!
    # Proof: d/da (a^2+ab+b^2)/(a+b) = (a^2+2ab)/(a+b)^2 >= 0!
    def _kr_ratio(a, b):
        den = a + b
        safe = den.lo > 1e-12
        d_s = IV(np.where(safe, den.lo, 1.0), np.where(safe, den.hi, 1.0))
        val = (a.sq() + a * b + b.sq()) * (2.0 / 3.0) / d_s
        return IV(np.where(safe, val.lo, 0.0), np.where(safe, val.hi, 0.0))
    ev_r1_lo = _kr_ratio(ro_lo, ri_lo).lo
    ev_r1_hi = _kr_ratio(ro_hi, ri_hi).hi

    # Note: strictly lower-bound E[f(z1, z2, r1, r2, phi)] by evaluating vol_lo!
    # Use vol_lo for weight, and upper-bound conditional means using vol_lo (for positive) / vol_hi (for negative)!
    ez1_lo = (mz1.lo / np.maximum(np.where(mz1.lo >= 0, vol.hi, vol.lo), 1e-300))
    ez1_hi = (mz1.hi / np.maximum(np.where(mz1.hi >= 0, vol.lo, vol.hi), 1e-300))
    ez1 = IV(np.nextafter(ez1_lo, NEG_INF), np.nextafter(ez1_hi, POS_INF))
    ez2_hi = np.nextafter(mz2.hi / vol.lo, POS_INF)
    er2_hi = np.nextafter(mr2.hi / vol.lo, POS_INF)

    # E[(z1 + z2 + q)^2] = E[z1^2] + E[z2^2] + 2 E[z1] E[z2] + 2 q (E[z1] + E[z2]) + q^2
    # Maximized over q in [q_lo, q_hi] at endpoint q_lo or q_hi!
    sz_ij = IV(ez1.lo[:, None], ez1.hi[:, None]) + IV(ez1.lo[None, :], ez1.hi[None, :])
    z1z2_hi = (IV(ez1.lo[:, None], ez1.hi[:, None]) * IV(ez1.lo[None, :], ez1.hi[None, :])).hi * 2.0
    q_term_lo = (sz_ij * 2.0 * IV(ql_iv[0], ql_iv[1]) + IV(ql_iv[0], ql_iv[1]).sq()).hi
    q_term_hi = (sz_ij * 2.0 * IV(qh_iv[0], qh_iv[1]) + IV(qh_iv[0], qh_iv[1]).sq()).hi
    base_hi = np.nextafter(
        ez2_hi[:, None] + ez2_hi[None, :] + z1z2_hi + np.maximum(q_term_lo, q_term_hi) + er2_hi[:, None] + er2_hi[None, :],
        POS_INF,
    )
    # Use a tiny minimum positive floor for exact u (always > 0 on L(q_lo) since |k1+k2+q| > 0? Wait: k1+k2+q can hit 0!)
    # Check if base - 2*r1*r2*cphi could be <= 0; add safety only by skipping panels where u_hi <= 0 (impossible since E[d^2] > 0)
    # Phi panels on [0, pi]: mean cos(phi) on [p_a, p_b] = (sin(p_b) - sin(p_a)) / (p_b - p_a)
    p_edges = np.linspace(0.0, 1.0, K + 1)
    p_a = IV(p_edges[:-1]) * IV(PI[0], PI[1])
    p_b = IV(p_edges[1:]) * IV(PI[0], PI[1])
    mean_cos = (iv_sin(p_b) - iv_sin(p_a)) / (p_b - p_a)  # shape (K,)

    w_pair = np.maximum(0.0, np.nextafter(vol.lo[:, None] * vol.lo[None, :], NEG_INF))
    four_pi = IV(4.0, 4.0) * IV(PI[0], PI[1])
    acc_lo = 0.0
    for pk in range(K):
        # Term is -2 * E[r1] * E[r2] * mean_cos (or +2 if mean_cos < 0 -> we bound upper of u!)
        mc_lo = mean_cos.lo[pk]
        mc_hi = mean_cos.hi[pk]
        if mc_lo >= 0.0:
            # -2 * r1 * r2 * mc is negative => use lower bounds!
            cross_hi = -2.0 * ev_r1_lo[:, None] * ev_r1_lo[None, :] * mc_lo
        elif mc_hi <= 0.0:
            # -2 * r1 * r2 * mc is positive => use upper bounds!
            cross_hi = -2.0 * ev_r1_hi[:, None] * ev_r1_hi[None, :] * mc_lo
        else:
            cross_hi = 2.0 * ev_r1_hi[:, None] * ev_r1_hi[None, :] * max(0.0, -mc_lo)
        u_hi = np.nextafter(base_hi + cross_hi + 1.0e-12, POS_INF)
        # Ensure strictly positive upper bound (mean squared distance is always > 0!)
        u_hi = np.maximum(u_hi, 1.0e-12)
        # Evaluate lower bound of (4*pi/u_hi) * exp(-0.5 * a_G^2 * u_hi)
        v_lo = (four_pi / IV(u_hi, u_hi)) * iv_exp(-(IV(u_hi, u_hi) * IV(a_g2_half[0], a_g2_half[1])))
        acc_lo = math.nextafter(acc_lo + float(iv_sum(IV(w_pair * v_lo.lo, w_pair * v_lo.hi)).lo), NEG_INF)
    # Factor 4.0 / K (since phi uniform over K equal panels in [0, pi])
    return max(0.0, math.nextafter(acc_lo * (4.0 / K), NEG_INF))


def line_integrals():
    """E2, phi2, J (upper bounds) and N1 (lower bound) via outward IV monotone cells."""
    t0 = time.time()
    two_kf = _iv_mul_s((2.0, 2.0), KF)
    # Fine grid for E2 and phi2 on [0, 60]
    x = geom_edges(60.0, 100000, 1.00006, kink=KF[0] * 2.0)
    lo_x, hi_x = IV(x[:-1]), IV(x[1:])
    w_x = hi_x - lo_x
    Sl, Sh = S_monotone_bounds(lo_x, hi_x)
    Ul, Uh = U_hat_pt_bounds(lo_x, hi_x)
    nu_iv = IV(NU[0], NU[1])
    pi_iv = IV(PI[0], PI[1])
    four_pi = pi_iv * 4.0
    # Check far tail q > 60: int_60^inf q^4 Uhat(q)^2 dq <= I_sum^2 * int_60^inf q^4 exp(-b_min^2 q^2) dq
    I_sum_q = sum(ii[1] for ii in I_IV)
    b_min_l = min(bi[0] for bi in B_IV)
    e2_tail = (I_sum_q ** 2) * _exp_pt(-(b_min_l * b_min_l) * 3600.0, True) * 1.0e8
    require(e2_tail < 1.0e-12, f"E2 q>60 tail bound too large: {e2_tail}")
    far_q = IV(60.0).sq().sq().sq() * U_hat_iv(60.0)
    require(far_q.hi < 1.0e-12, f"q tail too large: {far_q.hi}")
    # Check 0 < s(q) = 1 - 2*nu*S*U <= 1 on EVERY cell AND tail (S <= 1, U decreasing)
    s_min_check = (nu_iv * 2.0 * Sh * Uh).hi
    require(float(np.max(s_min_check)) < 1.0 - 1.0e-5, f"s(q) positivity failed: max 2nuSU={np.max(s_min_check)}")
    tail_2nuSU = (nu_iv * 2.0 * U_hat_iv(60.0)).hi
    require(tail_2nuSU < 1.0e-10, "s(q) tail check")

    # E2 per volume (Theorem B eq 2.3): (1/(2pi^2)) int [nu^2 q^4 S U^2 + 8pi nu^3 S^3 U^2 - 8pi nu^2 S^2 U] dq
    pos = iv_sum(w_x * (nu_iv.sq() * hi_x.sq().sq() * Sh * Uh.sq() + four_pi * 2.0 * (nu_iv.sq() * nu_iv) * (Sh.sq() * Sh) * Uh.sq()))
    neg = iv_sum(w_x * (four_pi * 2.0 * nu_iv.sq() * Sl.sq() * Ul))
    # Tail q > 60: positive term <= int_60^inf nu^2 q^4 U^2 dq/(2pi^2) <= far_q * 1e-10 < 1e-18 (check explicitly!)
    E2 = (pos - neg) / (pi_iv.sq() * 2.0) + IV(1.0e-10, 1.0e-10)
    # phi2 = 16 nu^2 (int (s S / q)^2 dq + 1/60)
    sh = (IV(1.0) - nu_iv * 2.0 * Sl * Ul).minimum(1.0)
    # S(q)/q is decreasing: for lo < 2kF, (3 - (lo/(2kF))^2)/(4kF); else Sh / lo
    lo_lt = lo_x.lo < two_kf[0]
    lo_s = IV(np.where(lo_lt, lo_x.lo, 0.0), np.where(lo_lt, lo_x.hi, 0.0))
    ratio_small = (IV(3.0) - (lo_s / IV(two_kf[0], two_kf[1])).sq()) / (IV(KF[0], KF[1]) * 4.0)
    lo_safe = IV(np.where(lo_lt, 1.0, lo_x.lo), np.where(lo_lt, 1.0, lo_x.hi))
    ratio_big = Sh / lo_safe
    slope = IV(np.where(lo_lt, ratio_small.lo, ratio_big.lo), np.where(lo_lt, ratio_small.hi, ratio_big.hi))
    phi2 = nu_iv.sq() * 16.0 * (iv_sum(w_x * (sh * slope).sq()) + IV(1.0 / 60.0, math.nextafter(1.0 / 60.0, POS_INF)))

    # Exchange functions j_0(q) and j_G(q) on fine grid y (aligned at 2*kF) so nu*dq variation < 1e-5!
    y = geom_edges(40.0, 4800, 1.0008, kink=KF[0] * 2.0)
    # Analytic tail check q > 40 in J: Uhat(40) <= I_sum * exp(-0.5 * b_min^2 * 1600)
    j_tail = (I_sum_q ** 2) * _exp_pt(-(b_min_l * b_min_l) * 1600.0, True) * 1.0e8
    require(j_tail < 1.0e-12, f"J q>40 tail bound too large: {j_tail}")
    far_J = IV(40.0).sq().sq() * U_hat_iv(40.0)
    require(far_J.hi < 1.0e-12, f"J tail too large: {far_J.hi}")
    ql_y, qh_y = IV(y[:-1]), IV(y[1:])
    qm = (ql_y + qh_y) * 0.5
    dq = qh_y - ql_y
    vol_y = (qh_y.sq() * qh_y - ql_y.sq() * ql_y) / (pi_iv.sq() * 6.0)
    Sl_y, Sh_y = S_monotone_bounds(ql_y, qh_y)
    Ul_y, Uh_y = U_hat_pt_bounds(ql_y, qh_y)

    # j_a(q) = nu * (2/pi) * int_0^{q+2kF} [(T(p+q) - T(|p-q|))/(2pq) - S(p)] * exp(-0.5*a^2*p^2) dp
    # |D'(p)| <= 3/(2kF), |D(p)| <= 1, |d/dp exp(-0.5*a^2*p^2)| <= a / sqrt(e) <= 0.61 * a
    require(1.0 / C["e"][0] <= 0.61 * 0.61, "a/sqrt(e) bound")
    a_g2_half = _iv_mul_s((0.5, 0.5), _iv_mul_s(AG, AG))
    inv_sqrt_e = _iv_div_s((1.0, 1.0), _iv_sqrt_s(C["e"]))
    lip_p_G = _iv_add_s(_iv_div_s((1.5, 1.5), KF), _iv_mul_s(AG, inv_sqrt_e))
    lip_p_0 = _iv_div_s((1.5, 1.5), KF)
    # Vectorized midpoint evaluation in chunks of 40 q-cells; |j_a'(q)| <= 6*nu/pi => |j(q)-j(qm)| <= (3*nu/pi)*dq
    np_j = 1200
    idx_j = (np.arange(np_j, dtype=np.float64) + 0.5)
    j0_hi = np.empty(len(y) - 1, dtype=np.float64)
    jG_lo = np.empty(len(y) - 1, dtype=np.float64)
    two_nu_pi = IV(NU[0], NU[1]) * 2.0 / pi_iv
    three_nu_pi = IV(NU[0], NU[1]) * 3.0 / pi_iv
    for s_i in range(0, len(y) - 1, 50):
        e_i = min(len(y) - 1, s_i + 50)
        kv = IV(qm.lo[s_i:e_i, None], qm.hi[s_i:e_i, None])
        L = kv + IV(two_kf[0], two_kf[1])
        h = L / float(np_j)
        p = h * IV(idx_j[None, :])
        D = (T_iv(p + kv) - T_iv((p - kv).abs())) / (p * kv * 2.0) - S_iv(p)
        wtG = iv_exp(-(p.sq() * IV(a_g2_half[0], a_g2_half[1])))
        v0 = iv_sum(D, axis=1) * IV(h.lo[:, 0], h.hi[:, 0]) * two_nu_pi
        vG = iv_sum(D * wtG, axis=1) * IV(h.lo[:, 0], h.hi[:, 0]) * two_nu_pi
        L1 = IV(L.lo[:, 0], L.hi[:, 0])
        h1 = IV(h.lo[:, 0], h.hi[:, 0])
        e0 = (two_nu_pi * L1 * IV(lip_p_0[0], lip_p_0[1]) * h1 * 0.25).hi
        eG = (two_nu_pi * L1 * IV(lip_p_G[0], lip_p_G[1]) * h1 * 0.25).hi
        evq = (three_nu_pi * dq[s_i:e_i]).hi
        j0_hi[s_i:e_i] = np.nextafter(v0.hi + e0 + evq, POS_INF)
        jG_lo[s_i:e_i] = np.maximum(0.0, np.nextafter(vG.lo - eG - evq, NEG_INF))

    J = iv_sum(vol_y * nu_iv * Sh_y * Uh_y.sq() * IV(j0_hi)) + IV(1.0e-10, 1.0e-10)

    # N1 lower bound: evaluate I_AB(q, a_G) on 240 coarse blocks covering y (monotonicity: inner lune L(q_blk_lo)!)
    gl4_x, gl4_w = verified_leggauss(4)
    yc = geom_edges(18.0, 240, 1.012, kink=KF[0] * 2.0)
    iab_c = np.zeros(len(yc) - 1, dtype=np.float64)
    for j in range(len(yc) - 1):
        if yc[j] >= 0.02:
            iab_c[j] = _iab_phi_slab_jensen_one(float(yc[j]), float(yc[j + 1]), a_g2_half, gl4_x, gl4_w, Mz=24, K=12)
    # Map each fine cell [ql_y, qh_y] to its enclosing coarse cell [yc[idx], yc[idx+1]]!
    # Wait: if [ql_y, qh_y] straddles a yc edge, use the minimum of the two overlapping coarse cells!
    idx_lo = np.searchsorted(yc, y[:-1], side="right") - 1
    idx_hi = np.searchsorted(yc, y[1:], side="left") - 1
    idx_lo = np.clip(idx_lo, 0, len(yc) - 2)
    idx_hi = np.clip(idx_hi, 0, len(yc) - 2)
    iab_lo = np.where(y[1:] <= 18.0, np.minimum(iab_c[idx_lo], iab_c[idx_hi]), 0.0)
    # Above q=18, iab is negligible (< 1e-12), so 0 is a valid lower bound!
    low_y = IV(jG_lo) * 2.0 + IV(iab_lo)
    N1_iv = iv_sum(vol_y * nu_iv * Sl_y * Ul_y.sq() * low_y) * 0.5
    log(f"line_integrals: E2/n={E2.hi/N0[0]:.7f} phi2={phi2.hi:.7f} J/n={J.hi/N0[0]:.7f} N1/n={N1_iv.lo/N0[1]:.7f} ({time.time()-t0:.2f}s)")
    return E2.hi, phi2.hi, J.hi, N1_iv.lo


# ---------------------------------------------------------------------------
# 2. Triangle integrals: E3, T3, M22 (monotone cells in outward IV)
# ---------------------------------------------------------------------------

def _b_G_iv(v):
    """Exact ball integral b_G(v) = phi_G(0) * erf(a_G * kF * (v/nu)^(1/3) / sqrt(2))."""
    x = (iv_cbrt((v / IV(NU[0], NU[1])).clip0()) * IV(AG[0], AG[1]) * IV(KF[0], KF[1]) / IV(C["sqrt2"][0], C["sqrt2"][1])).clip0()
    return iv_erf(x) * IV(PHI0[0], PHI0[1])


def triangle_integrals():
    """E3, T3, M22 upper bounds via monotone triangle cells in outward IV."""
    t0 = time.time()
    x = geom_edges(40.0, 960, 1.003, kink=KF[0] * 2.0)
    lo, hi = IV(x[:-1]), IV(x[1:])
    # Far tail check: top^8 * Uhat(top) < 1e-9
    far = IV(40.0).sq().sq().sq() * U_hat_iv(40.0)
    require(far.hi < 1.0e-9, f"triangle tail too large: {far.hi}")

    Sl, Sh = S_monotone_bounds(lo, hi)
    w1 = U_hat_int_q(x, 1)  # upper bound on int q Uhat(q) dq
    # Exact upper bound on int q Uhat(q)^2 dq
    w2_acc = IV(np.zeros_like(lo.lo), np.zeros_like(lo.lo))
    for i1 in range(len(I_IV)):
        for i2 in range(len(I_IV)):
            al = _iv_add_s(_iv_div_s((0.25, 0.25), A_IV[i1]), _iv_div_s((0.25, 0.25), A_IV[i2]))
            two_al = _iv_mul_s((2.0, 2.0), al)
            el = iv_exp(-(lo.sq() * al))
            eh = iv_exp(-(hi.sq() * al))
            pref = _iv_mul_s(I_IV[i1], I_IV[i2])
            w2_acc = w2_acc + IV(pref[0], pref[1]) * (el - eh).clip0() / two_al
    w2 = w2_acc

    # Check i4 = int q^2/(2pi^2) Uhat^4 dq, i2 = int q^2/(2pi^2) Uhat^2 dq
    Uh = U_hat_iv(lo)
    pi_iv = IV(PI[0], PI[1])
    nu_iv = IV(NU[0], NU[1])
    vol = (hi.sq() * hi - lo.sq() * lo) / (pi_iv.sq() * 6.0)
    i4 = (iv_sum(vol * Uh.sq().sq()) + IV(1.0e-12, 1.0e-12)).hi
    i2 = (iv_sum(vol * Uh.sq()) + IV(1.0e-12, 1.0e-12)).hi

    sl = _iv_div_s((0.75, 0.75), KF)  # S(q) <= 3/(4*kF) * q
    y = geom_edges(80.0, 1000, 1.003, kink=KF[0] * 2.0)
    yl, yh = y[:-1], y[1:]

    S1 = Sh.hi[:, None]
    S2 = Sh.hi[None, :]
    L1 = Sl.lo[:, None]
    L2 = Sl.lo[None, :]
    W = w1.hi[:, None] * w1.hi[None, :]
    W = np.nextafter(W * (1.0 + 4.0 * U64), POS_INF)
    W2 = w2.hi[:, None] * w2.hi[None, :]
    W2 = np.nextafter(W2 * (1.0 + 4.0 * U64), POS_INF)
    mS = np.minimum(S1, S2)
    B = IV(np.nextafter(2.0 * nu_iv.lo * mS, NEG_INF), np.nextafter(2.0 * nu_iv.hi * mS, POS_INF))
    bB = _b_G_iv(B).hi
    half = np.nextafter(0.5 * nu_iv.hi * (S1 + S2), POS_INF)
    dgap = np.maximum(lo.lo[:, None] - hi.hi[None, :], lo.lo[None, :] - hi.hi[:, None])
    summ = hi.hi[:, None] + hi.hi[None, :]
    inv_4pi2 = float((IV(1.0) / (pi_iv.sq() * 4.0)).hi)
    sl_h = sl[1]

    E3_hi = 0.0
    T3_hi = 0.0
    M22_hi = 0.0
    for l_f, h_f in zip(yl, yh):
        in_ = (dgap <= h_f) & (summ >= l_f)
        if not np.any(in_):
            continue
        s3l_iv, s3h_iv = S_monotone_bounds(l_f, h_f)
        s3l = float(s3l_iv.lo)
        s3h = float(s3h_iv.hi)
        u3 = float(U_hat_iv(l_f).hi)
        u3_h = float(U_hat_iv(h_f).lo)
        sh3 = min(1.0, math.nextafter(1.0 - 2.0 * nu_iv.lo * s3l * u3_h + 1.0e-12, POS_INF))
        kb = np.minimum(np.minimum(S1 + S2 - s3l, s3h + S1 - L2), s3h + S2 - L1)
        kb = np.where(in_, np.maximum(kb, 0.0), 0.0)
        kb = np.nextafter(kb * (1.0 + 4.0 * U64), POS_INF)
        Wk = W * kb
        Wkk = float(iv_sum(Wk * kb).hi)
        if l_f > 0.0:
            wq = iv_log_ratio(l_f, h_f)[1]
            e3_term = 4.0 * pi_iv.hi * sh3 * Wkk * wq
        else:
            e3_term = 4.0 * pi_iv.hi * sh3 * float(iv_sum(W * in_).hi) * (sl_h * sl_h) * (h_f * h_f * 0.5)
        E3_hi = math.nextafter(E3_hi + e3_term, POS_INF)

        A_s = IV(2.0 * nu_iv.lo * s3h, 2.0 * nu_iv.hi * s3h)
        bA = float(_b_G_iv(A_s).hi)
        min_ab = np.minimum(A_s.hi * bB, B.hi * bA)
        t3_fac = (h_f * h_f - l_f * l_f) * 0.5 * u3
        T3_hi = math.nextafter(T3_hi + t3_fac * float(iv_sum(Wk * min_ab).hi), POS_INF)

        K_m = (nu_iv.hi ** 3) * ((sl_h * h_f) ** 2) * i4
        G_m = nu_iv.hi * (sl_h * h_f) * i2
        if l_f > 0.0:
            K_m = min(K_m, (nu_iv.hi ** 2) * float(iv_sum(W2 * kb * kb * half).hi) * inv_4pi2 / l_f)
            G_m = min(G_m, nu_iv.hi * float(iv_sum(Wk).hi) * inv_4pi2 / l_f)
        disc = max(0.0, math.nextafter(4.0 * K_m + 4.0 * G_m * G_m, POS_INF))
        F_m = nu_iv.hi * (4.0 * K_m + 5.0 * G_m * G_m + 2.0 * G_m * math.nextafter(math.sqrt(disc), POS_INF))
        M22_hi = math.nextafter(M22_hi + (2.0 / pi_iv.lo) * (h_f - l_f) * 0.5 * F_m, POS_INF)

    inv_8pi4 = float((IV(1.0) / (pi_iv.sq().sq() * 8.0)).hi)
    E3 = math.nextafter(E3_hi * (nu_iv.hi ** 2) * inv_8pi4 * (1.0 + 1.0e-9) + 1.0e-9, POS_INF)
    T3 = math.nextafter(T3_hi * nu_iv.hi * inv_8pi4 * (1.0 + 1.0e-9) + 1.0e-9, POS_INF)
    M22 = math.nextafter(M22_hi / N0[0] * (1.0 + 1.0e-9) + 1.0e-9, POS_INF)
    log(f"triangle_integrals: E3/n={E3/N0[0]:.7f} T3/n={T3/N0[0]:.7f} M22={M22:.7f} ({time.time()-t0:.2f}s)")
    return E3, T3, M22


# ---------------------------------------------------------------------------
# 3. Exact Fraction Expansion of h_z^1..h_z^6 & Moment Integrals (X6, X8, cbar)
# ---------------------------------------------------------------------------

def _build_symbolic_pows(deg=6):
    """Exact Fraction expansion of h_z^d = sum_{(A, m)} w * exp(-A|u|^2 + m*z*u_z - A*z^2/4)."""
    t1 = {}
    for ci, ai in zip(C_FRAC, A_FRAC):
        t1[(ai, ai)] = t1.get((ai, ai), Fraction(0)) + ci
        t1[(ai, -ai)] = t1.get((ai, -ai), Fraction(0)) - ci
    pows = {1: t1}
    for d in range(2, deg + 1):
        nxt = {}
        for (A1, m1), w1 in pows[d - 1].items():
            for (A2, m2), w2 in t1.items():
                key = (A1 + A2, m1 + m2)
                nxt[key] = nxt.get(key, Fraction(0)) + w1 * w2
        pows[d] = {k: v for k, v in nxt.items() if v != 0}
    return pows


def _frac_pair_table(pows, specs):
    """Build exact-grouped pair table for sub_{2j}(z) = nu * sum w * exp(-kc*z^2) * I(beta, dc*z)."""
    # Exact key: (beta, abs_dc, kc) -> list of exact Fraction (w_rat, A1*A2) or exact IV enclosure!
    # Here we accumulate exact IV enclosures directly from exact Fraction weights * pi^3 / (A1*A2)^(3/2)!
    pi3_iv = _iv_mul_s(PI, _iv_mul_s(PI, PI))
    grp = {}
    raw_abs = 0.0
    for mult, d1, d2 in specs:
        m_f = Fraction(mult)
        for (A1, m1), w1 in pows[d1].items():
            b1 = Fraction(1, 4) / A1
            dc1 = m1 / (2 * A1)
            kc1 = (A1 - m1 * m1 / A1) / 4
            for (A2, m2), w2 in pows[d2].items():
                b2 = Fraction(1, 4) / A2
                dc2 = m2 / (2 * A2)
                kc2 = (A2 - m2 * m2 / A2) / 4
                key = (b1 + b2, abs(dc1 - dc2), kc1 + kc2)
                # w_rat = mult * w1 * w2 / (A1 * A2)^(3/2)
                # Exact A1*A2 = p/q; compute outward IV of m*w1*w2 * (pi^3) / (A1*A2)^(3/2)
                wr = m_f * w1 * w2
                wr_iv = _frac_to_iv_scalar(wr)
                aa_iv = _frac_to_iv_scalar(A1 * A2)
                den = _iv_mul_s(aa_iv, _iv_sqrt_s(aa_iv))
                term = _iv_div_s(_iv_mul_s(wr_iv, pi3_iv), den)
                if key in grp:
                    grp[key] = _iv_add_s(grp[key], term)
                else:
                    grp[key] = term
                raw_abs = math.nextafter(raw_abs + max(abs(term[0]), abs(term[1])), POS_INF)
    # Build packed arrays with unique betas and unique dcs for fast IV evaluation
    keys = sorted(grp.keys())
    betas_u = sorted(set(k[0] for k in keys))
    dcs_u = sorted(set(k[1] for k in keys))
    b_map = {b: i for i, b in enumerate(betas_u)}
    d_map = {d: i for i, d in enumerate(dcs_u)}
    return dict(
        betas_lo=np.array([_frac_to_iv_scalar(b)[0] for b in betas_u], dtype=np.float64),
        betas_hi=np.array([_frac_to_iv_scalar(b)[1] for b in betas_u], dtype=np.float64),
        dcs_lo=np.array([_frac_to_iv_scalar(d)[0] for d in dcs_u], dtype=np.float64),
        dcs_hi=np.array([_frac_to_iv_scalar(d)[1] for d in dcs_u], dtype=np.float64),
        kcs_lo=np.array([_frac_to_iv_scalar(k[2])[0] for k in keys], dtype=np.float64),
        kcs_hi=np.array([_frac_to_iv_scalar(k[2])[1] for k in keys], dtype=np.float64),
        bi=np.array([b_map[k[0]] for k in keys], dtype=np.int32),
        di=np.array([d_map[k[1]] for k in keys], dtype=np.int32),
        w_lo=np.array([grp[k][0] for k in keys], dtype=np.float64),
        w_hi=np.array([grp[k][1] for k in keys], dtype=np.float64),
        raw_abs=raw_abs,
        max_kc=float(max(k[2] for k in keys)),
        max_dc=float(max(k[1] for k in keys)),
    )


def _frac_raw_table(pows, deg):
    """Exact-grouped raw integral raw_deg(z) = nu * sum w * exp(-kc*z^2) * (pi/A)^(3/2)."""
    grp = {}
    raw_abs = 0.0
    for (A, m), w in pows[deg].items():
        kc = (A - m * m / A) / 4
        pa = _iv_div_s(PI, _frac_to_iv_scalar(A))
        pref = _iv_mul_s(_frac_to_iv_scalar(w), _iv_mul_s(pa, _iv_sqrt_s(pa)))
        if kc in grp:
            grp[kc] = _iv_add_s(grp[kc], pref)
        else:
            grp[kc] = pref
        raw_abs = math.nextafter(raw_abs + max(abs(pref[0]), abs(pref[1])), POS_INF)
    keys = sorted(grp.keys())
    return dict(
        kcs_lo=np.array([_frac_to_iv_scalar(k)[0] for k in keys], dtype=np.float64),
        kcs_hi=np.array([_frac_to_iv_scalar(k)[1] for k in keys], dtype=np.float64),
        w_lo=np.array([grp[k][0] for k in keys], dtype=np.float64),
        w_hi=np.array([grp[k][1] for k in keys], dtype=np.float64),
        raw_abs=raw_abs,
        max_kc=float(max(keys)),
    )


def _eval_raw(tab, z_iv):
    """Evaluate raw_{2j}(z) = nu * sum w * exp(-kc * z^2) at scalar z_iv (or array z_iv)."""
    z2 = z_iv.sq()
    e = iv_exp(-(IV(tab["kcs_lo"], tab["kcs_hi"]) * z2))
    return iv_sum(IV(tab["w_lo"], tab["w_hi"]) * e) * IV(NU[0], NU[1])


def _eval_sub_at_z(tab, z_iv, qg, B_lo, B_hi, q_err_pad):
    """Evaluate outward IV of sub_{2j}(z) at scalar z_iv using unique (dc) sinc table."""
    # Evaluate sinc(dc * z * q) on shape (n_dc, n_q)
    dcz = IV(tab["dcs_lo"], tab["dcs_hi"]) * z_iv
    x = IV(dcz.lo[:, None], dcz.hi[:, None]) * IV(qg.lo[None, :], qg.hi[None, :])
    sc = iv_sinc(x)  # (n_dc, n_q)
    # Pair dot product: sum_q sc[di[k], q] * B[bi[k], q] with exact outward gamma_nq rounding!
    nq = qg.lo.size
    gam_q = 2.0 * nq * U64 / (1.0 - nq * U64)
    # Split into positive/negative B? B_lo >= 0 everywhere (1 - S(q) >= 0, w >= 0, exp > 0)!
    # Compute iq_lo, iq_hi rigorously for every unique (di, bi) pair in tab:
    # Fast chunked matmul on positive B:
    sl = sc.lo[tab["di"]]  # (M, nq)
    sh = sc.hi[tab["di"]]  # (M, nq)
    bl = B_lo[tab["bi"]]   # (M, nq), >= 0
    bh = B_hi[tab["bi"]]   # (M, nq), >= 0
    # Min/max product per entry:
    p_lo = np.where(sl >= 0.0, sl * bl, sl * bh)
    p_hi = np.where(sh >= 0.0, sh * bh, sh * bl)
    mag = np.maximum(np.abs(p_lo), np.abs(p_hi))
    iq_pad = gam_q * np.sum(mag, axis=1) + q_err_pad
    iq_lo = np.nextafter(np.sum(p_lo, axis=1) - iq_pad, NEG_INF)
    iq_hi = np.nextafter(np.sum(p_hi, axis=1) + iq_pad, POS_INF)
    # Multiply by w * exp(-kc * z^2) and sum!
    ek = iv_exp(-(IV(tab["kcs_lo"], tab["kcs_hi"]) * z_iv.sq()))
    we = IV(tab["w_lo"], tab["w_hi"]) * ek
    return iv_sum(we * IV(iq_lo, iq_hi)) * IV(NU[0], NU[1])


def _prepare_q_weights(tab, qg, wq, nq=80, z_max=16.0):
    """Prepare Bernstein-bounded q weights B = wq * exp(-beta * q^2) on [0, 2*kF]."""
    b_l = IV(tab["betas_lo"], tab["betas_hi"])
    q2 = qg.sq()
    eb = iv_exp(-(IV(b_l.lo[:, None], b_l.hi[:, None]) * IV(q2.lo[None, :], q2.hi[None, :])))
    B = eb * IV(wq.lo[None, :], wq.hi[None, :])
    B_lo = np.maximum(0.0, B.lo)
    B_hi = B.hi
    rho_q = 1.30
    Aq, Yq = ellipse_axes(KF[1], rho_q)
    Rq = KF[1] + Aq.hi
    xr = Rq / (2.0 * KF[0])
    M_s = 1.0 + 1.5 * xr + 0.5 * (xr ** 3)
    M_q = (Rq * Rq / (2.0 * PI[0] * PI[0])) * M_s
    max_beta = float(np.max(tab["betas_hi"]))
    M_e = _exp_pt(max_beta * Yq.hi * Yq.hi, True)
    M_sc = _exp_pt(Yq.hi * tab["max_dc"] * z_max, True)
    q_err = gauss_err(KF[1], nq, rho_q, M_q * M_e * M_sc)
    require(q_err < 1.0e-10, f"q-quadrature error too big: {q_err}")
    return B_lo, B_hi, math.nextafter(float(q_err), POS_INF)


def _eval_V_and_h2(z_iv):
    """Exact K2(z) = V(z) and h2 = int |h_z|^2 du (using exact Gaussian convolution)."""
    # int h_z^2 du = 2 * sum_{i,j} c_i c_j (pi/(a_i+a_j))^{3/2} * (1 - exp(-(a_i a_j/(a_i+a_j)) * z^2))
    z2 = z_iv.sq()
    acc = IV(0.0)
    for i in range(len(C_IV)):
        for j in range(len(C_IV)):
            ap = _iv_add_s(A_IV[i], A_IV[j])
            mu = _iv_div_s(_iv_mul_s(A_IV[i], A_IV[j]), ap)
            pa = _iv_div_s(PI, ap)
            pref = _iv_mul_s((2.0, 2.0), _iv_mul_s(_iv_mul_s(C_IV[i], C_IV[j]), _iv_mul_s(pa, _iv_sqrt_s(pa))))
            acc = acc + IV(pref[0], pref[1]) * (IV(1.0) - iv_exp(-(z2 * IV(mu[0], mu[1])))).clip0()
    return acc


def moment_integrals(phi2):
    """Compute rigorous upper bounds on X6, X8, cbar (and Ro, Re, M23) via Bernstein-ellipse GL."""
    t0 = time.time()
    pows = _build_symbolic_pows(6)
    raw2 = _frac_raw_table(pows, 2)
    raw4 = _frac_raw_table(pows, 4)
    raw6 = _frac_raw_table(pows, 6)
    sub2 = _frac_pair_table(pows, [(1, 1, 1)])
    sub4 = _frac_pair_table(pows, [(4, 3, 1), (-3, 2, 2)])
    sub6 = _frac_pair_table(pows, [(6, 5, 1), (-15, 4, 2), (10, 3, 3)])
    log(f"moment tables: K2={len(sub2['bi'])} K4={len(sub4['bi'])} K6={len(sub6['bi'])} ({time.time()-t0:.2f}s)")

    # Panel schedule:
    #   [0, 16]:  8 panels of width 2, exact K2, K4, K6 (nz=32, rho_z=2.4, nq=80)
    #   [16, 36]: 10 panels of width 2, exact K2, K4, K6 (nz=32, rho_z=2.4, nq=104)
    #   [36, 80]: 22 panels of width 2, exact K2, K4 + fixed per-panel K6 upper envelope (nz=32, rho_z=2.4, nq=160)
    #   (80, inf): exact Theorem B uniform caps fV, f4, f6 (chi(80) ~ 6e-6!)
    Z_K6_A = 16.0
    Z_K6 = 36.0
    Z1 = 80.0
    m_k6_a = 8
    m_k6 = 18
    m_pan = 40
    nz = 32
    Gz_x, Gz_w = verified_leggauss(nz)
    nq = 80
    gn_q, gw_q = verified_leggauss(nq)
    kf_iv = IV(KF[0], KF[1])
    qg48 = (gn_q + 1.0) * kf_iv
    wq_q = gw_q * kf_iv * (qg48.sq() / (IV(PI[0], PI[1]).sq() * 2.0)) * (IV(1.0) - S_iv(qg48)).clip0()
    B2l, B2h, eq2 = _prepare_q_weights(sub2, qg48, wq_q, nq=nq, z_max=Z_K6_A)
    B4l, B4h, eq4 = _prepare_q_weights(sub4, qg48, wq_q, nq=nq, z_max=Z_K6_A)
    B6l, B6h, eq6 = _prepare_q_weights(sub6, qg48, wq_q, nq=nq, z_max=Z_K6_A)
    # Mid-range q-quadrature (nq_m = 104, z_max = 36) for exact K2, K4, K6 on [16, 36]
    nq_m = 104
    gn_m, gw_m = verified_leggauss(nq_m)
    qg_m = (gn_m + 1.0) * kf_iv
    wq_m = gw_m * kf_iv * (qg_m.sq() / (IV(PI[0], PI[1]).sq() * 2.0)) * (IV(1.0) - S_iv(qg_m)).clip0()
    B2ml, B2mh, eq2m = _prepare_q_weights(sub2, qg_m, wq_m, nq=nq_m, z_max=Z_K6)
    B4ml, B4mh, eq4m = _prepare_q_weights(sub4, qg_m, wq_m, nq=nq_m, z_max=Z_K6)
    B6ml, B6mh, eq6m = _prepare_q_weights(sub6, qg_m, wq_m, nq=nq_m, z_max=Z_K6)
    # Far-range q-quadrature (nq_f = 160, z_max = Z1 = 80) for K2 and K4 on [36, 80]
    nq_f = 160
    gn_f, gw_f = verified_leggauss(nq_f)
    qg_f = (gn_f + 1.0) * kf_iv
    wq_f = gw_f * kf_iv * (qg_f.sq() / (IV(PI[0], PI[1]).sq() * 2.0)) * (IV(1.0) - S_iv(qg_f)).clip0()
    B2fl, B2fh, eq2f = _prepare_q_weights(sub2, qg_f, wq_f, nq=nq_f, z_max=Z1)
    B4fl, B4fh, eq4f = _prepare_q_weights(sub4, qg_f, wq_f, nq=nq_f, z_max=Z1)

    # Exact single-center K4_single, K6_single and overlap chi(z) (used on [16, 80] and tail z > 80)
    def single_K(deg):
        t1_s = {ai: ci for ci, ai in zip(C_FRAC, A_FRAC)}
        ps = {1: t1_s}
        for d in range(2, deg + 1):
            nxt = {}
            for A1, w1 in ps[d - 1].items():
                for A2, w2 in t1_s.items():
                    nxt[A1 + A2] = nxt.get(A1 + A2, Fraction(0)) + w1 * w2
            ps[d] = nxt
        raw_s = sum(_iv_mul_s(_frac_to_iv_scalar(w), _iv_mul_s(_iv_div_s(PI, _frac_to_iv_scalar(A)), _iv_sqrt_s(_iv_div_s(PI, _frac_to_iv_scalar(A)))))[1] for A, w in ps[deg].items())
        specs = [(4, 3, 1), (-3, 2, 2)] if deg == 4 else [(6, 5, 1), (-15, 4, 2), (10, 3, 3)]
        sub_s = 0.0
        err_s = 0.0
        eq_s = eq4 if deg == 4 else eq6
        for mult, d1, d2 in specs:
            def eval_hat(d):
                acc = IV(np.zeros_like(qg48.lo), np.zeros_like(qg48.lo))
                abs_w = 0.0
                for A, w in ps[d].items():
                    pa = _iv_div_s(PI, _frac_to_iv_scalar(A))
                    pref = _iv_mul_s(_frac_to_iv_scalar(w), _iv_mul_s(pa, _iv_sqrt_s(pa)))
                    inv4a = _iv_div_s((0.25, 0.25), _frac_to_iv_scalar(A))
                    acc = acc + IV(pref[0], pref[1]) * iv_exp(-(qg48.sq() * IV(inv4a[0], inv4a[1])))
                    abs_w = math.nextafter(abs_w + max(abs(pref[0]), abs(pref[1])), POS_INF)
                return acc, abs_w
            h1, aw1 = eval_hat(d1)
            h2, aw2 = eval_hat(d2)
            prod = iv_sum(wq_q * h1 * h2) * float(mult)
            sub_s = math.nextafter(sub_s + prod.lo, NEG_INF)
            err_s = math.nextafter(err_s + abs(float(mult)) * aw1 * aw2 * eq_s, POS_INF)
        return max(0.0, math.nextafter(NU[1] * (raw_s - sub_s + err_s), POS_INF))

    k4_single = single_K(4)
    k6_single = single_K(6)
    I_sum = sum(ii[1] for ii in I_IV)
    c_sum = sum(ci[1] for ci in C_IV)

    def overlap(zv):
        acc = 0.0
        for i in range(len(C_IV)):
            for j in range(len(C_IV)):
                ap = _iv_add_s(A_IV[i], A_IV[j])
                mu = _iv_div_s(_iv_mul_s(A_IV[i], A_IV[j]), ap)
                pa = _iv_div_s(PI, ap)
                pref = _iv_mul_s(_iv_mul_s(C_IV[i], C_IV[j]), _iv_mul_s(pa, _iv_sqrt_s(pa)))
                acc = math.nextafter(acc + pref[1] * _exp_pt(-mu[0] * zv * zv, True), POS_INF)
        return acc

    def chi_at(zv):
        xz = KF[0] * zv * 0.5
        p_bd = (KF[1] ** 3 / (2.0 * PI[0] * PI[0]) * (1.0 + xz) / (xz ** 3) * I_sum) ** 2
        return math.nextafter(NU[1] * (overlap(zv) + overlap(zv * 0.5)) + p_bd, POS_INF)

    # Analytic Bernstein-ellipse majorants on each width-2 panel (half_w = 1.0, rho = 2.4)
    rho_z = 2.4
    Az, Yz = ellipse_axes(1.0, rho_z)
    bH = sum(ci[1] * 2.0 * _exp_pt(ai[1] * Yz.hi * Yz.hi * 0.25, True) for ci, ai in zip(C_IV, A_IV))
    bH1 = sum(ii[1] * 2.0 * _exp_pt(ai[1] * Yz.hi * Yz.hi * 0.25, True) for ii, ai in zip(I_IV, A_IV))
    bV = math.nextafter(2.0 * NU[1] * bH * bH1, POS_INF)
    b4 = math.nextafter(8.0 * NU[1] * (bH ** 3) * bH1, POS_INF)
    b6 = math.nextafter(32.0 * NU[1] * (bH ** 5) * bH1, POS_INF)
    b_h2 = math.nextafter(bH * bH1, POS_INF)
    b_h4 = math.nextafter((bH ** 3) * bH1, POS_INF)

    x6_fn = lambda V, K4, K6: 15.0 * V ** 3 + 15.0 * V * K4 + (45.0 / 13.0) * K6
    X6 = 0.0
    X8 = 0.0
    cbar = 0.0
    mass_lo = 0.0
    tail_ez = 0.0

    for ip in range(m_pan):
        z_lo_pan = float(2 * ip)
        z_hi_pan = float(2 * ip + 2)
        z_mid = float(2 * ip + 1)
        Rz_p = z_hi_pan + Az.hi
        pz_maj_p = 4.0 * PI[1] * Rz_p * Rz_p * (NU[1] ** 2) * _exp_pt(2.0 * KF[1] * Yz.hi, True)
        bL1_p = sum(2.0 * ii[1] * Rz_p * math.sqrt(ai[1] / PI[0]) * _exp_pt(ai[1] * Yz.hi * Yz.hi * 0.25, True) for ii, ai in zip(I_IV, A_IV))
        tail_ez = math.nextafter(tail_ez + gauss_err(1.0, nz, rho_z, pz_maj_p), POS_INF)
        H_pan = math.nextafter(sum(ci[1] * min(1.0, z_hi_pan * math.sqrt(2.0 * ai[1] / C["e"][0])) for ci, ai in zip(C_IV, A_IV)), POS_INF)
        tau = 0.02 + 0.16 * min(ip + 1, 4) / 4.0
        z_nodes = z_mid + Gz_x
        z_arr_l = z_nodes.lo
        z_arr_h = z_nodes.hi
        v_list = []
        k4_list = []
        k6_list = []
        h2_list = []
        h4_list = []
        if ip < m_k6:
            k6_mode = "exact"
            if ip < m_k6_a:
                qq, b2l_, b2h_, e2_, b4l_, b4h_, e4_, b6l_, b6h_, e6_ = qg48, B2l, B2h, eq2, B4l, B4h, eq4, B6l, B6h, eq6
            else:
                qq, b2l_, b2h_, e2_, b4l_, b4h_, e4_, b6l_, b6h_, e6_ = qg_m, B2ml, B2mh, eq2m, B4ml, B4mh, eq4m, B6ml, B6mh, eq6m
            for j in range(nz):
                zv = IV(z_arr_l[j], z_arr_h[j])
                r2_v = _eval_raw(raw2, zv)
                r4_v = _eval_raw(raw4, zv)
                r6_v = _eval_raw(raw6, zv)
                s2_v = _eval_sub_at_z(sub2, zv, qq, b2l_, b2h_, e2_)
                s4_v = _eval_sub_at_z(sub4, zv, qq, b4l_, b4h_, e4_)
                s6_v = _eval_sub_at_z(sub6, zv, qq, b6l_, b6h_, e6_)
                v_list.append(max(0.0, (r2_v - s2_v).hi))
                k4_list.append(max(0.0, (r4_v - s4_v).hi))
                k6_list.append(max(0.0, (r6_v - s6_v).hi))
                h2_list.append(max(0.0, (r2_v / IV(NU[0], NU[1])).hi))
                h4_list.append(max(0.0, (r4_v / IV(NU[0], NU[1])).hi))
            b6_p = b6
        else:
            # Far panel [16, 80]: exact K2, K4 (with nq_f=160!), plus constant analytic K6 cap OR 4*H_pan^2*K4!
            k6_const = math.nextafter(2.0 * k6_single + 62.0 * (c_sum ** 4) * chi_at(z_lo_pan), POS_INF)
            for j in range(nz):
                zv = IV(z_arr_l[j], z_arr_h[j])
                r2_v = _eval_raw(raw2, zv)
                r4_v = _eval_raw(raw4, zv)
                s2_v = _eval_sub_at_z(sub2, zv, qg_f, B2fl, B2fh, eq2f)
                s4_v = _eval_sub_at_z(sub4, zv, qg_f, B4fl, B4fh, eq4f)
                v_list.append(max(0.0, (r2_v - s2_v).hi))
                k4_list.append(max(0.0, (r4_v - s4_v).hi))
                h2_list.append(max(0.0, (r2_v / IV(NU[0], NU[1])).hi))
                h4_list.append(max(0.0, (r4_v / IV(NU[0], NU[1])).hi))
            k4_mean_cap = 4.0 * H_pan * H_pan * float(np.mean(k4_list))
            if k6_const <= k4_mean_cap:
                k6_mode = "const"
                k6_list = [k6_const] * nz
                b6_p = k6_const
            else:
                k6_mode = "cap"
                k6_list = [4.0 * H_pan * H_pan * kv for kv in k4_list]
                b6_p = 4.0 * H_pan * H_pan * b4
        V = np.array(v_list, dtype=np.float64)
        K4 = np.array(k4_list, dtype=np.float64)
        K6 = np.array(k6_list, dtype=np.float64)
        h2 = np.array(h2_list, dtype=np.float64)
        h4 = np.array(h4_list, dtype=np.float64)
        # Fixed per-panel tau (AM-GM L3 <= (tau*h2 + h4/tau)/2 holds for ALL tau > 0 identically!)
        tau = max(0.02, round(math.sqrt(max(float(np.mean(h4)), 1e-12) / max(float(np.mean(h2)), 1e-12)), 3))
        t_pan = max(round(math.sqrt(max(float(np.mean(K4)), 0.0)), 3), 0.005)
        use_V_om = float(np.mean(V)) <= float(np.mean((t_pan + K4 / t_pan) * 0.25))
        use_V2_om = float(np.mean(V * V)) <= float(np.mean(K4 * 0.25))
        om_term = V if use_V_om else (t_pan + K4 / t_pan) * 0.25
        om2_term = (V * V) if use_V2_om else (K4 * 0.25)
        L1 = np.zeros(nz, dtype=np.float64)
        for ii, ai in zip(I_IV, A_IV):
            L1 += 2.0 * ii[1] * iv_erf(z_nodes * _iv_sqrt_s(ai) * 0.5).hi
        L3 = (tau * h2 + h4 / tau) * 0.5
        pz = P_iv(z_nodes)
        W_iv = z_nodes.sq() * pz.sq() * Gz_w * (IV(PI[0], PI[1]) * 4.0)
        W_hi = W_iv.hi
        W_lo = np.maximum(0.0, W_iv.lo)
        mass_lo = math.nextafter(mass_lo + float(iv_sum(W_lo).lo), NEG_INF)

        p_x6 = 15.0 * V ** 3 + 15.0 * V * K4 + (45.0 / 13.0) * K6
        p_x8 = (
            105.0 * V ** 4
            + 525.0 * V ** 2 * K4
            + 160.0 * K4 ** 2
            + 97.0 * V * K6
            + 242.0 * om_term * K6
            + 965.0 * om2_term * K4
            + 8.0 * (H_pan ** 2) * K6
        )
        p_cb = NU[1] * L1 * (V * L1 + (7.0 / 3.0) * L3)
        X6 = math.nextafter(X6 + float(iv_sum(IV(W_hi) * IV(p_x6)).hi), POS_INF)
        X8 = math.nextafter(X8 + float(iv_sum(IV(W_hi) * IV(p_x8)).hi), POS_INF)
        cbar = math.nextafter(cbar + float(iv_sum(IV(W_hi) * IV(p_cb)).hi), POS_INF)
        b_om = bV if use_V_om else (t_pan + b4 / t_pan) * 0.25
        b_om2 = (bV * bV) if use_V2_om else (b4 * 0.25)
        bx8 = 105 * bV**4 + 525 * bV**2 * b4 + 160 * b4**2 + 97 * bV * b6_p + 242 * b_om * b6_p + 965 * b_om2 * b4 + 8 * H_pan**2 * b6_p
        b_cb = NU[1] * bL1_p * (bV * bL1_p + (7.0 / 3.0) * (tau * b_h2 + b_h4 / tau) * 0.5)
        X6 = math.nextafter(X6 + gauss_err(1.0, nz, rho_z, pz_maj_p * x6_fn(bV, b4, b6_p)), POS_INF)
        X8 = math.nextafter(X8 + gauss_err(1.0, nz, rho_z, pz_maj_p * bx8), POS_INF)
        cbar = math.nextafter(cbar + gauss_err(1.0, nz, rho_z, pz_maj_p * b_cb), POS_INF)

    # Tail z > Z1 = 80: exact Theorem B uniform caps!
    tail = math.nextafter(NU[1] - mass_lo + tail_ez, POS_INF)
    require(tail > 0.0 and tail < 0.002, f"tail mass unexpected: {tail}")

    xt = geom_edges(60.0, 2000, 1.005)
    lt, ht = IV(xt[:-1]), IV(xt[1:])
    dt = ht - lt
    St_l, St_h = S_monotone_bounds(lt, ht)
    Ut_l, _ = U_hat_pt_bounds(lt, ht)
    varw2 = (iv_sum(dt * ht.sq() * St_h * Ut_l.sq()) * IV(NU[0], NU[1]) / IV(PI[0], PI[1]).sq() + IV(1.0e-12, 1.0e-12)).hi
    TV = (iv_sum((ht * St_h - lt * St_l).clip0() * Ut_l.sq()) * 2.0 + IV(1.0e-12, 1.0e-12)).hi
    fV = math.nextafter(varw2 + NU[1] * TV / ((PI[0] * Z1) ** 2), POS_INF)
    chi = chi_at(Z1)
    f4 = math.nextafter(2.0 * k4_single + 14.0 * (c_sum ** 2) * chi, POS_INF)
    f6 = math.nextafter(2.0 * k6_single + 62.0 * (c_sum ** 4) * chi, POS_INF)
    f_om = min(fV, math.nextafter(math.sqrt(f4) * 0.5, POS_INF))
    # U3 = int U^3 du
    U3 = 0.0
    for i in range(len(C_IV)):
        for j in range(len(C_IV)):
            for k in range(len(C_IV)):
                ap = _iv_add_s(_iv_add_s(A_IV[i], A_IV[j]), A_IV[k])
                pa = _iv_div_s(PI, ap)
                pref = _iv_mul_s(_iv_mul_s(_iv_mul_s(C_IV[i], C_IV[j]), C_IV[k]), _iv_mul_s(pa, _iv_sqrt_s(pa)))
                U3 = math.nextafter(U3 + pref[1], POS_INF)

    X6_t = tail * x6_fn(fV, f4, f6)
    X8_t = tail * (
        105.0 * fV ** 4 + 525.0 * fV ** 2 * f4 + 160.0 * f4 ** 2
        + 97.0 * fV * f6 + 242.0 * f_om * f6 + 965.0 * f_om ** 2 * f4 + 8.0 * c_sum ** 2 * f6
    )
    log(f"  panels X6={X6:.6e} tail_X6={X6_t:.6e} | panels X8={X8:.6e} tail_X8={X8_t:.6e} | fV={fV:.5f} f4={f4:.5e} f6={f6:.5e}")
    X6 = math.nextafter(X6 + X6_t, POS_INF)
    X8 = math.nextafter(X8 + X8_t, POS_INF)
    cbar = math.nextafter(cbar + tail * NU[1] * (2.0 * I_sum) * (fV * (2.0 * I_sum) + (7.0 / 3.0) * 2.0 * U3), POS_INF)

    # Ro = sqrt(phi2 * X6) / 6, Re = sqrt(phi2 * X8) / 24
    Ro = math.nextafter(math.sqrt(math.nextafter(phi2 * X6, POS_INF)) / 6.0, POS_INF)
    Re = math.nextafter(math.sqrt(math.nextafter(phi2 * X8, POS_INF)) / 24.0, POS_INF)
    # M23 = (3*pi/kF) * (c_r3^2 * cbar)^(1/3) * (6*pi^2 * X6 / 36)^(2/3) / (4*pi^2), c_r3 = 1.30 => c_r3^2 = 1.69
    c1 = _iv_mul_s((1.69, 1.69), (cbar, cbar))
    c2 = _iv_div_s(_iv_mul_s(_iv_mul_s((6.0, 6.0), _iv_mul_s(PI, PI)), (X6, X6)), (36.0, 36.0))
    t1 = float(iv_cbrt(c1[1]).hi)
    t2_c = float(iv_cbrt(c2[1]).hi)
    t2 = math.nextafter(t2_c * t2_c, POS_INF)
    M23 = math.nextafter((0.75 / (PI[0] * KF[0])) * t1 * t2, POS_INF)
    log(f"moment_integrals: tail={tail:.3e} bV={bV:.2f} b4={b4:.1f} b6={b6:.1f} Ro/n={Ro/N0[0]:.7f} Re/n={Re/N0[0]:.7f} M23={M23:.7f} ({time.time()-t0:.2f}s)")
    return Ro, Re, M23, X6


def upper_bound():
    self_verify()
    E2, phi2, J, N1 = line_integrals()
    E3, T3, M22 = triangle_integrals()
    Ro, Re, M23, X6 = moment_integrals(phi2)
    # y2 = (X6 / 36) * (0.5 * phi_G(0))
    y2 = math.nextafter((X6 / 36.0) * (0.5 * PHI0[1]), POS_INF)
    keep = max(0.0, math.nextafter(N1 - T3, NEG_INF))
    if keep > y2:
        d = max(0.0, math.nextafter(math.sqrt(keep) - math.sqrt(y2), NEG_INF))
        X_lo = math.nextafter(d * d, NEG_INF)
    else:
        X_lo = 0.0
    m2_s = math.nextafter(math.sqrt(M22) + math.sqrt(M23), POS_INF)
    M2 = math.nextafter(m2_s * m2_s, POS_INF)
    # Sum upper bound per electron (divide by N0_lo for positive terms, N0_hi for negative terms!)
    hf = C["hf"][1]
    e2_n = math.nextafter(E2 / (N0[0] if E2 >= 0 else N0[1]), POS_INF)
    j_n = math.nextafter(J / N0[0], POS_INF)
    e3_n = math.nextafter(E3 / N0[0], POS_INF)
    ro_n = math.nextafter(Ro / N0[0], POS_INF)
    re_n = math.nextafter(Re / N0[0], POS_INF)
    ex_n = math.nextafter(X_lo / N0[1], NEG_INF)
    hi = hf + e2_n + j_n + e3_n + ro_n + re_n + M2 - ex_n
    # Outward-round total sum (8 terms)
    hi = math.nextafter(hi + 1.0e-9, POS_INF)
    parts = {
        "HF": hf, "E2": e2_n, "J": j_n, "E3": e3_n,
        "R3_odd": ro_n, "R3_even": re_n, "M2": M2,
        "M22": M22, "M23": M23, "N1": N1 / N0[1], "T3": T3 / N0[0],
        "y2": y2 / N0[0], "exchange": -ex_n, "total": hi,
    }
    for k, v in parts.items():
        log(f"  {k:10s}: {v:+.8f}")
    return hi


def main():
    t0 = time.time()
    hi = upper_bound()
    # Format exact decimal string strictly >= hi
    s_hi = f"{hi:.7f}"
    while Fraction(s_hi) < Fraction(hi):
        s_hi = f"{float(s_hi) + 1.0e-7:.7f}"
    require(Fraction(LO_CLAIM) < Fraction(s_hi), "empty/inverted interval")
    log(f"Total runtime: {time.time() - t0:.2f}s => [{LO_CLAIM}, {s_hi}]")
    print(json.dumps({"interval": [LO_CLAIM, s_hi]}))


if __name__ == "__main__":
    main()
