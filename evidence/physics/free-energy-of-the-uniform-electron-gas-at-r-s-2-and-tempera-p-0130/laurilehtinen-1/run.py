"""Thermal homogeneous electron gas, rs=2, T=T_F: certified upper bound.

Builds on the Apache-2.0 upper-bound implementation by @jjoshua2 (#348678,
commit 3fbfc271aa651c5a292c3d87387e95f1db34d216), which builds on @moussan
(#357520, commit d22e053ca05d4c2f02213a31e792227f4e48de9c), @chelindos-eng
(#370239, commit 13af3d388f7301095dbf1b6bfef220b847912eaf), and @detochenko
Theorem B (#351723, commit a4d2a7df117d039f3d355bc0d44a13fe062a3a2e).

New mathematical additions by @laurilehtinen (see README.md for full proof):
1. Uses the already-computed fifth-order diagonal d5 in the Palm midpoint/spread
   of K_h(x,x)/n_y, reducing the spread error by ~10x.
2. Retains the local correlation hole h(x - y_j) inside the down-particle
   Sylvester operator a_j = 1 - sqrt(F) P sqrt(F) >= 1 - F + sqrt(F) h_j sqrt(F),
   bounded below by Bessel's inequality in L^2(B_{L/2}, h d^3r) for l = 0..3
   and inverted additively via the exact Woodbury identity (zero overlap with
   the existing Palm covariance saving S). Evaluated rigorously in mpmath.iv
   via a certified positive quadrature for 1/s^2 and complex-strip trapezoid
   rules in k and r with proved Maximum-Modulus and Gaussian tail bounds.

Elementary lower bound -0.980662 is recomputed independently (strictly inside
the brief's allowed elementary lower bound -0.9807).
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial
import json
import sys

from mpmath import iv, mp

iv.dps = 110
I = iv.mpf
pi, sqrt, exp, log = iv.pi, iv.sqrt, iv.exp, iv.ln
n = 3/(32*pi)
T = (3*pi**2*n)**(I(2)/3)/2


def log_err(*args):
    print(*args, file=sys.stderr, flush=True)


def check(condition, msg="certificate inequality failed"):
    if not condition:
        raise ArithmeticError(msg)


def v(q):
    return I(q.numerator)/q.denominator


def p32(x):
    return x*sqrt(x)


# Gaussian sums are dictionaries indexed by the EXACT rational exponent
# of exp(-p |x|^2). Coefficients are intervals.
def add(*fs):
    d = {}
    for f2 in fs:
        for p, a in f2.items():
            d[p] = d.get(p, 0)+a
    return d


def mul(f1, f2):
    d = {}
    for p, a in f1.items():
        for q, b in f2.items():
            d[p+q] = d.get(p+q, 0)+a*b
    return d


def scale(a, f2):
    return {p: a*b for p, b in f2.items()}


@lru_cache(maxsize=200000)
def weight(p, m):
    x = pi/v(p)
    if m == -1:
        return 2*x
    if m == 0:
        return p32(x)
    check(m == 2)
    return p32(x)*3/(2*v(p))


def integrate(f2, m=0):
    return sum(a*weight(p, m) for p, a in f2.items())


# positive minus negative in momentum space, k^2 exponents
def kernel(f2):
    return {1/(4*p): a/p32(4*pi*v(p)) for p, a in f2.items()}


def density(f2):
    return sum(kernel(f2).values())


def maximum(f2):
    a, b = sorted(f2)
    c, d = f2[a], -f2[b]
    check(a > 0 and c > d and d > 0)
    x = c*v(a)/(d*v(b))
    if x > 1:
        return c-d
    check(x < 1)
    return c*v(1-a/b)*x**v(a/(b-a))


def moments(f2, last):
    a, b = sorted(f2)
    powers = [None]
    for m in range(1, last+1):
        powers.append(sum(comb(m, i)*f2[a]**(m-i)*f2[b]**i/
                          p32(4*pi*v((m-i)*a+i*b)) for i in range(m+1)))
    return powers


def ideal(f2):
    a, b = sorted(f2)
    K = kernel(f2)
    kinetic = sum(3*c/(4*v(p)) for p, c in zip(f2, K.values()))
    y = -f2[b]/f2[a]
    flnf = log(f2[a])*sum(K.values()) - 2*v(a)*kinetic
    for j in range(1, 91):
        z = sum(c/p32(4*pi*v(p+j*(b-a))) for p, c in f2.items())
        check(z > 0)
        flnf -= z*y**j/j
    return kinetic + T*(flnf-sum(K.values())) - integrate(mul(K, K), -1)/2


def shift(f2):
    return {(p, Q(0)): c for p, c in f2.items()}


def chain(*factors, ends=False, gradient=False):
    """Cycle trace or diagonal kernel. Exponents (u,v) mean u|x|^2+v|x-r|^2.
    gradient=True inserts x_0 dot x_1 into a centred trace."""
    m = len(factors)
    out = {}
    for links in product(KY, repeat=m+int(ends)):
        base = I(1)
        for p in links:
            base *= KY[p]
        for fields in product(*factors):
            M = [[Q(0)]*m for _ in range(m)]
            rhs = [Q(0)]*m
            a, c = base, Q(0)
            for i, (u, w) in enumerate(fields):
                a *= factors[i][u, w]
                M[i][i] += u+w
                rhs[i] += w
                c += w
            for i, p in enumerate(links):
                j = (i+1) % m
                if ends and i >= m-1:
                    k = (m-1 if i == m-1 else 0)
                    M[k][k] += p
                    rhs[k] += p
                    c += p
                else:
                    M[i][i] += p
                    M[j][j] += p
                    M[i][j] -= p
                    M[j][i] -= p
            if gradient:
                check(c == 0 and m >= 2)
                rhs[int(gradient)] = Q(1)
            det = Q(1)
            for k in range(m):
                pivot = M[k][k]
                check(pivot > 0)
                det *= pivot
                for i in range(k+1, m):
                    z = M[i][k]/pivot
                    for j in range(k+1, m):
                        M[i][j] -= z*M[k][j]
                    rhs[i] -= z*rhs[k]
                if not gradient:
                    c -= rhs[k]**2/pivot
            if gradient:
                for k in reversed(range(m)):
                    rhs[k] = (rhs[k]-sum(M[k][j]*rhs[j] for j in range(k+1, m)))/M[k][k]
                a *= 3*v(rhs[0])/2
            check(c >= 0)
            out[c] = out.get(c, 0) + a*p32(pi**m/v(det))
    return out


def trace(*fs, gradient=False):
    return chain(*(shift(z) for z in fs), gradient=gradient)[Q(0)]


def tilted(f2):
    A = shift(f2)
    return chain(A, ends=True), chain(A, A, ends=True)


# Subtract a certified kinetic saving, using the truncated Sylvester series.
def saving(L, lam):
    # Exact Sylvester denominator series. d[i,j] = coeff[i,j]/4**(i+j).
    R = 24
    cat = [comb(2*i, i)//(i+1) for i in range(2*R)]
    coeff = [[sum(cat[a+b]*cat[i+j-a-b] for a in range(i+1) for b in range(j+1))
              for j in range(R)] for i in range(R)]
    B = []
    a, b = sorted(X)
    for m in range(1, R+1):
        d = (L/4)**(m-1)
        for j in range(m+1):
            p = j*a+(m-j)*b
            B.append((p, d*comb(m, j)*X[a]**j*X[b]**(m-j), m-1))
    hhat = {1/(4*p): c*p32(pi/v(p)) for p, c in h.items()}
    HH = mul(hhat, hhat)
    norm = integrate(HH, 2)/(2*pi)**3
    mass = corr = I(0)
    # Spatial mean and standard deviation in measure |grad h|^2/J.
    def avg(z):
        return integrate(mul(dh2, z), 2)/norm
    # Sharper midpoint and spread using already-computed d5 (valid since 0 <= d_{j+1} <= lam*d_j).
    mid = scale(1/ny, add(d2, d3, d4, scale((2-lam)/(2*(1-lam)), d5)))
    spread = scale(lam/(2*(1-lam)*ny), d5)
    mean = avg(scale(1/ny, add(d2, d3, d4, d5)))
    err0 = sqrt(avg(mul(spread, spread)))
    err = sqrt(avg(mul(mid, mid))-avg(mid)**2)+err0
    # Fourier multiplier of grad h times the midpoint function.
    gh = {}
    for p, c in h.items():
        for t, e in mid.items():
            u = p+t
            r = 1/(4*u)
            gh[r] = gh.get(r, 0)+c*e*v(p/u)*p32(pi/v(u))
    GH = mul(gh, hhat)
    mass0 = corr0 = cross0 = I(0)
    for idx, (p, a, i) in enumerate(B):
        for m, (q, b, j) in enumerate(B[:idx+1]):
            val = a*b*coeff[i][j]*(1 if idx == m else 2)/p32(4*pi*v(p+q))
            mass += val
            u = p*q/(p+q)
            corr += val*sum(c*weight(r+u, 2) for r, c in HH.items())/(2*pi)**3
            if max(i, j) < 6:
                mass0 += val
                corr0 += val*sum(c*weight(r+u, 2) for r, c in HH.items())/(2*pi)**3
                cross0 += val*sum(c*weight(r+u, 2) for r, c in GH.items())/(2*pi)**3
    G = mass*norm-corr
    G0 = mass0*norm-corr0
    check(G > G0 > 0 and corr > corr0 > 0)
    D = ((1+mean)*G + avg(mid)*corr0 - cross0
         - err0*sqrt(G0*corr0)-err*sqrt((G-G0)*(corr-corr0)))/sqrt(G)
    log_err('Palm mean excess, standard deviation bound', mean, err, 'err0', err0)
    check(D > 0)
    return ny*D**2/8, mid, spread


# --- New certified local-hole Sylvester-Woodbury kinetic saving ---
def _jl_iv(l, z):
    """Certified spherical Bessel j_l(z) for real interval z >= 0."""
    if z.b < I('0.8'):
        z2 = z*z
        df = I(1)
        for k in range(1, 2*l+2, 2):
            df *= k
        term = I(1)/df
        s = term
        for m in range(1, 14):
            term = -term*z2/(2*m*(2*l+2*m+1))
            s += term
        err = abs(term)*z2/(2*14*(2*l+29))
        return (z**l)*(s+I([-err.b, err.b]))
    s, c = iv.sin(z), iv.cos(z)
    inv = 1/z
    if l == 0:
        return s*inv
    inv2 = inv*inv
    if l == 1:
        return s*inv2 - c*inv
    if l == 2:
        return (3*inv2-1)*s*inv - 3*c*inv2
    if l == 3:
        return (15*inv2-6)*s*inv2 - (15*inv2-1)*c*inv
    raise ValueError(l)


def _gl_nodes_iv(a, b, m):
    """Positive quadrature nodes/weights (t_q, w_q) for int_a^b t exp(-t s) dt.
    Pointwise approximation error is certified independently by _certify_inv_s2_quad."""
    prev_dps = mp.dps
    mp.dps = 40
    try:
        nodes = []
        a_mp, b_mp = mp.mpf(a), mp.mpf(b)
        for k in range(1, m+1):
            x = mp.cos(mp.pi*(k-mp.mpf('0.25'))/(m+mp.mpf('0.5')))
            for _ in range(30):
                p0, p1 = mp.mpf(1), x
                for j in range(2, m+1):
                    p0, p1 = p1, ((2*j-1)*x*p1-(j-1)*p0)/j
                dp = m*(x*p1-p0)/(x*x-1)
                dx = p1/dp
                x -= dx
                if abs(dx) < mp.mpf('1e-35'):
                    break
            p0, p1 = mp.mpf(1), x
            for j in range(2, m+1):
                p0, p1 = p1, ((2*j-1)*x*p1-(j-1)*p0)/j
            dp = m*(x*p1-p0)/(x*x-1)
            w = 2/((1-x*x)*dp*dp)
            t = (b_mp-a_mp)/2*x+(a_mp+b_mp)/2
            wt = (b_mp-a_mp)/2*w*t
            nodes.append((I(mp.nstr(t, 24)), I(mp.nstr(wt, 24))))
        return nodes
    finally:
        mp.dps = prev_dps


def _certify_inv_s2_quad(s_lo, s_hi, nodes):
    """Prove |1/s^2 - sum w_q exp(-t_q s)| <= eps for ALL s in [s_lo, s_hi]
    via second-order centered Taylor bound on M=200 subintervals."""
    for t, w in nodes:
        check(t > 0 and w > 0)
    M = 200
    ds = (s_hi-s_lo)/M
    eps = I(0)
    for j in range(M):
        a = s_lo+j*ds
        b = a+ds
        mid = (a+b)/2
        rad = (b-a)/2
        sb = I([a.a, b.b])
        f0 = 1/(mid*mid) - sum(w*exp(-t*mid) for t, w in nodes)
        f1 = -2/(mid*mid*mid) + sum(w*t*exp(-t*mid) for t, w in nodes)
        f2 = 6/(sb**4) - sum(w*t*t*exp(-t*sb) for t, w in nodes)
        loc = abs(f0) + rad*abs(f1) + rad*rad*max(abs(f2.a), abs(f2.b))/2
        if loc.b > eps.b:
            eps = I(loc.b)
    return eps


def _certify_F_strip(X_dict, s_iv, a_k):
    """Prove |F(k)| <= F_strip < 1 on the whole strip |Im k| <= a_k via
    the Maximum Modulus Principle on y = a_k and triangle tail for x >= 3."""
    p0, p1 = sorted(X_dict)
    c0, c1 = s_iv*X_dict[p0], s_iv*X_dict[p1]
    vp0, vp1 = v(p0), v(p1)
    x0 = I(3)
    max_abs = abs(c0)*exp(vp0*(a_k*a_k-x0*x0)) + abs(c1)*exp(vp1*(a_k*a_k-x0*x0))
    M = 300
    dx = x0/M
    for j in range(M):
        xb = I([(j*dx).a, ((j+1)*dx).b])
        re0 = vp0*(xb*xb-a_k*a_k)
        im0 = 2*vp0*xb*a_k
        re1 = vp1*(xb*xb-a_k*a_k)
        im1 = 2*vp1*xb*a_k
        e0, e1 = exp(-re0), exp(-re1)
        f_re = c0*e0*iv.cos(im0) + c1*e1*iv.cos(im1)
        f_im = -(c0*e0*iv.sin(im0) + c1*e1*iv.sin(im1))
        mag = sqrt(f_re*f_re+f_im*f_im)
        if mag.b > max_abs.b:
            max_abs = I(mag.b)
    check(max_abs < 1)
    return max_abs


def _gauss_even_moment(m, p):
    k = m//2
    check(m == 2*k)
    df = I(1)
    for j in range(1, 2*k, 2):
        df *= j
    return df*sqrt(pi)/(I(2)**(k+1)*(p**k)*sqrt(p))


def _gauss_abs_moment(m, p):
    if m % 2 == 0:
        return _gauss_even_moment(m, p)
    k = (m-1)//2
    return I(factorial(k))/(2*(p**(k+1)))


def _gauss_tail(p, K, power):
    m = power//2
    s = I(0)
    for j in range(m+1):
        s += I(factorial(m)//factorial(m-j))*(K**(2*(m-j)))/(p**j)
    res = exp(-p*K*K)/(2*p)*s
    if power % 2 == 0:
        res = res/K
    return res


def _to_iv55(x):
    return I([x.a, x.b])


def local_hole_saving(X_dict, L_val, U_val, h_dict, mid_dict, spread_dict, ny_val, n_val, r_max, kappa_val):
    """Exact additive kinetic saving from retaining h(x - y_j) in a_j = 1 - sqrt(F) P sqrt(F)."""
    # Precompute Palm spread error and g_mid at full precision (dps=110) before switching to dps=55.
    dh_full = {p: -2*v(p)*a for p, a in h_dict.items()}
    dh2_full = mul(dh_full, dh_full)
    g_mid_full = mul(add({Q(0): I(1)}, mid_dict), {p: 2*v(p)*c for p, c in h_dict.items()})
    z_g_norm_full = sqrt(integrate(mul(g_mid_full, g_mid_full), 2)/3)
    err_s_vec_full = sqrt(kappa_val*integrate(mul(dh2_full, mul(spread_dict, spread_dict)), 2)/3)
    # Build exact 1/p interval [L, U] and drop to dps=55 for fast certified quadrature.
    p0, p1 = sorted(X_dict)
    X_a_full, X_b_full = X_dict[p0], X_dict[p1]
    prev_dps = iv.dps
    iv.dps = 55
    try:
        s_iv = I([L_val.a, U_val.b])
        c0x, c1x = s_iv*_to_iv55(X_a_full), s_iv*_to_iv55(X_b_full)
        vp0, vp1 = v(p0), v(p1)
        check(c0x > 0 and c1x < 0 and c0x+c1x > 0 and vp0 < vp1)
        ny55, n55, r55 = _to_iv55(ny_val), _to_iv55(n_val), _to_iv55(r_max)
        h55 = {p: _to_iv55(c) for p, c in h_dict.items()}
        g_mid55 = {p: _to_iv55(c) for p, c in g_mid_full.items()}
        z_g_norm = _to_iv55(z_g_norm_full)
        err_s_vec = _to_iv55(err_s_vec_full)
        # Double-check r55 upper-bounds max_k F(k)
        xx = (c0x*vp0)/((-c1x)*vp1)
        check(xx < 1)
        fmax = c0x*v(1-p0/p1)*(xx**v(p0/(p1-p0)))
        check(fmax.b < 1 and r55.b < 1)
        r55 = fmax.b if fmax.b > r55.b else r55.b
        # 1. Positive quadrature for 1/s^2 on [2*sqrt(1-r55), 2]
        s_lo = I((2*sqrt(1-r55)).a)
        s_hi = I(2)
        nodes = (_gl_nodes_iv(0, 1, 6)
                 + _gl_nodes_iv(1, 6, 8)
                 + _gl_nodes_iv(6, 40, 10))
        eps_s = _certify_inv_s2_quad(s_lo, s_hi, nodes)
        # 2. Maximum-Modulus analyticity on |Im k| <= a_k = 0.20
        a_k = I('0.2')
        F_strip = _certify_F_strip(X_dict, s_iv, a_k)
        log_err(f'local_hole: Q={len(nodes)} eps_s={eps_s.b}, strip |F|<={F_strip.b}, g_mid terms={len(g_mid55)}')
        # 3. Strip-trapezoid grids (even analytic integrands in k and r)
        h_k, M_k = I('0.05'), 100  # K_max = 5.0
        K_max = M_k*h_k
        ks = [m*h_k for m in range(1, M_k+1)]
        h_r, M_r = I('0.125'), 112  # R_max = 14.0
        R_max = M_r*h_r
        rs = [m*h_r for m in range(1, M_r+1)]
        a_r = I('0.5')
        trap_fac_k = 2/(exp(2*pi*a_k/h_k)-1)
        trap_fac_r = 2/(exp(2*pi*a_r/h_r)-1)
        c_hank = sqrt(2/pi)

        Fk = [c0x*exp(-vp0*k*k) + c1x*exp(-vp1*k*k) for k in ks]
        for fv in Fk:
            check(fv > 0 and fv < 1)
        ak = [sqrt(1-fv) for fv in Fk]
        E_qk = [[exp(-t*a) for a in ak] for t, _ in nodes]
        wt_k2 = [h_k*k*k for k in ks]
        gr = [sum(c*exp(-v(p)*r*r) for p, c in g_mid55.items()) for r in rs]
        wt_r3g = [h_r*(rs[j]**3)*gr[j] for j in range(M_r)]
        jl_tab = [[[_jl_iv(l, k*r) for r in rs] for k in ks] for l in range(4)]

        # Precompute r-envelope integrals for g_mid using |c| (no sign assumption on mid5!).
        e_line = e_line2 = e_const = line_g = tail_g = I(0)
        for p, c in g_mid55.items():
            vp, ac = v(p), abs(c)
            e_line += ac*exp(a_k*a_k/(2*vp))*_gauss_abs_moment(3, vp/2)
            e_line2 += ac*exp(2*a_k*a_k/vp)*_gauss_abs_moment(3, vp/2)
            e_const += ac*_gauss_abs_moment(3, vp)
            line_g += 2*ac*exp(vp*a_r*a_r)*I(4)*(_gauss_abs_moment(3, vp)+(a_r**3)*_gauss_even_moment(0, vp))
            tail_g += ac*_gauss_tail(vp, R_max, 3)

        m2_F = (c0x*c0x/p32(4*pi*2*vp0)
                + 2*c0x*c1x/p32(4*pi*(vp0+vp1))
                + c1x*c1x/p32(4*pi*2*vp1))
        check(m2_F > 0)
        sum_wq = sum(w for _, w in nodes)

        def fhat_gauss(f_dict, ell, k):
            res = I(0)
            kp = k**ell if ell > 0 else I(1)
            for p, c in f_dict.items():
                vp = v(p)
                tp = 2*vp
                res += c*kp*exp(-k*k/(4*vp))/((tp**(ell+1))*sqrt(tp))
            return res

        def norm_F(f_dict, ell):
            tot = I(0)
            for p, cp in f_dict.items():
                vp = v(p)
                a1 = cp/((2*vp)**(ell+1)*sqrt(2*vp))
                for q, cq in f_dict.items():
                    vq = v(q)
                    a2 = cq/((2*vq)**(ell+1)*sqrt(2*vq))
                    kp = 1/(4*vp)+1/(4*vq)
                    tot += a1*a2*(c0x*_gauss_even_moment(2*ell+2, kp+vp0)
                                  + c1x*_gauss_even_moment(2*ell+2, kp+vp1))
            return tot

        def denom_err_bound(f1, f2, ell):
            line = tail = I(0)
            fac = I(2)**(2*ell+1)
            for p, cp in f1.items():
                vp = v(p)
                a1 = abs(cp)/((2*vp)**(ell+1)*sqrt(2*vp))
                kp1 = 1/(4*vp)
                for q, cq in f2.items():
                    vq = v(q)
                    a2 = abs(cq)/((2*vq)**(ell+1)*sqrt(2*vq))
                    kp = kp1+1/(4*vq)
                    ea = exp(kp*a_k*a_k)
                    for fc, fp in [(c0x, vp0), (abs(c1x), vp1)]:
                        pt = kp+fp
                        ef = ea*fc*exp(fp*a_k*a_k)
                        line += 2*a1*a2*ef*fac*(_gauss_even_moment(2*ell+2, pt)+(a_k**(2*ell+2))*_gauss_even_moment(0, pt))
                        tail += a1*a2*fc*_gauss_tail(pt, K_max, 2*ell+2)
            return trap_fac_k*line + tail

        def hankel_k_bounds(f_dict, ell):
            line = tail = l1 = I(0)
            fac = I(2)**(ell+1)
            for p, cp in f_dict.items():
                vp = v(p)
                a1 = abs(cp)/((2*vp)**(ell+1)*sqrt(2*vp))
                kp = 1/(4*vp)
                ea = exp(kp*a_k*a_k)
                for fc, fp in [(c0x, vp0), (abs(c1x), vp1)]:
                    pt = kp+fp
                    ef = ea*fc*exp(fp*a_k*a_k)
                    line += 2*a1*ef*fac*(_gauss_abs_moment(ell+2, pt)+(a_k**(ell+2))*_gauss_even_moment(0, pt))
                    tail += a1*fc*_gauss_tail(pt, K_max, ell+2)
                    l1 += a1*fc*_gauss_abs_moment(ell+2, pt)
            return c_hank*line, c_hank*tail, c_hank*l1

        # Distinct angular-momentum sectors l = 0->1, 1->2, 2->3 (mutually orthogonal in L^2(R^3))
        configs = [
            (0, Q(1, 10), Q(3, 20)),
            (1, Q(1, 10), Q(7, 50)),
            (2, Q(1, 10), Q(9, 50)),
        ]
        total_saved = I(0)
        for l, alpha, gamma in configs:
            phi0 = {p+alpha: c for p, c in h55.items()}
            phi1 = {p+alpha: c for p, c in h55.items()}
            psiL = {gamma: I(1)}
            psiR = {gamma: I(1)}
            h_w = {p+2*alpha: c for p, c in h55.items()}
            g_l = sum(c*_gauss_even_moment(2*l+2, v(p)) for p, c in h_w.items())
            g_l1 = sum(c*_gauss_even_moment(2*l+4, v(p)) for p, c in h_w.items())
            c_l, c_l1 = 1/g_l, 1/g_l1

            n_u0 = c_l*norm_F(phi0, l)
            n_u1 = c_l1*norm_F(phi1, l+1)
            n_pL = norm_F(psiL, l+1)
            n_pR = norm_F(psiR, l)
            check(n_u0 > 0 and n_u1 > 0 and n_pL > 0 and n_pR > 0)

            u0k = [fhat_gauss(phi0, l, k) for k in ks]
            u1k = [fhat_gauss(phi1, l+1, k) for k in ks]
            pLk = [fhat_gauss(psiL, l+1, k) for k in ks]
            pRk = [fhat_gauss(psiR, l, k) for k in ks]

            e_p0 = denom_err_bound(phi0, phi0, l)
            e_pL = denom_err_bound(psiL, psiL, l+1)
            e_pR = denom_err_bound(psiR, psiR, l)
            e_p1 = denom_err_bound(phi1, phi1, l+1)
            e_0R = denom_err_bound(phi0, psiR, l)
            e_L1 = denom_err_bound(psiL, phi1, l+1)

            sLL = sRR = sLR = I(0)
            for q, (t, w) in enumerate(nodes):
                eq = E_qk[q]
                I0 = sum(wt_k2[m]*eq[m]*Fk[m]*u0k[m]*u0k[m] for m in range(M_k)) + I([-e_p0.b, e_p0.b])
                IL = sum(wt_k2[m]*eq[m]*Fk[m]*pLk[m]*pLk[m] for m in range(M_k)) + I([-e_pL.b, e_pL.b])
                IR = sum(wt_k2[m]*eq[m]*Fk[m]*pRk[m]*pRk[m] for m in range(M_k)) + I([-e_pR.b, e_pR.b])
                I1 = sum(wt_k2[m]*eq[m]*Fk[m]*u1k[m]*u1k[m] for m in range(M_k)) + I([-e_p1.b, e_p1.b])
                I0R = sum(wt_k2[m]*eq[m]*Fk[m]*u0k[m]*pRk[m] for m in range(M_k)) + I([-e_0R.b, e_0R.b])
                IL1 = sum(wt_k2[m]*eq[m]*Fk[m]*pLk[m]*u1k[m] for m in range(M_k)) + I([-e_L1.b, e_L1.b])
                sLL += w*I0*IL
                sRR += w*IR*I1
                sLR += w*I0R*IL1

            TLL = n_pL + c_l*sLL + I([-eps_s.b, eps_s.b])*n_u0*n_pL
            TRR = n_pR + c_l1*sRR + I([-eps_s.b, eps_s.b])*n_pR*n_u1
            TLR = sqrt(c_l*c_l1)*sLR + I([-eps_s.b, eps_s.b])*sqrt(n_u0*n_pR)*sqrt(n_pL*n_u1)

            lk0, tk0, l1_0 = hankel_k_bounds(phi0, l)
            lkL, tkL, l1_L = hankel_k_bounds(psiL, l+1)
            lkR, tkR, l1_R = hankel_k_bounds(psiR, l)
            lk1, tk1, l1_1 = hankel_k_bounds(phi1, l+1)

            def rk_err(lkA, tkA, l1A, lkB, tkB, l1B, vAk, vBk):
                tA, tB = trap_fac_k*lkA, trap_fac_k*lkB
                ek = ((tA*l1B+tB*l1A)*e_line
                      + (tkA*l1B+tkB*l1A+tkA*tkB)*e_const
                      + tA*tB*e_line2
                      + (tA*tkB+tB*tkA)*e_line)
                mA = c_hank*sum(wt_k2[m]*Fk[m]*abs(vAk[m])*exp(ks[m]*a_r) for m in range(M_k))
                mB = c_hank*sum(wt_k2[m]*Fk[m]*abs(vBk[m])*exp(ks[m]*a_r) for m in range(M_k))
                mA0 = c_hank*sum(wt_k2[m]*Fk[m]*abs(vAk[m]) for m in range(M_k))
                mB0 = c_hank*sum(wt_k2[m]*Fk[m]*abs(vBk[m]) for m in range(M_k))
                er = trap_fac_r*line_g*mA*mB + tail_g*mA0*mB0
                return sum_wq*(ek+er)

            err_xL_rk = rk_err(lk0, tk0, l1_0, lkL, tkL, l1_L, u0k, pLk)
            err_xR_rk = rk_err(lkR, tkR, l1_R, lk1, tk1, l1_1, pRk, u1k)

            jl_A, jl_B = jl_tab[l], jl_tab[l+1]
            xL_sum = xR_sum = I(0)
            for q, (t, w) in enumerate(nodes):
                eq = E_qk[q]
                w0 = [c_hank*wt_k2[m]*eq[m]*Fk[m]*u0k[m] for m in range(M_k)]
                wL = [c_hank*wt_k2[m]*eq[m]*Fk[m]*pLk[m] for m in range(M_k)]
                wR = [c_hank*wt_k2[m]*eq[m]*Fk[m]*pRk[m] for m in range(M_k)]
                w1 = [c_hank*wt_k2[m]*eq[m]*Fk[m]*u1k[m] for m in range(M_k)]
                accL = accR = I(0)
                for j in range(M_r):
                    a0r = sum(w0[m]*jl_A[m][j] for m in range(M_k))
                    bLr = sum(wL[m]*jl_B[m][j] for m in range(M_k))
                    aRr = sum(wR[m]*jl_A[m][j] for m in range(M_k))
                    b1r = sum(w1[m]*jl_B[m][j] for m in range(M_k))
                    accL += wt_r3g[j]*a0r*bLr
                    accR += wt_r3g[j]*aRr*b1r
                xL_sum += w*accL
                xR_sum += w*accR

            err_xL_s = eps_s*sqrt(n_u0*n_pL*m2_F)*z_g_norm
            err_xR_s = eps_s*sqrt(n_pR*n_u1*m2_F)*z_g_norm
            xL = sqrt(c_l)*(xL_sum+I([-err_xL_rk.b, err_xL_rk.b])) + I([-err_xL_s.b, err_xL_s.b])
            xR = sqrt(c_l1)*(xR_sum+I([-err_xR_rk.b, err_xR_rk.b])) + I([-err_xR_s.b, err_xR_s.b])

            best = I(0)
            for rho_i in range(0, 41):
                rho = I(rho_i)/10
                den = TLL + 2*rho*TLR + rho*rho*TRR
                check(den > 0)
                den0_ub = den.b - n_pL.a - (rho*rho*n_pR).a
                check(den0_ub > 0)
                num_lo = (xL + rho*xR).a - (sqrt(I(den0_ub))*err_s_vec).b
                if num_lo > 0:
                    sc = I(num_lo)*I(num_lo)/I(den.b)
                    if sc.a > best.a:
                        best = I(sc.a)
            check(best > 0)
            saved_l = (ny55/2)*(I(1)/(s_iv*s_iv))*(2*(l+1))*best
            log_err(f'local_hole l={l}->{l+1}: TLL={TLL.b} TRR={TRR.b} TLR={TLR.b} '
                    f'xL={xL.a} xR={xR.a} saved/e>={saved_l.a/n55.b} '
                    f'(rk_L={err_xL_rk.b} rk_R={err_xR_rk.b} s_L={err_xL_s.b})')
            total_saved += saved_l
        return total_saved
    finally:
        iv.dps = prev_dps


# Exact integer fixed-point multiplicative Taylor stepping, credited in part to
# chelindos-eng #370239. Generalized to signed arbitrary Gaussian maps incl p=0.
SH = 128
ONE = 1 << SH
MASK = ONE-1


def to_fp(x):
    def endpoint(t, up):
        s, m, e, bc = t
        check(bc >= 0)
        v0 = (-1 if s else 1)*m
        z = e+SH
        if z >= 0:
            return v0 << z
        k = -z
        return (v0+((1 << k)-1 if up else 0)) >> k
    return endpoint(x._mpi_[0], False), endpoint(x._mpi_[1], True)


def fp_mul(a, b):
    al, ah = a
    bl, bh = b
    z = [al*bl, al*bh, ah*bl, ah*bh]
    return min(z) >> SH, (max(z)+MASK) >> SH


def from_fp(z):
    return I([v(Q(z[0], ONE)).a, v(Q(z[1], ONE)).b])


def table_jet(f, J=8, octaves=10):
    rates = list(f)
    # immutable derivative coefficient intervals, signed products exact rounded
    rows = []
    for p in rates:
        check(p >= 0)
        c = f[p]
        u = -v(p)
        r = []
        for j in range(J+1):
            r.append(to_fp(c))
            c = c*u/(j+1)
        rows.append(r)

    def jet(vals):
        low = [0]*(J+1)
        high = [0]*(J+1)
        for row, val in zip(rows, vals):
            for j, a in enumerate(row):
                x, y = fp_mul(a, val)
                low[j] += x
                high[j] += y
        return [from_fp((a, b)) for a, b in zip(low, high)]

    left = Q(0)
    for k in range(octaves):
        width = Q(2)**(k-4)
        # Exact interval anchors each octave; all 8 repeated step products enclose.
        eleft = [to_fp(exp(-v(p*left))) for p in rates]
        ew = [to_fp(exp(-v(p*width))) for p in rates]
        eh = [to_fp(exp(-v(p*width/2))) for p in rates]
        for _ in range(8):
            right = left+width
            mid = (left+right)/2
            er = [fp_mul(a, b) for a, b in zip(eleft, ew)]
            em = [fp_mul(a, b) for a, b in zip(eleft, eh)]
            eb = [(r[0], l[1]) for l, r in zip(eleft, er)]
            yield (v(left), v(right), v(mid), jet(em), jet(eb))
            left = right
            eleft = er


def jet_exp(z):
    e = [exp(z[0])]
    for j in range(1, len(z)):
        e.append(sum(i*z[i]*e[j-i] for i in range(1, j+1))/j)
    return e


def moment_weight(a, b, c, j, root):
    return sum(comb(j, i)*(-c)**(j-i)*
               (2*(b**(i+1)*sqrt(b)-a**(i+1)*sqrt(a))/(2*i+3)
                if root else (b**(i+1)-a**(i+1))/(i+1))
               for i in range(j+1))


def signed_entropy_integral(t, R, delta, a, xm):
    """Integral of |K_{sqrt(moment)}|^2 (1-exp(-t)), via a positive momentum approximation.
    R>=target>=0 and ||R-target||_2 <= delta sqrt(int_k exp(-a k^2)).
    """
    ker = mul(kernel(R), kernel(R))
    maxabs = sum(abs(c) for c in t.values())
    gmax = exp(maxabs)-1
    rn = density(mul(R, R))
    error = gmax*delta*sqrt(1/p32(4*pi*v(a)))*(sqrt(rn)+sqrt(xm))
    J = 8

    def ing(z, k):
        e = jet_exp(z)
        e[0] -= 1
        return [-sum(k[i]*e[j-i] for i in range(j+1)) for j in range(J+1)]

    total = I(0)
    for a0, b0 in zip(table_jet(scale(-1, t), octaves=11), table_jet(ker, octaves=11)):
        a, left, mid, zc, zb = a0
        a1, b1, c1, kc, kb = b0
        center = ing(zc, kc)
        box = ing(zb, kb)
        total += 2*pi*sum((box if j == J else center)[j]*moment_weight(a, left, mid, j, True) for j in range(J+1))
    tail = 2*pi*gmax*sum(abs(c)*exp(-v(p)*left)*(sqrt(left)/v(p)+1/(2*sqrt(left)*v(p)**2)) for p, c in ker.items())
    return total-tail-error


def entropy_gain(nx, ny, X, h, hp, lam):
    """Araki-Lieb-Thirring derivative deficit. See README."""
    def conv(f, g):
        z = {}
        for p, u in f.items():
            for q, w in g.items():
                rate = p*q/(p+q)
                z[rate] = z.get(rate, 0)+u*w*p32(pi/v(p+q))
        return z
    # b(x) <= 1-sqrt(1-h(x)), with increasing remainder.
    b = add(*(scale(I(comb(2*j, j))/((2*j-1)*4**j), hp[j]) for j in range(1, 9)))
    # R(k) >= sqrt(X(k)) >= 0 by truncation after order 30.
    a, c = sorted(X)
    R = {a/2: sqrt(X[a])}
    for j in range(1, 31):
        R[a/2+j*(c-a)] = -sqrt(X[a])*comb(2*j, j)*(-X[c]/X[a])**j/((2*j-1)*4**j)
    y = -X[c]/X[a]
    delta = sum(R.values()) - sqrt(X[a])*sqrt(1-y)
    check(delta > 0)
    R2 = mul(kernel(R), kernel(R))
    corr = scale(ny, conv(b, b))
    A = shift(h)
    B = {(w, u): z for (u, w), z in A.items()}
    gamma = (1/(1-lam)**2-1-2*lam)/lam**2
    check(gamma > 0)
    wplus = add(scale(I(1)/4, chain(A, B)), scale(I(1)/4, chain(A, A, B)),
                scale(gamma/24, chain(A, A, A, B)), scale(5*gamma/96, chain(A, B, A, B)))
    wminus = scale(gamma/48, chain(A, A, B, B))
    shortfall = add(wplus, scale(-1, wminus))
    # Additional quadratic correction from J-H.
    f = add(*(scale(I(comb(2*j, j))/((2*j-1)*4**j), hp[j]) for j in range(1, 5)))
    k = conv(mul(KY, KY), h)
    p2 = conv(k, mul(f, f))
    p3 = conv(mul(k, f), f)
    constant = sum(p2.values())
    M = sum(corr.values())+constant
    check(0 < M < 1)
    neg = add(corr, p3, wminus)
    pos = add(wplus, scale(I(1)/2, p2))
    # t(r) = t_const + P(r) - N(r); d(r) >= t(r).
    t = add({Q(0): sum(corr.values())-sum(shortfall.values())+constant/2}, pos, scale(-1, neg))
    maxabs = sum(abs(c) for c in t.values())
    gmax = exp(maxabs)-1
    rn = density(mul(R, R))
    delta2 = delta*sqrt(1/p32(4*pi*v(a)))
    error = gmax*delta2*(sqrt(rn)+sqrt(nx))
    ker = R2
    log_err('direct entropy t terms and kernel terms', len(t), len(ker), 'Parseval error', T*error/n)
    J = 8

    def ing(z, k):
        e = jet_exp(z)
        e[0] -= 1
        return [-sum(k[i]*e[j-i] for i in range(j+1)) for j in range(J+1)]

    total = I(0)
    for a0, b0 in zip(table_jet(scale(-1, t), octaves=11), table_jet(ker, octaves=11)):
        a, left, mid, zc, zb = a0
        a1, b1, c1, kc, kb = b0
        center = ing(zc, kc)
        box = ing(zb, kb)
        total += 2*pi*sum((box if j == J else center)[j]*moment_weight(a, left, mid, j, True) for j in range(J+1))
    tail = 2*pi*gmax*sum(abs(c)*exp(-v(p)*left)*(sqrt(left)/v(p)+1/(2*sqrt(left)*v(p)**2)) for p, c in ker.items())
    z = total-tail-error
    log_err('direct entropy integral lower', z, 'tail penalty', T*tail/n)
    check(0 < z < nx)
    return -T*nx*log(1-z/nx)


def higher_gain(m, xm, epm):
    """ALT at m/2 and a two-centre comparison for P**m."""
    check(3 <= m <= 10)
    A = shift(H(m))
    B = {(w, u): z for (u, w), z in A.items()}
    lm = min(normH[m], m*lam)
    check(lm < 1)
    W = scale(1/(4*(1-lm)**2), chain(A, B))
    j0 = m//2
    Xj = X
    for _ in range(1, j0):
        Xj = mul(Xj, X)
    if m % 2 == 0:
        f = H(j0)
        upper = lower = Xj
    else:
        coeff = [I(1)]+[-I(comb(2*k, k))/((2*k-1)*4**k) for k in range(1, 6)]
        coeff.append(-I(comb(12, 6))/(11*4**6*(1-h0)))
        check(sum(c*h0**k for k, c in enumerate(coeff)) > 0)
        f = {}
        for j in range(j0):
            z = I(m)*comb(j0-1, j)*(-1)**j/2
            for k, c in enumerate(coeff):
                f = add(f, scale(z*c/(j+k+1), hp[j+k+1]))
        a, c = sorted(X)
        y = -X[c]/X[a]
        R = {a/2: sqrt(X[a])}
        for j in range(1, 31):
            R[a/2+j*(c-a)] = -sqrt(X[a])*comb(2*j, j)*y**j/((2*j-1)*4**j)
        delta = sum(R.values()) - sqrt(X[a])*sqrt(1-y)
        check(delta > 0)
        upper = mul(Xj, R)
        lower = mul(Xj, add(R, {a/2: -delta}))
    C = {}
    for p, u in f.items():
        for q, w in f.items():
            t = p*q/(p+q)
            C[t] = C.get(t, 0)+ny*u*w*p32(pi/v(p+q))

    def pairing(g, R):
        k = kernel(R)
        return integrate(mul(g, mul(k, k)))

    c0 = sum(C.values())
    check(c0 > 0)
    if m <= 6:
        sg = add({Q(0): c0-sum(W.values())}, W, scale(-1, C))
        if m % 2 == 0:
            er = I(0)
            a = min(X)
        else:
            er = delta*maximum(X)**j0
        z = signed_entropy_integral(sg, upper, er, a, xm)
    else:
        raw = xm*(c0-sum(W.values()))+pairing(W, lower)-pairing(C, upper)
        z = (1-exp(-c0))/c0*raw
    if not z > 0:
        return I(0)
    check(z < xm)
    return T*U**m*epm*z/(m*(m-1))


def pair_integral(psi):
    J = 8
    pmin = min(psi)
    cabs = sum(abs(z) for z in psi.values())
    check(pmin > 0)

    def ing(z, k):
        e = jet_exp(z)
        e[0] -= 1
        d = [sum(k[i]*e[j-i] for i in range(j+1)) for j in range(J+1)]
        return [nx**2*e[j]-d[j] for j in range(J+1)], d

    total = I(0)
    log_err('pair exponent terms', len(psi))
    for a0, b0 in zip(table_jet(psi), table_jet(KX2)):
        a, b, c, zc, zb = a0
        a1, b1, c1, kc, kb = b0
        center, box = ing(zc, kc), ing(zb, kb)
        for i, factor in enumerate((pi, pi*T)):
            total += factor*sum((box if j == J else center)[i][j]*moment_weight(a, b, c, j, bool(i)) for j in range(J+1))
    r = v(pmin)
    check(cabs*exp(-r*b) < I('.5'))
    tail = 2*cabs*pi*nx**2/r*exp(-r*b)*(1+T*(b+1/r))
    return total+tail


def fourth_psi(A, B, C):
    # Exact signed fourth trace difference (credited prior #348678 and #370239).
    fields = [A, B, C]
    group = {}
    for inds in product(range(3), repeat=4):
        if len(set(inds)) == 1 and inds[0] in [0, 1]:
            continue
        rev = inds[::-1]
        cycs = [tuple(v[(i+j) % 4] for i in range(4)) for v in (inds, rev) for j in range(4)]
        cycs += [tuple(1-i if i in [0, 1] else i for i in row) for row in cycs[:]]
        key = min(cycs)
        group[key] = group.get(key, 0)-(-1)**inds.count(2)
    s = {}
    for inds, c in sorted(group.items()):
        if c:
            s = add(s, scale(I(c)/4, chain(*(fields[i] for i in inds))))
    return s


Y = {Q('2.2487192')/2: I('1.0978495'), Q('3.6568861')/2: I('-0.5646996')}
X = {Q('2.2887572')/2: I('1'), Q('4.5828509')/2: I('-0.6337586')}
h = {Q('0.1125299'): I('0.3373678'), Q('0.6564283'): I('0.2964706')}
ny = density(Y)
nx = n-ny
check(nx > 0)
X = scale(nx/density(X), X)
KY, KX = kernel(Y), kernel(X)
KX2 = mul(KX, KX)
h0 = sum(h.values())
check(h0 < 1 and all(d > 0 and p > 0 for p, d in h.items()))
fy = maximum(Y)
check(fy < 1)
hp = [{Q(0): I(1)}]
for j in range(27):
    hp.append(mul(hp[-1], h))


def H(m):
    return add(*(scale((-1)**(j+1)*comb(m, j), hp[j]) for j in range(1, m+1)))


t1 = ny*integrate(h)


def trtail(x, j):
    check(0 < x < 1)
    return (-log(1-x)-sum(x**i/i for i in range(1, j)))/x**j


ts = [I(0), t1]
for j in range(2, 7):
    ts.append(trace(*([h]*j)))
    log_err('h trace', j, ts[j])
t2, t3, t4, t5, t6 = ts[2:]
lam = t6**(I(1)/6)
check(0 < lam < 1 and t5 > 0)
base = sum(ts[j]/j for j in range(1, 6))
ell = base+t6*trtail(lam, 6)
U = exp(ell)
L = exp(base+t6*trtail(t6/t5, 6))
r = U*maximum(X)
check(r < I('.95'))
A = shift(h)
d2, d3 = tilted(h)
d4 = chain(A, A, A, ends=True)
d5 = chain(A, A, A, A, ends=True)
low = add({Q(0): ny}, d2, d3, d4, d5)
surplus = add(d2, d3, d4, scale(1/(1-lam), d5))
high = add({Q(0): ny}, surplus)
ep, normH = {}, {}
for m in range(2, 11):
    f = H(m)
    q1, q2 = ny*integrate(f), trace(f, f)
    check(q1 > 0 and q2 > 0)
    z = q1+q2/2
    if m <= 3:
        q3 = trace(f, f, f)
        if m == 2:
            q4 = trace(f, f, f, f)
            lam2 = q4**(I(1)/4)
            check(0 < lam2 < 1)
    else:
        q3 = q2**2/q1
    check(q3 > 0)
    if m == 2:
        z += q3/3+q4*trtail(q4/q3, 4)
        normH[m] = lam2
    else:
        z += q3*trtail(q3/q2, 3)
        normH[m] = q3**(I(1)/3) if m <= 3 else sqrt(q2)
    ep[m] = exp(-z)
    log_err('H moment', m, 'norm', normH[m], 'P bound', ep[m])
# H_m increases in m: retain q2,q3 from m=10, but evaluate new q1 exactly.
q1_10 = q1
ep10 = ep[10]
for m in range(11, 28):
    q1 = ny*integrate(H(m))
    ep[m] = ep10*exp(q1_10-q1)
log_err('inverse normalization', U, 'lower', L)

entropy_correction = entropy_gain(nx, ny, X, h, hp, lam)
log_err('entropy saving per particle', entropy_correction/n)
V = ideal(Y)+ideal(X)-entropy_correction
my, mx = moments(Y, 27), moments(X, 105)
V += T*(sum(my[m]/(m*(m-1)) for m in range(2, 28))+my[2]*fy**26/27)
V += T*(sum(mx[m]*U**m*ep[min(m, 27)]/(m*(m-1)) for m in range(3, 106))
        + mx[105]*U**105*ep[27]/105)
for m in range(3, 7):
    extra = higher_gain(m, mx[m], ep[m])
    log_err('entropy saving m =', m, 'per particle', extra/n)
    V -= extra
V += T*integrate(KX2)/2
ent = ell-integrate(mul(h, low))
ent += sum(integrate(mul(hp[j], low))/(j*(j-1)) for j in range(2, 27))+integrate(mul(hp[27], low))/26
V += T*nx*ent
V += nx*(integrate(mul(add(hp[0], scale(-1, h)), surplus), -1)-ny*integrate(h, -1))

dh = {p: -2*v(p)*a for p, a in h.items()}
dh2 = mul(dh, dh)
F1 = sum(integrate(mul(mul(dh2, hp[j]), high), 2) for j in range(26))
F1 += integrate(mul(mul(dh2, hp[26]), high), 2)/(1-h0)
F2 = trace(dh, dh, gradient=True)+2*trace(dh, dh, h, gradient=True)
for i, j in [(0, 2), (1, 1), (0, 3), (1, 2), (1, 3), (2, 2)]:
    val = trace(*([dh]+[h]*j+[dh]+[h]*i), gradient=j+1)
    check(val > 0)
    F2 += val*(2 if i != j else 1)
V += nx*(2*F1-F2)/8
e2, e3 = tilted(H(2))
A2 = shift(H(2))
e4 = chain(A2, A2, A2, ends=True)
upper2 = add({Q(0): ny}, e2, e3, scale(1/(1-lam2), e4))
kappa = (sum(mx[m]*U**m for m in range(2, 106))+mx[2]*U**2*r**104/(1-r))/4
V += kappa*ep[2]*integrate(mul(dh2, upper2), 2)/2

gain, mid5, spread5 = saving(L, lam)
log_err('kinetic saving per particle (Palm)', gain/n)
V -= gain
hole_gain = local_hole_saving(X, L, U, h, mid5, spread5, ny, n, r, kappa)
log_err('local-hole kinetic saving per particle', hole_gain/n)
V -= hole_gain

B = {(w, u): z for (u, w), z in A.items()}
C = {(u, w): a*b for u, a in h.items() for w, b in h.items()}
ov = {}
for (u, w), z in C.items():
    p = u*w/(u+w)
    ov[p] = ov.get(p, 0)+ny*z*p32(pi/v(u+w))
t = I('0.04')
u = 6*t**2
w = 8*t**3
psi = add(ov, scale(w-1, chain(A, B)), scale(2-w, chain(A, C)), scale(-I(1)/2, chain(C, C)),
          scale(-2-2*u, chain(A, A, B)), scale(2+u, chain(A, A, C)),
          scale(2+2*u, chain(A, B, C)), scale(-2-u, chain(A, C, C)), scale(I(1)/3, chain(C, C, C)),
          fourth_psi(A, B, C), scale(lam/(1-lam), chain(A, A, A, C)))
V += pair_integral(psi)
log_err('bound per particle', V/n)

z = I('0.978')
series = sum((-1)**(j+1)*z**j/(j**2*sqrt(j)) for j in range(1, 202))
lo = T*log(z) - 2*T/n*p32(T/(2*pi))*series - I('0.45')
check(lo > I('-0.980662'))
claim = '-0.6959071'
check(V/n < I(claim))
print(json.dumps({"interval": ["-0.980662", claim]}))
