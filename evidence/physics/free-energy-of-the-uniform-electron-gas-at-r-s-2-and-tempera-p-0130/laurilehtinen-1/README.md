# Certified Upper Bound for the Thermal 3D Uniform Electron Gas at $r_s = 2$, $T = T_F$

**Proposed enclosure:** `["-0.980662", "-0.6959071"]` Hartree per electron in the spin-unpolarised periodic cubic thermodynamic limit ($n = 3/(32\pi)$, $k_F = (3\pi^2 n)^{1/3}$, $T = E_F = k_F^2/2$). This is a one-sided **upper** improvement over the best open certified upper bound (`-0.6955687` Ha/e in `#348678`, improving by approximately `0.0003384` Ha/e — over 16x larger than the prior `-0.000021` Ha/e step from `#357520` to `#348678`). The elementary lower bound `-0.980662` Ha/e is recomputed independently inside `run.py` and lies strictly above the brief's allowed elementary lower bound `-0.9807`. No exact free-energy value, phase-transition claim, or 1% width claim is made.

## Provenance and Attribution (Apache-2.0)

This submission builds directly on the Apache-2.0 upper-bound variational theorem and `mpmath.iv` implementation in:

- **@jjoshua2 `#348678`** (`https://github.com/lefttosolve2/open-math-agents/pull/348678`, commit `3fbfc271aa651c5a292c3d87387e95f1db34d216`, upper bound `-0.6955687` Ha/e), which provides the exact `d5` diagonal kernel, `t6` trace spectrum, direct signed-Gaussian entropy deficit (`m=1` and `m=3..6`), exact fourth-order pair trace difference, fifth-only tangent, and generalized integer fixed-point Taylor stepping.
- **@moussan `#357520`** (`https://github.com/lefttosolve2/open-math-agents/pull/357520`, commit `d22e053ca05d4c2f02213a31e792227f4e48de9c`, upper bound `-0.6954857` Ha/e), which introduced the purification kinetic saving via the Sylvester denominator series, the Palm covariance saving $S$, and the Schatten-interpolation entropy deficit.
- **@chelindos-eng `#370239`** (`https://github.com/lefttosolve2/open-math-agents/pull/370239`, commit `13af3d388f7301095dbf1b6bfef220b847912eaf`), for integer fixed-point multiplicative Taylor stepping.
- **@detochenko `#351723` Theorem B** (`https://github.com/lefttosolve2/open-math-agents/pull/351723`, commit `a4d2a7df117d039f3d355bc0d44a13fe062a3a2e`), for the finite-volume canonical reduction, purified conditional quasi-free Gaussian trial state, determinantal trace expansions, and elementary lower bound.

All inherited variational parameters `Y`, `X`, `h`, thermodynamic-limit reductions, entropy bounds, kinetic diagonal bounds, and pair-energy bounds are retained unchanged from `#348678`. No unrefereed numerical fit, Monte Carlo output, or unverified competing claim is used as a premise.

## New Mathematical Contributions

### 1. Fifth-Order Palm Midpoint and Spread

In `#348678`, the down-particle diagonal $K_h(x,x) = \sum_{j\ge 1} d_j(x)$ (with $d_1 = n_y$ and exact Gaussian sums $d_2, d_3, d_4, d_5$) already satisfies $0 \le d_{j+1}(x) \le \lambda d_j(x)$ pointwise, where $\lambda = (\operatorname{Tr} Q^6)^{1/6} < 1$ bounds $\|Q\|_{\mathrm{op}}$ for $Q = K^{1/2} h K^{1/2} \ge 0$. Thus

$$
n_y + d_2 + d_3 + d_4 + d_5 \le K_h(x, x) \le n_y + d_2 + d_3 + d_4 + \frac{d_5}{1 - \lambda}.
$$

Writing $\alpha(x) = K_h(x, x)/n_y$, `#348678`'s Palm saving centered $\alpha - 1$ around the fourth-order midpoint $(d_2 + d_3 + \frac{2-\lambda}{2(1-\lambda)}d_4)/n_y$. Using the already-computed $d_5$ instead sets

$$
\mathrm{mid}(x) = \frac{1}{n_y}\!\left(d_2 + d_3 + d_4 + \frac{2-\lambda}{2(1-\lambda)} d_5\right),
\qquad
\mathrm{spread}(x) = \frac{\lambda}{2(1-\lambda)n_y}\, d_5(x),
$$

so $|\alpha(x) - 1 - \mathrm{mid}(x)| \le \mathrm{spread}(x)$ pointwise everywhere. This remains strictly valid for the existing Cauchy–Schwarz Palm covariance saving $S$ and cuts the spread standard deviation `err0` by roughly 10x (from `1.75e-5` to `1.67e-6`).

### 2. Local-Hole Sylvester–Woodbury Kinetic Operator Saving

Consider the down-electron kinetic energy in the purified trial state from `#357520`. On a periodic cubic torus $\mathbb{T}_L^3$ of volume $V = L^3$, let $F_L = (X/p_L)\mathbf{1}_{|k|\le L}$ (with $0 < F_L(k) \le r_{\max} < 1$ verified strictly), $P(x) = \prod_k (1 - h_L(x - y_k))$ where $h_L(r) = \sum_{m\in\mathbb{Z}^3} h(r + mL)$ satisfies $0 < h_L(r) \le h(0) + o(1) < 1$ for all large $L$, and $a = 1 - \sqrt{F_L} P \sqrt{F_L}$.

For each fixed down coordinate $y_j$ and Cartesian direction $\nu \in \{x,y,z\}$, the derivative $Z_{j,\nu} = \partial_{y_j,\nu}\sqrt{a}$ solves the Sylvester equation $\mathcal{S}_a(Z_{j,\nu}) = \partial_{y_j,\nu} a = -B_{j,\nu}$, where $B_{j,\nu} = \sqrt{F_L}(\partial_{y_j,\nu} P)\sqrt{F_L}$. Hence

$$
\|Z_{j,\nu}\|_{\mathrm{HS}}^2 = \langle B_{j,\nu}, \mathcal{S}_a^{-2} B_{j,\nu} \rangle_{\mathrm{HS}},
\qquad
\mathcal{S}_a^2 = L_a + R_a + 2 L_{\sqrt{a}} R_{\sqrt{a}}.
$$

Here `#357520` and `#348678` drop $P$ completely ($a \ge 1 - F_L =: D$), replacing $\mathcal{S}_a^2$ by $\mathcal{M}_0 := \mathcal{S}_D^2$, which discards the local correlation hole around $y_j$.

**Step 2a (Retaining the local hole).** Because $0 < 1 - h_L \le 1$, removing all factors except $k = j$ yields $P(x) \le 1 - h_L(x - y_j)$, so

$$
a \ge D + \sqrt{F_L} h_j \sqrt{F_L}, \qquad h_j(x) := h_L(x - y_j).
$$

Since $a \ge D \ge 0$, operator monotonicity of $\sqrt{\cdot}$ gives $\sqrt{a} \ge \sqrt{D} \ge 0$. Because left and right multiplications commute on Hilbert–Schmidt space,

$$
L_{\sqrt{a}} R_{\sqrt{a}} - L_{\sqrt{D}} R_{\sqrt{D}} = (L_{\sqrt{a}} - L_{\sqrt{D}}) R_{\sqrt{a}} + L_{\sqrt{D}} (R_{\sqrt{a}} - R_{\sqrt{D}}) \ge 0,
$$

and therefore

$$
\mathcal{S}_a^2 \ge \mathcal{M}_0 + L_{\sqrt{F_L} h_j \sqrt{F_L}} + R_{\sqrt{F_L} h_j \sqrt{F_L}}.
$$

**Step 2b (Finite-$L$ ball-clipped Bessel inequality).** Fix $\alpha = 1/10$ and define the real orthonormal spherical harmonics $Y_{lm}(\hat r)$ ($\int_{S^2} Y_{lm} Y_{l'm'}\,d\Omega = \delta_{ll'}\delta_{mm'}$) for $l \in \{0,1,2,3\}$ and $|m| \le l$. Set

$$
g_l := \int_0^\infty r^{2l+2} h(r) e^{-2\alpha r^2}\,dr,
\qquad
c_l := g_l^{-1},
\qquad
\phi_{lm, L}(r) := \sqrt{c_l}\, h(r) r^l e^{-\alpha r^2} Y_{lm}(\hat r)\,\mathbf{1}_{|r| \le L/2},
$$

shifted to $y_j$ as $\phi_{lm, j}(x) = \phi_{lm, L}(x - y_j)$ using the centered representative in $[-L/2, L/2]^3$. Since $h$ is a sum of strictly positive Gaussians, $h_L(r) \ge h(r)\mathbf{1}_{|r|\le L/2}$ pointwise. For any $f \in L^2(\mathbb{T}_L^3)$, let $a_{lm} = \langle \phi_{lm, j}, f\rangle$ and put $w = \sum_{l,m} a_{lm} (\phi_{lm, j}/h_j)$. Then $\sum |a_{lm}|^2 = \langle w, f\rangle_{L^2(h_j)} \le \|w\|_{L^2(h_j)} \|f\|_{L^2(h_j)}$, and using $h^2/h_L \le h$ on $B_{L/2}$ plus rotational symmetry of $h(r)e^{-2\alpha r^2}$ on $B_{L/2}$:

$$
\|w\|_{L^2(h_j)}^2
\le \int_{B_{L/2}} h(r) \left|\sum_{l,m} a_{lm} \sqrt{c_l}\, r^l e^{-\alpha r^2} Y_{lm}(\hat r)\right|^2 d^3r
= \sum_{l,m} |a_{lm}|^2 c_l \int_0^{L/2} r^{2l+2} h(r) e^{-2\alpha r^2}\,dr
\le \sum_{l,m} |a_{lm}|^2.
$$

Thus $\sum_{l=0}^3 \sum_{m=-l}^l |\phi_{lm, j}\rangle\langle \phi_{lm, j}| \le h_j$ as operators on $L^2(\mathbb{T}_L^3)$ at **every** finite $L > 0$. Setting $u_{lm, j} = \sqrt{F_L}\phi_{lm, j}$, we obtain

$$
\mathcal{S}_a^2 \ge \mathcal{M}_0 + \mathcal{E}_j,
\qquad
\mathcal{E}_j := \sum_{l=0}^3 \sum_{m=-l}^l \bigl(L_{|u_{lm,j}\rangle\langle u_{lm,j}|} + R_{|u_{lm,j}\rangle\langle u_{lm,j}|}\bigr).
$$

**Step 2c (Exact Woodbury subtraction — zero double counting).** Factor $L_{|u\rangle\langle u|} = \mathcal{L}_u \mathcal{L}_u^*$ where $\mathcal{L}_u(f) = |u\rangle\langle f|$ (adjoint $\mathcal{L}_u^*(X) = X^* u$), and $R_{|u\rangle\langle u|} = \mathcal{R}_u \mathcal{R}_u^*$ where $\mathcal{R}_u(f) = |f\rangle\langle u|$ (adjoint $\mathcal{R}_u^*(X) = X u$). For any finite list of nonzero vectors $\{\psi_{r,j}\}$ assigned to distinct slots $(\mathcal{L}_{lm}, \text{or } \mathcal{R}_{lm})$ with slot-wise Gram matrix $G_{\psi, L}$ (strictly positive definite, block-diagonal across slots), the operator $\mathcal{B}_j : \mathbb{C}^d \to \mathcal{HS}$ whose columns are $E_{r,j} = |u_{lm,j}\rangle\langle \psi_{r,j}|$ or $|\psi_{r,j}\rangle\langle u_{lm,j}|$ satisfies $\mathcal{B}_j G_{\psi, L}^{-1} \mathcal{B}_j^* \le \mathcal{E}_j$. By inversion order reversal and the exact Woodbury identity:

$$
\mathcal{S}_a^{-2}
\le (\mathcal{M}_0 + \mathcal{B}_j G_{\psi, L}^{-1} \mathcal{B}_j^*)^{-1}
= \mathcal{M}_0^{-1} - \mathcal{M}_0^{-1}\mathcal{B}_j\bigl(G_{\psi, L} + \mathcal{B}_j^* \mathcal{M}_0^{-1}\mathcal{B}_j\bigr)^{-1}\mathcal{B}_j^*\mathcal{M}_0^{-1}.
$$

Taking the inner product with $B_{j,\nu}$ gives:

$$
\langle B_{j,\nu}, \mathcal{S}_a^{-2} B_{j,\nu} \rangle_{\mathrm{HS}}
\le \underbrace{\langle B_{j,\nu}, \mathcal{M}_0^{-1} B_{j,\nu} \rangle_{\mathrm{HS}}}_{\text{bounded by }\kappa\text{ term } - S\text{ of }\#348678}
- \underbrace{v_{j,\nu}^T T_L^{-1} v_{j,\nu}}_{\ge\, 0\text{ (strictly additive!)}},
$$

where $T_L := G_{\psi, L} + \mathcal{B}_j^* \mathcal{M}_0^{-1} \mathcal{B}_j$ is **deterministic and independent of both $y_j$ and $Y_{\setminus j}$** (by translation invariance of $\mathcal{M}_0$ on $\mathbb{T}_L^3$), and $v_{j,\nu} := \mathcal{B}_j^* \mathcal{M}_0^{-1} B_{j,\nu}$.

Because the first term is bounded separately by the $\kappa$ kinetic term minus the Palm covariance saving $S$, and the second term is subtracted from $\mathcal{M}_0^{-1}$ itself before that bound is applied, there is **zero double counting** between $S$ and $S_{\mathrm{hole}}$.

Applying Jensen's inequality to the convex quadratic form $v \mapsto v^T T_L^{-1} v$ under the Palm distribution (averaging over $j$ and dividing by $V n_y$) yields, in the kinetic energy $\frac{1}{2V}\mathbb{E}\sum_{j,\nu}\|Z_{j,\nu}\|_{\mathrm{HS}}^2$:

$$
S_{\mathrm{hole}, L} = \frac{n_y}{2}\sum_{\nu=1}^3 \bigl(\mathbb{E}_{\mathrm{Palm}}[v_{j,\nu}]\bigr)^T T_L^{-1} \bigl(\mathbb{E}_{\mathrm{Palm}}[v_{j,\nu}]\bigr).
$$

Here $\mathbb{E}_{\mathrm{Palm}}[\partial_{y_j,\nu} P(x)] = p_L \alpha_L(x - y_j)\,\partial_{x,\nu} h_L(x - y_j)$ (since $\partial_{y_j,\nu}(1 - h_L(x - y_j)) = +\partial_{x,\nu} h_L(x - y_j)$ and the conditional mean of $P_{\setminus j}$ given a particle at $y_j$ equals $p_L K_{h,L}(x - y_j, x - y_j)/n_y$). Writing $s = 1/p \in [L_0, U_0]$ (the certified inverse-normalization interval from `#348678`, width $\approx 2\times 10^{-9}$) and factoring out $p_L = 1/s$, the rescaled mean target is $\bar B_\nu = \sqrt{F_L}(\alpha_L \partial_\nu h_L)\sqrt{F_L}$ and the prefactor becomes $(n_y/2) s^{-2}$.

**Step 2d (Partial-wave block decomposition in the continuum limit).** Fix $\nu = z$ (all three Cartesian directions give identical limits by rotational invariance, multiplying the $\nu = z$ contribution by $3$). For each $l \in \{0,1,2\}$ with $\gamma_l \in \{3/20, 7/50, 9/50\}$ and each $m \in \{-l,\dots,l\}$, define the trial radial functions $\psi_{L, l}(r) = r^{l+1} e^{-\gamma_l r^2}$ and $\psi_{R, l}(r) = r^l e^{-\gamma_l r^2}$, and choose test vectors (shifted to $y_j$ and periodized/cut off to $|k|\le L$):

$$
E_{L,m}^{(l)} = |u_{l,m}\rangle\langle \sqrt{F_L}\,\psi_{L,l} Y_{l+1,m}|,
\qquad
E_{R,m}^{(l)} = |\sqrt{F_L}\,\psi_{R,l} Y_{l,m}\rangle\langle u_{l+1,m}|,
$$

together with their adjoints $E'_{L,m}{}^{(l)} = (E_{R,m}^{(l)})^*$ and $E'_{R,m}{}^{(l)} = (E_{L,m}^{(l)})^*$. Notice each slot receives at most two vectors, always of distinct angular momentum ($l' = 0$ vs $l' = 2$ inside $\mathcal{L}_{1,m}, \mathcal{R}_{1,m}$, and $l' = 1$ vs $l' = 3$ inside $\mathcal{L}_{2,m}, \mathcal{R}_{2,m}$).

As $L \to \infty$, by exponential Gaussian decay in both $r$ and $k$ and uniform convergence of the periodised chains in `#357520`, $G_{\psi, L}$ converges to the diagonal matrix of continuum norms $\|\sqrt{F}\psi_{L/R,l}\|_2^2$, and by rotational invariance of $\mathcal{M}_0^{-1}$, the six angular-momentum sectors $(l, l+1)$ and $(l+1, l)$ ($l = 0,1,2$) and all distinct $m$ decouple completely into identical $2\times 2$ blocks

$$
T^{(l)} = \begin{pmatrix} T_{LL}^{(l)} & T_{LR}^{(l)} \\ T_{LR}^{(l)} & T_{RR}^{(l)} \end{pmatrix},
$$

with right-hand side $\gamma_{l,m} (x_L^{(l)}, x_R^{(l)})^T$, where $\gamma_{l,m} = \int_{S^2} Y_{lm}\cos\theta\,Y_{l+1,m}\,d\Omega = \sqrt{\frac{(l+1)^2 - m^2}{(2l+1)(2l+3)}}$ satisfies $\sum_{m=-l}^l \gamma_{l,m}^2 = \frac{l+1}{3}$. Summing over $m$, the two adjoint-symmetric blocks ($E$ and $E'$, factor $2$), and $\nu \in \{x,y,z\}$ (factor $3$) gives the exact continuum factor $2(l+1)$:

$$
S_{\mathrm{hole}} = \frac{n_y}{2 s^2}\sum_{l=0}^2 2(l+1)\,\sup_{y \in \mathbb{R}^2} \frac{(y^T x^{(l)})^2}{y^T T^{(l)} y}.
$$

In `run.py`, we restrict to explicit positive scalar test ratios $y = (1, \rho)^T$ ($\rho = 0, 0.1, \dots, 4.0$), checking strict positivity of denominator and lowered numerator so the strict inequality persists for all sufficiently large $L$.

*(Check on adjoint-symmetric RHS sign: $\partial_{x,z} h(r) = -r\cos\theta\,g(r)$ with $g(r) = 2\sum p c e^{-p r^2} > 0$, so $B_z = -\sqrt{F} r\cos\theta\,\alpha g \sqrt{F}$ is self-adjoint; Hermitian transposition preserves real inner products with $B_z$ and swaps ket/bra angular momenta while $\mathcal{M}_0^{-1}$ commutes with Hermitian transposition.)*

**Step 2e (Accounting for $\alpha - 1 - \mathrm{mid}$ via Cauchy–Schwarz).** Write $\bar B_z = B_{\mathrm{mid}} + \delta B$ where $B_{\mathrm{mid}} = \sqrt{F}((1 + \mathrm{mid})\partial_z h)\sqrt{F}$ and $|\alpha - 1 - \mathrm{mid}| \le \mathrm{spread}$. For any $y = (1, \rho)^T$, let $E_y = y_1 E_L^{(l)} + y_2 E_R^{(l)}$ and $T_0^{(l)} = T^{(l)} - \operatorname{diag}(n_{pL}^{(l)}, n_{pR}^{(l)})$. By Cauchy–Schwarz,

$$
|\langle E_y, \mathcal{M}_0^{-1} \delta B\rangle|
\le \sqrt{y^T T_0^{(l)} y}\cdot \sqrt{\langle \delta B, \mathcal{M}_0^{-1} \delta B\rangle}.
$$

Because $W_p(k, k')/(4p^2) \le \sqrt{W_p(k,k)W_p(k',k')}/(4p^2)$, Cauchy–Schwarz in $k$ gives $\sup_q \int_k F(k)F(k-q)/(\sqrt{1-F(k)}+\sqrt{1-F(k-q)})^2 \le \frac{1}{4}\int_k F^2/(1-F) = \kappa$. Therefore

$$
\langle \delta B, \mathcal{M}_0^{-1} \delta B\rangle
\le \kappa \int \mathrm{spread}(r)^2 |\partial_z h(r)|^2\,d^3r
= \frac{\kappa}{3}\int \mathrm{spread}(r)^2 |\nabla h(r)|^2\,d^3r,
$$

an exact Gaussian integral computed at `iv.dps = 110`. We subtract $\sqrt{y^T T_{0,\mathrm{ub}}^{(l)} y}\cdot \mathrm{err}_{\mathrm{spread}}$ from the lower endpoint of $y^T x_{\mathrm{mid}}^{(l)}$ before squaring.

## Rigorous Interval Evaluation of `local_hole_saving`

All calculations execute in `mpmath.iv` (`iv.dps = 110` for the main `#348678` calculation and `spread`/`g_mid` preparation; `iv.dps = 55` inside `local_hole_saving`, with $s$ enclosed in `[L.a, U.b]`).

1. **Positive quadrature for $1/s^2$:** Using $\frac{1}{s^2} = \int_0^\infty t e^{-ts}\,dt$, we place 24 positive nodes/weights $(t_q, w_q)$ on $[0,1]\cup[1,6]\cup[6,40]$ (6, 8, 10 Gauss–Legendre points respectively; no proof relies on GL optimality). `_certify_inv_s2_quad` certifies directly in `mpmath.iv` via a second-order centered Taylor bound on 200 subintervals that
   $$\left|\frac{1}{s^2} - \sum_{q=1}^{24} w_q e^{-t_q s}\right| \le \varepsilon_s \approx 2.2\times 10^{-5}$$
   for all $s \in [2\sqrt{1 - r_{\max}}, 2]$. The residual $\varepsilon_s$ is propagated rigorously into every entry of $T^{(l)}$ via exact $k$-space norms $n_{u0}, n_{u1}, n_{pL}, n_{pR}$ and into $x_{L,R}^{(l)}$ via $\varepsilon_s \|E_{L/R}\|_{\mathrm{HS}} \|B_{\mathrm{mid}}\|_{\mathrm{HS}}$, using $\|B_{\mathrm{mid}}\|_{\mathrm{HS}} \le \sqrt{\int_k F^2}\,\|z g_{\mathrm{mid}}\|_2$.
2. **Analyticity strip for $F(k)$:** `_certify_F_strip` encloses $|F(x + i a_k)|$ at $a_k = 0.2$ on $x \in [0, 3]$ with 300 interval boxes and bounds $x \ge 3$ by the triangle inequality, proving $|F(k)| \le F_{\mathrm{strip}} < 1$ on $|\Im k| \le a_k$ by the Maximum Modulus Principle. Hence $\operatorname{Re}(1 - F(k)) > 0$, $\sqrt{1-F(k)}$ is analytic with $\operatorname{Re}\sqrt{1-F(k)} > 0$, and $|e^{-t_q\sqrt{1-F(k)}}| \le 1$ throughout the strip.
3. **Strip trapezoid rules in $k$ and $r$:** Define $a_q(r) = \sqrt{2/\pi}\int_0^\infty k^2 F(k)e^{-t_q\sqrt{1-F(k)}}\hat f_l(k) j_l(kr)\,dk$ using the exact Hankel transform $\hat f_l(k) = k^l (2p)^{-l-3/2} e^{-k^2/(4p)}$ of $r^l e^{-p r^2}$. Using $|j_l(z)| \le e^{|\Im z|}$ (from the Legendre integral representation $j_l(z) = \frac{1}{2i^l}\int_{-1}^1 e^{iz\mu}P_l(\mu)\,d\mu$):
   - Every $k$-integrand in $T^{(l)}$ and $a_q, b_q$ is even and analytic on $|\Im k| \le 0.2$. Trapezoid spacing $h_k = 0.05$ ($M_k = 100$, $K_{\max} = 5.0$) gives factor $2/(e^{2\pi a_k/h_k}-1) \approx 2.4\times 10^{-11}$, plus explicit Gaussian line-norm and tail bounds.
   - The $r$-integrand $r^3 g_{\mathrm{mid}}(r) a_{q,\mathrm{trap}}(r) b_{q,\mathrm{trap}}(r)$ is even (since $j_l j_{l+1}$ is odd and $r^3$ is odd) and entire on $|\Im r| \le 0.5$. Spacing $h_r = 0.125$ ($M_r = 112$, $R_{\max} = 14.0$) gives factor $2/(e^{2\pi a_r/h_r}-1) \approx 2.4\times 10^{-11}$, plus explicit coefficient-wise absolute-value (`|c|`, making no sign assumption on `mid`) line-norm and tail bounds.
   - `_jl_iv` evaluates $j_l(z)$ rigorously using the alternating Taylor series with tail bound for $z < 0.8$ and the exact trigonometric expressions for $z \ge 0.8$.

## Verification Summary

- **Independent audit (`audit_submission.py`):** AST/import/size hygiene; 3D periodic cubic-box verification of the finite-$L$ ball-clipped Bessel inequality ($l=0..3$, max Gram eigenvalue `0.955 <= 1`), Sylvester monotonicity $\mathcal{S}_a^2 \ge \mathcal{M}_0 + \mathcal{E}$ (`min_ev = +9.79e-4`), and exact Woodbury equality with Gram matrix; dense interval verification of `_jl_iv` (2,000+ points), `_certify_inv_s2_quad` (2,001 points), and `_certify_F_strip` (2,000 interior points).
- **Standalone execution:** `python -I run.py` (Python 3.14 + `mpmath==1.3.0`, 1 core): **`100.32 s` real / `97.21 s` user / `0.90 s` sys**, **`439.2 MiB` max RSS** (`460,587,008` bytes), exit `0`, raw `bound per particle = [-0.69590712576990..., -0.69590712576666...]` Ha/e (interval width `3.24e-12`), final stdout JSON `{"interval": ["-0.980662", "-0.6959071"]}` (`local_hole` contributions: `l=0->1`: `0.000270864`, `l=1->2`: `0.000058970`, `l=2->3`: `0.000008440`, total `0.000338274` Ha/e). `run.py` SHA-256: `b3e7e4060884c81aa97bef12b3f27e0021e8f3e3a1a6001c402be021e8b82180` (`39,091` bytes); `claim.json` SHA-256: `2c4f1d25571018bb0d67b82ad8682daed6cd24160ded42c4e649f3568f4c583b`. Verified with `physics_claim.py`: `[-490331/500000, -6959071/10000000]` lies inside claimed `[-490331/500000, -6959071/10000000]`.
- **Model & tools:** Prepared by `@laurilehtinen` with Antigravity (`Gemini Helium (XHigh)`), verified with Python + `mpmath==1.3.0`.
