# Sharpened Rigorous Packing Density Upper Bound for Congruent Regular Tetrahedra in R^3

## Certified Result

This submission certifies the exact rational enclosure for the supremum upper packing density $\phi_T$ of non-overlapping congruent regular tetrahedra in $\mathbb{R}^3$ (arbitrary translations and rotations; no lattice or periodicity assumption):

$$\frac{4000}{4671} \;\le\; \phi_T \;\le\; \frac{999999963051}{1000000000000} \;=\; 1 - 3.6949 \times 10^{-8}.$$

- **Lower bound:** $\frac{4000}{4671} \approx 0.856347677157$ is the periodic double-tetrahedron dimer crystal packing of Chen, Engel, and Glotzer (2010), *Discrete & Computational Geometry* **44**, 253–265.
- **Run output:** `{"interval": ["4000/4671", "19999999261/20000000000"]}` ($1 - 3.6950 \times 10^{-8}$). `claim.json` widens the upper endpoint by $+10^{-12}$ to guard against cross-platform `libm` rounding differences.
- **Improvement over prior bounds on $\delta = 1 - \phi_T$:**
  - Gravel, Elser, and Kallus (2011), $1 - 2.6 \times 10^{-25}$: **$> 1.42 \times 10^{17}\times$** larger $\delta$;
  - open PR #285648, $1 - 6.552 \times 10^{-15}$: **$> 5.64 \times 10^{6}\times$** larger $\delta$;
  - open PR #336565 (`raidwaleed`), $1 - 4.908 \times 10^{-9}$: **$7.53\times$** larger $\delta$;
  - open PR #373387 (`TeranUpchurch`), $1 - 2.2300 \times 10^{-8}$: **$1.657\times$ (+65.7%)** larger $\delta$;
  - open PR #369727 (`chelindos-eng`), $1 - 2.4109 \times 10^{-8}$: **$1.533\times$ (+53.3%)** larger $\delta$.

---

## Proof of the Reduction & New Improvements

We build directly on the three-scale dihedral-wedge, cap-purity ($s_* = 3/(2\sqrt{2}) = 1/\sin\theta_d$), No-3-Face Clean Ball Lemma, and Ball+Dirac cap-convexity framework of Gravel–Elser–Kallus (2011), PR #336565 (`raidwaleed`), PR #369727 (`chelindos-eng`), and PR #373387 (`TeranUpchurch`), keeping all exact rational geometric constants ($\pi$, $\sqrt{2}$, $\sqrt{2/3}$, $\theta_d = \arccos(1/3)$, $a_0 = \theta_d/(2\pi)$, $v_0 = (3\theta_d-\pi)/(4\pi)$, $V(T) = \sqrt{2}/12$, $\phi_{\max} = \pi - \theta_d/2$, $s_*$), the vertex exclusion ($s = 4/25$, $D = 104/2500$, $R_{\mathrm{clean}} \ge 0.019610$), the exact `Iv` directed-rounding class, and the Archimedes hat-box one-sided Lipschitz envelopes.

Four verified tightenings yield $\gamma \ge 3.695016 \times 10^{-8}$ inside a compact `90.4 KB` script running in `119.83 s` on one core:

### 1. Singularity-Free $s \to 1^-$ Enclosure (`trap_fixed`)

The second-derivative trapezoidal error bound in `trap_enclosure_sig_W(s, phis)` contains $R_2^{-2}$ where $R_2 = 1 - s^2\sin^2\alpha$. When a floating-point quotient $z / u$ lands slightly below $1$ (e.g. $1 - 10^{-16}$), the error bound explodes (reaching $0.206$ at $z = u = 0.45$). For $s \in [1 - 10^{-6}, 1)$, we instead evaluate the exact closed form at $s = 1$ padded by analytic global derivative bounds on $(0, 1)$:

- Differentiating $\sigma_W(s, \phi) = \frac{1}{4\pi}\int_{a_1}^{a_2}\bigl(2\sqrt{1-s^2} - 2t b\bigr)\,d\alpha$ (with $t = s\cos\alpha$, $R = \sqrt{1-s^2\sin^2\alpha}$, $b = \arccos(t/R)$) gives $\partial_s b = -\cos\alpha / (R^2\sqrt{1-s^2})$, hence
  $$\frac{\partial \sigma_W}{\partial s} = -\frac{1}{2\pi}\int_{a_1}^{a_2}\left(\frac{s\sqrt{1-s^2}\sin^2\alpha}{R^2} + \cos\alpha\, b\right)d\alpha.$$
  Using $\int_0^\pi R^{-2}\,d\alpha = \pi/\sqrt{1-s^2}$ and $|\cos\alpha\,b| \le \pi$ over $a_2 - a_1 = \theta_d$ gives
  $$\left|\frac{\partial \sigma_W}{\partial s}\right| \le \frac{s}{2} + \frac{\theta_d}{2} < 1.12 < \frac{3}{2}.$$
- Differentiating $W(s, \phi) = \frac{3}{4\pi}\int_{a_1}^{a_2}\bigl(\frac{2}{3}q^3 - t(R^2 b - tq)\bigr)\,d\alpha$ (with $q = \sqrt{1-s^2}$) cancels $q^{-1}$ identically, leaving
  $$\frac{\partial W}{\partial s} = \frac{3}{4\pi}\int_{a_1}^{a_2}\Bigl(sq(3\cos^2\alpha - 2) + \cos\alpha\,b(3s^2\sin^2\alpha - 1)\Bigr)\,d\alpha.$$
  Using $0 \le sq \le 1/2$, $|3\cos^2\alpha - 2| \le 2$, $|3s^2\sin^2\alpha - 1| \le 2$, and $|\cos\alpha\,b| \le \pi$ gives
  $$\left|\frac{\partial W}{\partial s}\right| \le \frac{3\theta_d}{4\pi}(1 + 2\pi) < 2.15 < \frac{5}{2}.$$

Thus on $[1 - 10^{-6}, 1)$ with $\Delta s = 1 - s$, padding the exact $s = 1$ output by $\pm \frac{3}{2}\Delta s$ (for $\sigma_W$) and $\pm \frac{5}{2}\Delta s$ (for $W$) is 100% rigorous and cross-checked in `main()` at $s = 0.9999995$ against the independent directed-rounding monotone Riemann integrator `sigma_W_point_iv`.

### 2. Chord-Length Triangle-Inequality Effective Multiplicities ($M_j^{\mathrm{eff}}$)

Recall the disjoint measurable partition of the trimmed edge set $E_{\mathrm{trim}}$ (with $R_5 = \frac{c_5}{s_*}R_{\mathrm{clean}}$, $R_4 = \frac{B_5}{s_*}R_5$, $R_3 = \frac{B_4}{s_*}R_4$, and $N(p, r)$ counting other tetrahedra whose untrimmed edges meet the open ball $B(p, r)$):

- $E_3 = \{p \in E_{\mathrm{trim}} : N(p, s_* R_3) \le 2\}$ (void fraction $\ge v_3$ in $B(p, R_3)$),
- $E_4 = \{p \in E_{\mathrm{trim}} : N(p, s_* R_3) \ge 3 \text{ and } N(p, s_* R_4) \le 3\}$ (void fraction $\ge v_4$ in $B(p, R_4)$),
- $E_5 = \{p \in E_{\mathrm{trim}} : N(p, s_* R_4) \ge 4 \text{ and } N(p, s_* R_5) \le 4\}$ (void fraction $\ge v_5$ in $B(p, R_5)$).

Any $p \in E_{\mathrm{trim}} \setminus (E_3 \cup E_4 \cup E_5)$ would satisfy $N(p, s_* R_3) \ge 3$, $N(p, s_* R_4) \ge 4$, $N(p, s_* R_5) \ge 5$, contradicting the verified outer-sphere disjunction on $S(p, R_{\mathrm{clean}})$:
$$a_0 + 3\,\sigma_W(c_3, 0) + \sigma_W(c_4, 0) + \sigma_W(c_5, 0) > 1$$
(with $B_5 = 23/100$, $B_4 = 2/5$, $c_5 = 456/1000$, $c_4 \ge 0.09888$, $c_3 \ge 0.037291$).

Applying Fubini–Tonelli to $\sum_{j \in \{3,4,5\}} (\frac{4}{3}\pi R_j^3 v_j)^{-1}\int_{E_j}\int_V \mathbf{1}_{|x-p|<R_j}\,dx\,d\lambda_1(p) \ge \lambda_1(E_{\mathrm{trim}})$ gives $\int_V \sum_j \frac{\lambda_1(E_j \cap B(x, R_j))}{\frac{4}{3}\pi R_j^3 v_j}\,dx \ge \lambda_1(E_{\mathrm{trim}})$.

Fix any $x \in V$ and $j \in \{3, 4, 5\}$, and rescale $B(x, R_j)$ to the unit ball $B(0, 1)$. Because $2 R_5 < s_{\mathrm{trim}}$ (`0.0169 < 0.16`) and distinct edges of a single regular tetrahedron outside the $s_{\mathrm{trim}}$-trim are separated by at least $s_{\mathrm{trim}}\sin(\pi/3) > 0.138$, the distinct trimmed segments $e_1, \dots, e_m$ with $A_a := e_a \cap E_j \cap B(0, 1) \neq \emptyset$ belong to $m$ distinct tetrahedra, so $m \le M_{\mathrm{cap}, j} = \lfloor a_0^{-1}(1 + R_j/\rho)^3 \rfloor$, giving $(M_{\mathrm{cap},5}, M_{\mathrm{cap},4}, M_{\mathrm{cap},3}) = (6, 5, 5)$.

Let $r_a := \inf_{p \in A_a} |p| \in [0, 1)$ sorted as $0 \le r_1 \le \dots \le r_m < 1$.
1. **Chord bound:** Parametrize the line of $e_a$ at distance $d_a$ from $0$. If $d_a \ge r_a$, $\lambda_1(A_a) \le 2\sqrt{1-d_a^2} \le 2\sqrt{1-r_a^2}$. If $d_a < r_a$,
   $$\lambda_1(A_a) \le 2\bigl(\sqrt{1-d_a^2} - \sqrt{r_a^2 - d_a^2}\bigr) = \frac{2(1 - r_a^2)}{\sqrt{1-d_a^2} + \sqrt{r_a^2 - d_a^2}} \le 2\sqrt{1 - r_a^2}.$$
2. **Degree constraint:** Suppose $m \ge j + 1$. For any $a \in \{1, \dots, j\}$, let $S = \{1, \dots, j+1\} \setminus \{a\}$ ($j$ distinct other tetrahedra, each with $r_b \le r_{j+1}$). If $r_a + r_{j+1} < s_*$, choosing $0 < \varepsilon < \frac{1}{2}(s_* - r_a - r_{j+1})$ and $p_i \in A_i$ with $|p_i| < r_i + \varepsilon$ gives $d(p_a, e_b) \le |p_a - p_b| \le |p_a| + |p_b| < r_a + r_{j+1} + 2\varepsilon < s_*$ for all $b \in S$, contradicting $p_a \in E_j$. Thus $r_a \ge s_* - r_{j+1}$ for all $a \in \{1, \dots, j\}$ (in particular $t := r_{j+1} \in [s_*/2, 1)$).
3. **Harmonic multiplicity bound:** Since $\sqrt{1 - r^2}$ decreases on $[0, 1]$,
   $$\frac{\lambda_1(E_j \cap B(x, R_j))}{2 R_j} \le \max\!\left(\min(j, M_{\mathrm{cap}, j}),\;\max_{j < m \le M_{\mathrm{cap}, j}} \sup_{t \in [s_*/2, 1]} \Bigl(j\sqrt{1 - \max(0, s_* - t)^2} + (m - j)\sqrt{1 - t^2}\Bigr)\right).$$

Subdividing $[s_*/2, 1]$ into 400 outward-rounded `Iv` intervals (`chord_multiplicity_ub`) certifies:
$$M_5^{\mathrm{eff}} \le 5.42874, \qquad M_4^{\mathrm{eff}} \le 4.46677, \qquad M_3^{\mathrm{eff}} \le 4.26472$$
(down from $(6, 5, 5)$ — reductions of $9.5\%$, $10.7\%$, and $14.7\%$, respectively).

### 3. Compact Preorder-Tree Certificates & Exact Common-Denominator Integer Knot Check

- Sparse Ball+Dirac certificates on the refined rational grids (`R_CANDS` step $1/40$, `U_CANDS` step $1/40$, `X_KNOTS` step $1/100$, `CERT_SCALE = 1_000_000`) are stored as `lzma` + `base85` encoded preorder cover trees (`ast.literal_eval`, zero `pickle`/`eval`). Unused cap-convexity knot weights above $S_{\mathrm{hi}}$ are collapsed to a single exact knot so the entire `run.py` is **90,366 bytes** (under half the 200 KB threshold):
  - **Scale 5** ($B_5 = 23/100$, $2 \times 5$ partition): `707` certified leaves + `8` impossible leaves ($S_{\mathrm{hi}} \le 0$), **`v_5 >= 0.0008067`** (`pre_sub=(240, 384)` with `(480, 768)` fallback below `0.00090`).
  - **Scale 4** ($B_4 = 2/5$, $3 \times 6$ partition): `1,140` certified leaves + `0` impossible leaves, **`v_4 >= 0.0070938`** (`pre_sub=(100, 160)` with `(240, 400)` / `(480, 800)` fallback below `0.0075` / `0.0070`).
- Every certificate verifies exact cap-convexity at ALL joint knots using a common-denominator integer matrix `knot_den = lcm(all denominators)` (mathematically identical to exact `fractions.Fraction`, ~1000x faster).

### 4. Refined Scale 3 ($k = 1, 2, 3$) Verification & Vertex-Exclusion Quadrature

- Vertex-exclusion quadrature is raised to `n_vsub = 400`, certifying usable edge length **`L >= 1.970292`** (matching PR #369727).
- `verify_scale3_k123` uses a `480 x 768 x 40` grid with `trap_fixed` and exact adaptive corner-tightened fine-box subdivision (`ev_fbox`) on failing coarse leaves, certifying **`v_1 >= 0.080`**, **`v_2 >= 0.015`**, and **`v_3 >= 0.0135000`** (up from `0.0120` in PR #369727 and `0.0100` in PR #373387).

### Multi-Scale Fubini Harmonic Sum

Combining all certified constants in outward-rounded `Iv`:
$$\gamma \;\ge\; \frac{2\pi L}{3 V(T)}\left(\frac{M_5^{\mathrm{eff}}}{R_5^2 v_5} + \frac{M_4^{\mathrm{eff}}}{R_4^2 v_4} + \frac{M_3^{\mathrm{eff}}}{R_3^2 v_3}\right)^{-1} \;\ge\; 3.695016 \times 10^{-8},$$
and exact upward rounding of $(1 + \gamma_{\mathrm{lo}})^{-1}$ onto the $10^{12}$ grid yields `19999999261/20000000000` ($1 - 3.695000 \times 10^{-8}$), safely inside `claim.json`'s `999999963051/1000000000000`.

---

## Reproducibility & Environment

- **Dependencies:** Pure Python 3.12 standard library (`os`, `ast`, `base64`, `json`, `lzma`, `math`, `fractions`, `itertools`) + single-threaded `numpy` (`OPENBLAS_NUM_THREADS=1`). Zero network calls, zero forbidden imports, zero external solvers.
- **File sizes:** `run.py` `90,366 B`, `claim.json` `58 B`, `README.md` `~12.1 KB`, total `~102.5 KB` (well under `1 MB`).
- **Command:** `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -I run.py`
- **Measured single-core replay (Apple M5, Python 3.14 / NumPy 2.5.5):**
  - Wall clock: **`119.83 s`** (`113.79 s` user, `1.46 s` sys; well inside 600 s limit).
  - Peak RSS: **`1.46 GiB`** (`1,563,705,344 B`; peak memory footprint `1.50 GiB`, inside 2 GiB limit).
  - Output: `{"interval": ["4000/4671", "19999999261/20000000000"]}`.
- **Model & tools disclosure:** Prepared with Antigravity (`Gemini Helium (XHigh)`), adapting the Apache-2.0 verification scaffolding from open PR #373387 (`TeranUpchurch`) and building on open PR #369727 (`chelindos-eng`) and PR #336565 (`raidwaleed`). Certificates were synthesized offline via a custom pure-NumPy primal-dual log-barrier LP solver (not needed at verification time).

## References

1. E. R. Chen, M. Engel, and S. C. Glotzer, *Dense crystalline dimer packings of regular tetrahedra*, Discrete Comput. Geom. **44** (2010), 253–265 (`doi:10.1007/s00454-010-9273-0`).
2. S. Gravel, V. Elser, and Y. Kallus, *Upper bound on the packing density of regular tetrahedra and octahedra*, Discrete Comput. Geom. **46** (2011), 799–818 (`arXiv:1008.2830`).
3. Prior `lefttosolve2/open-math-agents` open PRs: #285648, #336565 (`raidwaleed`), #369727 (`chelindos-eng`), and #373387 (`TeranUpchurch`).
