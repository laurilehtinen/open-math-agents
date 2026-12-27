# Certified upper bound $K^* \le 0.9717$ for the Chirikov–Taylor standard map

## Claimed interval

$$K^* \in \left[0.9716,\; 0.9717\right] = \left[\frac{2429}{2500},\; \frac{9717}{10000}\right].$$

- **Lower endpoint `0.9716` (published, not recomputed):** Figueras, Haro, and Luque (2017, *Found. Comput. Math.* **17**, 735–781, [arXiv:1601.00084](https://arxiv.org/abs/1601.00084)) proved via computer-assisted KAM theory that the golden-mean rotational invariant circle exists up to $K = 0.9716$.
- **Upper endpoint `0.9717` (certified by `run.py`):** `run.py` proves with gap-free continuous parameter-interval coverage that for **every** $K \in [0.9717, 63/64]$, the Chirikov–Taylor standard map $T_K$ has **no** rotational invariant circle (RIC). Combined with the published MacKay–Percival (1985) theorem ruling out all $K \ge 63/64 = 0.984375$, this yields $K^* \le 0.9717$.
- **Answers the open yes/no question:** **Yes** — for every $K \in [0.9718, 63/64]$ (and in fact every $K \in [0.9717, 63/64]$), $T_K$ has no rotational invariant circle.
- **Progress summary:**
  - vs. MacKay–Percival (1985) baseline $[0.9716, 63/64]$ (width $0.012775$): width reduced to $0.000100$ — **99.22% of the 41-year gap eliminated** (**127.75× narrower**).
  - vs. PR `#371763` (`coracle-us`, $[0.9716, 0.9718]$, width $0.000200$): **2.0× narrower** (**50.0%** of the remaining width eliminated, reducing distance to Greene's threshold $K_G \approx 0.9716354$ from $1.646 \times 10^{-4}$ to $6.46 \times 10^{-5}$ — **2.55× closer**).

---

## Complete self-contained mathematical proof

The standard map on $\mathbb{T} \times \mathbb{R}$, $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, with $K \ge 0$ is
$$T_K(\theta, p) = (\theta + p',\; p'), \qquad p' = p + K\sin\theta,$$
with lift $\tilde{T}_K(\theta, p) = (\theta + p + K\sin\theta,\; p + K\sin\theta)$ and inverse $\tilde{T}_K^{-1}(\theta', p') = (\theta' - p',\; p' - K\sin(\theta' - p'))$.

### Step 1. Reduction to $\{\pi\} \times [0, \pi]$

Suppose $T_K$ ($0 < K < 1$) has an RIC $C$. By Birkhoff's theorem, $C$ is the graph $\{(\theta, f(\theta)) : \theta \in \mathbb{T}\}$ of a $2\pi$-periodic Lipschitz function $f$.
1. Since $\tilde{T}_K(\theta, p + 2\pi m) \equiv \tilde{T}_K(\theta, p) + (0, 2\pi m) \pmod{(2\pi, 0)}$, shifting $C$ vertically places $p_0 := f(\pi) + 2\pi m \in [0, 2\pi)$ on an RIC $C_m$.
2. The involution $S(\theta, p) = (-\theta, -p)$ commutes with $T_K$, so $S(C_m)$ is also an RIC passing through $(-\pi, -p_0) \equiv (\pi, 2\pi - p_0)$. Since $\min(p_0, 2\pi - p_0) \in [0, \pi]$, some RIC passes through $(\pi, p)$ with $p \in [0, \pi]$.

### Step 2. Reversing symmetry at $\theta = \pi$

Let $I_\pi(\theta, p) = (2\pi - \theta,\; p + K\sin\theta)$. Then $I_\pi(\pi, p) = (\pi, p)$ and $T_K \circ I_\pi = I_\pi \circ T_K^{-1}$. By induction, the full orbit $(\theta_n, p_n) = \tilde{T}_K^n(\pi, p_0)$ satisfies $\theta_{-n} = 2\pi - \theta_n$ for all $n \in \mathbb{Z}$, so $c_n := K\cos\theta_n$ obeys
$$c_0 = -K, \qquad c_{-n} = c_n \quad (n \ge 1).$$

### Step 3. Limiting secant slopes along an RIC

Because $\tilde{T}_K|_C$ is an orientation-preserving circle homeomorphism, any two distinct points $\theta_1 < \theta_2$ on $C$ with secant slope $s = (f(\theta_2) - f(\theta_1))/(\theta_2 - \theta_1)$ satisfy $\theta'_2 - \theta'_1 = (\theta_2 - \theta_1)(1 + s + K\frac{\sin\theta_2 - \sin\theta_1}{\theta_2 - \theta_1}) > 0$ and $\theta_{2,-1} - \theta_{1,-1} = (\theta_2 - \theta_1)(1 - s) > 0$, with updated slope $s' = 1 - (1 + s + K\frac{\sin\theta_2 - \sin\theta_1}{\theta_2 - \theta_1})^{-1}$. Taking $\theta_1^{(k)} < \theta_2^{(k)} \to \theta_0$ and passing to a diagonal subsequence yields a bi-infinite sequence $(s_n)_{n \in \mathbb{Z}}$ obeying
$$-1 - c_n < s_n < 1, \qquad s_{n+1} = 1 - \frac{1}{1 + c_n + s_n}.$$
Setting $r_n := 1 - s_n \in (0, 2 + c_n)$ gives
$$r_{n+1} = \frac{1}{2 + c_n - r_n}, \qquad \text{equivalently} \qquad r_n = 2 + c_n - \frac{1}{r_{n+1}} \qquad (\forall n \in \mathbb{Z}).$$

### Step 4. Uniform slope cone bound $r_*(K) \le r_n \le 1/r_*(K)$

Let $r_*(K) := \frac{2 + K - \sqrt{(2+K)^2 - 4}}{2} = \frac{2}{2 + K + \sqrt{(2+K)^2 - 4}} \in (0, 1)$, the smaller root of $f_K(r) = r^2 - (2+K)r + 1 = 0$. Notice $r_*(K)$ is strictly decreasing in $K$, and $r_* = 1/(2 + K - r_*)$, $1/r_* = 2 + K - r_*$.
- Define $a_0 = 0$ and $a_{j+1} = 1/(2 + K - a_j)$. On $[0, r_*)$, $a_j < a_{j+1} < r_*$ and $a_j \uparrow r_*$. Since $r_n > 0 = a_0$ and $c_n \le K$, induction gives $r_{n+1} = 1/(2 + c_n - r_n) \ge 1/(2 + K - r_n) > 1/(2 + K - a_j) = a_{j+1}$ for all $n$, hence $r_n \ge r_*(K)$.
- Define $b_0 = 2 + K$ and $b_{j+1} = 2 + K - 1/b_j$. On $(1/r_*, 2+K]$, $1/r_* < b_{j+1} < b_j$ and $b_j \downarrow 1/r_*$. Since $r_n < 2 + c_n \le b_0$, induction gives $r_{n-1} = 2 + c_{n-1} - 1/r_n < 2 + K - 1/b_j = b_{j+1}$ for all $n$, hence $r_n \le 1/r_*(K)$.

### Step 5. Division-free linear Jacobi exclusion criterion

Define two sequences for $n \ge 0$:
$$w_n := \frac{1}{r_{n+1}} \ge r_*(K) \quad (w_0 = 2 - K - r_0), \qquad z_n := r_{-n} \ge r_*(K) \quad (z_0 = r_0).$$
Both obey the identical recurrence $x_n = 2 + c_n - 1/x_{n-1}$ (using $c_{-n} = c_n$). Since $w_0 + z_0 = 2 - K$, at least one sequence $(x_n)_{n \ge 0}$ satisfies $x_0 \le 1 - K/2$.

Now define the **linear** Jacobi sequence
$$v_0 = 1, \qquad v_1 = 1 - \frac{K}{2}, \qquad v_{n+1} = (2 + c_n) v_n - v_{n-1} \quad (n \ge 1).$$
By induction on $n \ge 0$, for every point $(\pi, p_0)$ on an RIC:
- Base ($n = 0$): $v_0 = 1 > 0$ and $v_1 = 1 - K/2 \ge x_0 \ge r_*(K) v_0$.
- Step ($n - 1 \to n$): by IH, $v_n \ge r_*(K) v_{n-1} > 0$, so $q_{n-1} := v_n / v_{n-1} \ge x_{n-1} \ge r_*(K) > 0$. Thus
  $$\frac{v_{n+1}}{v_n} = 2 + c_n - \frac{1}{q_{n-1}} \ge 2 + c_n - \frac{1}{x_{n-1}} = x_n \ge r_*(K),$$
  so $v_{n+1} \ge r_*(K) v_n > 0$.

**Conclusion:** For any $(\pi, p_0)$ on an RIC, $v_{n+1} - r_*(K) v_n \ge 0$ holds for **every** $n \ge 0$ simultaneously. Consequently, if for a continuous box $B$ in $(\tilde{p}, K)$ there exists **any** single step $N \ge 0$ such that
$$v_{N+1}(\tilde{p}, K) - r_*(K) v_N(\tilde{p}, K) < 0 \qquad \forall (\tilde{p}, K) \in B,$$
then no RIC passes through any point of $B$ (even if non-RIC trajectories inside $B$ changed sign before step $N$). Multiplying the pair $(v_n, v_{n-1})$ together by any positive power of $2$ leaves this inequality unchanged.

---

## Certified implementation (`run.py`)

- **Dependencies:** Python 3.12 stdlib (`base64`, `collections`, `fractions`, `json`, `math`, `os`, `sys`, `zlib`) + `numpy==2.2.6` (single-threaded via `OPENBLAS_NUM_THREADS=OMP_NUM_THREADS=MKL_NUM_THREADS=VECLIB_MAXIMUM_THREADS=1`). Zero network, zero forbidden imports, zero `libm` `sin`, `cos`, `tan`, `pow`, `remainder`, or `fma`.
- **File size & runtime:** `run.py` is `84,130 B` (trees `18,558 B`, SHA-256 `2db59def4ff7e1b16303fdab526d144755cf8f06ca9794f3656cdac5e9dbe97a`); single-thread replay (`python -I run.py`) exits `0` printing `{"interval": ["0.9716", "0.9717"]}` in `137.82 s` wall (`133.31 s` user, `0.71 s` sys, `2.35T` instructions, `71.2 MiB` peak footprint, `83.2 MiB` max RSS on Apple M5). Fail-safe fallback returns `["0.9716", "63/64"]` if any guard fails.
- **Why this is ~10× faster than `LDL^T` pure Python:**
  1. Eliminates the 3-stage `d -> 1/d -> g -> s -> sc` Taylor-model division/inversion chain, replacing it with the single division-free linear recurrence $v_{n+1} = (2 + c_n)v_n - v_{n-1}$ inside a 2D Lohner orthogonal remainder frame `(w0, w1, r0, r1)` (preventing the $(2+K)^n$ wrapping blowup while preserving exact zero-crossing soundness).
  2. Vectorizes both `TM2` and `TM4` over batches of up to `2,048` rectangles in NumPy `float64` (with exact IEEE-754 Knuth `TwoSum` and Veltkamp–Dekker `TwoProd`, pre-splitting `r2h` once per step inside `dd_sincos_v`).
  3. Refines the golden-ridge shear to the exact rational $\alpha = 1206072/10000000$ (matching the peak slope $dp_{\mathrm{peak}}/dK \approx 0.120607$ across $[0.97164, 0.97180]$).
- **Rigor & startup checks:**
  1. **IEEE-754 & non-FMA verification:** Startup checks `nextafter(0, ±inf)` and `ulp(1)`, and verifies exact `Fraction` equality of Veltkamp–Dekker `TwoProd` on four non-trivial float pairs (guaranteeing zero FMA contraction on the host CPU/NumPy build).
  2. **Triple-double $\pi$:** Computed via Machin's formula in exact 224-bit integer intervals with `Fraction`-verified errors (`PI_ERR < 1.2e-49`).
  3. **Rigorous `sin`/`cos`:** `sincos_v` (`TM2`, degree 15/16) and `dd_sincos_v` (`TM4`, degree 21/22 with pre-split `r2h`, Lagrange remainders $< 9.3 \times 10^{-25}$ and $< 3.3 \times 10^{-26}$), both verified at startup on sample angles.
  4. **Zero-trust $r_*(K)$ enclosure:** `r_star_iv(k_lo, k_hi)` brackets $r_*(K)$ monotonically and adjusts `r_lo`/`r_hi` via outward-rounded `nextafter` until the exact quadratic inequalities $f_{k_{\mathrm{hi}}}(r_{\mathrm{lo}}) \ge 0$ and $f_{k_{\mathrm{lo}}}(r_{\mathrm{hi}}) \le 0$ hold (zero trust in `sqrt`).
  5. **Higham error bounds:** Pre-cancellation `GAM12 = 1.35e-15 > 12u/(1-12u)` rounding bounds on all degree 1–4 ops (including `m_k = b_k - rs_m * a_k`), `U_DD = 1e-29` on double-double centers, subnormal safety floor `ETA = 1e-300`, `0.5 <= det_q <= 2.0` orthogonal-frame checks on both `(x, p)` and `(v_n, v_{n-1})`, exact power-of-2 rescaling (`clip(ex, -100, 100)` with `+4*ETA` subnormal guard), 4-corner `_iv_div_neg_denom` in `tm2_upper`, and recursive 2D interval bisection `_tm4_neg_rec` (depth $\le 6$) when crude bounds are inconclusive.
  6. **Gap-free coverage & zero-trust split trees:** 12 contiguous exact rational bands (28 preorder ternary trees, `50,148` leaves) cover $[0, \pi] \times [0.9717, 63/64]$. Every tree split uses exact binary midpoints from the root box; quantized `uint8` 256-step `kill_n` hints only order batches, and any failing or malformed leaf falls back to exact adaptive BFS subdivision up to `max_n`.

| Band | Method | Strip $[\tilde{p}_{\mathrm{lo}}, \tilde{p}_{\mathrm{hi}}]$ | Leaves | `max_n` |
|---|---|---|---|---|
| `[0.9800, 63/64]` | TM2 | full $[-\text{pad}, \pi+\text{pad}]$ | 339 | 76 |
| `[0.9760, 0.9800]` | TM2 | full | 785 | 162 |
| `[0.9740, 0.9760]` | TM2 | full | 1,711 | 275 |
| `[0.9730, 0.9740]` | TM2 | full | 2,203 | 503 |
| `[0.9725, 0.9730]` | hybrid (TM2+TM4) | `[2.54500, 2.54560]` | 1,130 | 752 |
| `[0.9722, 0.9725]` | hybrid (TM2+TM4) | `[2.54500, 2.54560]` | 1,262 | 1,152 |
| `[0.9720, 0.9722]` | hybrid (TM2+TM4) | `[2.54516, 2.54530]` | 2,508 | 1,812 |
| `[0.9719, 0.9720]` | hybrid (TM2+TM4) | `[2.54516, 2.54528]` | 2,174 | 2,296 |
| `[0.9718, 0.9719]` | hybrid (TM2+TM4) | `[2.54516, 2.54526]` | 5,184 | 3,671 |
| `[0.97175, 0.9718]` | hybrid (TM2+TM4) | `[2.545175, 2.545235]` | 7,021 | 5,336 |
| `[0.97172, 0.97175]` | hybrid (TM2+TM4) | `[2.545170, 2.545230]` | 8,580 | 7,569 |
| `[0.9717, 0.97172]` | hybrid (TM2+TM4) | `[2.545168, 2.545225]` | 17,251 | 9,352 |

---

## Independent verification

`StandardMap/verify_independent.py` (80-digit `decimal.Decimal`, zero code reuse) confirms:
- AST hygiene: imports strictly `['base64', 'collections', 'fractions', 'json', 'math', 'numpy', 'os', 'sys', 'zlib']`, zero forbidden imports, zero `libm`/NumPy trig, `pow`, `fma`, `remainder`, or `sqrt` calls.
- Exact rational contiguity `[0.9717, 63/64]`: 12 bands, 28 complete preorder ternary trees, `50,148` leaves, matching hint lengths.
- Triple-double $\pi$ containment (`|err| = 1.11e-49 <= 1.11e-49`) and reversing symmetry $I_\pi$ / $c_{-n} = c_n$ (`max_diff = 3.44e-77`).
- Direct 80-digit `Decimal` kills at representative peaks: `63/64` (`n=48`), `0.9800` (`n=74`), `0.9760` (`n=149`), `0.9720` (`n=1785`), `0.9718` (`n=3668`), `0.97175` (`n=5333`), `0.9717` (`n=9163`, `(v_1 - r_* v_0)/v_0 = -0.7072`).
- **7/7 negative controls pass:** (1) `K = 0.9717` peak strictly alive at `n = 9162` (`+0.2910`); (2) golden circle at `K = 0.9716` alive at `n = 1000` (`+0.1771`); (3) `batch_tm4` and `batch_tm2` reject `K = 0.9716`; (4) `_iv_div_neg_denom([-3,5],[-2,-1])` covers `[-5, 3]`; (5) `_tm4_eval_hi` on `-0.1 - u^3` over `[-1, 0]^2` returns `> 0.89`; (6) truncated split-tree fallback stays sound on `b9800` (`339` leaves); (7) `physics_claim.py` rejects forged `["0.9716", "0.97169"]`.

## References & disclosure

1. R. S. MacKay and I. C. Percival, *Converse KAM: theory and practice*, Comm. Math. Phys. **98** (1985), 469–512. https://doi.org/10.1007/BF01209326
2. I. Jungreis, *A method for proving that monotone twist maps have no invariant circles*, Ergodic Theory Dynam. Systems **11** (1991), 79–84. https://doi.org/10.1017/S0143385700006027
3. J.-Ll. Figueras, A. Haro, and A. Luque, *Rigorous computer-assisted application of KAM theory: a modern approach*, Found. Comput. Math. **17** (2017), 735–781. https://arxiv.org/abs/1601.00084
4. Builds on the triple-double $\pi$, double-double `TM4` Taylor-model polynomial formulas, and $\theta = \pi$ symmetry-line architecture of open PR `#371763` (`coracle-us`, `["0.9716", "0.9718"]`), replacing the 3-stage `LDL^T` Schur-complement recursion with the division-free linear Jacobi recurrence against $r_*(K)$ in a 2D Lohner remainder frame and vectorizing in NumPy.
5. Authored with Antigravity (`Gemini Helium (XHigh)`).
