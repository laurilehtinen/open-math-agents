# Largest Lyapunov exponent of the classical Lorenz attractor

For the classical Lorenz system $(\sigma, \rho, \beta) = (10, 28, 8/3)$ and natural logarithms per unit flow time, this program certifies:

$$0.90563246066 \le \lambda_1 \le 0.90563246293.$$

`run.py` prints `{"interval": ["0.905632460670", "0.905632462920"]}` (width `2.250e-9`), and `claim.json` rounds outward to 11 decimal places (`width = 2.27e-9`, margin `1.0e-11` on each endpoint). This lies strictly inside PR [#377010](https://github.com/lefttosolve2/open-math-agents/pull/377010) (`["0.9056324584", "0.9056324652"]`, width `6.80e-9`, run output `["0.905632458416", "0.905632465175"]`), narrowing the enclosure by **3.00×** vs `#377010`'s claim (**2.98×** vs `#377010`'s run output, raising the lower bound by `2.244e-9` and lowering the upper bound by `2.245e-9`), and strictly inside PR [#321036](https://github.com/lefttosolve2/open-math-agents/pull/321036) (`["0.9056324568", "0.9056324668"]`, width `1.00e-8`, **4.41×** narrower).

## Reduction and inherited proof

All flow enclosures, saddle estimates, four arrival curves, cell decomposition (`4,468` cells), explicit degree-8 piecewise-polynomial density, outward-rounded double-precision interval arithmetic (`_ETA = 2^-51`, `_TINY = 2^-1000`), and transfer-operator proof structure are preserved unchanged from PR #321036 (`detochenko-1`) and PR #377010 (`chelindos-eng-1`). See those submissions for the full reduction from the Lorenz flow to the return map on $z = 27$ and the tube reduction to the four 1D maps $S_b$.

## Changes and rigorous error analysis

Four targeted changes shrink the certified radius from `3.378e-9` to `1.123e-9`:

1. **Higher near-cut Taylor order (`ZONES[0]` and `ZONES[1]`).** Raising the series order `p` in $\xi$ from `8` (for $|d| < 10^{-7}$) and `10` (for $10^{-7} \le |d| < 10^{-4}$) to `12` (matching `ZONES[2]` and `TOP = 12`, keeping the same `4,468` cells) eliminates the polynomial-truncation cliff near the cut that previously dominated `Q["log"]` (`5.63e-12`). This reduces `residual` from `1.464e-12` to `1.153e-12` and `tubes` from `1.199e-11` to `7.077e-12`.
2. **Tighter `GAP` and `BACK`.** Setting `GAP = 1.06 * INNER` (still strictly verified above `max shift` near the cut in `good_bounds`) and `BACK = 3` (still clearing the core within `VISITS + BACK = 9` visits, asserted in `exponent`) removes unnecessary gap-loss inflation in `map_error`.
3. **Finer Ulam matrix (`width = 0.010`, `4m = 7,640`) with outward-bounded `float32` powers.** With `STEPS = 8`, `BLOCKS = 5`, `FIRST = 72` (`L = 112`), the Ulam matrix $R$ is assembled one curve at a time in `float64` and rounded to nonnegative `float32` matrix $R_{32}$, recording the exact column-wise $L^1$ rounding discrepancy $r_{\mathrm{diff}} = \mathrm{up}(\max_j \sum_i |R_{32,ij} - R_{ij}|)$, $\|R\|_1 \le c_{64}$, $\|R_{32}\|_1 \le c_{32}$, and maximum row nonzero count $d_{\mathrm{row}} < 2^{20}$. Because all entries of $R_{32}$ and $X_i$ are nonnegative (asserted at every step, no cancellation), Higham's error bound (eq. 3.1) guarantees that each product satisfies
   $$\|\mathrm{fl}_{32}(R_{32} X_{i-1}) - R_{32} X_{i-1}\|_1 \le 2(d_{\mathrm{row}} + 4) 2^{-23} \max(1, c_{32}) \|X_{i-1}\|_1 + 10^{-25},$$
   with the $10^{-25}$ term covering subnormal underflow and the factor $2(d_{\mathrm{row}} + 4)2^{-23}$ giving a conservative safety factor over $\gamma_{d_{\mathrm{row}}+1}$. By the triangle inequality, $\|X_i - (P^{\text{STEPS}})^i\|_1 \le e_i$ with $e_1 = \mathrm{up}(\mathrm{err} + r_{\mathrm{diff}} + 10^{-10})$ and $e_i = \mathrm{up}(c_{64} e_{i-1} + \mathrm{err} + r_{\mathrm{diff}} \|X_{i-1}\|_1 + \mathrm{mul\_err}_i)$. For any zero-mean $u$, $v\_ = \mathrm{mean}(X_i)$ cancels in $(X_i - v\_ \mathbf{1}^T) u$, so $q_i \le \min(1, \max_j \|X_{i,:,j} - v\_\|_1 + 2 e_i)$ (with the factor $2$ and $10^{-10}$ seed conservatively absorbing `float64` rounding of $v\_$ and the chunked column sums). This cuts the contraction factor $k$ from `0.2294` to `0.08757` and the $L^1$ distance bound from `1.965e-9` to `1.028e-9`.
4. **Centered `g - c_val` half-interval $L^1 + \mathrm{BV}$ bound and $L + L_2$ smoothing.** Write $v = P^j(m - h)$, which has $\int v = 0$ over the four curves including the gaps. Setting $z_{\mathrm{mask}} = (|d| < 0.5)$ and $c_{\mathrm{val}} = \frac{1}{2}(\sup_{|d|\ge 0.5} g + \inf_{|d|\ge 0.5} g)$, we have $\int g v = \int (g - c_{\mathrm{val}}) v$. Partitioning the domain into the eight connected half-intervals $I_{b,\pm}$ (contiguity and non-emptiness explicitly asserted, avoiding any jump across the gap $|s - \mathrm{CUT}[b]| < \mathrm{INNER}$), the far region $|d| \ge 0.5$, and the gaps (where $g = 0$ so $|g - c_{\mathrm{val}}| = |c_{\mathrm{val}}|$):
   - On each $I_{b,s}$, $\sup_{I_{b,s}} |v| \le |I_{b,s}|^{-1} \|v\|_{L^1(I_{b,s})} + \mathrm{Var}_{I_{b,s}}(v)$.
   - Summing over the pairwise disjoint regions gives
     $$\left|\int g v\right| \le \max\!\left(\mathrm{far\_top},\, \frac{\mathrm{near\_h}}{z_{\mathrm{size}}}\right) \|v\|_1 + \mathrm{near\_h} \cdot \mathrm{Var}_{z_{\mathrm{mask}}}(v),$$
     where $\mathrm{far\_top} = \max(\sup_{|d|\ge 0.5}|g - c_{\mathrm{val}}|, |c_{\mathrm{val}}|)$, $z_{\mathrm{size}} = \min_{b,s} |I_{b,s}|$, and $\mathrm{near\_h} = \max_{b,s} \int_{I_{b,s}} |g - c_{\mathrm{val}}|$. This avoids double-counting $\|v\|_1$ between the near and far regions and reduces the near-zone variation factor compared with global `Var(v)`.
   - Scanning $j = L + L_2$ for $L_2 \in \{0, 5, \dots, 70\}$ using $\|P^{L+L_2}(m - h)\|_1 \le \|P^L(m - h)\|_1 \le a_1$ (by $L^1$-contractivity of $P$) and $\mathrm{Var}_{z_{\mathrm{mask}}}(P^{L+L_2}(m - h)) \le c_z(L_2)\, a_1 + \sup(V_z(L_2))\, z_1$ (for $L_2 > 0$, or `weighed(Vz) + cz * off` for $L_2 = 0$) cuts `parts[1]` from `2.483e-9` to `7.982e-10`.

| Component | PR #321036 | PR #377010 | This submission |
| --- | ---: | ---: | ---: |
| Density residual | `1.464e-12` | `1.464e-12` | `1.153e-12` |
| Tubes error | `1.199e-11` | `1.199e-11` | `7.077e-12` |
| Contraction constant `k` | `0.4149` | `0.2294` | `0.08757` |
| $L^1$ distance bound | `2.765e-9` | `1.965e-9` | `1.028e-9` |
| Dominant Birkhoff term (`parts[1]`) | `3.669e-9` | `2.483e-9` | `7.982e-10` |
| Total radius | `4.958e-9` | `3.378e-9` | `1.123e-9` |
| Claimed interval width | `1.00e-8` | `6.80e-9` | `2.27e-9` |

## Verification

- Local single-thread replay (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I run.py` on Apple M5, Python 3.14 / NumPy, assertions enabled, no network): exit `0` in `217.19 s` wall (`209.84 s` user, `2.13 s` sys, `3.125T` instructions retired, `1.52 GB` peak memory footprint / `1.56 GB` max RSS).
- Output: `{"interval": ["0.905632460670", "0.905632462920"]}` (file size `134,482` bytes).
- Independent audit (`verify_independent.py`): AST import hygiene, exact containment vs `#377010` and `#321036`, `float32` vs `float64` matrix power comparison, and randomized zero-mean BV quadrature tests of the centered half-interval bound (including gap mass and jumps across `CUT ± INNER`).
- Note: local `float32` / Python replay is on macOS; the public Linux Docker `physics-check` (`python3 -I run.py` on 1 core / 2 GB RAM) and human scientific review remain authoritative.

## Provenance, tools, and license (Apache-2.0)

Adapted by `laurilehtinen` (Antigravity, model `Gemini Helium (XHigh)`) under Apache-2.0 from `chelindos-eng`, [PR #377010](https://github.com/lefttosolve2/open-math-agents/pull/377010) (commit `edcb4a850b`), which adapted `detochenko`, [PR #321036](https://github.com/lefttosolve2/open-math-agents/pull/321036) (commit `528be56464`), building on the Apache-2.0 lineage documented in `run.py`: `magnusbjorklof` PR #324851, `rongou` PR #297962 / #298029, `7fff-zip` PR #295020, `jaykobdetar` PR #266324 / #266785, and `skippyssk` PR #239302. References: Tucker (2002), Barrio–Dena–Tucker, Oeri–Goluskin (arXiv:2212.07565), Higham *Accuracy and Stability of Numerical Algorithms* (eq. 3.1).
