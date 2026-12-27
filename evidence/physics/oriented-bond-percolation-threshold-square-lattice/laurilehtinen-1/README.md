# Refined survival and extinction bounds for oriented square bond percolation

This submission certifies the exact rational enclosure

```
83675/131072 <= p_c <= 10627/16384
```

(`0.63838958740234375 <= p_c <= 0.64862060546875`, width `0.01023101806640625`) for the critical probability $p_c$ of 2D oriented bond percolation on the square lattice (equivalently $(1+1)$-d diagonal directed percolation). It strictly improves on PR `#345150` (`FMP-engineer`, `["167251/262144", "170075/262144"]` = `[0.63801193, 0.64878464]`) on **both** endpoints:

| Bound | `#343262` (`qadmium`) | `#345150` (`FMP-engineer`) | This submission | Gain vs `#345150` |
| --- | --- | --- | --- | --- |
| Lower | `167251/262144` (`0.63801193`) | `167251/262144` (`0.63801193`) | `83675/131072` (`0.63838959`) | `+99/262144` (`+0.00037766`) |
| Upper | `170079/262144` (`0.64879990`) | `170075/262144` (`0.64878464`) | `10627/16384` (`0.64862061`) | `-43/262144` (`-0.00016403`, `10.75x` step) |
| Width | `0.01078796` | `0.01077271` | `0.01023102` | `-0.00054169` (`-5.03%`) |

This certifies a rigorous two-sided bound on $p_c$, not its exact value (numerical estimates put $p_c \approx 0.644700185(5)$, Jensen 1999). Note that PR `#373929` (`mohui666`) separately proposes a stronger one-sided lower bound `16087/25000 = 0.64348`; this contribution primarily advances the upper bound (cutting below `170075/262144` by `43/262144`) while also strengthening the bundled fast edge-drift lower bound from `W = 18` to `W = 19`.

## Exact changes relative to `#345150`

This script builds directly on the Apache-2.0 verifier and witness data of PR `#345150` (`FMP-engineer`, commit `ec9be23d01`, itself adapting `qadmium`'s PR `#343262`, commit `72d571f438c1c704811cef8d75ea5463aba18388`). All inherited witness matrices (`L`, `K0`, `K1`, `g`, `r`, `QR`, `QL`, `X00..X11`, `c`), all exact integer constructions, all cone invariance tests, and all rounding error bounds are unchanged. Only three lines are changed:

1. **Tighter upper probability (`PN = 170075 -> 170032` at `PS = 18`):** Replays all 27 local and short-gap checks rigorously at `p = 170032/262144 = 10627/16384 = 0.64862060546875`. Because the inherited flux was already slightly conservative on `form 110`, total generator pairs actually **decrease** from `19,642` million (`#345150`) to `19,436` million (`form 110`: `5,427.7M -> 4,801.8M`). (A Hildreth minimum-norm QP test also reached `170000/262144` on 22/27 forms with 5 outer-bound-only failures at `||dx|| = 1.5e-5`, so `10627/16384` keeps the entire witness unmodified and strictly faster than `#345150`.)
2. **Tighter bundled lower bound (`lower_bound(*D["low"]) -> lower_bound(19, 669400, 20, 100)`):** Upgrades the finite right-edge auxiliary Markov chain from window width `W = 18` (`75` steps, `PL = 669004/2^20 = 167251/262144`) to `W = 19` (`100` steps, `PL = 669400/2^20 = 83675/131072 = 0.63838959`), verifying `drift <= -2.92e-4` with rounding error `<= 1e-12` (`~4 MB` array, `~7.7 s`).
3. **Thread pinning (`VECLIB_MAXIMUM_THREADS=1`):** Added alongside `OPENBLAS_NUM_THREADS`, `OMP_NUM_THREADS`, and `MKL_NUM_THREADS` for deterministic single-thread execution on macOS as well as Linux.

## Proof summary and error analysis

### 1. Upper bound ($p_c \le 10627/16384$)

In the rotated $(1+1)$-d representation, each site between adjacent occupied/empty sites $(a_x, a_{x+1})$ in row $n$ is independently infected in row $n+1$ with probability $q_{a_x + a_{x+1}}$ where $q_0 = 0$, $q_1 = p$, $q_2 = p(2-p)$. A nonnegative function $H$ on finite sets with $H(\emptyset) = 1$, $H(\{0\}) < 1$, and $\mathbb{E}[H(A') \mid A] \le H(A)$ for every finite $A$ implies $\mathbb{P}(A_n = \emptyset) \le \mathbb{E}[H(A_n)] \le H(\{0\}) < 1$ for all $n$, hence survival and $p_c \le p$.

$H$ is represented as a matrix product $H(A) = e_0 M_{w_1} \cdots M_{w_n} \ell$ with $d = 10$ near states and a half-infinite chain, using symmetric dyadic matrices $L, K_0, K_1$ and dyadic scalars $g > 0$, $0 < r \le 2/5$ such that $M_a = I - \mathcal{K}_a \mathcal{L}$ satisfies $\mathcal{L} M_a = M_a^T \mathcal{L}$, $e_0 M_0 = e_0$, $M_0 \ell = \ell$, $c > 0$, $\ell_c > 0$, and $H(\{0\}) = 1 - c K_1(0,0) \in [0, 1)$.

Introducing the local flux matrices $X_{ab}$ (near states plus $k = 6$ chain sites) and Toeplitz chain flux $T = \sum_{|h| \le 6} c_h S^h$ gives the telescoping identity

$$\mathbb{E}[H(A') \mid A] - H(A) = c \sum_{k=1}^n F_{a_{k-1} a_k a_{k+1}}(u_{k-1}, v_k),$$

with short runs of $g \le 20$ zeros summed into gap forms $B_g(u, v)$. The verifier proves:
- Invariance of the quadratic cones $Q_{\text{right}}, Q_{\text{left}}$ (via S-lemma Cholesky tests for $t < 75$ and linear functional checks on ramps/late sets), chain input $\ge 0$, vacuum gain $\ge 0$, near $\ell$-mass $\ge 0$, and $\ell > 0$ on $Q_{\text{right}}$ — hence $H \ge 0$ everywhere.
- History-weight ratios $\rho_m, \mathrm{up}_m$ for late zero runs ($t \ge 30$ ramps, $t \ge 75$ balls) via exact $M_0^t$ propagation up to $t = 260$, power-bound tails beyond $U = 120$, and $\mathrm{SAFE} = 1 + 10^{-9}$ outward inflation.
- Nonpositivity of all 8 local forms $F_{abc}$ and all 19 gap forms $B_2, \dots, B_{20}$ by exhaustive branch-and-bound cone splitting (`19,436` million generator pairs total, `open pairs = []` at termination).

**Rounding error control:** All powers of $M_0^t$ ($t \le 75$, and $t \le 260$ on the visible window), letters, cone images, ramps, and local/gap forms are computed in exact Python arbitrary-precision integers and rounded once to binary64. Every matrix product propagates an entrywise error vector $R \mapsto |A|R + \gamma_n |A||P|$ ($\gamma_n = nu/(1-nu)$, $u = 2^{-53}$). Every sign check tests $F + \text{error} \le 0$ (multiplying errors by $1/(1 - |\beta|)$ when switching to an ellipsoid section), and all scalar bounds inflate by `1 + 1e-9`.

### 2. Lower bound ($p_c \ge 83675/131072$)

For $p = 669400 / 2^{20} = 83675/131072$, consider the process started from $(-\infty, 0]$ tracked relative to its rightmost wet site, keeping a window of width $W = 19$ and forcing all sites strictly left of the window to remain wet (which stochastically dominates the true rightmost edge). Value iteration (`100` steps) produces a bounded function $h$ on the $2^{19}$ window states satisfying

$$\mathbb{E}[\Delta + h(X_{t+1}) \mid X_t = x] - h(x) \le -2.92 \times 10^{-4}$$

for all $2^{19}$ states, with explicit IEEE-754 rounding bound `err = 8 * (2W + 6) * 2^-53 * (max|h| + W + 4) <= 1e-12` (since $p$ has 20 bits, $p$ and $p(2-p)$ are exact in binary64). Thus edge $+ h + 2.9 \times 10^{-4} n$ is a supermartingale with bounded steps, so the right edge diverges to $-\infty$ a.s., the reflected left edge diverges to $+\infty$ a.s., the cluster from $\{0\}$ dies out a.s., and $p_c \ge 83675/131072$.

## Verification

- **Replay command:** `/usr/bin/time -l python -I run.py` (Apple M5, single thread via `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`).
- **Result (after zero-math-change speedup following run `52024620710` `610 s` Docker timeout):** Exit `0` in `283.65 s` wall (`240.17 s` user, `2.49 s` sys, `2.39T` instructions vs `3.26T` prior; `form 110`: `73.5 s`). Upper check finished at `278.3 s` (`19,436` million pairs, `p_c <= 10627/16384`); lower check finished at `283.5 s` (`window 19: drift <= -2.92e-04`, `rounding error <= 1e-12`, `p_c >= 0.6383895874023438`). Peak memory footprint `1,158,071,784 B` (`1.08 GiB`).
- **Speedup changes (zero mathematical or witness changes):** Kept `np.einsum`, replaced `np.c_` with preallocated `append_cols2`, cached `(nd_list, sz)` in `items_of` (cleared on `s.c.clear()` and per `verify()`), cached `sup_late` by `(id(a), id(b))` cleared per `verify()`, hoisted `BC`/`BA` in `late()` into `open_balls`, skipped empty `not neg.any()` / `ok.all()` / `not b.any()` branches, and raised `WORD` cache `3000 -> 6000` and local `Family.data` cache `120 -> 200` (gap families kept at `120`).
- **Exact stdout:** `{"interval": ["83675/131072", "10627/16384"]}`.
- **Exact claim check (`physics_claim.py`):** `certified: the run's interval [83675/131072, 10627/16384] lies inside the claimed [83675/131072, 10627/16384] (exact rational comparison)`.
- **File size & static check:** `run.py` is `53,700 B` (`<= 200 KB`), zero forbidden imports (`base64`, `fractions`, `itertools`, `json`, `numpy`, `os`, `sys`, `time`, `zlib`), passes `python -W error -m py_compile` and `tools/physics_evidence_check.py`.

## Credits, references, and disclosure

- **Prior Left to Solve PRs:** `#345150` (`FMP-engineer`, commit `ec9be23d01`, Apache-2.0 verifier code, witness data, and proof structure), `#343262` (`qadmium`, commit `72d571f438c1c704811cef8d75ea5463aba18388`, Apache-2.0 original witness and infinite-chain cone-flux method), `#339834`, `#332834`, and `#373929` (`mohui666`, stronger separate lower bound `0.64348`).
- **Literature:** Holley and Liggett (1978); Liggett (1995), *Ann. Appl. Probab.* 5, 613–636; Balister, Bollobás and Stacey (1993, 1994); Belitsky and Ritchie (2006), *J. Stat. Phys.* 122, 279–302; Couronné (2023), arXiv:2308.11259; Jensen (1999) numerical estimate.
- **Tools and model:** Generated and verified using Antigravity with model `Gemini Helium (XHigh)`, Python (`numpy`, standard library only), and Left to Solve's local format/claim checkers (`physics_evidence_check.py`, `physics_claim.py`).
