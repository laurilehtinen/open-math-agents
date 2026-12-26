# Spin-2 AKLT Model on the Square Lattice: Certified Enclosure `[1057e-35, 199/12500]`

`run.py` certifies the exact rational spectral-gap enclosure

$$\gamma \in \left[\,1057 \times 10^{-35},\; \frac{199}{12500}\,\right] = [1.057 \times 10^{-32},\; 0.01592]$$

for the spin-2 AKLT model on the square lattice ($\gamma = \liminf_{L \to \infty,\; L \text{ even}} \gamma_L$, normalized with one unit-coefficient spin-4 projector per edge):

- **Lower endpoint:** $\gamma_L \ge 1057 \times 10^{-35} = 1.057 \times 10^{-32}$ for all even $L \ge e^{46}$ — strictly improving the best prior certified lower endpoint $6.507 \times 10^{-33}$ (`#378741`) by **`+62.44%`** ($1.6244\times$).
- **Upper endpoint:** $\gamma_L \le 199/12500 = 0.01592$ for all even $L \ge 10^5$ — strictly improving the best prior certified upper endpoint $159227/10000000 = 0.0159227$ (`#378741`) by **`-2.7 \times 10^{-6}`**.

## Provenance and Attribution (Apache-2.0)

This certificate builds directly on and recomputes from scratch the Apache-2.0 verified certificates in `lefttosolve2/open-math-agents`:

- `#378741` (`chelindos-eng`) — finer rational log-ratio rounding, per-tiling Lemma Z budgets, `L0_EXP = 46`, `A_TOR = 16`, `Q_D = 41133/10000`, `M2 = 1833/5000`, `SIG1 = 6003/2500`, `THETA_E = 6945/10000`, and dressed-plaquette upper endpoint `159227/10000000`.
- `#376865` and `#344104` (`deronekokitakami-sudo`) — dressed-plaquette variational upper bound with exact integer exterior correlation boxes and 50 translation equalities; depth-table response bounds, Birkhoff-metric small-height chain contraction, weighted pass-5 column generation, and tiling recursion.
- `#344753` (`FMP-engineer`) — five-spin star gap $s \ge 23619/500000$ via exact elimination.
- `#329941` (`SamPetkov`), `#300677` (`treybeathard-jpg`), and Aronow & Lopatto (`arXiv:2611.00580`) — multiscale classical variance recursion, local ring checks, and spin-patch positive-definiteness reduction.

Every local ring check, exterior box, structure-factor walk bound, depth-table cell, five-spin star Bareiss PSD elimination, spin-patch PD certificate, pass-5 column-generation tree, and exact rational inequality is recomputed from scratch by `run.py` with no external data files or network calls.

## Summary of Changes Relative to `#378741`

Only 9 code lines (plus the recomputed 158-row depth-table initial proposal `TABLE`) differ from `#378741`'s `run.py`:

### 1. Upper Endpoint (`199/12500 = 0.01592`)

- Shifted the variational dressing parameter inside the same dressed-plaquette trial family $(1 - t H)\Phi - \sum_p D_p$ from $t = 33/40 = 0.825$ to **`T_DRESS = 337/400 = 0.8425`**, keeping the exact same `WORDS`, `EQS`, `EQ_DEN`, `ALPHA`, `COEF`, and `WALK` structure-factor certificate.
- Exact integer branch-and-bound maximization over the $2 \times 4$ block gives $\le -0.515881$ and over the $3 \times 3$ block certifies `float max 0.468120 <= need 0.468121` (`margin = +9.1 \times 10^{-7}`), passing `box_max_ok` in exact integer arithmetic at **`LAM = 199/12500 = 0.01592`**.

### 2. Lower Endpoint (`1057e-35 = 1.057e-32`)

- **Tighter pass-2 bridge half-width (`R2_MIN = 28`, `b2 = 57`, `h2 = 10`, `Q = 67`):**
  Lowers `R2_MIN` from `30` to `28` (reducing pass-3 side length $Q = b_2 + h_2$ from `70` to `67`, dropping $C_3$ from `16.5235` to `15.8903`, $-0.6332$ in the exponent). At `R2_MIN = 28`, the chain-contraction width check holds strictly with $m = 9$ (`def chain(H, m=9):` and `check(2 * R2_MIN + 1 >= 6 * 9 + 1)`, i.e., $57 \ge 55$, satisfying both the $6m - 1 = 53$ and $6m + 1 = 55$ bounds).
- **Exact `SUMS`, `CELLS` partition shift, and `lat = 0` table lookup:**
  - `SUMS = (35, 35), (34, 58), (58, 58)` (was `(35, 35), (35, 62), (62, 62)`): for `H >= H_TAB = 34`, every row $y$ satisfies $d_S + d_N = (y - 1) + (H + 1 - y) = H \ge 34$; for `H >= H_T2 = 58`, $d_S + d_N = H \ge 58$; and for every pass-2 bridge with half-width $r \ge 28$, $d_E + d_W = 2r + 2 \ge 58$.
  - Shifted the `t = 1, 2` horizontal bucket boundary in `CELLS` from `30` to `28` (keeping the exact same 158 cells with zero gaps and zero overlaps, checked by `len(rows) == len(CELLS) == len(set(CELLS))`), so `T2[:, d, 28]` reads a dedicated `b >= 28` bucket rather than being lumped with `b = 25`.
  - In `depth_cost(d, far, H, lat, four)`, bridges with `lat = 0` satisfy $r \ge R_{\min} = 44 \ge \mathrm{DM} = 42$ (with $d_E + d_W = 2r + 2 \ge 90 \ge 58$), so they look up `T1[:, d, 42]` (for $H < H_{T2}$) and `T2[:, d, 42]` (for $H \ge H_{T2}$), while pass-2 bridges (`lat = 1`, called only for $H \ge H_{T2}$) look up `T2[:, d, 28]`.
- **Tighter lateral decay rate (`QB = 7/5`):**
  Raised `QB` from `13/10` to `7/5` across `expand()`, `cell(..., lat=True)`, `Q7`, and `lateral(r, side)` ($2\,\mathrm{cost}_3(b) / (1 - 1/Q_B)$). All 158 cells of the recomputed `TABLE` pass the unmodified exact verification check `ratio < 1` (`largest ratio 0.99924`).
- **Tighter edge contraction (`THETA_E = 347/500 = 0.6940`):**
  Tightened from `6945/10000` to `6940/10000`, verified from scratch by `edge_theta` (boxes `[[1, 1, 1], [1, 1, 1], [1, 1, 1], [1, 9, 6147]]`), reducing `R_BASE` to `359557934527/9562500000` (`37.60083`).
- **Resulting lower-bound constants:**
  `W0 = 3.6019` (`H = 57`), `W2_low = 3.6019`, `W2_high = 3.4816`, `J2 = 0.3606`, `C1 = 7.27`, `C2 = 7.68`, `C3 = 15.8903`, `C4 = 10.1466`, `C5 = 3.7608`, `R5/R_BASE = 48.8616`, `P = 5519`, `Q = 67`, `h2 = 10`, `b2 = 57`, `STEPS2 = 735`, `STEPS3 = 5514`, `STEPS4 = 66`, `power = 33.7213`, `inv_gap_hi ~ 9.453599e+31`, certifying `1057e-35 * inv_gap_hi <= 1` in exact rational arithmetic.

## Verification and Resource Profile

- File size: `run.py` is `189,628 B` (`< 200 KB`), `claim.json` is `40 B`.
- Command: `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -I run.py` (stdlib + `numpy`, single thread, no network, no external files).
- Compile check: `python3 -W error -m py_compile run.py` passed cleanly.
- Local Apple M5 timing (Python 3.14, `numpy 2.5.5`): `169.46 s` wall (`161.20 s` user, `2.48 s` sys; `certify5` phase RSS `1569.9 MiB`, comparable to `#378741`'s `1.46 GiB` Docker RSS since zero array shapes or grid dimensions grew; macOS `ru_maxrss` reports `3.80 GiB` due to retained freed arenas).
- Final stdout line: `{"interval": ["1057e-35", "199/12500"]}`.
- Exact `fractions.Fraction` containment: `claim.json` equals the run output interval exactly.

## Tools and Model Disclosure

- Prepared using Antigravity (`Gemini Helium (XHigh)`) with Python 3.14, `numpy 2.5.5`, and `fractions.Fraction`.
