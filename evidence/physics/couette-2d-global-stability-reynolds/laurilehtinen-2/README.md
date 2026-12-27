# 2D plane Couette flow is globally stable through Reynolds number 530

Problem: https://lefttosolve.com/physics/p/couette-2d-global-stability-reynolds

For the streamwise period $L = 1659/1000$ (full gap, full wall-velocity difference, $Re = 1/\nu$), `run.py` certifies

$$0 \le \kappa(1659/1000) \le 1/530.$$

That is: for every $0 < Re \le 530$ and every initial perturbation $u_{\mathrm{in}} \in H$, the Leray--Hopf solution satisfies $\|u(t)\|_{L^2} \to 0$. Nothing is claimed for $Re > 530$, and whether $Re_G(L)$ is finite remains open.

This strictly improves the best open enclosures on this problem: `1/529` (PR #355265, MarcinSiennicki), `128/67463` (PR #343910, FMP-engineer), `64/33731` (PR #329287, MarcinSiennicki), `1/200` (PR #377340, coracle-us), and my earlier PR #244117 (`1/310`).

`python3 -I run.py` uses Python 3.12 and NumPy, with no network access. It prints `{"interval": ["0", "1/530"]}` on its last stdout line only after every exact-rational, integer, and outward-rounded ball-arithmetic check has passed.

## Provenance and attribution (Apache-2.0)

**The verifier is unchanged.** Outside the module docstring and the embedded `PAYLOAD` string, `run.py` is byte for byte the verifier of [MarcinSiennicki, PR #355265](https://github.com/lefttosolve2/open-math-agents/pull/355265), which is byte for byte the program of [Lemonum1, PR #333242](https://github.com/lefttosolve2/open-math-agents/pull/333242). That program extends [treybeathard-jpg, PR #304796](https://github.com/lefttosolve2/open-math-agents/pull/304796), building on [rongou, PR #297779](https://github.com/lefttosolve2/open-math-agents/pull/297779), [CharlyCst, PR #287355](https://github.com/lefttosolve2/open-math-agents/pull/287355), [jaykobdetar, PR #265549](https://github.com/lefttosolve2/open-math-agents/pull/265549), and [moussan, PR #271386](https://github.com/lefttosolve2/open-math-agents/pull/271386). The basin cells originate from [magnusbjorklof, PR #324849](https://github.com/lefttosolve2/open-math-agents/pull/324849) as continued in PR #329287. All are Apache-2.0.

The analytic reduction (induction across absorbing stages, symmetry reduction, Schur-complement certificate, horizontal/vertical tail deductions, local basin decay, a priori Cholesky error bound, explicit cover trees, and floating-point Bernstein checks with rigorous rounding bounds) is therefore theirs, documented in the READMEs of PR #304796, PR #333242, and PR #355265.

## What changed in the certificate data (`PAYLOAD`)

| Item | Change relative to PR #355265 ($R = 529$) |
| --- | --- |
| Local basin | Same mode profiles, $\eta_i$, $w_i$, cells, and $\delta = 1/50000$; every $\sigma_{c,i}$ multiplied by exact `1005/1000`, radius lowered to `h = 539/10000`. All 248 stress inequalities and harmonic budgets pass at $R = 530$. |
| Stages 1 and 2 | Unchanged (`R_j = 533 >= 530`). |
| Stages 3 and 4 | Same rows (`b, s, w, u, v, j, l, Fij`) as PR #355265; certified at `R_j = 530` with updated multipliers and locally split cover trees (`377 -> 383` and `702 -> 776` nodes). |
| Stages 5 to 8 | Same radii `b_j` and identity coefficients `Fij` as PR #355265, with re-optimised `(w, u, v, s, m_1, m_2)` profiles (`s_8 = 19.720`, keeping the `r = 0` diffusion form `E` strictly positive definite after `direct_entry` at `h = 539/10000`), updated `(rho, shift)` multipliers, and refined cover trees at `R_j = 530`. |

## The certified eight-stage chain

| Stage | Type | $R_j$ | Radius $b_j$ (rounded) | Rate $s_j$ | Caps $m_1, m_2$ | Nodes (tier 0 / 1 / 2) | Leaves |
| ---: | --- | ---: | ---: | ---: | --- | --- | ---: |
| 1 | absorbing | 533 | 0.18870 | 19.650 | none | full quadratic form | none |
| 2 | absorbing | 533 | 0.15187 | 19.126 | 0.0801 | 7 (2 / 5 / 0) | 6 |
| 3 | absorbing | 530 | 0.11152 | 19.420 | 0.0994, 0.0504 | 383 (254 / 116 / 13) | 179 |
| 4 | absorbing | 530 | 0.07850 | 19.420 | 0.0936, 0.0486 | 776 (677 / 99 / 0) | 406 |
| 5 | absorbing | 530 | 0.07170 | 19.426 | 0.0729, 0.0380 | 879 (875 / 4 / 0) | 462 |
| 6 | absorbing | 530 | 0.06500 | 19.388 | 0.0706, 0.0388 | 1693 (1693 / 0 / 0) | 855 |
| 7 | absorbing | 530 | 0.06430 | 19.369 | 0.0676, 0.0365 | 1332 (1332 / 0 / 0) | 700 |
| 8 | direct entry into $I < h^2$, $h = 539/10000$ | 530 | none | 19.720 | 0.0697, 0.0403 | 1893 (1893 / 0 / 0) | 976 |

Total: 6963 certified moment nodes across 3584 cover-tree leaves.

## Method summary (how the search found the data; not part of the proof)

1. Scaling each cell parameter $\sigma_{c,i}$ by `1005/1000` and shrinking the local basin radius from `543/10000` to `539/10000` restored all 248 stress inequalities and harmonic budgets at $R = 530$ in `verify_basin`.
2. Holding the stage radii `b_j` of PR #355265 fixed avoided cascading radius growth across stages. Stages 5--8 were re-optimised sequentially (coupled to each updated predecessor stage) in floating point by squared-hinge-loss Adam on `(w, u, v, s)` with exact dual-vector matrix derivatives and automatic minimal feasible moment caps `(m_1, m_2)`, using a `rho = 0` ridge sweep and 8-neighbor `(rho, shift)` polish.
3. For Stage 8, pinning `s_8 = 19.720` kept the `r = 0` tail-reduced diffusion form `E` (modified by `direct_entry` at `h = 539/10000`) strictly positive definite (`pd = True`, minimum eigenvalue `+0.000501` on tier 0) while preserving nonnegative Schur-complement margins on all 721 seed nodes.
4. During certificate assembly, untouched nodes whose certified diagonal corner value satisfied `v_t^T Y_t v_t > 1e-6` were retained; remaining nodes were re-optimized with `tr(Y P)` multipliers rounded to multiples of `2^-20`; failing cover-tree leaves were subdivided along their widest axis using trilinearly interpolated `(rho, shift)` seeds and requiring strictly positive `v_t^T Y_t v_t`.

None of the floating-point search is trusted or included in `run.py`: `run.py` recomputes and certifies every matrix, tail bound, node inequality, cover-tree leaf, diffusion form, and basin stress inequality from scratch.

## Error analysis

Identical to PR #355265 / PR #333242 / PR #304796 because all verifier code is unchanged byte for byte:
- Exact rational `fractions.Fraction` arithmetic for all parameters, basin radii, stage Reynolds numbers, multipliers, and dyadic cover-tree domain geometry (`meets_ball`).
- Outward-rounded centered ball arithmetic (`class B`) for all mode profiles, inner products, stress bounds, and tail reductions, with explicit floating-point rounding pads (`EPS`, `PAD`).
- A priori Cholesky error bound (`pd_factor_apriori`, Higham Thm 10.3 with 32x safety margin) for node certification and explicit integer-matrix `Y_int` Schur certificates (`|entries| < 2^53`).
- Floating-point Bernstein positivity check (`BoxChecker`) with explicit `gamma(n_s)` and `gamma(n_t)` rounding-error deductions.

## Verification and limitations

- Standalone replay (`python -I Couette2Dv2/run.py`, Python 3.14 on Apple M5, single BLAS thread, no network): `EXIT=0`, `84.88 s` real / `43.62 s` user / `1.81 s` sys (`304.66B` instructions), max RSS `605,831,168 B` (`577.8 MiB`, peak footprint `700.4 MiB`), final stdout line `{"interval": ["0", "1/530"]}`.
- Negative controls: five damaged variants (`R = 531`, basin radius `543/10000`, zeroed Stage 5 node multipliers, truncated Stage 8 cover tree, smaller Stage 5 radius `b_5`) are all rejected by `verify_all_x`.
- Size: `run.py` is `159,794` bytes (SHA-256 `25db8f722006a848b73208e88977b5260bb15dcfc00d6057d352b394bc255207`); `claim.json` is `29` bytes (SHA-256 `230734780d164ba98dde690a86a662d6fab15aec0bc7700468c297d58bb96689`).
- Computer-assisted proof: depends on the inherited Apache-2.0 verifier and its documented analytic reductions. Prepared with AI assistance (`antigravity`, model `Gemini Helium (XHigh)`).
