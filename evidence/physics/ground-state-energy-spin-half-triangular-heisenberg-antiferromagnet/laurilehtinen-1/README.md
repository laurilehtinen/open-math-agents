# Tightened certified enclosure for the spin-1/2 triangular Heisenberg antiferromagnet

This submission certifies the rigorous ground-state energy per site enclosure

```
e_0 in [-0.568445, -0.546894]
```

for the nearest-neighbour spin-1/2 Heisenberg antiferromagnet $H = \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ ($J = 1$, $\mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i$) on the infinite triangular lattice. It strictly tightens the prior `#353517` (`jjoshua2`) submission on both endpoints:

| Bound | `#353517` claim | `#353517` Docker run | This submission claim | Gain vs `#353517` claim (vs run) |
| --- | --- | --- | --- | --- |
| Lower | `-0.568454` | `-0.5684496` | `-0.568445` | `+9.0e-6` (`+4.6e-6`) |
| Upper | `-0.5468` | `-0.5468595` | `-0.546894` | `-9.4e-5` (`-3.45e-5`) |
| Width | `0.021654` | `0.0215901` | `0.021551` | `-1.03e-4` (`-3.91e-5`) |

This certifies a two-sided bound on $e_0$, not an exact solution.

## Exact changes relative to `#353517`

This verifier builds directly on the self-contained size-compliant checker in PR `#353517` (`evidence/physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/jjoshua2-1/run.py`, SHA-256 `681b22590031052082f912415da4ecdc34efbd65c8f6e340816d886962677106`), leaving the embedded ansatz data (`STRONG_X`, `DATA_L`, `GATE_F`, `GATE_V`, `GATE_G`), all geometry checks, and all certification inequalities unchanged. Four minimal edits are made:

1. **Lower-bound eigenvalue clip (`1e-6 -> 2e-6` in `shield`):** In the untrusted fixed-point proposal `shield(bas, A0, start, ROUNDS, RELAX, 2e-6)`, raising the spectral floor of $\log \rho_B$ from `1e-6 * w_max` to `2e-6 * w_max` halves the `e * exp(-l)` diagonal perturbation in `certify`, improving the certified lower endpoint from `-0.5684502` to `-0.5684431` (rounded outward to `-0.568445` to leave safety margin across BLAS implementations) at zero runtime cost.
2. **Upper-bound MPS sweep count (`(400, 5) -> (400, 10)` in `main`):** Increasing the untrusted strip DMRG proposal at bond dimension `D = 400` from 5 sweeps to 10 sweeps lowers the column energy from `-4.383168` to `-4.383458` and improves the certified upper endpoint from `-0.54685975` to `-0.5469000` (rounded outward to `-0.546894` to leave safety margin across BLAS implementations) with no increase in memory footprint and only modest runtime overhead. (Separately, a Cayley gradient test on `GATE_G` at `D = 400` confirmed `G` is already stationary along the preconditioned inner-energy gradient: `alpha = 0.002` gave `dE_in = -0.0005260`, `dE_out = +0.0005267`, net `+0.0000008`.)
3. **Removed `ctypes`:** `#353517` imported `ctypes` solely to call `malloc_trim(0)` inside `free()`. That import and call are removed so `run.py` uses only standard non-forbidden modules (`base64`, `decimal`, `fractions`, `gc`, `io`, `json`, `lzma`, `math`, `numpy`, `os`, `resource`, `sys`, `time`).
4. **Added `VECLIB_MAXIMUM_THREADS=1`:** Set alongside `OPENBLAS_NUM_THREADS`, `OMP_NUM_THREADS`, and `MKL_NUM_THREADS` before importing `numpy` for deterministic single-thread execution on macOS as well as Linux.

No change is made to `ROUNDS = 17`, `RELAX = [1.5, 1.5, 1.5, 1.5]`, `T = 77294/2^20`, `tol = 3e-8`, or any certified error allowance.

## Proof summary and error analysis

Both bounds remain completely self-contained and require no trust in any search or optimization step (`optimise`, `shield`, `STRONG_X`, `DATA_L`, `GATE_F`, `GATE_V`, `GATE_G` act solely as finite numerical proposals).

### Lower bound (conditional-entropy Gibbs variational certificate)

By translation, rotation, and reflection averaging of a large-torus ground state, the reduced density matrix $\rho_R$ depends only on the shape of $R$. Let $C$ be the 16-site cluster in `SITES` and $B = C \setminus \{(1,1)\}$. Because no site of $B$ is mapped into $B$ by the half-turn about $(1,1)$, weak monotonicity of von Neumann entropy (Lieb and Ruskai, 1973) gives $S(\rho_C) - S(\rho_B) \ge 0$. Adding zero-expectation overlap differences $X_j$ on $R_j$ minus $h_j(R_j)$ (averaged over the $D_3$ symmetries of $C$) preserves $\operatorname{tr}(K \rho_C) = e_0$, and replacing $L$ by its $D_3$ average $\langle L \rangle$ preserves $\operatorname{tr}((L - \langle L \rangle) \rho_B) = 0$. Therefore, for every $T > 0$, symmetric $X_j$, and symmetric $L$ on $B$,

$$e_0 \ge -T \ln \lambda_{\max}(Y), \qquad M = \operatorname{tr}_c \exp(-K/T + \langle L \rangle), \qquad Y_{ij} = M_{ij} \frac{\ell_i - \ell_j}{e^{\ell_i} - e^{\ell_j}}$$

in the eigenbasis of $L$ with eigenvalues $\ell_i$, by the Gibbs variational principle and concavity/homogeneity of $s \mapsto \operatorname{tr} \exp(-K/T + \ln s)$ (Lieb, 1973).

All rounding and representation errors are rigorously bounded in `certify`:
- Exact $D_3$ projector residual and Gram check bound the spin-adapted basis deviation (`max bas err = 6.29e-11`).
- Polar-factor residuals (`polar`), exact $\gamma_n$ product bounds, shifted exponent truncation (`top - 36`, tail $\le 10^{-15}$), degree-16 elementary exponential envelopes (`exp_poly`), and a `1e-5` safety reserve give the scalar exponent error `delta ≈ 1.016e-5` (`T * delta ≈ 7.5e-7`).
- Partial-trace error (`eps ≈ 4.64e-10`) propagates into the diagonal correction `e * exp_poly(-l)` of `Y` via operator monotonicity of the Fréchet derivative of $\ln$.
- `largest(y)` upper-bounds $\lambda_{\max}(Y)$ via a direct residual check $t I - Y - F F^T$, and the final logarithm uses `Decimal` precision 80 with outward rounding to a rational fraction floored at $10^{-7}$.

### Upper bound (infinite 8-row MPS strip with two-layer orthogonal seam gates)

The lattice is partitioned into strips of width $W = 8$ in the real $120^\circ$-rotated spin frame. Every strip carries an identical real infinite MPS of bond dimension `D = 400`, coupled across every seam by two layers of real orthogonal gates: $16 \times 16$ gates `f` on pairs of rows $(B, T)$ at columns $(2k, 2k+1)$ and $256 \times 256$ gates `G` on $(b, B, T, t)$ at columns $(2k+1, 2k+2)$.

All variational-energy errors are rigorously bounded in `certified_upper`:
- Each MPS tensor is polar-projected to an exact isometry (`isometry`, error `~8.4e-15`, charged `3 * eps` per use); gates are orthonormalized to $< 10^{-13}$.
- Transfer-channel fixed-point drift $\delta = \|T(\rho_0) - \rho_0\|_1$ (`~3.2e-13`) gives a finite-block decoupling bound $14.8 \sqrt{\delta} \approx 8.37 \times 10^{-6}$ per site.
- Contracting Pauli words of 6 and 10 spins tracks Frobenius rounding bounds at every step; SVD truncation of the 10-spin edge-$B$ weight matrix (`tol = 3e-8`, cut-off norm `~9.4e-6`) and gate-contraction error (`1e-6` per two columns) contribute `arithmetic error ≈ 5.9e-6` per site.
- Adding the seam and bulk bond energies plus all error allowances and ceiling-rounding to $10^{-7}$ yields a rigorous variational upper bound on $e_0$.

## Verification

- **Replay command:** `/usr/bin/time -l python -I run.py` (Apple M5, single thread via `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`).
- **Result:** Exit `0` in `106.64 s` wall (`96.75 s` user, `2.16 s` sys); lower end finished at `62.3 s` (`delta = 1.01588e-5`, `eps = 4.64255e-10`, floor `-0.5684430936`), upper end finished at `106.5 s` (`isometry error = 8.4e-15`, `drift = 3.1e-13`, `seam = -5.066184859`, `arithmetic error = 5.9e-6`, `finite blocks = 8.2e-6`, upper `-0.5469000`). Peak macOS RSS `3,446,800,384 B` (`3.21 GiB`; unchanged `D = 400` footprint versus `#353517`, which measured `1,567,076 KiB` RSS in Linux Docker).
- **Exact stdout:** `{"interval": ["-5684431/10000000", "-5469/10000"]}`.
- **Exact claim check (`physics_claim.py`):** `certified: the run's interval [-5684431/10000000, -5469/10000] lies inside the claimed [-113689/200000, -273447/500000] (exact rational comparison)`.
- **File size & static check:** `run.py` is `191,031 B` (`<= 200 KB`), SHA-256 `8f5b7adcec6b1d81445c592eece92a8ac825d86180ea7124858c5c6ec5a134b7`, zero `ctypes` or forbidden imports, passes `python -W error -m py_compile` and `tools/physics_evidence_check.py`.

## Credits, references, and disclosure

- **Prior Left to Solve PRs:** `#353517` (`jjoshua2`, verifier code, embedded overlap/gate data, and proof architecture; revisions also draw on `jjoshua2/open-problems` commit `309e4a4be4c5d113e2bc0c498e56fa310512209d`), `#346828` (`FMP-engineer`), `#334943` (`nobody519`), `#318511` (`titoreinaldo`), and `#296385` (`rongou`) for the strip-plus-seam-gates construction.
- **Literature:** Lieb and Ruskai (1973), *J. Math. Phys.* 14, 1938 (weak monotonicity); Lieb (1973), *Adv. Math.* 11, 267 (concavity of trace-exp); Poulin and Hastings (2011), *Phys. Rev. Lett.* 106, 080403; Fawzi, Fawzi and Scalet (2024), *J. Math. Phys.* 65, 032201; Kull, Schuch, Dive and Navascués (2024), arXiv:2212.03014.
- **Tools and model:** Generated and verified using Antigravity with model `Gemini Helium (XHigh)`, Python (`numpy`, standard library only), and Left to Solve's local format/claim checkers (`physics_evidence_check.py`, `physics_claim.py`).

- Re-triggered CI after GitHub HTTP 429 sparse-fetch failure on run `52011767784` (no code changes).
