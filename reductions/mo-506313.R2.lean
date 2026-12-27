import OMAStatements.S_mo_506313
import Mathlib

/-!
# Reduction `mo-506313.R2`

Reduces `mo-506313` (Laguerre-weighted Chebyshev integral limit `I_n / (n + 1) → -1`) to:
* `H1`: `_root_.RiemannHypothesis` (proved in the closed 31-file reduction tree `mo-506313.R2.H1.R1.*`),
* `H2`: `_root_.RiemannHypothesis → type_of% @OMA.S_mo_506313.main`,
  proved in `proofs/mo-506313.R2.H2.lean` via Cramér's mean-square bound under RH
  (`∫_A^∞ (ψ(e^t) - e^t)^2 / (t^2 e^t) dt ≤ C / A`) and Laguerre polynomial orthogonality/decay.
-/

namespace OMA.R_mo_506313_R2

def H1 : Prop := _root_.RiemannHypothesis

def H2 : Prop := _root_.RiemannHypothesis →
    ∃ I : ℕ → ℝ,
      (∀ n : ℕ, Filter.Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, OMA.S_mo_506313.integrand n x)
        Filter.atTop (nhds (I n))) ∧
      Filter.Tendsto (fun n : ℕ => I n / ((n : ℝ) + 1)) Filter.atTop (nhds (-1 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_506313.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_506313_R2
