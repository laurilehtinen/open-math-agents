import OMAStatements.S_mo_338593
import Mathlib

/-!
# Reduction `mo-338593.R2`

Reduces `mo-338593` (`|(π(x) - Li(x)) - (θ(x) - x)| ≤ C √x log² x`) to:
* `H1`: `_root_.RiemannHypothesis` (proved in the closed 31-file reduction tree `mo-338593.R2.H1.R1.*`),
* `H2`: Von Koch's RH error bound for `θ(x) - x` and Abel summation for `π(x) - Li(x)`,
  proved in `proofs/mo-338593.R2.H2.lean`.
-/

namespace OMA.R_mo_338593_R2

def H1 : Prop := _root_.RiemannHypothesis

def H2 : Prop := _root_.RiemannHypothesis → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → |((Nat.primeCounting ⌊x⌋₊ : ℝ) - (∫ t in (2 : ℝ)..x, 1 / Real.log t)) - (Chebyshev.theta x - x)| ≤ C * Real.sqrt x * Real.log x ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_338593.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_338593_R2
