import OMAStatements.S_mo_262396
import Mathlib

/-!
# Reduction `mo-262396.R2`

Reduces `mo-262396` (`∃ X, ∀ x ≥ X, Li x ≤ π(x) → x ≤ ϑ(x)`) to:
* `H1`: `_root_.RiemannHypothesis` (proved in the closed 31-file reduction tree `mo-262396.R2.H1.R1.*`),
* `H2`: `_root_.RiemannHypothesis → type_of% @OMA.S_mo_262396.main`,
  proved in `proofs/mo-262396.R2.H2.lean`.
-/

namespace OMA.R_mo_262396_R2

def H1 : Prop := _root_.RiemannHypothesis

def H2 : Prop := _root_.RiemannHypothesis →
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      OMA.S_mo_262396.Li x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) → x ≤ OMA.S_mo_262396.theta x

theorem main : H1 → H2 → type_of% @OMA.S_mo_262396.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_262396_R2
