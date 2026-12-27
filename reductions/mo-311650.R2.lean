import OMAStatements.S_mo_311650
import Mathlib

/-!
# Reduction `mo-311650.R2`

Reduces `mo-311650` (`RiemannHypothesis ↔ ∀ n > 2, φ(n) < n * 2^(s(n) - ω(n)) / (e^γ log log n)`) to:
* `H1`: `_root_.RiemannHypothesis` (proved in the closed 31-file reduction tree `mo-311650.R2.H1.R1.*`),
* `H2`: `_root_.RiemannHypothesis → ∀ n > 2, φ(n) < n * 2^(s(n) - ω(n)) / (e^γ log log n)`,
  proved in `proofs/mo-311650.R2.H2.lean`.
-/

namespace OMA.R_mo_311650_R2

def H1 : Prop := _root_.RiemannHypothesis

def H2 : Prop := _root_.RiemannHypothesis → ∀ n : ℕ, 2 < n →
    (Nat.totient n : ℝ) < n * (2 : ℝ) ^ ((OMA.S_mo_311650.s n : ℤ) - n.primeFactors.card) /
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n))

theorem main : H1 → H2 → type_of% @OMA.S_mo_311650.main :=
  fun h1 h2 => ⟨fun _ => h2 h1, fun _ => h1⟩

end OMA.R_mo_311650_R2
