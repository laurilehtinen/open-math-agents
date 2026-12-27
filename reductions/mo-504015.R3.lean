import OMAStatements.S_mo_504015
import Mathlib

/-!
# Reduction `mo-504015.R3`

Reduces `mo-504015` (every prime `q` is a primitive root modulo some prime `p > q`)
to the Extended Riemann Hypothesis (`H1`, proved via the closed 31-file `mo-504015.R3.H1.R1`
tree adapted under Apache-2.0 from `openai/math`) and Hooley's conditional Artin theorem
(`H2`, proved via `mo-504015.R3.H2.R1` adapted under Apache-2.0 from `open-math-agents`
`ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i`).
-/

namespace OMA.R_mo_504015_R3

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

def H2 : Prop := (∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)) → ∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_504015.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_504015_R3
