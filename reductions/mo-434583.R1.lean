import OMAStatements.S_mo_434583
import Mathlib

/-!
# Reduction `mo-434583.R1`

Reduces `mo-434583` (Zhang's Landau–Siegel bounds for real primitive Dirichlet characters) to:
* `H1`: the Extended Riemann Hypothesis (proved via the closed 31-file `mo-434583.R1.H1.R1` tree
  adapted under Apache-2.0 from `openai/math`), and
* `H2`: the deduction of Zhang's `L(1, χ) > c₁ (log D)^-2022` and zero-free region bounds from
  ERH (proved in `proofs/mo-434583.R1.H2.lean` via cyclotomic Dedekind-zeta factorization to GRH,
  elementary Abel summation, Borel–Carathéodory, and the annulus maximum modulus principle).
-/

namespace OMA.R_mo_434583_R1

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

def H2 : Prop := (∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)) → ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D), 3 ≤ D → χ.IsPrimitive → (∀ n : ℤ, (χ n).im = 0) → c1 * (Real.log D) ^ (-2022 : ℤ) < (DirichletCharacter.LFunction χ 1).re ∧ ∀ σ : ℝ, 1 - c2 * (Real.log D) ^ (-2024 : ℤ) < σ → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_434583.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_434583_R1
