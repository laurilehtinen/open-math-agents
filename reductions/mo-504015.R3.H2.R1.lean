import OMAReductions.R_mo_504015_R3
import Mathlib

/-!
# Reduction `mo-504015.R3.H2.R1`

Splits Hooley's conditional Artin theorem for `mo-504015` into:
* `H1`: the two ERH-conditional Dedekind von Mangoldt analytic estimates (effective Chebyshev upper
  bound and Prime Ideal Theorem asymptotic for every number field `K`), proved in
  `proofs/mo-504015.R3.H2.R1.H1.lean` (<= 350 KB), and
* `H2`: Hooley's Kummer-degree, Selberg-sieve, and density-to-existence deduction of `mo-504015`
  from `H1` and `ERH`, proved in `proofs/mo-504015.R3.H2.R1.H2.lean` (<= 220 KB).
-/

open NumberField Filter Finset Ideal
open scoped Topology NumberField

namespace OMA.R_mo_504015_R3_H2_R1

def H1 : Prop := (∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], (∀ Z : ℂ → ℂ, (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s) → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) → ∀ x : ℕ, 4 ≤ Real.log x → ∑ n ∈ Icc 1 x, (∑' u : {u : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} × ℕ // absNorm u.1.val ^ (u.2 + 1) = n}, Real.log (absNorm u.val.1.val)) ≤ (8 / 3 : ℝ) * x + C * Real.sqrt x * (Real.log x) ^ 2 * (Real.log (discr K).natAbs + Module.finrank ℚ K)) ∧ (∀ (K : Type) [Field K] [NumberField K], (∀ Z : ℂ → ℂ, (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s) → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) → Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (∑' u : {u : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} × ℕ // absNorm u.1.val ^ (u.2 + 1) = n}, Real.log (absNorm u.val.1.val))) / N) atTop (𝓝 1))

def H2 : Prop := ((∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], (∀ Z : ℂ → ℂ, (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s) → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) → ∀ x : ℕ, 4 ≤ Real.log x → ∑ n ∈ Icc 1 x, (∑' u : {u : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} × ℕ // absNorm u.1.val ^ (u.2 + 1) = n}, Real.log (absNorm u.val.1.val)) ≤ (8 / 3 : ℝ) * x + C * Real.sqrt x * (Real.log x) ^ 2 * (Real.log (discr K).natAbs + Module.finrank ℚ K)) ∧ (∀ (K : Type) [Field K] [NumberField K], (∀ Z : ℂ → ℂ, (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s) → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) → Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (∑' u : {u : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} × ℕ // absNorm u.1.val ^ (u.2 + 1) = n}, Real.log (absNorm u.val.1.val))) / N) atTop (𝓝 1))) → (∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)) → ∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1

theorem main : H1 → H2 → OMA.R_mo_504015_R3.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_mo_504015_R3_H2_R1
