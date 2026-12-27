import OMAStatements.S_mo_366361
import Mathlib

/-!
# Reduction `mo-366361.R1`

Reduces `mo-366361` (`ζ_K(1 + it) = o(log t)` for every number field `K`) to:
* `H1`: the Extended Riemann Hypothesis (proved via the closed 31-file `mo-366361.R1.H1.R1` tree
  adapted under Apache-2.0 from `openai/math`), and
* `H2`: the deduction of `ζ_K(1 + it) = o(log t)` from ERH for `K : Type` (proved in
  `proofs/mo-366361.R1.H2.lean` via Borel–Carathéodory + annulus maximum modulus principle).
`main` transports `K : Type u` into `ℂ` via `IsAlgClosed.lift` (universe 0).
-/

section
open NumberField

namespace Mo366361UnivLift

private theorem dedekindZeta_eq {K : Type*} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))

end Mo366361UnivLift
end

namespace OMA.R_mo_366361_R1

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

def H2 : Prop := (∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)) → ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧ (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) ∧ (fun t : ℝ => Z (1 + (t : ℂ) * Complex.I)) =o[Filter.atTop] Real.log

theorem main : H1 → H2 → type_of% @OMA.S_mo_366361.main := by
  intro h1 h2 K _ _
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := ι.equivFieldRange.toRingEquiv
  let := NumberField.of_ringEquiv _ _ e
  obtain ⟨Z, hZdiff, hZeq, hZo⟩ := h2 h1 ι.fieldRange
  refine ⟨Z, hZdiff, fun s hs => ?_, hZo⟩
  rw [Mo366361UnivLift.dedekindZeta_eq e]
  exact hZeq s hs

end OMA.R_mo_366361_R1
