import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Transcendence/MixedTate, license Apache-2.0) with a brief bridge to FormalConjectures.Wikipedia.RiemannZetaValues.
This closed atomic reduction tree partitions the 649-module (~6.9 MB stripped)
proof of `RiemannZetaValues.transcendental_three` into 19 reductions and 20 leaf proofs,
each <= 460 KB and <= 290 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`GenericPoint`, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open Curves Curves.Tangent
theorem associator_kz : IsKZ associator := by
  let p := liPole (1 : ℂˣ)
  refine ⟨associator_traverse.shuffle,
    fun b => straight_letter clear_one b (by cases b <;> simp), ?_,
    ?_⟩
  · intro w
    change straight p w = (-1)^_ * straight p _
    have h : ∀ i, p i = 1 - p (!i) := by intro i; cases i <;> simp [p]
    calc
      _ = (Series.antipode (Series.relabel Bool.not (straight p))) w := by rw [← straight_dual clear_one _ h]
      _ = _ := by simp [dual]
  · refine ⟨fun w t => forward p t w,
      (fun ht => (traverse_forward clear_one ht).aug), ?_, ?_, forward_reg clear_one⟩
    · intro b w t ht
      have : p b = if b then 1 else 0 := by cases b <;> simp [p]
      rw [← this]
      exact forward_deriv_cons clear_one ht b w
    · intro w hw
      exact forward_tendsto_zero p w true (by grind) (by simp [p])

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1.H1 := @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.associator_kz
