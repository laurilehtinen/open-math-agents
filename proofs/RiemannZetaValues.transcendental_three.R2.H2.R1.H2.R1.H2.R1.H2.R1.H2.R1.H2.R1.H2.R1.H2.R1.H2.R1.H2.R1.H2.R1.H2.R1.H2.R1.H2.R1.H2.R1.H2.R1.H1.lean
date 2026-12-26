import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
theorem CurveCoord.assemblyStep : CurveCoord where
  coordinate {k A} _ _ _ _ {ι} x := by
    obtain ⟨P,hP⟩ := exists_projection_through ι {x}
    obtain ⟨y,rfl⟩ := hP x (Finset.mem_singleton_self x)
    have : Algebra.Etale A P.B := .of_isLocalizationAway P.s
    have h : HolIsoAt P.z (y.restrict A) := by
      rw [← (Sol.holIsoAt_restrict A y).comp_iff,
        show _ ∘ Sol.restrict A = P.B.z from funext (P.z_restrict)]
      exact P.B.holIsoAt_z ..
    obtain ⟨e,hx,he⟩ := h.exists_chart
    exact ⟨e,hx,P.t,fun z _ => congrFun he z⟩

end OAI.NumberTheory.Transcendence.Curves
end
theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep
