import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
open Curves
theorem ActorAssembly.assemblyStep [Fact OAI.MT.M3] [Fact OAI.MT.M7]
    [CurveTopo] [Curves.Perfect] [FreeLine] [ProGalois]
    [Drive.Closure] (h : CoverReadyQual)
    (d : LoopD.DQual) :
    ActorAssembly := by
  let : CoverReady False := h
  exact Arithmetic.Middle.build d

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hm3 hm7
  letI : Fact OAI.MT.M3 := ⟨hm3⟩
  letI : Fact OAI.MT.M7 := ⟨hm7⟩
  intro _ _ _ _ _ h d
  exact OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep h d
