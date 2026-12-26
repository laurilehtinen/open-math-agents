import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
