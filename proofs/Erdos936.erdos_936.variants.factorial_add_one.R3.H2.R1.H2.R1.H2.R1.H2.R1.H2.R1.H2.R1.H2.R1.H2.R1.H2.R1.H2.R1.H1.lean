import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
This closed atomic reduction tree partitions the 506-module (~3.72 MB stripped)
proof of `Erdos936.erdos_936.variants.factorial_add_one` into 12 reductions and 13 leaf proofs,
each <= 450 KB and <= 260 local definitions per reduction.
(The `diag_bound` tactic / `Bound.lean` and all `set_option`, `attribute`,
`notation`, and disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open WireGeometry Diagonal
theorem assemblyStepBlock [Fact OAI.ABC._milestoneProp_6] [PriceGeometry] [MetricResults] [NoCrossing] :
    BlockObstruction := by
  obtain ⟨d, hd, hnt⟩ := Square.nonTree
  exact obstruction fun _ _ _ p => MetricResults.plane _ hd hnt p

end OAI.NumberTheory.Transcendence.Tensor.Tropical
theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hm6 hm7
  letI : Fact OAI.ABC._milestoneProp_6 := ⟨hm6⟩
  letI : Fact OAI.ABC._milestoneProp_7 := ⟨hm7⟩
  exact fun _ _ _ => OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
