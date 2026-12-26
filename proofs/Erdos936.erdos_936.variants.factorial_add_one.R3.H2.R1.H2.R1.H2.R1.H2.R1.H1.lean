import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H2_R1_H2_R1_H2_R1_H2_R1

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

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence.Schanuel
theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    (K : Subfield ℂ) [NumberField K] (h : Complex.I ∈ K) :
    ∃ H : ColdPrice K, ArchOnly H ∧ H.tpUpper := by
  obtain ⟨v', ht', hv', hf⟩ := hp K h
  exact ⟨_, archOnly v' ht' hv' hf, tpUpper v' ht' hv'⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_of_heightObstruction
