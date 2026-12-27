import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
This closed atomic reduction tree partitions the 649-module (~6.72 MB stripped)
proof into 15 reductions and 16 leaf proofs, each <= 460 KB and <= 60 local
definitions per reduction. The `scl` tactic / `Arith.Scl.*` and `generic_point`
modules were replaced with direct Mathlib proofs, and all disallowed `set_option`,
`attribute`, `notation`, and `@[...]` directives were replaced with plain Lean 4.33.1.
-/

theorem OMA.solution : OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  ⟨OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled, OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled⟩
