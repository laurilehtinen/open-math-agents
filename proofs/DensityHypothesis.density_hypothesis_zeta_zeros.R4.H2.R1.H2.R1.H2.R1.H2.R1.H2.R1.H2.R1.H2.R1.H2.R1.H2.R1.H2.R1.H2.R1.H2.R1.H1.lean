import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0),
combined with an original Lean 4.33.1 Jensen-formula / Mellin-Gamma bridge
(`DensityBridge.density_hypothesis_of_RH`) proving `DensityHypothesis.density_hypothesis_zeta_zeros`
from `RiemannHypothesis`. This closed atomic reduction tree partitions the proof into
15 reductions and 16 leaf proofs, each <= 460 KB, with all `scl`/`pulse_bound`/`generic_point`
tactics replaced by pure Mathlib proofs.
-/

theorem OMA.solution : OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ _ _ _ _ H hm sq _ _ s => OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.fence_square H hm sq s
