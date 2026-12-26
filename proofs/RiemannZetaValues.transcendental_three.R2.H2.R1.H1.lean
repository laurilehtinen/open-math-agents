import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H2_R1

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
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix MatrixApprox Mobile Arith PolyAction Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)
open Engine
theorem DRigid.assemblyStep [Closure] (sc : EngineScales)
    (law : WorldLaw) (control : ControlLaw) : DRigid := by
  intro K _ ι _ _ V hv hc d p
  obtain ⟨k, hk⟩ := supply_rho sc hv p 0
  unfold WorldLaw at law
  unfold ControlLaw at control
  filter_upwards [eventually_ge_atTop ((d+2)^k), law, control] with s hs hw hctrl
  obtain ⟨_, _, B₀, _, _, sup⟩ := hk d s hs
  filter_upwards [eventually_ge_atTop B₀] with B hB
  obtain ⟨J, _, _, _, w, e, input, u, good, _⟩ := sup B hB
  apply hctrl _ _ _ _ _ (continuous_rho hc d s p)
  rw [← e]
  apply hw _ _ _ _ _ _ _ input
  obtain ⟨T, π, h⟩ := good
  exact ⟨T, π, u, h⟩

end OAI.NumberTheory.Transcendence.LoopD
end
theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H2_R1.H1 := @OAI.NumberTheory.Transcendence.LoopD.DRigid.assemblyStep
