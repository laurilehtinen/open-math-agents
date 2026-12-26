import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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


theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hm1 hm9 hm10 hm11 hm12 hm13 hm14 hm15
  have hArith := @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep
  have hPrice := @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep
  have hMetric := @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep
  have hHost := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep
  have hNames := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep
  have hPanels := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep hNames
  have hOpen := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep
  have hSparse := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep
  have hComp := @hm12 hPanels hOpen hSparse hm14
  have hNum := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep
  have hMeso := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep hNum
  have hPhaseA := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep hSparse hMeso
  have hPhaseB := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep
  have hNoCross := hm11 hHost hm13 hComp hPhaseA hPhaseB
  have hBlock := @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock hPrice hMetric hNoCross
  have hRobust := @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep hBlock
  have hLaurent := @OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assemblyStep hArith hRobust
  have hCore := @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep hLaurent
  have hStrong := @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep hCore
  have hSensor := @hm15 hStrong
  have hCompiler := @hm9 hSensor
  have hMobile := @hm10 hCompiler
  have hScales := @OAI.NumberTheory.Transcendence.LoopD.WorldScales.assemblyStep
  have hWorld := @OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assemblyStep hMobile hScales
  have hReach := @OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assemblyStep
  have hControl := hm1 hReach
  exact ⟨hWorld, hControl⟩
