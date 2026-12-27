import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
open scoped Classical Topology ENNReal RealInnerProductSpace
theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact fun _ A v w => OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_bilinear_sum A v w
