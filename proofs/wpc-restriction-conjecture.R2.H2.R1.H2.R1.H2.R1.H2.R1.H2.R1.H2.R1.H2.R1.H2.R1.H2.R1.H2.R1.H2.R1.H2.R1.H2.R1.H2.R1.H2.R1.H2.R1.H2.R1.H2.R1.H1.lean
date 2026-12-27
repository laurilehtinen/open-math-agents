import OMAReductions.R_wpc_restriction_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-restriction-conjecture.R2. -/
open scoped Classical Topology ENNReal RealInnerProductSpace
theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact fun _ _ _ h hab => OAI.Analysis.PDE.Dirichlet.exists_norm_bound_mono h hab
