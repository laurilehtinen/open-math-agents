import OMAReductions.R_wp_rokhlin_s_R3_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wp-rokhlin-s.R3. -/
open scoped Classical Topology ENNReal
theorem OMA.solution : OMA.R_wp_rokhlin_s_R3_H2_R1_H2_R1_H2_R1.H1 := by
  exact fun _ _ μ _ T hT hmix k hk => OAI.Rokhlin.mixing_all_finite_orders μ T hT hmix k hk
