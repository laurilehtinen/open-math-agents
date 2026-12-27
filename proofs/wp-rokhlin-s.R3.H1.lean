import OMAReductions.R_wp_rokhlin_s_R3
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wp-rokhlin-s.R3. -/
open scoped Classical Topology ENNReal
theorem OMA.solution : OMA.R_wp_rokhlin_s_R3.H1 := by
  exact fun T => OAI.Rokhlin.timeMap_zero T
