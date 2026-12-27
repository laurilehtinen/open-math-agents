import OMAReductions.R_wp_bochner_riesz_conjecture_R2
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wp-bochner-riesz-conjecture.R2. -/
open scoped Classical Topology ENNReal RealInnerProductSpace
theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R2.H1 := by
  exact OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity
