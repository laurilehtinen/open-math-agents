import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n hn p α hp hα
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 1 := by linarith
  have hp2 : 2 ≤ p := by
    have hgt : (2 : ℝ) < 2 * (n : ℝ) / ((n : ℝ) - 1) := by
      rw [lt_div_iff₀ hden]; linarith
    linarith
  have hnonneg : 0 ≤ ((n : ℝ) - 1) / 2 - (n : ℝ) / p := by
    have hppos : 0 < p := by linarith
    have hmul : 2 * (n : ℝ) ≤ p * ((n : ℝ) - 1) := (div_le_iff₀ hden).mp hp
    have hdiv : (n : ℝ) / p ≤ ((n : ℝ) - 1) / 2 := by
      rw [div_le_div_iff₀ hppos (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith
  have hord : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p =
      ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p := by
    unfold OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
    rw [max_eq_right hnonneg]
    ring
  let ε : ℝ := α - OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsum : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε = α := by
    dsimp [ε]; ring
  obtain ⟨C, hC, hb⟩ :=
    OAI.Analysis.Fourier.LocalSmoothing.euclideanLocalSmoothing_negative
      OAI.Analysis.Fourier.LocalSmoothing.euclidean_local_smoothing hn hp2 (Or.inl hε)
  rw [hsum] at hb
  exact ⟨C, hC, hb⟩
