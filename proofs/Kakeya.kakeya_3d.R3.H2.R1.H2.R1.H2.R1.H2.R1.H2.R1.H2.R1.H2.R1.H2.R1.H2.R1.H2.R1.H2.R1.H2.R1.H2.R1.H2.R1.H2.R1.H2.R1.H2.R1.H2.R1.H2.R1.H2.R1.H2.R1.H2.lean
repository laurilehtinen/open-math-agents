import OMAReductions.R_Kakeya_kakeya_3d_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see Kakeya.kakeya_3d.R3. -/
open MeasureTheory
open scoped RealInnerProductSpace ENNReal EuclideanGeometry
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro S hS
  have h := OAI.MeasureTheory.Kakeya.kakeya 3 (by norm_num) S (by
    intro ω hω
    obtain ⟨a, ha⟩ := hS ω hω
    refine ⟨a + (1 / 2 : ℝ) • ω, ?_⟩
    rintro y ⟨t, ⟨ht0, ht1⟩, rfl⟩
    apply ha
    refine ⟨t + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
    module)
  simpa using h
