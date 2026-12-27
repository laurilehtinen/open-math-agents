import OMAReductions.R_wpc_restriction_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-restriction-conjecture.R2. -/

open MeasureTheory
open scoped Classical ENNReal RealInnerProductSpace Pointwise

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n hn p hp
  have hSR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture :=
    OAI.Analysis.Fourier.Restriction.localSmoothing_sphericalRestrictionConjecture
      OAI.Analysis.Fourier.LocalSmoothing.euclidean_local_smoothing
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hcrit : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < p := by
    simpa [OAI.Analysis.Fourier.LocalSmoothing.criticalExponent] using hp
  have hmix : ((n : ℝ) + 1) / ((n : ℝ) - 1) *
      OAI.Analysis.Fourier.Restriction.conjugateExponent ∞ < p := by
    rw [OAI.Analysis.Fourier.Restriction.conjugateExponent, if_pos rfl, mul_one]
    have hle : ((n : ℝ) + 1) / ((n : ℝ) - 1) ≤ 2 * (n : ℝ) / ((n : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    exact hle.trans_lt hp
  have hp_pos : (0 : ℝ) < p := by
    have h2 : (2 : ℝ) < 2 * (n : ℝ) / ((n : ℝ) - 1) := by
      rw [lt_div_iff₀ hden]; linarith
    linarith
  obtain ⟨C, hC_pos, hC⟩ := hSR n hn ∞ (by simp) p hcrit hmix
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩
  intro f M hf hbound
  let g : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ω => if h : ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 then f ⟨ω, h⟩ else 0
  have hg_meas : Measurable g := by
    have hEmb : MeasurableEmbedding
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) :=
      MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
    have hfeq : g = Function.extend Subtype.val f (0 : EuclideanSpace ℝ (Fin n) → ℂ) := by
      funext ω
      by_cases h : ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      · change (if h' : ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 then f ⟨ω, h'⟩ else 0) = _
        rw [dif_pos h]
        exact (Subtype.val_injective.extend_apply f (0 : EuclideanSpace ℝ (Fin n) → ℂ) ⟨ω, h⟩).symm
      · change (if h' : ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 then f ⟨ω, h'⟩ else 0) = _
        rw [dif_neg h]
        have hn' : ¬ ∃ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (a : EuclideanSpace ℝ (Fin n)) = ω := fun ⟨a, ha⟩ => h (ha ▸ a.2)
        exact (Function.extend_apply' f (0 : EuclideanSpace ℝ (Fin n) → ℂ) ω hn').symm
    rw [hfeq]
    exact hEmb.measurable_extend hf measurable_const
  have hg_bound : ∀ ω, ‖g ω‖ₑ ≤ (M : ENNReal) := by
    intro ω
    dsimp [g]
    split_ifs with h
    · rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (hbound ⟨ω, h⟩)).trans_eq ENNReal.ofReal_coe_nnreal
    · simp
  have hg_eLp : eLpNorm g ∞ (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ (M : ENNReal) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall hg_bound)
  have hg_mem : MemLp g ∞ (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    ⟨hg_meas.aestronglyMeasurable, hg_eLp.trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨hExt_mem, hExt_le⟩ := hC g hg_mem
  have heq : ∀ x : EuclideanSpace ℝ (Fin n),
      OMA.S_wpc_restriction_conjecture.extension n f x =
        OAI.Analysis.Fourier.Restriction.sphericalExtension g ((2 * Real.pi) • x) := by
    intro x
    unfold OMA.S_wpc_restriction_conjecture.extension
      OAI.Analysis.Fourier.Restriction.sphericalExtension
      OAI.Analysis.Fourier.Restriction.sphereMeasure
    have hcont : Continuous (fun ω : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (Complex.I * ((inner ℝ ((2 * Real.pi) • x) ω : ℝ) : ℂ))) := by
      fun_prop
    have haesm : AEStronglyMeasurable
        (fun ω : EuclideanSpace ℝ (Fin n) =>
          Complex.exp (Complex.I * ((inner ℝ ((2 * Real.pi) • x) ω : ℝ) : ℂ)) * g ω)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) :=
      hcont.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable
    rw [integral_map measurable_subtype_coe.aemeasurable haesm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have hgw : g (ω : EuclideanSpace ℝ (Fin n)) = f ω := dif_pos ω.2
    dsimp only
    rw [hgw, real_inner_smul_left, mul_comm]
    congr 2
    push_cast
    ring
  have hscale :
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) =>
          OAI.Analysis.Fourier.Restriction.sphericalExtension g ((2 * Real.pi) • x))
        (ENNReal.ofReal p) volume ≤
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume := by
    let c : ℝ := 2 * Real.pi
    have hc_gt1 : (1 : ℝ) < c := by dsimp [c]; linarith [Real.pi_gt_three]
    have hc_pos : (0 : ℝ) < c := by linarith
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hq0 : ENNReal.ofReal p ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero]; linarith
    have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop,
        ENNReal.toReal_ofReal hp_pos.le]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    have hsm : Measure.map (fun x : EuclideanSpace ℝ (Fin n) => c • x) volume =
        ENNReal.ofReal (|c⁻¹| ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) • volume := by
      ext s hs
      rw [Measure.map_apply (continuous_const_smul c).measurable hs, Measure.smul_apply, smul_eq_mul]
      have hpre : (fun x : EuclideanSpace ℝ (Fin n) => c • x) ⁻¹' s = c⁻¹ • s := by
        ext x
        simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc_ne), inv_inv]
      rw [hpre, Measure.addHaar_smul, abs_pow]
    have hmeas_ext : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ^ p)
        (Measure.map (fun x : EuclideanSpace ℝ (Fin n) => c • x) volume) := by
      rw [hsm]
      exact (hExt_mem.aestronglyMeasurable.enorm.pow_const p).smul_measure _
    calc
      ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g (c • x)‖ₑ ^ p ∂volume
          = ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ^ p
              ∂Measure.map (fun x : EuclideanSpace ℝ (Fin n) => c • x) volume :=
            (lintegral_map' hmeas_ext (continuous_const_smul c).measurable.aemeasurable).symm
      _ = ENNReal.ofReal (|c⁻¹| ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) *
            ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ^ p ∂volume := by
            rw [hsm, lintegral_smul_measure, smul_eq_mul]
      _ ≤ 1 * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ^ p ∂volume := by
            refine mul_le_mul' ?_ le_rfl
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            have hinv_le : |c⁻¹| ≤ 1 := by
              rw [abs_of_pos (inv_pos.mpr hc_pos)]
              exact inv_le_one_of_one_le₀ hc_gt1.le
            exact pow_le_one₀ (abs_nonneg _) hinv_le
      _ = ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ^ p ∂volume :=
            one_mul _
  calc
    eLpNorm (OMA.S_wpc_restriction_conjecture.extension n f) (ENNReal.ofReal p) volume
        = eLpNorm (fun x => OAI.Analysis.Fourier.Restriction.sphericalExtension g ((2 * Real.pi) • x))
            (ENNReal.ofReal p) volume := by
          congr 1; funext x; exact heq x
    _ ≤ eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume :=
          hscale
    _ ≤ ENNReal.ofReal C * eLpNorm g ∞ (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
          hExt_le
    _ ≤ ENNReal.ofReal C * (M : ENNReal) :=
          mul_le_mul' le_rfl hg_eLp
