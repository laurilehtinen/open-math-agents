import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.KLS.Sobolev.SobolevApproximation ===
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
omit [NeZero d] in
private lemma exists_smooth_cutoff
    {K Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ η : (EuclideanSpace ℝ (Fin d)) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ K, η x = 1) ∧
      tsupport η ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) (s := Metric.thickening δ K) (t := K)
      isOpen_thickening hK.isClosed (self_subset_thickening hδ_pos K) with
    ⟨η, hη_smooth, hη_range, hη_support, hη_one_iff⟩
  refine ⟨η, contMDiff_iff_contDiff.mp hη_smooth, ?_, hη_range, ?_, ?_⟩
  · apply HasCompactSupport.intro' (K := Metric.cthickening δ K)
    · exact hK.cthickening (r := δ)
    · simpa using (isClosed_cthickening : IsClosed (Metric.cthickening δ K))
    · intro x hx
      have hxt : x ∉ tsupport η := by
        intro hxt
        have hx_closure : x ∈ closure (Metric.thickening δ K) := by
          rw [tsupport, hη_support] at hxt
          exact hxt
        exact hx ((Metric.closure_thickening_subset_cthickening δ K) hx_closure)
      exact image_eq_zero_of_notMem_tsupport hxt
  · intro x hx
    exact (hη_one_iff x).1 hx
  · rw [tsupport, hη_support]
    exact Metric.closure_thickening_subset_cthickening δ K |>.trans hδΩ
private lemma memW01p_of_global_approx_supported
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} {u : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hw : MemW1pWitness p u Ω)
    (φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφ_compact : ∀ n, HasCompactSupport (φ n))
    (hφ_sub : ∀ n, tsupport (φ n) ⊆ Ω)
    (hφ_fun :
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p (volume.restrict Ω))
        atTop (nhds 0))
    (hφ_grad :
      ∀ i : Fin d, Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        p (volume.restrict Ω)) atTop (nhds 0)) :
    MemW01p p u Ω := by
  let _ := (inferInstance : NeZero d)
  exact ⟨hw.memW1p, hw, φ, hφ_smooth, hφ_compact, hφ_sub, hφ_fun, hφ_grad⟩
omit [NeZero d] in
theorem zero_outside_of_tsupport_subset
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hsub : tsupport f ⊆ Ω) {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∉ Ω) :
    f x = 0 := by
  by_cases hfx : f x = 0
  · exact hfx
  · exfalso
    exact hx (hsub (subset_tsupport f (mem_support.mpr hfx)))
theorem fderiv_apply_zero_outside_of_tsupport_subset
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsub : tsupport f ⊆ Ω) {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∉ Ω) (i : Fin d) :
    (fderiv ℝ f x) (EuclideanSpace.single i 1) = 0 := by
  let _ := (inferInstance : NeZero d)
  let _ := hf
  apply zero_outside_of_tsupport_subset
    (Ω := Ω)
    (f := fun y => (fderiv ℝ f y) (EuclideanSpace.single i 1))
  · exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))).trans hsub
  · exact hx
public noncomputable def zeroExtend_memW1pWitness_p
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {v : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hv : MemW01p (ENNReal.ofReal p) v Ω)
    (hw : MemW1pWitness (ENNReal.ofReal p) v Ω) :
    MemW1pWitness (ENNReal.ofReal p) (Ω.indicator v) Set.univ := by
  classical
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  let hw₀ : MemW1pWitness (ENNReal.ofReal p) v Ω := Classical.choose hv.2
  let hExφ := Classical.choose_spec hv.2
  let φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ := Classical.choose hExφ
  have hφspec := Classical.choose_spec hExφ
  have hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) := hφspec.1
  have hφ_compact : ∀ n, HasCompactSupport (φ n) := hφspec.2.1
  have hφ_sub : ∀ n, tsupport (φ n) ⊆ Ω := hφspec.2.2.1
  have hφ_fun :
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) := hφspec.2.2.2.1
  have hφ_grad :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw₀.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0) := hφspec.2.2.2.2
  let G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun x =>
    WithLp.toLp 2 fun i => Ω.indicator (fun y => hw.weakGrad y i) x
  refine
    { memLp := ?_
      weakGrad := G
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · simpa using
      (MeasureTheory.memLp_indicator_iff_restrict
        (μ := volume) (s := Ω) (f := v) (p := ENNReal.ofReal p) hΩ_meas).2 hw.memLp
  · intro i
    simpa [G, PiLp.toLp_apply] using
      (MeasureTheory.memLp_indicator_iff_restrict
        (μ := volume) (s := Ω) (f := fun y => hw.weakGrad y i) (p := ENNReal.ofReal p) hΩ_meas).2
        (hw.weakGrad_component_memLp i)
  · intro i
    have hp_le : 1 ≤ p := le_of_lt hp
    have hcompΩ :
        (fun x => hw₀.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => hw.weakGrad x i) := by
      exact HasWeakPartialDeriv.ae_eq hΩ (hw₀.isWeakGrad i) (hw.isWeakGrad i)
        ((hw₀.weakGrad_component_memLp i).locallyIntegrable (by
          simpa using (ENNReal.ofReal_le_ofReal hp_le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))
        ((hw.weakGrad_component_memLp i).locallyIntegrable (by
          simpa using (ENNReal.ofReal_le_ofReal hp_le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))
    refine HasWeakPartialDeriv.of_eLpNormApprox_p
      (d := d) (Ω := Set.univ) (p := p) (hΩ := isOpen_univ) (hp := hp)
      (i := i) (f := Ω.indicator v) (g := fun x => G x i)
      (ψ := φ)
      (gψ := fun n x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Measure.restrict_univ]
      simpa using
        (MeasureTheory.memLp_indicator_iff_restrict
          (μ := volume) (s := Ω) (f := v) (p := ENNReal.ofReal p) hΩ_meas).2 hw.memLp
    · rw [Measure.restrict_univ]
      simpa [G, PiLp.toLp_apply] using
        (MeasureTheory.memLp_indicator_iff_restrict
          (μ := volume) (s := Ω) (f := fun y => hw.weakGrad y i) (p := ENNReal.ofReal p) hΩ_meas).2
          (hw.weakGrad_component_memLp i)
    · intro n
      simpa using
        HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i) (f := φ n)
          isOpen_univ ((hφ_smooth n).of_le (by norm_cast))
    · intro n
      have hφ_memLp :
          MemLp (φ n) (ENNReal.ofReal p) (volume.restrict Ω) :=
        ((hφ_smooth n).continuous.memLp_of_hasCompactSupport (hφ_compact n)).restrict Ω
      have hEq :
          (fun x => φ n x - Ω.indicator v x) =
            Ω.indicator (fun x => φ n x - v x) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [hx]
        · have hφx : φ n x = 0 := zero_outside_of_tsupport_subset (Ω := Ω) (hφ_sub n) hx
          simp [hx, hφx]
      rw [Measure.restrict_univ, hEq,
        MeasureTheory.memLp_indicator_iff_restrict (μ := volume) (s := Ω)
          (p := ENNReal.ofReal p) hΩ_meas]
      exact hφ_memLp.sub hw.memLp
    · have hEq :
          (fun n => eLpNorm (fun x => φ n x - Ω.indicator v x) (ENNReal.ofReal p) volume) =
            fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω) := by
        funext n
        have hFn :
            (fun x => φ n x - Ω.indicator v x) =
              Ω.indicator (fun x => φ n x - v x) := by
          ext x
          by_cases hx : x ∈ Ω
          · simp [hx]
          · have hφx : φ n x = 0 := zero_outside_of_tsupport_subset (Ω := Ω) (hφ_sub n) hx
            simp [hx, hφx]
        rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
          (μ := volume) (s := Ω) (p := ENNReal.ofReal p) hΩ_meas]
      rw [Measure.restrict_univ, hEq]
      simpa using hφ_fun
    · intro n
      let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
      have hderiv_smooth :
          ContDiff ℝ (⊤ : ℕ∞) (fun x => (fderiv ℝ (φ n) x) ei) :=
        (hφ_smooth n).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)
          |>.clm_apply contDiff_const
      have hderiv_memLp :
          MemLp (fun x => (fderiv ℝ (φ n) x) ei) (ENNReal.ofReal p) (volume.restrict Ω) :=
        (hderiv_smooth.continuous.memLp_of_hasCompactSupport
          ((hφ_compact n).fderiv_apply (𝕜 := ℝ) _)).restrict Ω
      have hEq :
          (fun x => (fderiv ℝ (φ n) x) ei - G x i) =
            Ω.indicator (fun x => (fderiv ℝ (φ n) x) ei - hw.weakGrad x i) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [G, hx]
        · have hdx :
              (fderiv ℝ (φ n) x) ei = 0 := by
            simpa [ei] using
              fderiv_apply_zero_outside_of_tsupport_subset (Ω := Ω) (hf := hφ_smooth n)
                (hsub := hφ_sub n) hx i
          simp [G, hx, hdx]
      rw [Measure.restrict_univ, hEq,
        MeasureTheory.memLp_indicator_iff_restrict (μ := volume) (s := Ω)
          (p := ENNReal.ofReal p) hΩ_meas]
      exact hderiv_memLp.sub (hw.weakGrad_component_memLp i)
    · have hEq :
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
              (ENNReal.ofReal p) volume) =
            fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
                (ENNReal.ofReal p) (volume.restrict Ω) := by
        funext n
        have hFn :
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i) =
              Ω.indicator
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) := by
          ext x
          by_cases hx : x ∈ Ω
          · simp [G, hx]
          · have hdx :
                (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) = 0 := by
              exact fderiv_apply_zero_outside_of_tsupport_subset (Ω := Ω) (hf := hφ_smooth n)
                (hsub := hφ_sub n) hx i
            simp [G, hx, hdx]
        rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
          (μ := volume) (s := Ω) (p := ENNReal.ofReal p) hΩ_meas]
      rw [Measure.restrict_univ, hEq]
      have hEqSeq :
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω)) =
            (fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw₀.weakGrad x i)
                (ENNReal.ofReal p) (volume.restrict Ω)) := by
        funext n
        have hDiffAe :
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              =ᵐ[volume.restrict Ω]
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw₀.weakGrad x i) := by
          filter_upwards [hcompΩ] with x hx
          simp [hx]
        exact eLpNorm_congr_ae hDiffAe
      rw [hEqSeq]
      simpa using hφ_grad i
omit [NeZero d] in
private lemma tsupport_convolution_subset_cthickening
    {κ u : (EuclideanSpace ℝ (Fin d)) → ℝ} {r : ℝ}
    (hκ : Function.support κ ⊆ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin d))) r)
    (hu : HasCompactSupport u) :
    tsupport (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ⊆ Metric.cthickening r (tsupport u) := by
  let _ := hu
  have hsupport :
      Function.support (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
        ⊆ Function.support κ + Function.support u :=
    support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
  have hsum :
      Function.support κ + Function.support u ⊆ Metric.cthickening r (tsupport u) := by
    intro x hx
    rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    have ha_ball : a ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin d))) r := hκ ha
    have hb_tsupport : b ∈ tsupport u := subset_tsupport u hb
    refine Metric.mem_cthickening_of_dist_le (x := a + b) (y := b) (δ := r)
      (tsupport u) hb_tsupport ?_
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      using ha_ball
  simpa [tsupport] using
    closure_minimal (hsupport.trans hsum) isClosed_cthickening
omit [NeZero d] in
private lemma tsupport_normed_convolution_subset_cthickening
    (φ : ContDiffBump (0 : (EuclideanSpace ℝ (Fin d)))) {u : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : HasCompactSupport u) :
    tsupport ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ⊆ Metric.cthickening φ.rOut (tsupport u) :=
  tsupport_convolution_subset_cthickening
    (r := φ.rOut)
    (fun x hx => (Metric.mem_ball.1 ((by simpa [φ.support_normed_eq] using hx))).le)
    hu
public noncomputable def shrinkingBump (n : ℕ) : ContDiffBump (0 : (EuclideanSpace ℝ (Fin d))) where
  rIn := (((n : ℝ) + 1)⁻¹) / 2
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hr_pos : 0 < (((n : ℝ) + 1)⁻¹ : ℝ) := by positivity
    nlinarith
omit [NeZero d] in
private lemma tendsto_shrinkingBump_rOut :
    Tendsto (fun n => (shrinkingBump (d := d) n).rOut) atTop (nhds 0) := by
  have h :
      Tendsto (fun n : ℕ => (((n : ℝ) + 1) : ℝ)⁻¹) atTop (nhds (0 : ℝ)) :=
    by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [shrinkingBump] using h
omit [NeZero d] in
private theorem eLpNorm_normedConvolution_le
    (φ : ContDiffBump (0 : (EuclideanSpace ℝ (Fin d))))
    {p : ℝ} (hp : 1 ≤ p) {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      (ENNReal.ofReal p) volume ≤
    eLpNorm f (ENNReal.ofReal p) volume := by
  let ψ : (EuclideanSpace ℝ (Fin d)) → ℝ := φ.normed volume
  let ρ : (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun y => ENNReal.ofReal (ψ y)
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity ρ
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
  have hp_toReal : (ENNReal.ofReal p).toReal = p := by
    simp [hp_pos.le]
  have hρ_meas : Measurable ρ := by
    exact φ.continuous_normed.measurable.ennreal_ofReal
  have hρ_lt_top : ∀ᵐ y ∂volume, ρ y < ∞ := by
    filter_upwards with y
    simp [ρ]
  have hρ_ne_top : ∀ᵐ y ∂volume, ρ y ≠ ∞ := by
    filter_upwards [hρ_lt_top] with y hy
    exact hy.ne
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [show ν = volume.withDensity ρ by rfl, withDensity_apply _ MeasurableSet.univ]
    rw [Measure.restrict_univ]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      φ.integrable_normed (Filter.Eventually.of_forall φ.nonneg_normed)]
    simpa [ρ, ψ] using φ.integral_normed (μ := volume)
  have hf_loc : LocallyIntegrable f volume := by
    exact hf.locallyIntegrable (by simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p))
  have hh_int : Integrable (fun x => ‖f x‖ ^ p) volume := by
    simpa [hp_toReal] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hψ_int : Integrable ψ volume := by
    simpa [ψ] using φ.integrable_normed
  have hψ_cont : Continuous ψ := by
    simpa [ψ] using φ.continuous_normed
  have hψ_cpt : HasCompactSupport ψ := by
    simpa [ψ] using φ.hasCompactSupport_normed (μ := volume)
  have hconv_cont :
      Continuous (((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) : (EuclideanSpace ℝ (Fin d)) → ℝ) := by
    exact hψ_cpt.continuous_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont hf_loc
  have hpointwise :
      ∀ x : (EuclideanSpace ℝ (Fin d)),
        ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p ≤
          (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x := by
    intro x
    have hce_f :
        ConvolutionExistsAt ψ f x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      exact (hψ_cpt.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont hf_loc) x
    have hce_h :
        ConvolutionExistsAt ψ (fun y => ‖f y‖ ^ p) x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      exact (hψ_cpt.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont hh_int.locallyIntegrable) x
    have hconv_ν :
        ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) = ∫ y, f (x - y) ∂ν := by
      rw [show ν = volume.withDensity ρ by rfl]
      rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top]
      rw [MeasureTheory.convolution_def]
      refine integral_congr_ae ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ.nonneg_normed y, mul_comm]
    have h_int_norm_vol :
        Integrable (fun y => (ρ y).toReal * ‖f (x - y)‖) volume := by
      refine hce_f.integrable.norm.congr ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ.nonneg_normed y]
    have h_int_norm :
        Integrable (fun y => ‖f (x - y)‖) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' hρ_meas hρ_lt_top).2 <| by
        simpa [ρ, ψ, φ.nonneg_normed] using h_int_norm_vol
    have h_int_rpow_vol :
        Integrable (fun y => (ρ y).toReal * ‖f (x - y)‖ ^ p) volume := by
      refine hce_h.integrable.congr ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, φ.nonneg_normed y, mul_comm]
    have h_int_rpow :
        Integrable (fun y => ‖f (x - y)‖ ^ p) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' hρ_meas hρ_lt_top).2 <| by
        simpa [ρ, ψ, φ.nonneg_normed] using h_int_rpow_vol
    have hnorm_le : ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ≤ ∫ y, ‖f (x - y)‖ ∂ν := by
      rw [hconv_ν]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have hJensen :
        (∫ y, ‖f (x - y)‖ ∂ν) ^ p ≤ ∫ y, ‖f (x - y)‖ ^ p ∂ν := by
      have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ p) := convexOn_rpow hp
      have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Ici (0 : ℝ)) := by
        exact continuousOn_id.rpow_const (by
          intro t ht
          exact Or.inr hp_pos.le)
      have hmem : ∀ᵐ y ∂ν, ‖f (x - y)‖ ∈ Set.Ici (0 : ℝ) := by
        filter_upwards with y
        exact norm_nonneg _
      exact hconv.map_integral_le hcont isClosed_Ici hmem h_int_norm h_int_rpow
    calc
      ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p
          ≤ (∫ y, ‖f (x - y)‖ ∂ν) ^ p := by
            exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_pos.le
      _ ≤ ∫ y, ‖f (x - y)‖ ^ p ∂ν := hJensen
      _ = ∫ y, ψ y * ‖f (x - y)‖ ^ p ∂volume := by
            rw [show ν = volume.withDensity ρ by rfl]
            rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top]
            refine integral_congr_ae ?_
            filter_upwards with y
            simp [ρ, ψ, φ.nonneg_normed y, mul_comm]
      _ = (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x := by
            simp [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, mul_comm]
  have hconv_h_int :
      Integrable (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) volume := by
    exact hψ_int.integrable_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hh_int
  have hpow_int :
      Integrable (fun x =>
        ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p) volume := by
    refine Integrable.mono' hconv_h_int ?_ ?_
    · exact (hconv_cont.norm.rpow_const (by intro x; exact Or.inr hp_pos.le)).aestronglyMeasurable
    · filter_upwards with x
      have hnonneg : 0 ≤ |((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)| ^ p := by
        positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hpointwise x
  have h_int_le :
      ∫ x, ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p ∂volume ≤
        ∫ x, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x ∂volume := by
    refine integral_mono_ae hpow_int hconv_h_int ?_
    filter_upwards with x
    exact hpointwise x
  have h_conv_eq :
      ∫ x, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x ∂volume =
        ∫ x, ‖f x‖ ^ p ∂volume := by
    calc
      ∫ x, (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖f y‖ ^ p)) x ∂volume
          = (∫ x, ψ x ∂volume) * (∫ x, ‖f x‖ ^ p ∂volume) := by
              simpa [ContinuousLinearMap.lsmul_apply, mul_comm, mul_left_comm, mul_assoc] using
                (MeasureTheory.integral_convolution
                  (L := ContinuousLinearMap.lsmul ℝ ℝ)
                  (μ := volume) (ν := volume) hψ_int hh_int)
      _ = ∫ x, ‖f x‖ ^ p ∂volume := by
            simp [ψ, φ.integral_normed (μ := volume)]
  have hconv_memLp :
      MemLp ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) : (EuclideanSpace ℝ (Fin d)) → ℝ)
        (ENNReal.ofReal p) volume := by
    exact (MeasureTheory.integrable_norm_rpow_iff
      hconv_cont.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).1 <| by
        simpa [hp_toReal] using hpow_int
  calc
    eLpNorm ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) : (EuclideanSpace ℝ (Fin d)) → ℝ)
        (ENNReal.ofReal p) volume
      = ENNReal.ofReal ((∫ x, ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x)‖ ^ p ∂volume) ^ p⁻¹) := by
          simpa [hp_toReal] using
            hconv_memLp.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂volume) ^ p⁻¹) := by
          apply ENNReal.ofReal_le_ofReal
          refine Real.rpow_le_rpow ?_ (h_int_le.trans_eq h_conv_eq) ?_
          · exact integral_nonneg fun _ => by positivity
          · exact inv_nonneg.mpr hp_pos.le
    _ = eLpNorm f (ENNReal.ofReal p) volume := by
          symm
          simpa [hp_toReal] using hf.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
omit [NeZero d] in
private theorem normedConvolution_sub_eq
    (φ : ContDiffBump (0 : (EuclideanSpace ℝ (Fin d)))) {f g : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume) :
    (fun x =>
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
        ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) =
    (fun x =>
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => f y - g y) x) := by
  ext x
  have hce_f := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hf_loc
  have hce_g := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hg_loc
  have hf_int :
      Integrable (fun t => φ.normed volume t * f (x - t)) volume := by
    exact (hce_f x).congr <| Eventually.of_forall fun t => by
      simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hg_int :
      Integrable (fun t => φ.normed volume t * g (x - t)) volume := by
    exact (hce_g x).congr <| Eventually.of_forall fun t => by
      simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub hf_int hg_int]
  congr 1
  ext t
  ring
omit [NeZero d] in
private theorem eLpNorm_normedConvolution_sub_le
    (φ : ContDiffBump (0 : (EuclideanSpace ℝ (Fin d))))
    {p : ℝ} (hp : 1 ≤ p) {f g : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    eLpNorm
      (fun x =>
        ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
          ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
      (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume := by
  rw [normedConvolution_sub_eq (d := d) φ
    (hf.locallyIntegrable (by
      simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))
    (hg.locallyIntegrable (by
      simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)))]
  exact eLpNorm_normedConvolution_le (d := d) φ hp (hf.sub hg)
omit [NeZero d] in
private theorem tendsto_eLpNorm_normedConvolution_sub_of_continuous
    {p : ℝ} (hp : 1 ≤ p) {g : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hg_cont : Continuous g) (hg_comp : HasCompactSupport g) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
              g x)
          (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
  let _ := hp
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening 1 (tsupport g)
  let T : Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening (1 + 1) (tsupport g)
  have hS_comp : IsCompact S := hg_comp.isCompact.cthickening (r := 1)
  have hT_comp : IsCompact T := hg_comp.isCompact.cthickening (r := 1 + 1)
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  have hS_finite : volume S < ∞ := hS_comp.measure_lt_top
  have hS_sub_T : S ⊆ T := by
    simpa [S, T] using (cthickening_mono (show (1 : ℝ) ≤ 1 + 1 by norm_num) (tsupport g))
  have hg_support_sub : Function.support g ⊆ S := by
    intro x hx
    exact Metric.mem_cthickening_of_dist_le (x := x) (y := x) (δ := 1)
      (tsupport g) (subset_tsupport g hx) (by simp)
  have huc : UniformContinuousOn g T := hT_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn
  refine ENNReal.tendsto_nhds_zero.2 ?_
  intro ε hε
  by_cases hε_top : ε = ∞
  · filter_upwards with n
    simp [hε_top]
  let εr : ℝ := ε.toReal
  have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  let M : ℝ≥0∞ := volume S ^ ((1 : ℝ) / (ENNReal.ofReal p).toReal)
  have hM_top : M ≠ ∞ := by
    simp [M, hS_finite.ne]
  let C : ℝ := M.toReal + 1
  have hC_pos : 0 < C := by
    have hM_nonneg : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    dsimp [C]
    linarith
  let ε0 : ℝ := εr / C
  have hε0_pos : 0 < ε0 := by
    dsimp [ε0]
    positivity
  rcases Metric.uniformContinuousOn_iff.mp huc ε0 hε0_pos with ⟨δ0, hδ0_pos, hδ0⟩
  let δ : ℝ := min δ0 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ0_pos zero_lt_one
  have hsmall :
      ∀ᶠ n in atTop, (shrinkingBump (d := d) n).rOut < δ := by
    exact (tendsto_order.1 tendsto_shrinkingBump_rOut).2 _ hδ_pos
  filter_upwards [hsmall] with n hn
  have hrOut_le_one : (shrinkingBump (d := d) n).rOut ≤ 1 := by
    exact le_trans hn.le (min_le_right _ _)
  have hconv_support_sub :
      Function.support
          (((shrinkingBump (d := d) n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
        ⊆ S := by
    intro x hx
    have hts :
        tsupport
            (((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g))
          ⊆ S := by
      refine (tsupport_normed_convolution_subset_cthickening (d := d) (shrinkingBump (d := d) n) hg_comp).trans ?_
      simpa [S] using cthickening_mono hrOut_le_one (tsupport g)
    exact hts (subset_tsupport _ hx)
  have hdist :
      ∀ x : (EuclideanSpace ℝ (Fin d)),
        dist
            (((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
            (g x) ≤ ε0 := by
    intro x
    by_cases hx : x ∈ S
    · have hxT : x ∈ T := hS_sub_T hx
      refine (shrinkingBump (d := d) n).dist_normed_convolution_le hg_cont.aestronglyMeasurable ?_
      intro y hy
      have hyT : y ∈ T := by
        have hyS :
            y ∈ Metric.cthickening 1 S := by
          refine Metric.mem_cthickening_of_dist_le (x := y) (y := x) (δ := 1) S hx ?_
          exact le_trans hy.le hrOut_le_one
        have hyT' : y ∈ Metric.cthickening 1 (Metric.cthickening 1 (tsupport g)) := by
          simpa [S] using hyS
        have hyT'' : y ∈ Metric.cthickening (1 + 1) (tsupport g) := by
          simpa [S, cthickening_cthickening (show (0 : ℝ) ≤ 1 by positivity)
            (show (0 : ℝ) ≤ 1 by positivity) (tsupport g)] using hyT'
        simpa [T] using hyT''
      exact (hδ0 y hyT x hxT (lt_of_lt_of_le hy (le_trans hn.le (min_le_left _ _)))).le
    · have hconvx :
          (((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) = 0 := by
        exact zero_outside_of_tsupport_subset
          (Ω := S)
          ((tsupport_normed_convolution_subset_cthickening (d := d) (shrinkingBump (d := d) n) hg_comp).trans
            (by simpa [S] using cthickening_mono hrOut_le_one (tsupport g)))
          hx
      have hgx : g x = 0 := zero_outside_of_tsupport_subset (Ω := S)
        (show tsupport g ⊆ S by
          intro y hy
          exact Metric.mem_cthickening_of_dist_le (x := y) (y := y) (δ := 1)
            (tsupport g) hy (by simp))
        hx
      simp [hconvx, hgx, hε0_pos.le]
  have hbound :
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal ε0 * M := by
    refine eLpNorm_sub_le_of_dist_bdd
      (μ := volume) (p := ENNReal.ofReal p) (s := S) (hp := by simp)
      hS_meas hε0_pos.le hdist (fun x hx => hconv_support_sub hx) hg_support_sub
  have hfinal :
      ENNReal.ofReal ε0 * M < ε := by
    have hM_eq : M = ENNReal.ofReal (M.toReal) := by
      exact (ENNReal.ofReal_toReal hM_top).symm
    have hlt_real : ε0 * M.toReal < εr := by
      dsimp [ε0, C]
      have hfrac_lt_one : M.toReal / (M.toReal + 1) < 1 := by
        have hM_nonneg : 0 ≤ M.toReal := ENNReal.toReal_nonneg
        have hden_pos : 0 < M.toReal + 1 := by linarith
        have hnum_lt : M.toReal < M.toReal + 1 := by linarith
        exact (div_lt_one hden_pos).2 hnum_lt
      have hmul_lt : εr * (M.toReal / (M.toReal + 1)) < εr := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (mul_lt_mul_of_pos_left hfrac_lt_one hεr_pos)
      have hcalc :
          εr / (M.toReal + 1) * M.toReal = εr * (M.toReal / (M.toReal + 1)) := by
        field_simp [show M.toReal + 1 ≠ 0 by linarith]
      simpa [hcalc] using hmul_lt
    have hlt_ofReal :
        ENNReal.ofReal ε0 * M < ENNReal.ofReal εr := by
      rw [hM_eq, ← ENNReal.ofReal_mul (show 0 ≤ ε0 by positivity),
        ENNReal.ofReal_lt_ofReal_iff hεr_pos]
      exact hlt_real
    simpa [εr, hε_top] using hlt_ofReal
  exact hbound.trans hfinal.le
omit [NeZero d] in
theorem tendsto_eLpNorm_normedConvolution_sub
    {p : ℝ} (hp : 1 ≤ p) {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto
      (fun n =>
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
              f x)
          (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
  refine ENNReal.tendsto_nhds_zero.2 ?_
  intro ε hε
  by_cases hε_top : ε = ∞
  · filter_upwards with n
    simp [hε_top]
  let εr : ℝ := ε.toReal
  have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
  have hε3_pos : 0 < εr / 3 := by positivity
  obtain ⟨g, hg_comp, hg_smooth, hfg⟩ :=
    hf.exist_eLpNorm_sub_le (by simp) (by
      simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p))
      hε3_pos
  have hg_memLp : MemLp g (ENNReal.ofReal p) volume :=
    hg_smooth.continuous.memLp_of_hasCompactSupport hg_comp
  have hmid :
      Tendsto
        (fun n =>
          eLpNorm
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
                g x)
            (ENNReal.ofReal p) volume)
        atTop (nhds 0) :=
    tendsto_eLpNorm_normedConvolution_sub_of_continuous (d := d) hp hg_smooth.continuous hg_comp
  have hconv_diff :
      ∀ n,
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
          (ENNReal.ofReal p) volume ≤
          eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume := by
    intro n
    exact eLpNorm_normedConvolution_sub_le (d := d) (shrinkingBump (d := d) n) hp hf hg_memLp
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hmid (ENNReal.ofReal (εr / 3))
      (ENNReal.ofReal_pos.mpr hε3_pos)] with n hn
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have hA_cont :
      Continuous
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun y => f y - g y)) x) := by
    exact (shrinkingBump (d := d) n).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (shrinkingBump (d := d) n).continuous_normed ((hf.sub hg_memLp).locallyIntegrable hp_enn)
  have hB_cont :
      Continuous
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) := by
    exact (shrinkingBump (d := d) n).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (shrinkingBump (d := d) n).continuous_normed (hg_memLp.locallyIntegrable hp_enn)
  have hF_cont :
      Continuous
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) := by
    exact (shrinkingBump (d := d) n).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (shrinkingBump (d := d) n).continuous_normed (hf.locallyIntegrable hp_enn)
  have hA_sm :
      AEStronglyMeasurable
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun y => f y - g y)) x)
        volume := hA_cont.aestronglyMeasurable
  have hFG_sm :
      AEStronglyMeasurable
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        volume := hF_cont.aestronglyMeasurable.sub hB_cont.aestronglyMeasurable
  have hB_sm :
      AEStronglyMeasurable
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        volume := hB_cont.aestronglyMeasurable.sub hg_memLp.aestronglyMeasurable
  have hC_sm :
      AEStronglyMeasurable (fun x => g x - f x) volume :=
    hg_memLp.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have htri :
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            f x)
        (ENNReal.ofReal p) volume ≤
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        (ENNReal.ofReal p) volume +
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        (ENNReal.ofReal p) volume +
      eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
    have hdecomp :
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            f x) =
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) +
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x) +
        (fun x => g x - f x) := by
      ext x
      simp [sub_eq_add_neg, add_assoc, add_comm]
      ring
    rw [hdecomp]
    calc
      eLpNorm
          ((fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) +
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
                g x) +
            (fun x => g x - f x))
          (ENNReal.ofReal p) volume
          ≤
        eLpNorm
            ((fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
                ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) +
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
                g x))
            (ENNReal.ofReal p) volume +
          eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
          exact eLpNorm_add_le (hFG_sm.add hB_sm) hC_sm hp_enn
      _ ≤
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
          (ENNReal.ofReal p) volume +
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
              g x)
          (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
          gcongr
          exact eLpNorm_add_le hFG_sm hB_sm hp_enn
  have houter :
      eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
          (ENNReal.ofReal p) volume +
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
              g x)
          (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) + ENNReal.ofReal (εr / 3) := by
    have hfg' : eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (εr / 3) := by
      simpa [sub_eq_add_neg, add_comm] using! hfg
    have hgf' : eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (εr / 3) := by
      have hEq :
          eLpNorm (fun x => f x - g x) (ENNReal.ofReal p) volume =
            eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
        simpa [sub_eq_add_neg] using!
          (eLpNorm_sub_comm (fun x => f x) (fun x => g x) (ENNReal.ofReal p) volume)
      rw [← hEq]
      exact hfg'
    have hfirst_le :
        eLpNorm
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
                ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (εr / 3) := (hconv_diff n).trans hfg'
    calc
      eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
          (ENNReal.ofReal p) volume +
        eLpNorm
          (fun x =>
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
              g x)
          (ENNReal.ofReal p) volume +
        eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume
          ≤
        ENNReal.ofReal (εr / 3) +
          eLpNorm
            (fun x =>
              ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
                g x)
            (ENNReal.ofReal p) volume +
          eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
            gcongr
      _ ≤ ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3) +
            eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := by
            gcongr
      _ ≤ ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3) +
            ENNReal.ofReal (εr / 3) := by
            gcongr
      _ = (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) +
            ENNReal.ofReal (εr / 3) := by ac_rfl
  calc
    eLpNorm
      (fun x =>
        ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
          f x)
      (ENNReal.ofReal p) volume
        ≤
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
        (ENNReal.ofReal p) volume +
      eLpNorm
        (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x -
            g x)
        (ENNReal.ofReal p) volume +
      eLpNorm (fun x => g x - f x) (ENNReal.ofReal p) volume := htri
    _ ≤ (ENNReal.ofReal (εr / 3) + ENNReal.ofReal (εr / 3)) + ENNReal.ofReal (εr / 3) := houter
    _ ≤ ε := by
        have hsum : (εr / 3 + εr / 3) + εr / 3 = εr := by ring
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ εr / 3) (by positivity : 0 ≤ εr / 3),
          ← ENNReal.ofReal_add (by positivity : 0 ≤ εr / 3 + εr / 3) (by positivity : 0 ≤ εr / 3)]
        simp [hsum, εr, hε_top]
theorem MemW1pWitness.ae_eq_p
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 ≤ p) {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hw₁ hw₂ : MemW1pWitness (ENNReal.ofReal p) f Ω) :
    hw₁.weakGrad =ᵐ[volume.restrict Ω] hw₂.weakGrad := by
  let _ := (inferInstance : NeZero d)
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have hcomp :
      ∀ i : Fin d,
        (fun x => hw₁.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => hw₂.weakGrad x i) := by
    intro i
    exact HasWeakPartialDeriv.ae_eq hΩ (hw₁.isWeakGrad i) (hw₂.isWeakGrad i)
      ((hw₁.weakGrad_component_memLp i).locallyIntegrable hp_enn)
      ((hw₂.weakGrad_component_memLp i).locallyIntegrable hp_enn)
  filter_upwards [ae_all_iff.2 hcomp] with x hx
  ext i
  exact hx i
theorem MemW1pWitness.ae_eq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hw₁ hw₂ : MemW1pWitness 2 f Ω) :
    hw₁.weakGrad =ᵐ[volume.restrict Ω] hw₂.weakGrad := by
  let _ := (inferInstance : NeZero d)
  have hp2 : (1 : ENNReal) ≤ 2 := by
    norm_num
  have hcomp :
      ∀ i : Fin d,
        (fun x => hw₁.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => hw₂.weakGrad x i) := by
    intro i
    exact HasWeakPartialDeriv.ae_eq hΩ (hw₁.isWeakGrad i) (hw₂.isWeakGrad i)
      ((hw₁.weakGrad_component_memLp i).locallyIntegrable hp2)
      ((hw₂.weakGrad_component_memLp i).locallyIntegrable hp2)
  filter_upwards [ae_all_iff.2 hcomp] with x hx
  ext i
  exact hx i
omit [NeZero d] in
theorem convolution_fderiv_eq_convolution_weakPartial_univ
    {u g φ : (EuclideanSpace ℝ (Fin d)) → ℝ} {i : Fin d}
    (hweak : HasWeakPartialDeriv i g u Set.univ)
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_compact : HasCompactSupport φ) :
    ∀ x,
      ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
        (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  intro x
  let T : Homeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).trans (Homeomorph.addLeft x)
  let ψ : (EuclideanSpace ℝ (Fin d)) → ℝ := φ ∘ T
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    simpa [ψ, T, Function.comp, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using!
      hφ_smooth.comp (contDiff_const.add contDiff_id.neg)
  have hψ_compact : HasCompactSupport ψ := by
    simpa [ψ, T, Function.comp] using hφ_compact.comp_homeomorph T
  have key := hweak ψ hψ_smooth hψ_compact (by simp)
  have hderiv :
      ∀ t,
        (fderiv ℝ ψ t) (EuclideanSpace.single i 1) =
          - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) := by
    intro t
    have hfd :
        HasFDerivAt ψ
          (((fderiv ℝ φ (x + -t)).comp ((0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) - 1)) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) t := by
      simpa [ψ, T, Function.comp, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using!
        ((hφ_smooth.differentiable
            (show (((⊤ : ℕ∞) : WithTop ℕ∞)) ≠ 0 by simp) (x + -t)).hasFDerivAt.comp t
          ((hasFDerivAt_const x t).add (hasFDerivAt_id t).neg))
    calc
      (fderiv ℝ ψ t) (EuclideanSpace.single i 1)
        = (((fderiv ℝ φ (x + -t)).comp ((0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) - 1))
            (EuclideanSpace.single i 1)) := by
              rw [hfd.fderiv]
      _ = (fderiv ℝ φ (x + -t))
            (((0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) - 1) (EuclideanSpace.single i 1)) := by
              rfl
      _ = (fderiv ℝ φ (x + -t)) (- EuclideanSpace.single i 1) := by
            simp
      _ = - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) := by
            simp
  have hkey :
      ∫ t, g t * ψ t ∂volume =
        ∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
    have hkey' :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, g t * ψ t ∂volume := by
      simpa [Measure.restrict_univ] using key
    have hderiv_int :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
      calc
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume
          = ∫ t, -(u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1)) ∂volume := by
              refine integral_congr_ae ?_
              filter_upwards with t
              rw [hderiv t]
              ring
        _ = -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
              rw [integral_neg]
    linarith
  calc
      ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x
      = ∫ t, u t * (fderiv ℝ φ (x - t)) (EuclideanSpace.single i 1) ∂volume := by
          simpa [smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap
              (f := fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) (g := u) (x := x)
              (μ := volume))
    _ = ∫ t, g t * ψ t ∂volume := hkey.symm
    _ = (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
          simpa [ψ, T, Function.comp, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap (f := φ) (g := g) (x := x) (μ := volume)).symm
theorem exists_smooth_compactSupport_W1p_approx_univ
    {p : ℝ} (hp : 1 < p)
    {u : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Set.univ)
    (hu_compact : HasCompactSupport u) :
    ∃ φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n,
        tsupport (φ n) ⊆
          Metric.cthickening (shrinkingBump (d := d) n).rOut (tsupport u)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) := by
  let _ := (inferInstance : NeZero d)
  have hp_le : 1 ≤ p := le_of_lt hp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp_le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have hu_memLp : MemLp u (ENNReal.ofReal p) volume := by
    simpa [Measure.restrict_univ] using hw.memLp
  let φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ := fun n =>
    ((shrinkingBump (d := d) n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (shrinkingBump (d := d) n).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      ((shrinkingBump (d := d) n).contDiff_normed)
      (hu_memLp.locallyIntegrable hp_enn)
  · intro n
    apply HasCompactSupport.intro'
      (K := Metric.cthickening (shrinkingBump (d := d) n).rOut (tsupport u))
      (hu_compact.isCompact.cthickening (r := (shrinkingBump (d := d) n).rOut))
      (hu_compact.isCompact.cthickening (r := (shrinkingBump (d := d) n).rOut)).isClosed
    intro x hx
    exact zero_outside_of_tsupport_subset
      (Ω := Metric.cthickening (shrinkingBump (d := d) n).rOut (tsupport u))
      (tsupport_normed_convolution_subset_cthickening
        (d := d) (shrinkingBump (d := d) n) hu_compact)
      hx
  · intro n
    exact tsupport_normed_convolution_subset_cthickening
      (d := d) (shrinkingBump (d := d) n) hu_compact
  · simpa [φ] using
      tendsto_eLpNorm_normedConvolution_sub (d := d) hp_le hu_memLp
  · intro i
    have hGi_memLp : MemLp (fun y => hw.weakGrad y i) (ENNReal.ofReal p) volume := by
      simpa [Measure.restrict_univ] using hw.weakGrad_component_memLp i
    have hEq :
        (fun n =>
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            (ENNReal.ofReal p) volume) =
          fun n =>
            eLpNorm
              (fun x =>
                ((shrinkingBump (d := d) n).normed volume
                  ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => hw.weakGrad y i)) x -
                  hw.weakGrad x i)
              (ENNReal.ofReal p) volume := by
      funext n
      refine eLpNorm_congr_ae ?_
      filter_upwards with x
      let bump : (EuclideanSpace ℝ (Fin d)) → ℝ := (shrinkingBump (d := d) n).normed volume
      let Dbump : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ := fderiv ℝ bump
      let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i 1
      have hbump1 : ContDiff ℝ 1 bump := by
        simpa [bump] using
          ((shrinkingBump (d := d) n).contDiff_normed : ContDiff ℝ 1 ((shrinkingBump (d := d) n).normed volume))
      have hfd :=
        (shrinkingBump (d := d) n).hasCompactSupport_normed.hasFDerivAt_convolution_left
          (L := ContinuousLinearMap.lsmul ℝ ℝ)
          hbump1
          (hu_memLp.locallyIntegrable hp_enn) x
      have hDbump_cont : Continuous Dbump := by
        simpa [Dbump, bump] using hbump1.continuous_fderiv one_ne_zero
      have hDbump_compact : HasCompactSupport Dbump := by
        simpa [Dbump, bump] using ((shrinkingBump (d := d) n).hasCompactSupport_normed.fderiv (𝕜 := ℝ))
      have hfd' :
          (fderiv ℝ (φ n) x) ei =
            (((Dbump ⋆[
                ContinuousLinearMap.precompL (EuclideanSpace ℝ (Fin d)) (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x)
                ei) := by
        simpa [φ, bump, Dbump, ei] using
          congrArg (fun A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ => A ei) hfd.fderiv
      have hconv_apply :
          (((Dbump ⋆[
              ContinuousLinearMap.precompL (EuclideanSpace ℝ (Fin d)) (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x) ei) =
            (((fun y => (fderiv ℝ bump y) ei)
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) := by
        calc
          (((Dbump ⋆[
              ContinuousLinearMap.precompL (EuclideanSpace ℝ (Fin d)) (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x) ei)
              =
            ((u ⋆[
              ContinuousLinearMap.precompR (EuclideanSpace ℝ (Fin d)) (ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] Dbump) x) ei := by
                simpa [ContinuousLinearMap.precompL, Dbump] using
                  congrArg (fun F => F x ei)
                    (MeasureTheory.convolution_flip
                      (L := ContinuousLinearMap.precompR (EuclideanSpace ℝ (Fin d)) (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                      (μ := volume) (f := u) (g := Dbump))
          _ = (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (fun y => Dbump y ei)) x := by
                simpa [Dbump, bump] using
                  (MeasureTheory.convolution_precompR_apply
                    (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                    (μ := volume) (f := u) (g := Dbump)
                    (hf := hu_memLp.locallyIntegrable hp_enn)
                    (hcg := hDbump_compact) (hg := hDbump_cont) (x₀ := x) (x := ei))
          _ = (((fun y => Dbump y ei) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) := by
                simpa [smul_eq_mul, mul_comm] using
                  congrArg (fun F => F x)
                    ((MeasureTheory.convolution_flip
                      (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                      (μ := volume) (f := u) (g := fun y => Dbump y ei)).symm)
      calc
        (fderiv ℝ (φ n) x) ei - hw.weakGrad x i
          = (((Dbump ⋆[
                ContinuousLinearMap.precompL (EuclideanSpace ℝ (Fin d)) (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x)
                ei) - hw.weakGrad x i := by
                  rw [hfd']
        _ = (((fun y =>
              (fderiv ℝ bump y) ei)
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) - hw.weakGrad x i := by
                  rw [hconv_apply]
        _ = ((bump)
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => hw.weakGrad y i)) x -
                hw.weakGrad x i := by
                  simpa [ei] using
                    congrArg (fun z => z - hw.weakGrad x i)
                      (convolution_fderiv_eq_convolution_weakPartial_univ
                        (d := d) (i := i) (u := u) (g := fun y => hw.weakGrad y i)
                        (φ := bump)
                        (hw.isWeakGrad i)
                        (by
                          simpa [bump] using
                            ((shrinkingBump (d := d) n).contDiff_normed :
                              ContDiff ℝ (⊤ : ℕ∞) ((shrinkingBump (d := d) n).normed volume)))
                        ((shrinkingBump (d := d) n).hasCompactSupport_normed) x)
    exact hEq ▸ tendsto_eLpNorm_normedConvolution_sub (d := d) hp_le hGi_memLp
omit [NeZero d] in
private lemma fderiv_apply_eq_zero_of_eq_one_on_cthickening
    {K : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ} (hδ : 0 < δ)
    {η : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hη_one : ∀ x ∈ Metric.cthickening δ K, η x = 1)
    {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ K) (i : Fin d) :
    (fderiv ℝ η x) (EuclideanSpace.single i 1) = 0 := by
  have hη_eq : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by linarith : 0 < δ / 2)) ?_
    intro y hy
    rw [Metric.mem_ball] at hy
    have hy_closed : y ∈ Metric.closedBall x (δ / 2) := by
      rw [Metric.mem_closedBall]
      exact le_of_lt hy
    have hy_cthick_half : y ∈ Metric.cthickening (δ / 2) K :=
      Metric.closedBall_subset_cthickening hx (δ / 2) hy_closed
    have hy_cthick : y ∈ Metric.cthickening δ K :=
      Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) K hy_cthick_half
    exact hη_one y hy_cthick
  rw [Filter.EventuallyEq.fderiv_eq hη_eq]
  simp
omit [NeZero d] in
private theorem tsupport_mul_smooth_bounded_p_weakGrad_component_subset
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u η : (EuclideanSpace ℝ (Fin d)) → ℝ} (hw : MemW1pWitness p u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (i : Fin d) :
    tsupport
        (fun x =>
          (MemW1pWitness.mul_smooth_bounded_p
            (d := d) (p := p) hp hΩ hw hη hC₀ hC₁ hη_bound hη_grad_bound).weakGrad x i) ⊆
      tsupport η := by
  have hfirst :
      tsupport (fun x => η x * hw.weakGrad x i) ⊆ tsupport η :=
    tsupport_mul_subset_left
  have hsecond :
      tsupport (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) ⊆ tsupport η :=
    (tsupport_mul_subset_left :
      tsupport (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) ⊆
        tsupport (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1))).trans <|
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans subset_rfl
  simpa [MemW1pWitness.mul_smooth_bounded_p, PiLp.toLp_apply, smul_eq_mul] using
    (tsupport_add
      (fun x => η x * hw.weakGrad x i)
      (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x)).trans
      (union_subset hfirst hsecond)
theorem exists_smooth_W1p_approx_of_supportedWitness
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {u : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Ω)
    (hK_compact : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu_sub : tsupport u ⊆ K)
    (hgrad_sub : ∀ i : Fin d, tsupport (fun x => hw.weakGrad x i) ⊆ K) :
    ∃ φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0)) := by
  have hp_le : 1 ≤ p := le_of_lt hp
  have hK_compact_u : HasCompactSupport u := by
    apply HasCompactSupport.intro' (K := K) hK_compact hK_compact.isClosed
    intro x hx
    exact zero_outside_of_tsupport_subset (Ω := K) hu_sub hx
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK_compact.exists_cthickening_subset_open hΩ hKΩ
  let K' : Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening δ K
  have hK'_compact : IsCompact K' := hK_compact.cthickening (r := δ)
  have hK'_Ω : K' ⊆ Ω := hδΩ
  obtain ⟨χ, hχ_smooth, hχ_compact, _hχ_range, hχ_one, hχ_sub⟩ :=
    exists_smooth_cutoff (d := d) hK'_compact hΩ hK'_Ω
  have hu_memLp_univ : MemLp u (ENNReal.ofReal p) volume := by
    have hu_eq_ind : Ω.indicator u = u := by
      ext x
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, zero_outside_of_tsupport_subset (Ω := Ω) (hu_sub.trans hKΩ) hx]
    rw [← hu_eq_ind]
    exact (MeasureTheory.memLp_indicator_iff_restrict
      (μ := volume) (s := Ω) (f := u) (p := ENNReal.ofReal p) hΩ.measurableSet).2 hw.memLp
  have hgrad_memLp_univ :
      ∀ i : Fin d, MemLp (fun x => hw.weakGrad x i) (ENNReal.ofReal p) volume := by
    intro i
    have hgi_eq_ind : Ω.indicator (fun x => hw.weakGrad x i) = fun x => hw.weakGrad x i := by
      ext x
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, zero_outside_of_tsupport_subset (Ω := Ω) (hgrad_sub i |>.trans hKΩ) hx]
    rw [← hgi_eq_ind]
    exact (MeasureTheory.memLp_indicator_iff_restrict
      (μ := volume) (s := Ω) (f := fun x => hw.weakGrad x i) (p := ENNReal.ofReal p)
      hΩ.measurableSet).2 (hw.weakGrad_component_memLp i)
  let hwUniv : MemW1pWitness (ENNReal.ofReal p) u Set.univ := by
    refine
      { memLp := by simpa [Measure.restrict_univ] using hu_memLp_univ
        weakGrad := hw.weakGrad
        weakGrad_component_memLp := by
          intro i
          simpa [Measure.restrict_univ] using hgrad_memLp_univ i
        isWeakGrad := ?_ }
    ·
      intro i φ hφ_smooth hφ_compact _hφ_sub
      let ψ : (EuclideanSpace ℝ (Fin d)) → ℝ := fun x => χ x * φ x
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ_smooth.mul hφ_smooth
      have hψ_compact : HasCompactSupport ψ := by
        simpa [ψ] using! hχ_compact.mul_right (f' := φ)
      have hψ_sub : tsupport ψ ⊆ Ω := (tsupport_smul_subset_left χ φ).trans hχ_sub
      have key := hw.isWeakGrad i ψ hψ_smooth hψ_compact hψ_sub
      let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i 1
      have hχ_deriv_zero :
          ∀ x ∈ K, (fderiv ℝ χ x) ei = 0 := by
        intro x hx
        exact fderiv_apply_eq_zero_of_eq_one_on_cthickening
          (d := d) hδ_pos hχ_one hx i
      have hleft_pt :
          ∀ x,
            u x * (fderiv ℝ ψ x) ei =
              u x * (fderiv ℝ φ x) ei := by
        intro x
        by_cases hx : x ∈ K
        · have hχx : χ x = 1 := hχ_one x (Metric.self_subset_cthickening K hx)
          have hdχx : (fderiv ℝ χ x) ei = 0 := hχ_deriv_zero x hx
          have hχ_diff : Differentiable ℝ χ := hχ_smooth.differentiable (by simp)
          have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
          rw [fderiv_fun_mul hχ_diff.differentiableAt hφ_diff.differentiableAt]
          simp [ei, smul_eq_mul, hχx, hdχx]
        · have hux : u x = 0 := zero_outside_of_tsupport_subset (Ω := K) hu_sub hx
          simp [hux]
      have hright_pt :
          ∀ x,
            hw.weakGrad x i * ψ x =
              hw.weakGrad x i * φ x := by
        intro x
        by_cases hx : x ∈ K
        · have hχx : χ x = 1 := hχ_one x (Metric.self_subset_cthickening K hx)
          simp [ψ, hχx]
        · have hgx : hw.weakGrad x i = 0 :=
            zero_outside_of_tsupport_subset (Ω := K) (hgrad_sub i) hx
          simp [ψ, hgx]
      have hψ_deriv_sub : tsupport (fun x => (fderiv ℝ ψ x) ei) ⊆ Ω :=
        (tsupport_fderiv_apply_subset ℝ ei).trans hψ_sub
      have hleft_zero : ∀ x, x ∉ Ω → u x * (fderiv ℝ ψ x) ei = 0 := by
        intro x hx
        have hderivx : (fderiv ℝ ψ x) ei = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y => (fderiv ℝ ψ y) ei) (fun h => hx (hψ_deriv_sub h))
        simp [hderivx]
      have hright_zero : ∀ x, x ∉ Ω → hw.weakGrad x i * ψ x = 0 := by
        intro x hx
        have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψ_sub h))
        simp [hψx]
      have key_global :
          ∫ x, u x * (fderiv ℝ ψ x) ei ∂volume =
            -∫ x, hw.weakGrad x i * ψ x ∂volume := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hleft_zero,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero hright_zero]
        simpa [Measure.restrict_univ] using key
      have hleft_global :
          ∫ x, u x * (fderiv ℝ ψ x) ei ∂volume =
            ∫ x, u x * (fderiv ℝ φ x) ei ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards with x
        exact hleft_pt x
      have hright_global :
          ∫ x, hw.weakGrad x i * ψ x ∂volume =
            ∫ x, hw.weakGrad x i * φ x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards with x
        exact hright_pt x
      rw [hleft_global, hright_global] at key_global
      simpa [Measure.restrict_univ] using key_global
  rcases exists_smooth_compactSupport_W1p_approx_univ (d := d) hp hwUniv hK_compact_u with
    ⟨φ, hφ_smooth, hφ_compact, hφ_sup, hφ_fun, hφ_grad⟩
  have hsmall_lt :
      ∀ᶠ n in atTop, (shrinkingBump (d := d) n).rOut < δ := by
    exact (tendsto_order.1 (tendsto_shrinkingBump_rOut (d := d))).2 _ hδ_pos
  have hsmall :
      ∀ᶠ n in atTop, (shrinkingBump (d := d) n).rOut ≤ δ := by
    exact hsmall_lt.mono fun _ hn => hn.le
  rcases Filter.eventually_atTop.1 hsmall with ⟨N, hN⟩
  let ψ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ := fun n => φ (n + N)
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hφ_smooth (n + N)
  · intro n
    exact hφ_compact (n + N)
  · intro n
    have hle : (shrinkingBump (d := d) (n + N)).rOut ≤ δ := hN (n + N) (Nat.le_add_left _ _)
    exact (hφ_sup (n + N)).trans <|
      (Metric.cthickening_subset_of_subset (shrinkingBump (d := d) (n + N)).rOut hu_sub).trans <|
        (Metric.cthickening_mono hle K).trans hδΩ
  ·
    have hψ_fun_global :
        Tendsto
          (fun n => eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) volume)
          atTop (nhds 0) := by
      simpa [ψ] using! hφ_fun.comp (tendsto_add_atTop_nat N)
    have hψ_fun_nonneg :
        ∀ n,
          (0 : ℝ≥0∞) ≤ eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω) :=
      fun _ => zero_le
    have hψ_fun_bound :
        ∀ n,
          eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω) ≤
            eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) volume :=
      fun n =>
        eLpNorm_mono_measure (f := fun x => ψ n x - u x) Measure.restrict_le_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hψ_fun_global hψ_fun_nonneg hψ_fun_bound
  · intro i
    have hψ_grad_global :
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0) := by
      simpa [ψ] using! (hφ_grad i).comp (tendsto_add_atTop_nat N)
    have hψ_grad_nonneg :
        ∀ n,
          (0 : ℝ≥0∞) ≤
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω) :=
      fun _ => zero_le
    have hψ_grad_bound :
        ∀ n,
          eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω) ≤
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) volume :=
      fun n =>
        eLpNorm_mono_measure
          (f := fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          Measure.restrict_le_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hψ_grad_global hψ_grad_nonneg hψ_grad_bound
theorem memW01p_of_memW1p_of_tsupport_subset
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p) {u : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW1p (ENNReal.ofReal p) u Ω)
    (hu_compact : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ Ω) :
    MemW01p (ENNReal.ofReal p) u Ω := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal (le_of_lt hp) : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  rcases hu with ⟨hu_memLp, hu_grad⟩
  choose g hg_memLp hg_weak using hu_grad
  let G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := fun x => WithLp.toLp 2 fun i => g i x
  let hw : MemW1pWitness (ENNReal.ofReal p) u Ω :=
    { memLp := hu_memLp
      weakGrad := G
      weakGrad_component_memLp := hg_memLp
      isWeakGrad := hg_weak }
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hu_compact.isCompact.exists_cthickening_subset_open hΩ hu_sub
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening δ (tsupport u)
  have hK_compact : IsCompact K := hu_compact.isCompact.cthickening (r := δ)
  have hKΩ : K ⊆ Ω := hδΩ
  obtain ⟨η, hη_smooth, hη_compact, hη_range, hη_one, hη_sub⟩ :=
    exists_smooth_cutoff (d := d) hK_compact hΩ hKΩ
  have hη_bound : ∀ x, |η x| ≤ 1 := by
    intro x
    rcases hη_range ⟨x, rfl⟩ with ⟨hx0, hx1⟩
    rw [abs_of_nonneg hx0]
    exact hx1
  have hη_fderiv_compact : HasCompactSupport (fderiv ℝ η) := hη_compact.fderiv (𝕜 := ℝ)
  obtain ⟨Cη, hCη⟩ := hη_fderiv_compact.isCompact.exists_bound_of_continuousOn
    ((hη_smooth.continuous_fderiv (by simp)).continuousOn)
  let C₁ : ℝ := max Cη 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right _ _
  have hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁ := by
    intro x
    by_cases hx : x ∈ tsupport (fderiv ℝ η)
    · exact (hCη x hx).trans (le_max_left _ _)
    · have hzero : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [C₁, hzero]
  let v : (EuclideanSpace ℝ (Fin d)) → ℝ := fun x => η x * u x
  let hwCut :=
    MemW1pWitness.mul_smooth_bounded_p
      (d := d) (p := ENNReal.ofReal p) hp_enn hΩ hw hη_smooth
      zero_le_one hC₁_nonneg hη_bound hη_grad_bound
  have hv_eq_u : v = u := by
    funext x
    by_cases hx : x ∈ tsupport u
    · have hηx : η x = 1 := hη_one x (Metric.self_subset_cthickening (tsupport u) hx)
      simp [v, hηx]
    · have hux : u x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [v, hux]
  have hv_sub : tsupport v ⊆ tsupport η := tsupport_smul_subset_left η u
  have hgrad_sub :
      ∀ i : Fin d, tsupport (fun x => hwCut.weakGrad x i) ⊆ tsupport η := by
    intro i
    exact tsupport_mul_smooth_bounded_p_weakGrad_component_subset
      (d := d) (p := ENNReal.ofReal p) hp_enn hΩ hw hη_smooth zero_le_one hC₁_nonneg hη_bound
      hη_grad_bound i
  rcases exists_smooth_W1p_approx_of_supportedWitness
      (d := d) (Ω := Ω) (K := tsupport η) hΩ hp hwCut
      hη_compact.isCompact hη_sub hv_sub hgrad_sub with
    ⟨φ, hφ_smooth, hφ_compact, hφ_sub, hφ_fun, hφ_grad⟩
  simpa [v, hv_eq_u] using
    memW01p_of_global_approx_supported hwCut φ hφ_smooth hφ_compact hφ_sub hφ_fun hφ_grad
theorem sobolev_of_memW01p_univ
    {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hu : MemW01p (ENNReal.ofReal p) u Set.univ volume) :
    ∃ hw : MemW1pWitness (ENNReal.ofReal p) u Set.univ volume,
      eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
        ENNReal.ofReal (C_gns d p) *
          eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p) volume := by
  rcases hu with ⟨_, hw, φ, hφ_smooth, hφ_cpt, _hφ_sub, hφ_fun, hφ_grad⟩
  refine ⟨hw, ?_⟩
  have hu_aesm : AEStronglyMeasurable u volume := by
    simpa using hw.memLp.aestronglyMeasurable
  have hG_comp_aesm : ∀ i : Fin d,
      AEStronglyMeasurable (fun x => hw.weakGrad x i) volume := by
    intro i
    simpa using (hw.weakGrad_component_memLp i).aestronglyMeasurable
  have hφ_fun_univ :
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) := by
    simpa using hφ_fun
  have hφ_grad_univ : ∀ i : Fin d, Tendsto
      (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
    intro i
    simpa using hφ_grad i
  simpa [eLpNorm_norm] using
    sobolev_of_approx hp hpd hu_aesm hG_comp_aesm φ
      hφ_smooth hφ_cpt hφ_fun_univ hφ_grad_univ
end DeGiorgi
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PositiveSobolevApproximation ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology Convolution
noncomputable section
namespace CircleDomainRigidity
public def planarMollification (u : EuclideanPlane → ℝ) (n : ℕ) : EuclideanPlane → ℝ :=
  ((DeGiorgi.shrinkingBump (d := 2) n).normed volume
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
theorem planarMollification_smooth {u : EuclideanPlane → ℝ}
    (hu : LocallyIntegrable u volume) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (planarMollification u n) :=
  (DeGiorgi.shrinkingBump (d := 2) n).hasCompactSupport_normed.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (DeGiorgi.shrinkingBump (d := 2) n).contDiff_normed hu
theorem planarMollification_mem_Icc {u : EuclideanPlane → ℝ}
    (hu : AEStronglyMeasurable u volume) {a b : ℝ} (hb : ∀x, u x ∈ Icc a b)
    (n : ℕ) (x : EuclideanPlane) : planarMollification u n x ∈ Icc a b :=
  normed_convolution_mem_Icc volume (DeGiorgi.shrinkingBump n) hu (fun y _ => hb y)
theorem planarMollification_hasCompactSupport {u : EuclideanPlane → ℝ}
    (hu : HasCompactSupport u) (n : ℕ) : HasCompactSupport (planarMollification u n) := by
  exact (DeGiorgi.shrinkingBump (d := 2) n).hasCompactSupport_normed.convolution
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hu
theorem tendsto_planarMollifier_radius :
    Tendsto (fun n => (DeGiorgi.shrinkingBump (d := 2) n).rOut) atTop (𝓝 0) := by
  simpa only [DeGiorgi.shrinkingBump, one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
theorem planarMollification_tsupport_subset (u : EuclideanPlane → ℝ) (n : ℕ) :
    tsupport (planarMollification u n) ⊆
      Metric.cthickening (DeGiorgi.shrinkingBump (d := 2) n).rOut (tsupport u) := by
  have hs := support_convolution_subset
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := (DeGiorgi.shrinkingBump (d := 2) n).normed volume) (g := u)
  apply closure_minimal (hs.trans ?_) Metric.isClosed_cthickening
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
  rw [(DeGiorgi.shrinkingBump (d := 2) n).support_normed_eq] at ha
  have ha' : ‖a‖ < (DeGiorgi.shrinkingBump (d := 2) n).rOut := by
    simpa only [Metric.mem_ball, dist_zero_right] using ha
  apply Metric.mem_cthickening_of_dist_le (x := a + b) (y := b)
    (δ := (DeGiorgi.shrinkingBump (d := 2) n).rOut) (tsupport u)
    (subset_tsupport u hb)
  simpa only [dist_eq_norm, add_sub_cancel_right] using ha'.le
theorem planarMollification_support_eventually {u : EuclideanPlane → ℝ}
    (hu : HasCompactSupport u) {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    (hsub : tsupport u ⊆ Ω) : ∀ᶠ n in atTop, tsupport (planarMollification u n) ⊆ Ω := by
  obtain ⟨δ, hδ, hδΩ⟩ := hu.isCompact.exists_cthickening_subset_open hΩ hsub
  have hr : ∀ᶠ n in atTop, (DeGiorgi.shrinkingBump (d := 2) n).rOut < δ :=
    (tendsto_order.1 tendsto_planarMollifier_radius).2 δ hδ
  filter_upwards [hr] with n hn
  exact (planarMollification_tsupport_subset u n).trans
      ((Metric.cthickening_mono hn.le _).trans hδΩ)
theorem planarMollification_eventually_eq_on_plateau
    {u : EuclideanPlane → ℝ} {V : Set EuclideanPlane} (hV : IsOpen V)
    {c : ℝ} (hc : ∀x ∈ V, u x = c) {x : EuclideanPlane} (hx : x ∈ V) :
    ∀ᶠ n in atTop, planarMollification u n x = c := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV x hx
  have hr : ∀ᶠ n in atTop, (DeGiorgi.shrinkingBump (d := 2) n).rOut < δ :=
    (tendsto_order.1 tendsto_planarMollifier_radius).2 δ hδ
  filter_upwards [hr] with n hn
  exact normed_convolution_eq_of_constant volume (DeGiorgi.shrinkingBump n)
    (fun y hy => hc y (hball ((Metric.ball_subset_ball hn.le) hy)))
theorem planarMollification_derivative_of_weak {u g : EuclideanPlane → ℝ}
    (hu : LocallyIntegrable u volume) (i : Fin 2)
    (hweak : DeGiorgi.HasWeakPartialDeriv i g u univ) (n : ℕ) (x : EuclideanPlane) :
    (fderiv ℝ (planarMollification u n) x) (EuclideanSpace.single i 1) =
      ((DeGiorgi.shrinkingBump (d := 2) n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  let bump : EuclideanPlane → ℝ := (DeGiorgi.shrinkingBump (d := 2) n).normed volume
  let Dbump : EuclideanPlane → EuclideanPlane →L[ℝ] ℝ := fderiv ℝ bump
  let ei : EuclideanPlane := EuclideanSpace.single i 1
  have hb : ContDiff ℝ 1 bump := (DeGiorgi.shrinkingBump (d := 2) n).contDiff_normed
  have hs : HasCompactSupport bump := (DeGiorgi.shrinkingBump (d := 2) n).hasCompactSupport_normed
  have hd := hs.hasFDerivAt_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hb hu x
  have hd' : (fderiv ℝ (planarMollification u n) x) ei =
      ((Dbump ⋆[ContinuousLinearMap.precompL EuclideanPlane
        (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x) ei := by
    simpa only [planarMollification, bump, Dbump] using
      congrArg (fun A : EuclideanPlane →L[ℝ] ℝ => A ei) hd.fderiv
  have hconv :
      ((Dbump ⋆[ContinuousLinearMap.precompL EuclideanPlane
        (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x) ei =
      ((fun y => (fderiv ℝ bump y) ei) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x := by
    calc
      _ = ((u ⋆[ContinuousLinearMap.precompR EuclideanPlane
          (ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] Dbump) x) ei := by
        simpa [ContinuousLinearMap.precompL, Dbump] using
          congrArg (fun F => F x ei) (MeasureTheory.convolution_flip
            (L := ContinuousLinearMap.precompR EuclideanPlane (ContinuousLinearMap.lsmul ℝ ℝ).flip)
            (μ := volume) (f := u) (g := Dbump))
      _ = (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (fun y => Dbump y ei)) x := by
        exact MeasureTheory.convolution_precompR_apply
          (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (μ := volume)
          (f := u) (g := Dbump) hu (hs.fderiv (𝕜 := ℝ))
          (hb.continuous_fderiv one_ne_zero) x ei
      _ = _ := by
        simpa [Dbump] using congrArg (fun F => F x)
          ((MeasureTheory.convolution_flip (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
            (μ := volume) (f := u) (g := fun y => Dbump y ei)).symm)
  exact hd'.trans (hconv.trans
    (DeGiorgi.convolution_fderiv_eq_convolution_weakPartial_univ hweak
      (DeGiorgi.shrinkingBump (d := 2) n).contDiff_normed hs x))
theorem planarMollification_derivative {u : EuclideanPlane → ℝ}
    (hw : DeGiorgi.MemW1pWitness 2 u univ) (n : ℕ) (i : Fin 2) (x : EuclideanPlane) :
    (fderiv ℝ (planarMollification u n) x) (EuclideanSpace.single i 1) =
      ((DeGiorgi.shrinkingBump (d := 2) n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => hw.weakGrad y i)) x := by
  have hm : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hw.memLp
  exact planarMollification_derivative_of_weak (hm.locallyIntegrable (by norm_num))
    i (hw.isWeakGrad i) n x
theorem planarMollification_tendsto_L2 {u : EuclideanPlane → ℝ}
    (hu : MemLp u 2 volume) :
    Tendsto (fun n => eLpNorm (fun x => planarMollification u n x - u x) 2 volume)
      atTop (𝓝 0) := by
  have hu' : MemLp u (ENNReal.ofReal (2 : ℝ)) volume := by simpa using hu
  simpa only [planarMollification, ENNReal.ofReal_ofNat] using
    DeGiorgi.tendsto_eLpNorm_normedConvolution_sub (d := 2) (p := 2) (by norm_num) hu'
theorem planarMollification_tendsto_gradient_L2 {u : EuclideanPlane → ℝ}
    (hw : DeGiorgi.MemW1pWitness 2 u univ) (i : Fin 2) :
    Tendsto (fun n => eLpNorm (fun x =>
      (fderiv ℝ (planarMollification u n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
      2 volume) atTop (𝓝 0) := by
  have hgi : MemLp (fun x => hw.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using hw.weakGrad_component_memLp i
  have h := planarMollification_tendsto_L2 hgi
  convert h using 1
  funext n
  apply eLpNorm_congr_ae
  exact Eventually.of_forall fun x => congrArg (fun z => z - hw.weakGrad x i)
    (planarMollification_derivative hw n i x)
theorem exists_positive_smooth_compact_approx
    {u : EuclideanPlane → ℝ} (hw : DeGiorgi.MemW1pWitness 2 u univ)
    (hs : HasCompactSupport u) (hunit : ∀x, u x ∈ Icc 0 1)
    {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω) (hsub : tsupport u ⊆ Ω) :
    ∃ φ : ℕ → EuclideanPlane → ℝ,
      (∀n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧
        tsupport (φ n) ⊆ Ω ∧ ∀x, φ n x ∈ Icc 0 1) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 volume) atTop (𝓝 0) ∧
      ∀i : Fin 2, Tendsto (fun n => eLpNorm (fun x =>
        (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) 2 volume)
        atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (planarMollification_support_eventually hs hΩ hsub)
  have hu : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hw.memLp
  refine ⟨fun n => planarMollification u (n + N), ?_, ?_, ?_⟩
  · intro n
    exact ⟨planarMollification_smooth (hu.locallyIntegrable (by norm_num)) _,
      planarMollification_hasCompactSupport hs _, hN _ (Nat.le_add_left _ _),
      planarMollification_mem_Icc hu.aestronglyMeasurable hunit _⟩
  · exact (planarMollification_tendsto_L2 hu).comp (tendsto_add_atTop_nat N)
  · intro i
    exact (planarMollification_tendsto_gradient_L2 hw i).comp (tendsto_add_atTop_nat N)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactMollifierSampling ===
section
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem planarMollifier_samples_eventually
    {K V : Set EuclideanPlane} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∀ᶠ n in atTop, ∀x ∈ K,
      ball x (DeGiorgi.shrinkingBump (d := 2) n).rOut ⊆ V := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  have hr : ∀ᶠ n in atTop, (DeGiorgi.shrinkingBump (d := 2) n).rOut < δ :=
    (tendsto_order.1 tendsto_planarMollifier_radius).2 δ hδ
  filter_upwards [hr] with n hn x hx y hy
  apply hδV
  exact mem_cthickening_of_dist_le y x δ K hx
    ((mem_ball.1 hy).le.trans hn.le)
theorem planarMollification_mem_Icc_on_compact_eventually
    {u : EuclideanPlane → ℝ} (hu : AEStronglyMeasurable u volume)
    {K V : Set EuclideanPlane} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {a b : ℝ} (hb : ∀y ∈ V, u y ∈ Icc a b) :
    ∀ᶠ n in atTop, ∀x ∈ K, planarMollification u n x ∈ Icc a b := by
  filter_upwards [planarMollifier_samples_eventually hK hV hKV] with n hn x hx
  exact normed_convolution_mem_Icc volume (DeGiorgi.shrinkingBump n) hu
    (fun y hy => hb y (hn x hx hy))
theorem planarMollification_eq_on_compact_eventually
    {u : EuclideanPlane → ℝ} {K V : Set EuclideanPlane}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {c : ℝ} (hc : ∀y ∈ V, u y = c) :
    ∀ᶠ n in atTop, ∀x ∈ K, planarMollification u n x = c := by
  filter_upwards [planarMollifier_samples_eventually hK hV hKV] with n hn x hx
  exact normed_convolution_eq_of_constant volume (DeGiorgi.shrinkingBump n)
    (fun y hy => hc y (hn x hx hy))
theorem exists_smooth_compact_cutoff_one_near
    {K Ω : Set EuclideanPlane} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ (η : EuclideanPlane → ℝ) (V : Set EuclideanPlane),
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      (∀x, η x ∈ Icc 0 1) ∧ tsupport η ⊆ Ω ∧
      IsOpen V ∧ K ⊆ V ∧ ∀x ∈ V, η x = 1 := by
  choose r hr_pos hr_sub using fun x : K => Metric.isOpen_iff.mp hΩ x.1 (hKΩ x.2)
  let B : K → ContDiffBump (0 : EuclideanPlane) := fun x =>
    ⟨r x / 2, r x * (3 / 4), by linarith [hr_pos x], by linarith [hr_pos x]⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball x.1 (r x / 2))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (by linarith [hr_pos ⟨y, hy⟩])⟩)
  let φ : K → EuclideanPlane → ℝ := fun x z => (B x) (z - x.1)
  let η : EuclideanPlane → ℝ := fun z => 1 - ∏ x ∈ t, (1 - φ x z)
  let V : Set EuclideanPlane := ⋃ x ∈ t, ball x.1 (r x / 2)
  let L : Set EuclideanPlane := ⋃ x ∈ t, closedBall x.1 (r x * (3 / 4))
  have hL_compact : IsCompact L := t.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hL_sub : L ⊆ Ω := iUnion₂_subset fun x _ =>
    (closedBall_subset_ball (by linarith [hr_pos x])).trans (hr_sub x)
  have hη_zero : ∀ z, z ∉ L → η z = 0 := by
    intro z hz
    simp only [η]
    have hprod : ∏ x ∈ t, (1 - φ x z) = 1 := Finset.prod_eq_one fun x hx => by
      have hxz : z ∉ closedBall x.1 (r x * (3 / 4)) := fun h => hz (mem_biUnion hx h)
      have hdist : r x * (3 / 4) ≤ dist (z - x.1) 0 := by
        simp only [dist_zero_right, ← dist_eq_norm]
        exact le_of_not_ge (by simpa [mem_closedBall] using hxz)
      simp only [φ, (B x).zero_of_le_dist hdist, sub_zero]
    rw [hprod, sub_self]
  have hts : tsupport η ⊆ L :=
    closure_minimal (fun z hz => by by_contra h; exact hz (hη_zero z h)) hL_compact.isClosed
  refine ⟨η, V, ?_, hL_compact.of_isClosed_subset isClosed_closure hts, ?_, hts.trans hL_sub,
    isOpen_biUnion fun _ _ => isOpen_ball, ht, ?_⟩
  · refine contDiff_const.sub ?_
    refine t.induction (by simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : EuclideanPlane => (1 : ℝ)))) ?_
    intro x s hxs ih
    have hfx : ContDiff ℝ (⊤ : ℕ∞) (fun z => 1 - φ x z) :=
      contDiff_const.sub ((B x).contDiff.comp (contDiff_id.sub contDiff_const))
    have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun z => (1 - φ x z) * ∏ y ∈ s, (1 - φ y z)) := hfx.mul ih
    have heq : (fun z => ∏ y ∈ insert x s, (1 - φ y z)) = fun z => (1 - φ x z) * ∏ y ∈ s, (1 - φ y z) := funext fun z => Finset.prod_insert hxs
    exact heq ▸ hmul
  · intro z
    have h1 : 0 ≤ ∏ x ∈ t, (1 - φ x z) :=
      Finset.prod_nonneg fun x _ => sub_nonneg.mpr (B x).le_one
    have h2 : ∏ x ∈ t, (1 - φ x z) ≤ 1 :=
      Finset.prod_le_one (fun x _ => sub_nonneg.mpr (B x).le_one)
        (fun x _ => sub_le_self _ (B x).nonneg)
    exact ⟨sub_nonneg.mpr h2, sub_le_self _ h1⟩
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    have hdist : dist (z - x.1) 0 ≤ r x / 2 := by
      simp only [dist_zero_right, ← dist_eq_norm]
      exact (mem_ball.mp hzx).le
    have h1 : φ x z = 1 := (B x).one_of_mem_closedBall (by simpa [mem_closedBall] using hdist)
    have hprod : ∏ y ∈ t, (1 - φ y z) = 0 :=
      Finset.prod_eq_zero hx (by rw [h1, sub_self])
    simp only [η, hprod, sub_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactSobolevCutoff ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem memW1p_mul_compact_cutoff
    {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω) {u η : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1p 2 u Ω) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsη : HasCompactSupport η) : DeGiorgi.MemW1p 2 (fun x => η x * u x) Ω := by
  obtain ⟨A, hA⟩ := hη.continuous.bounded_above_of_compact_support hsη
  obtain ⟨B, hB⟩ := (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsη.fderiv (𝕜 := ℝ))
  exact (hu.someWitness.mul_smooth_bounded_p (by norm_num) hΩ hη
    (le_max_right A 0) (le_max_right B 0)
    (fun x => by simpa only [Real.norm_eq_abs] using (hA x).trans (le_max_left A 0))
    (fun x => (hB x).trans (le_max_left B 0))).memW1p
theorem exists_global_compact_cutoff_witness
    {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω) {u η : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1p 2 u Ω) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsη : HasCompactSupport η) (hsub : tsupport η ⊆ Ω) :
    Nonempty (DeGiorgi.MemW1pWitness 2 (fun x => η x * u x) univ) := by
  let v : EuclideanPlane → ℝ := fun x => η x * u x
  have hv : DeGiorgi.MemW1p 2 v Ω := memW1p_mul_compact_cutoff hΩ hu hη hsη
  have hsv : HasCompactSupport v := hsη.mul_right
  have hsubv : tsupport v ⊆ Ω := (tsupport_mul_subset_left).trans hsub
  have hv' : DeGiorgi.MemW1p (ENNReal.ofReal (2 : ℝ)) v Ω := by simpa using hv
  have hzero := DeGiorgi.memW01p_of_memW1p_of_tsupport_subset
    (p := 2) hΩ (by norm_num) hv' hsv hsubv
  have hi : Ω.indicator v = v := by
    funext x
    by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx v
    · rw [indicator_of_notMem hx]
      exact (DeGiorgi.zero_outside_of_tsupport_subset hsubv hx).symm
  have hw := DeGiorgi.zeroExtend_memW1pWitness_p (p := 2) hΩ (by norm_num) hzero hv'.someWitness
  rw [hi] at hw
  exact ⟨by simpa using hw⟩
theorem compact_cutoff_mem_Icc
    {Ω : Set EuclideanPlane} {u η : EuclideanPlane → ℝ}
    (hu : ∀x ∈ Ω, u x ∈ Icc 0 1) (hη : ∀x, η x ∈ Icc 0 1)
    (hsub : tsupport η ⊆ Ω) (x : EuclideanPlane) : η x * u x ∈ Icc 0 1 := by
  by_cases hx : x ∈ Ω
  · exact ⟨mul_nonneg (hη x).1 (hu x hx).1,
      (mul_le_mul (hη x).2 (hu x hx).2 (hu x hx).1 zero_le_one).trans_eq (one_mul 1)⟩
  · have hzero : η x = 0 := by
      by_contra hn
      exact hx (hsub (subset_tsupport η hn))
    simp only [hzero, zero_mul, mem_Icc, le_rfl, zero_le_one, and_self]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSobolevSmoothing ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem weakPartial_congrOn {V : Set EuclideanPlane} (hV : IsOpen V)
    {f g G : EuclideanPlane → ℝ} {i : Fin 2}
    (hG : DeGiorgi.HasWeakPartialDeriv i G f V) (hfg : EqOn f g V) :
    DeGiorgi.HasWeakPartialDeriv i G g V := by
  intro φ hφ hsφ hsubφ
  calc
    _ = ∫x in V, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
      setIntegral_congr_fun hV.measurableSet (fun x hx => by rw [hfg hx])
    _ = _ := hG φ hφ hsφ hsubφ
theorem weakGrad_eq_on_cutoff_plateau
    {Ω V : Set EuclideanPlane} (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    {u η : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : DeGiorgi.MemW1pWitness 2 (fun x => η x * u x) univ)
    (hone : ∀x ∈ V, η x = 1) (i : Fin 2) :
    (fun x => hw.weakGrad x i) =ᵐ[volume.restrict V] fun x => hu.weakGrad x i := by
  let hwV := hw.restrict hV (subset_univ V)
  let huV := hu.restrict hV hVΩ
  have hG := weakPartial_congrOn hV (hwV.isWeakGrad i)
    (fun x hx => by rw [hone x hx, one_mul])
  simpa only [hwV, huV, DeGiorgi.MemW1pWitness.restrict] using
    hG.ae_eq hV (huV.isWeakGrad i)
    ((hwV.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((huV.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
theorem tendsto_eLpNorm_restrict_zero
    {f : ℕ → EuclideanPlane → ℝ} {V : Set EuclideanPlane}
    (hf : Tendsto (fun n => eLpNorm (f n) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict V)) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun _ => bot_le) (fun n => eLpNorm_mono_measure (f n) Measure.restrict_le_self)
theorem exists_local_positive_sobolev_smoothing
    {Ω K : Set EuclideanPlane} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hunit : ∀x ∈ Ω, u x ∈ Icc 0 1) :
    ∃ (V : Set EuclideanPlane) (φ : ℕ → EuclideanPlane → ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
      (∀n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧
        ∀x, φ n x ∈ Icc 0 1) ∧
      (∀ᶠ n in atTop, tsupport (φ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict V))
        atTop (𝓝 0) ∧
      (∀i : Fin 2, Tendsto (fun n => eLpNorm (fun x =>
        (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
        2 (volume.restrict V)) atTop (𝓝 0)) ∧
      (∀W : Set EuclideanPlane, IsOpen W → K ⊆ W → ∀c : ℝ,
        (∀x ∈ W, u x = c) → ∀ᶠ n in atTop, ∀x ∈ K, φ n x = c) ∧
      (∀ᶠ n in atTop, ∀a b : ℝ, (∀x ∈ Ω, u x ∈ Icc a b) →
        ∀x ∈ K, φ n x ∈ Icc a b) := by
  obtain ⟨η, V, hη, hsη, hηunit, hsub, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hΩ hKΩ
  have hVΩ : V ⊆ Ω := by
    intro x hx
    apply hsub
    apply subset_tsupport η
    change η x ≠ 0
    rw [hone x hx]
    exact one_ne_zero
  let w : EuclideanPlane → ℝ := fun x => η x * u x
  obtain ⟨hw⟩ := exists_global_compact_cutoff_witness hΩ hu.memW1p hη hsη hsub
  have hwunit : ∀x, w x ∈ Icc 0 1 := compact_cutoff_mem_Icc hunit hηunit hsub
  have hwLp : MemLp w 2 volume := by simpa only [Measure.restrict_univ] using hw.memLp
  have hw_eq : EqOn w u V := fun x hx => by dsimp [w]; rw [hone x hx, one_mul]
  refine ⟨V, planarMollification w, hV, hKV, hVΩ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨planarMollification_smooth (hwLp.locallyIntegrable (by norm_num)) n,
      planarMollification_hasCompactSupport hsη.mul_right n,
      planarMollification_mem_Icc hwLp.aestronglyMeasurable hwunit n⟩
  · exact planarMollification_support_eventually hsη.mul_right hΩ
      (tsupport_mul_subset_left.trans hsub)
  · have hl := tendsto_eLpNorm_restrict_zero (V := V) (planarMollification_tendsto_L2 hwLp)
    convert hl using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    rw [hw_eq hx]
  · intro i
    have hgi := weakGrad_eq_on_cutoff_plateau hV hVΩ hu hw hone i
    have hl := tendsto_eLpNorm_restrict_zero (V := V)
      (planarMollification_tendsto_gradient_L2 hw i)
    convert hl using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [hgi] with x hx
    rw [hx]
  · intro W hW hKW c hc
    apply planarMollification_eq_on_compact_eventually hK (hV.inter hW)
      (subset_inter hKV hKW)
    intro x hx
    rw [hw_eq hx.1, hc x hx.2]
  · filter_upwards [planarMollifier_samples_eventually hK hV hKV] with n hn a b hab x hx
    apply normed_convolution_mem_Icc volume (DeGiorgi.shrinkingBump n) hwLp.aestronglyMeasurable
    intro y hy
    have hyV := hn x hx hy
    rw [hw_eq hyV]
    exact hab y (hVΩ hyV)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeightedSobolevErrors ===
section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem aestronglyMeasurable_mul_of_support
    {V : Set EuclideanPlane} (hV : MeasurableSet V)
    {f ψ : EuclideanPlane → ℝ} (hf : AEStronglyMeasurable f (volume.restrict V))
    (hψ : Continuous ψ) (hs : Function.support ψ ⊆ V) :
    AEStronglyMeasurable (fun x => ψ x * f x) volume := by
  have hi : V.indicator (fun x => ψ x * f x) = fun x => ψ x * f x := by
    funext x
    by_cases hx : x ∈ V
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, Function.notMem_support.mp (fun h => hx (hs h)), zero_mul]
  rw [← hi]
  exact (aestronglyMeasurable_indicator_iff hV).2 (hψ.aestronglyMeasurable.restrict.mul hf)
theorem eLpNorm_mul_le_of_support
    {V : Set EuclideanPlane} (hV : MeasurableSet V)
    {f ψ : EuclideanPlane → ℝ} (hf : AEStronglyMeasurable f (volume.restrict V))
    (hψ : Continuous ψ) {C : ℝ≥0} (hC : ∀x, ‖ψ x‖ ≤ C)
    (hs : Function.support ψ ⊆ V) :
    eLpNorm (fun x => ψ x * f x) 2 volume ≤ C * eLpNorm f 2 (volume.restrict V) := by
  have hi : V.indicator (fun x => ψ x * f x) = fun x => ψ x * f x := by
    funext x
    by_cases hx : x ∈ V
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, Function.notMem_support.mp (fun h => hx (hs h)), zero_mul]
  rw [← hi, eLpNorm_indicator_eq_eLpNorm_restrict hV]
  apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
  exact Eventually.of_forall fun x => by
    have hnn : ‖ψ x‖₊ ≤ C := by exact_mod_cast hC x
    simpa only [Pi.mul_apply, nnnorm_mul] using mul_le_mul' hnn (le_refl ‖f x‖₊)
theorem tendsto_eLpNorm_mul_zero_of_support
    {V : Set EuclideanPlane} (hV : MeasurableSet V)
    {f : ℕ → EuclideanPlane → ℝ} (hf : ∀n, AEStronglyMeasurable (f n) (volume.restrict V))
    {ψ : EuclideanPlane → ℝ} (hψ : Continuous ψ) (hsψ : HasCompactSupport ψ)
    (hs : Function.support ψ ⊆ V)
    (hlim : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ψ x * f n x) 2 volume) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := hψ.bounded_above_of_compact_support hsψ
  let C : ℝ≥0 := ⟨max A 0, le_max_right _ _⟩
  have hC : ∀x, ‖ψ x‖ ≤ C := fun x => (hA x).trans (le_max_left _ _)
  have hl : Tendsto (fun n => (C : ℝ≥0∞) * eLpNorm (f n) 2 (volume.restrict V))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => bot_le) (fun n => eLpNorm_mul_le_of_support hV (hf n) hψ hC hs)
theorem tendsto_partition_derivative_error
    {V : Set EuclideanPlane} (hV : IsOpen V)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u V)
    {φ : ℕ → EuclideanPlane → ℝ} (hφ : ∀n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hv : Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict V))
      atTop (𝓝 0))
    (hg : ∀i : Fin 2, Tendsto (fun n => eLpNorm (fun x =>
      (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
      2 (volume.restrict V)) atTop (𝓝 0))
    {ψ : EuclideanPlane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsψ : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ V) (i : Fin 2) :
    Tendsto (fun n => eLpNorm (fun x =>
      ψ x * ((fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i) +
      (fderiv ℝ ψ x) (EuclideanSpace.single i 1) * (φ n x - u x)) 2 volume)
      atTop (𝓝 0) := by
  let dψ : EuclideanPlane → ℝ := fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
  have hdψ : Continuous dψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsdψ : HasCompactSupport dψ := hsψ.fderiv_apply (𝕜 := ℝ) _
  have hsubdψ : Function.support dψ ⊆ V :=
    (subset_tsupport dψ).trans ((tsupport_fderiv_apply_subset ℝ _).trans hsub)
  have hv' := tendsto_eLpNorm_mul_zero_of_support hV.measurableSet
    (fun n => (hφ n).continuous.aestronglyMeasurable.restrict.sub hu.memLp.aestronglyMeasurable)
    hdψ hsdψ hsubdψ hv
  have hg' := tendsto_eLpNorm_mul_zero_of_support hV.measurableSet
    (fun n => ((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const
      |>.aestronglyMeasurable.restrict.sub (hu.weakGrad_component_memLp i).aestronglyMeasurable)
    hψ.continuous hsψ ((subset_tsupport ψ).trans hsub) (hg i)
  have hl := hg'.add hv'
  simp only [zero_add] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => bot_le)
  intro n
  have h1m : AEStronglyMeasurable (fun x =>
      ψ x * ((fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)) volume := by
    have hi : V.indicator (fun x =>
        ψ x * ((fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)) =
        fun x => ψ x * ((fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i) := by
      funext x
      by_cases hx : x ∈ V
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx,
            Function.notMem_support.mp (fun h => hx (hsub (subset_tsupport ψ h))), zero_mul]
    rw [← hi, aestronglyMeasurable_indicator_iff hV.measurableSet]
    exact hψ.continuous.aestronglyMeasurable.restrict.mul
      ((((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.restrict.sub
        (hu.weakGrad_component_memLp i).aestronglyMeasurable)
  have h2m : AEStronglyMeasurable (fun x => dψ x * (φ n x - u x)) volume := by
    have hi : V.indicator (fun x => dψ x * (φ n x - u x)) = fun x => dψ x * (φ n x - u x) := by
      funext x
      by_cases hx : x ∈ V
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, Function.notMem_support.mp (fun h => hx (hsubdψ h)), zero_mul]
    rw [← hi, aestronglyMeasurable_indicator_iff hV.measurableSet]
    exact hdψ.aestronglyMeasurable.restrict.mul
      ((hφ n).continuous.aestronglyMeasurable.restrict.sub hu.memLp.aestronglyMeasurable)
  exact eLpNorm_add_le h1m h2m (by norm_num)
theorem aestronglyMeasurable_partition_derivative_error
    {V : Set EuclideanPlane} (hV : IsOpen V)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u V)
    {v ψ : EuclideanPlane → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsub : tsupport ψ ⊆ V) (i : Fin 2) :
    AEStronglyMeasurable (fun x =>
      ψ x * ((fderiv ℝ v x) (EuclideanSpace.single i 1) - hu.weakGrad x i) +
      (fderiv ℝ ψ x) (EuclideanSpace.single i 1) * (v x - u x)) volume := by
  have hdv : Continuous (fun x => (fderiv ℝ v x) (EuclideanSpace.single i 1)) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ : Continuous (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (aestronglyMeasurable_mul_of_support hV.measurableSet
    (hdv.aestronglyMeasurable.restrict.sub (hu.weakGrad_component_memLp i).aestronglyMeasurable)
    hψ.continuous ((subset_tsupport ψ).trans hsub)).add
      (aestronglyMeasurable_mul_of_support hV.measurableSet
        (hv.continuous.aestronglyMeasurable.restrict.sub hu.memLp.aestronglyMeasurable)
        hdψ ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ _).trans hsub)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionApproximation ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_partition_smooth_approximants
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, IsOpen (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (u : EuclideanPlane → ℝ) (hu : ∀j, DeGiorgi.MemW1pWitness 2 u (W j))
    (hunit : ∀j x, x ∈ W j → u x ∈ Icc 0 1)
    (ε : ι → ℝ≥0∞) (hε : ∀j, 0 < ε j) :
    ∃v : ι → EuclideanPlane → ℝ, ∀j,
      (ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
        ∀x, v j x ∈ Icc 0 1) ∧
      (∀a b : ℝ, (∀x ∈ W j, u x ∈ Icc a b) →
        ∀x ∈ tsupport (ρ.weight j), v j x ∈ Icc a b) ∧
      (∀i : Fin 2, eLpNorm (fun x =>
        ρ.weight j x * ((fderiv ℝ (v j) x) (EuclideanSpace.single i 1) -
          (hu j).weakGrad x i) +
        (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (v j x - u x))
        2 volume < ε j) := by
  classical
  suffices H : ∀j, ∃v : EuclideanPlane → ℝ,
      (ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧ ∀x, v x ∈ Icc 0 1) ∧
      (∀a b : ℝ, (∀x ∈ W j, u x ∈ Icc a b) →
        ∀x ∈ tsupport (ρ.weight j), v x ∈ Icc a b) ∧
      (∀i : Fin 2, eLpNorm (fun x =>
        ρ.weight j x * ((fderiv ℝ v x) (EuclideanSpace.single i 1) -
          (hu j).weakGrad x i) +
        (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (v x - u x))
        2 volume < ε j) by
    choose v hv using H
    exact ⟨v, hv⟩
  intro j
  obtain ⟨V, φ, hV, hKV, hVW, hsmooth, _, hvalue, hgrad, _, hinterval⟩ :=
    exists_local_positive_sobolev_smoothing (hW j) (ρ.compact j).isCompact
      (hsub j) (hu j) (hunit j)
  let hw := (hu j).restrict hV hVW
  have hgrad' (i : Fin 2) : Tendsto (fun n => eLpNorm (fun x =>
      (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
      2 (volume.restrict V)) atTop (𝓝 0) := by
    simpa only [hw, DeGiorgi.MemW1pWitness.restrict] using hgrad i
  have herr (i : Fin 2) := tendsto_partition_derivative_error hV hw
    (fun n => (hsmooth n).1) hvalue hgrad' (ρ.smooth j) (ρ.compact j) hKV i
  have he : ∀ᶠ n in atTop, ∀i : Fin 2, eLpNorm (fun x =>
      ρ.weight j x * ((fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
        (hu j).weakGrad x i) +
      (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (φ n x - u x))
      2 volume < ε j := by
    apply eventually_all.mpr
    intro i
    simpa only [hw, DeGiorgi.MemW1pWitness.restrict] using
      (tendsto_order.1 (herr i)).2 (ε j) (hε j)
  obtain ⟨n, hn, hb⟩ := (he.and hinterval).exists
  exact ⟨φ n, hsmooth n, hb, hn⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionMixing ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace OpenPlanePartition
variable {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
  (ρ : OpenPlanePartition Ω ι)
public def mix (v : ι → EuclideanPlane → ℝ) (x : EuclideanPlane) : ℝ :=
  ∑ᶠ i, ρ.weight i x * v i x
theorem point_finite (x : EuclideanPlane) : HasFiniteSupport (fun i => ρ.weight i x) := by
  by_cases hx : x ∈ Ω
  · exact ρ.locallyFinite.point_finite ⟨x, hx⟩
  · have hz : ∀i, ρ.weight i x = 0 := fun i =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (ρ.inside i h))
    change (Function.support (fun i => ρ.weight i x)).Finite
    apply finite_empty.subset
    intro i hi
    exact False.elim (hi (hz i))
theorem mix_mem_Icc (v : ι → EuclideanPlane → ℝ) {x : EuclideanPlane}
    (hx : x ∈ Ω) {a b : ℝ} (hv : ∀i, ρ.weight i x ≠ 0 → v i x ∈ Icc a b) :
    ρ.mix v x ∈ Icc a b := by
  simpa only [mix, smul_eq_mul] using (convex_Icc a b).finsum_mem
    (fun i => ρ.nonneg i x) (ρ.sum_one ⟨x, hx⟩) hv
theorem eventually_finite_weights {x : EuclideanPlane} (hx : x ∈ Ω) :
    ∃s : Finset ι, ∀ᶠ y in 𝓝 x, ∀i ∉ s, ρ.weight i y = 0 := by
  classical
  obtain ⟨T, hT, hfin⟩ := ρ.locallyFinite ⟨x, hx⟩
  refine ⟨hfin.toFinset, ?_⟩
  have hsub : ∀ᶠ y : Ω in 𝓝 ⟨x, hx⟩, ∀i ∉ hfin.toFinset, ρ.weight i y = 0 := by
    filter_upwards [hT] with y hy i hi
    by_contra hn
    apply hi
    exact hfin.mem_toFinset.mpr ⟨y, hn, hy⟩
  have hmap : ∀ᶠ y in Filter.map (Subtype.val : Ω → EuclideanPlane) (𝓝 ⟨x, hx⟩),
      ∀i ∉ hfin.toFinset, ρ.weight i y = 0 := hsub
  have hm : Filter.map (Subtype.val : Ω → EuclideanPlane) (𝓝 (⟨x, hx⟩ : Ω)) = 𝓝 x :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩
  rwa [hm] at hmap
theorem mix_eventually_eq_sum (v : ι → EuclideanPlane → ℝ)
    {x : EuclideanPlane} (hx : x ∈ Ω) :
    ∃s : Finset ι, ρ.mix v =ᶠ[𝓝 x] fun y => ∑ i ∈ s, ρ.weight i y * v i y := by
  classical
  obtain ⟨s, hs⟩ := ρ.eventually_finite_weights hx
  refine ⟨s, hs.mono fun y hy => ?_⟩
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra his
  apply hi
  change ρ.weight i y * v i y = 0
  rw [hy i his, zero_mul]
theorem mix_contDiffOn (v : ι → EuclideanPlane → ℝ)
    (hv : ∀i, ContDiff ℝ (⊤ : ℕ∞) (v i)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ρ.mix v) Ω := by
  intro x hx
  obtain ⟨s, hs⟩ := ρ.mix_eventually_eq_sum v hx
  apply ContDiffAt.contDiffWithinAt
  apply ((ContDiff.sum (fun i _ => (ρ.smooth i).mul (hv i))).contDiffAt).congr_of_eventuallyEq
  exact hs
theorem mix_fderiv (v : ι → EuclideanPlane → ℝ)
    (hv : ∀i, ContDiff ℝ (⊤ : ℕ∞) (v i)) {x : EuclideanPlane} (hx : x ∈ Ω) :
    fderiv ℝ (ρ.mix v) x =
      ∑ᶠ i, fderiv ℝ (fun y => ρ.weight i y * v i y) x := by
  classical
  obtain ⟨s, hs⟩ := ρ.eventually_finite_weights hx
  have hsum : ρ.mix v =ᶠ[𝓝 x] fun y => ∑ i ∈ s, ρ.weight i y * v i y := by
    filter_upwards [hs] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra his
    apply hi
    change ρ.weight i y * v i y = 0
    rw [hy i his, zero_mul]
  rw [hsum.fderiv_eq]
  rw [fderiv_fun_sum (fun i _ =>
    ((ρ.smooth i).mul (hv i)).differentiable (by simp) x)]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra his
  apply hi
  change fderiv ℝ (fun y => ρ.weight i y * v i y) x = 0
  have hz : (fun y => ρ.weight i y * v i y) =ᶠ[𝓝 x] (fun _ => 0) :=
    hs.mono fun y hy => by
      change ρ.weight i y * v i y = 0
      rw [hy i his, zero_mul]
  rw [hz.fderiv_eq]
  exact fderiv_const_apply 0
end OpenPlanePartition
theorem finite_partition_gradient_error
    {ι : Type*} (s : Finset ι) (w dw v dv : ι → ℝ) (u G : ℝ)
    (hw : ∑i ∈ s, w i = 1) (hdw : ∑i ∈ s, dw i = 0) :
    (∑i ∈ s, (w i * dv i + dw i * v i)) - G =
      ∑i ∈ s, (w i * (dv i - G) + dw i * (v i - u)) := by
  simp_rw [mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw, hdw]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionErrorSum ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
public def partitionDerivativeError
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (u : EuclideanPlane → ℝ)
    (G : ι → EuclideanPlane → EuclideanPlane) (v : ι → EuclideanPlane → ℝ)
    (i : Fin 2) (j : ι) (x : EuclideanPlane) : ℝ :=
  ρ.weight j x * ((fderiv ℝ (v j) x) (EuclideanSpace.single i 1) - G j x i) +
    (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * (v j x - u x)
theorem partitionDerivativeError_pointFinite
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (u : EuclideanPlane → ℝ)
    (G : ι → EuclideanPlane → EuclideanPlane) (v : ι → EuclideanPlane → ℝ)
    (i : Fin 2) (x : EuclideanPlane) :
    HasFiniteSupport (fun j => partitionDerivativeError ρ u G v i j x) := by
  classical
  by_cases hx : x ∈ Ω
  · obtain ⟨s, hs⟩ := ρ.eventually_finite_weights hx
    apply s.finite_toSet.subset
    intro j hj
    by_contra hjs
    apply hj
    change partitionDerivativeError ρ u G v i j x = 0
    have hz : ρ.weight j =ᶠ[𝓝 x] (fun _ => 0) := hs.mono fun _ hy => hy j hjs
    have hd : fderiv ℝ (ρ.weight j) x = 0 := by
      rw [hz.fderiv_eq]
      exact fderiv_const_apply 0
    simp only [partitionDerivativeError, hz.eq_of_nhds, hd,
      zero_apply, zero_mul, zero_add]
  · apply finite_empty.subset
    intro j hj
    apply False.elim
    apply hj
    change partitionDerivativeError ρ u G v i j x = 0
    have hnot : x ∉ tsupport (ρ.weight j) := fun h => hx (ρ.inside j h)
    simp only [partitionDerivativeError, image_eq_zero_of_notMem_tsupport hnot,
      fderiv_of_notMem_tsupport ℝ hnot, zero_apply, zero_mul, zero_add]
theorem exists_partition_approximation_with_summed_error
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, IsOpen (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (u : EuclideanPlane → ℝ) (hu : ∀j, DeGiorgi.MemW1pWitness 2 u (W j))
    (hunit : ∀j x, x ∈ W j → u x ∈ Icc 0 1)
    (ε : ι → ℝ≥0∞) (hε : ∀j, 0 < ε j) :
    ∃v : ι → EuclideanPlane → ℝ,
      (∀j, (ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
          ∀x, v j x ∈ Icc 0 1) ∧
        ∀a b : ℝ, (∀x ∈ W j, u x ∈ Icc a b) →
          ∀x ∈ tsupport (ρ.weight j), v j x ∈ Icc a b) ∧
      ∀i : Fin 2, eLpNorm (fun x => ∑ᶠ j,
        partitionDerivativeError ρ u (fun j => (hu j).weakGrad) v i j x)
        2 volume ≤ ∑' j, ε j := by
  obtain ⟨v, hv⟩ := exists_partition_smooth_approximants ρ W hW hsub u hu hunit ε hε
  refine ⟨v, fun j => ⟨(hv j).1, (hv j).2.1⟩, ?_⟩
  intro i
  apply (eLpNorm_finsum_le_tsum_of_pointFinite volume _ ?_
    (partitionDerivativeError_pointFinite ρ u _ v i)).trans
  · exact ENNReal.tsum_le_tsum (fun j => ((hv j).2.2 i).le)
  · intro j
    exact aestronglyMeasurable_partition_derivative_error (hW j) (hu j)
      (hv j).1.1 (ρ.smooth j) (hsub j) i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionGradientIdentity ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace OpenPlanePartition
variable {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
  (ρ : OpenPlanePartition Ω ι)
theorem finite_weights_and_derivatives {x : EuclideanPlane} (hx : x ∈ Ω) :
    ∃s : Finset ι,
      (∀j ∉ s, ρ.weight j x = 0 ∧ fderiv ℝ (ρ.weight j) x = 0) ∧
      (ρ.mix (fun _ _ => 1) =ᶠ[𝓝 x] fun y => ∑j ∈ s, ρ.weight j y) ∧
      (∑j ∈ s, ρ.weight j x) = 1 ∧ (∑j ∈ s, fderiv ℝ (ρ.weight j) x) = 0 := by
  classical
  obtain ⟨s, hs⟩ := ρ.eventually_finite_weights hx
  have heq : ρ.mix (fun _ _ => 1) =ᶠ[𝓝 x] fun y => ∑j ∈ s, ρ.weight j y := by
    filter_upwards [hs] with y hy
    simp only [mix, mul_one]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hjs
    exact hj (hy j hjs)
  have hone : (fun y => ∑j ∈ s, ρ.weight j y) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [hs, Ω.isOpen.mem_nhds hx] with y hy hyΩ
    rw [← ρ.sum_one ⟨y, hyΩ⟩]
    symm
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hjs
    exact hj (hy j hjs)
  refine ⟨s, ?_, heq, hone.eq_of_nhds, ?_⟩
  · intro j hj
    have hz : ρ.weight j =ᶠ[𝓝 x] (fun _ => 0) := hs.mono fun _ hy => hy j hj
    refine ⟨hz.eq_of_nhds, ?_⟩
    rw [hz.fderiv_eq]
    exact fderiv_const_apply 0
  · calc
      _ = fderiv ℝ (fun y => ∑j ∈ s, ρ.weight j y) x :=
        (fderiv_fun_sum (fun j _ => (ρ.smooth j).differentiable (by simp) x)).symm
      _ = fderiv ℝ (fun _ : EuclideanPlane => (1 : ℝ)) x := hone.fderiv_eq
      _ = 0 := fderiv_const_apply 1
theorem mix_gradient_error_identity
    (u : EuclideanPlane → ℝ) (G : ι → EuclideanPlane → EuclideanPlane)
    (v : ι → EuclideanPlane → ℝ) (hv : ∀j, ContDiff ℝ (⊤ : ℕ∞) (v j))
    {x : EuclideanPlane} (hx : x ∈ Ω) (i : Fin 2) :
    (fderiv ℝ (ρ.mix v) x) (EuclideanSpace.single i 1) -
      (∑ᶠ j, ρ.weight j x * G j x i) =
      ∑ᶠ j, partitionDerivativeError ρ u G v i j x := by
  classical
  obtain ⟨s, hz, _, _, hd⟩ := ρ.finite_weights_and_derivatives hx
  have hmix := ρ.mix_fderiv v hv hx
  have hzero (j : ι) (hj : j ∉ s) :
      fderiv ℝ (fun y => ρ.weight j y * v j y) x = 0 := by
    rw [fderiv_fun_mul ((ρ.smooth j).differentiable (by simp) x)
      ((hv j).differentiable (by simp) x), (hz j hj).1, (hz j hj).2]
    simp
  have hf : (∑ᶠ j, fderiv ℝ (fun y => ρ.weight j y * v j y) x) =
      ∑j ∈ s, fderiv ℝ (fun y => ρ.weight j y * v j y) x := by
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hjs
    exact hj (hzero j hjs)
  have hG : (∑ᶠ j, ρ.weight j x * G j x i) = ∑j ∈ s, ρ.weight j x * G j x i := by
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hjs
    apply hj
    change ρ.weight j x * G j x i = 0
    rw [(hz j hjs).1, zero_mul]
  have herr : (∑ᶠ j, partitionDerivativeError ρ u G v i j x) =
      ∑j ∈ s, partitionDerivativeError ρ u G v i j x := by
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hjs
    apply hj
    change partitionDerivativeError ρ u G v i j x = 0
    simp only [partitionDerivativeError, (hz j hjs).1, (hz j hjs).2,
      zero_apply, zero_mul, zero_add]
  have hd' : (∑j ∈ s, (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1)) = 0 := by
    simpa only [sum_apply, zero_apply] using
      congrArg (fun A : EuclideanPlane →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hd
  rw [hmix, hf, hG, herr]
  simp only [sum_apply]
  have hprod (j : ι) :
      (fderiv ℝ (fun y => ρ.weight j y * v j y) x) (EuclideanSpace.single i 1) =
      ρ.weight j x * (fderiv ℝ (v j) x) (EuclideanSpace.single i 1) +
      (fderiv ℝ (ρ.weight j) x) (EuclideanSpace.single i 1) * v j x := by
    rw [fderiv_fun_mul ((ρ.smooth j).differentiable (by simp) x)
      ((hv j).differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hprod, partitionDerivativeError, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hd']
  ring
end OpenPlanePartition
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PositivePartitionSmoothing ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_positive_partition_smoothing
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, IsOpen (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (u : EuclideanPlane → ℝ) (hu : ∀j, DeGiorgi.MemW1pWitness 2 u (W j))
    (hunit : ∀j x, x ∈ W j → u x ∈ Icc 0 1)
    (ε : ι → ℝ≥0∞) (hε : ∀j, 0 < ε j) :
    ∃v : EuclideanPlane → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧ (∀x ∈ Ω, v x ∈ Icc 0 1) ∧
      (∀x ∈ Ω, ∀a b : ℝ,
        (∀j, ρ.weight j x ≠ 0 → ∀y ∈ W j, u y ∈ Icc a b) → v x ∈ Icc a b) ∧
      ∀i : Fin 2, eLpNorm (fun x =>
        (fderiv ℝ v x) (EuclideanSpace.single i 1) -
          ∑ᶠ j, ρ.weight j x * (hu j).weakGrad x i) 2 (volume.restrict Ω) ≤ ∑' j, ε j := by
  obtain ⟨v, hv, he⟩ := exists_partition_approximation_with_summed_error
    ρ W hW hsub u hu hunit ε hε
  have hsmooth (j : ι) := (hv j).1.1
  refine ⟨ρ.mix v, ρ.mix_contDiffOn v hsmooth, ?_, ?_, ?_⟩
  · intro x hx
    exact ρ.mix_mem_Icc v hx (fun j _ => (hv j).1.2.2 x)
  · intro x hx a b hab
    exact ρ.mix_mem_Icc v hx (fun j hj =>
      (hv j).2 a b (hab j hj) x (subset_tsupport (ρ.weight j) hj))
  · intro i
    calc
      _ = eLpNorm (fun x => ∑ᶠ j,
          partitionDerivativeError ρ u (fun j => (hu j).weakGrad) v i j x)
          2 (volume.restrict Ω) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact ρ.mix_gradient_error_identity u _ v hsmooth hx i
      _ ≤ eLpNorm (fun x => ∑ᶠ j,
          partitionDerivativeError ρ u (fun j => (hu j).weakGrad) v i j x) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ _ := he i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionGradientBound ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem partition_component_pointFinite
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (G : ι → EuclideanPlane → ℝ) (x : EuclideanPlane) :
    HasFiniteSupport (fun j => ρ.weight j x * G j x) := by
  apply (ρ.point_finite x).subset
  intro j hj
  by_contra hn
  apply hj
  change ρ.weight j x * G j x = 0
  rw [show ρ.weight j x = 0 from not_not.mp hn, zero_mul]
theorem partition_component_aestronglyMeasurable
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, MeasurableSet (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (G : ι → EuclideanPlane → ℝ)
    (hG : ∀j, AEStronglyMeasurable (G j) (volume.restrict (W j))) :
    AEStronglyMeasurable (fun x => ∑ᶠ j, ρ.weight j x * G j x) volume := by
  exact aestronglyMeasurable_finsum_of_pointFinite volume _
    (fun j => aestronglyMeasurable_mul_of_support (hW j) (hG j) (ρ.smooth j).continuous
      ((subset_tsupport (ρ.weight j)).trans (hsub j)))
    (partition_component_pointFinite ρ G)
theorem partition_component_bound
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, MeasurableSet (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (G : ι → EuclideanPlane → ℝ) (g : EuclideanPlane → ℝ)
    (hG : ∀j, ∀ᵐ x ∂volume.restrict (W j), |G j x| ≤ g x) :
    ∀ᵐ x ∂volume.restrict Ω, |∑ᶠ j, ρ.weight j x * G j x| ≤ g x := by
  have hglobal : ∀ᵐ x ∂(volume : Measure EuclideanPlane), ∀j, x ∈ W j → |G j x| ≤ g x :=
    ae_all_iff.mpr (fun j => (ae_restrict_iff' (hW j)).1 (hG j))
  filter_upwards [ae_restrict_of_ae hglobal, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  have hb : (∑ᶠ j, ρ.weight j x * G j x) ∈ Icc (-g x) (g x) := by
    simpa only [smul_eq_mul] using (convex_Icc (-g x) (g x)).finsum_mem
      (fun j => ρ.nonneg j x) (ρ.sum_one ⟨x, hxΩ⟩)
      (fun j hj => abs_le.mp (hx j (hsub j (subset_tsupport (ρ.weight j) hj))))
  exact abs_le.mpr hb
theorem partition_component_memLp
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, MeasurableSet (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (G : ι → EuclideanPlane → ℝ)
    (hGm : ∀j, AEStronglyMeasurable (G j) (volume.restrict (W j)))
    {g : EuclideanPlane → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (hG : ∀j, ∀ᵐ x ∂volume.restrict (W j), |G j x| ≤ g x) :
    MemLp (fun x => ∑ᶠ j, ρ.weight j x * G j x) 2 (volume.restrict Ω) := by
  apply hg.of_le (partition_component_aestronglyMeasurable ρ W hW hsub G hGm).restrict
  filter_upwards [partition_component_bound ρ W hW hsub G g hG] with x hx
  simpa only [Real.norm_eq_abs] using hx.trans (le_abs_self (g x))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionGradientEnergy ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem partition_smooth_gradient_energy
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    (hW : ∀j, MeasurableSet (W j)) (hsub : ∀j, tsupport (ρ.weight j) ⊆ W j)
    (G : ι → EuclideanPlane → ℝ)
    (hGm : ∀j, AEStronglyMeasurable (G j) (volume.restrict (W j)))
    {g : EuclideanPlane → ℝ} (hg : MemLp g 2 (volume.restrict Ω))
    (hG : ∀j, ∀ᵐ x ∂volume.restrict (W j), |G j x| ≤ g x)
    {w : EuclideanPlane → ℝ}
    (i : Fin 2) {ε : ℝ≥0∞}
    (herr : eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1) -
      ∑ᶠj, ρ.weight j x * G j x) 2 (volume.restrict Ω) < ε) :
    MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ∧
    eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) ≤
      ε + eLpNorm g 2 (volume.restrict Ω) := by
  let P : EuclideanPlane → ℝ := fun x => ∑ᶠj, ρ.weight j x * G j x
  let D : EuclideanPlane → ℝ := fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)
  have hP : MemLp P 2 (volume.restrict Ω) :=
    partition_component_memLp ρ W hW hsub G hGm hg hG
  have hD_aesm : AEStronglyMeasurable D (volume.restrict Ω) :=
    (measurable_fderiv_apply_const ℝ w (EuclideanSpace.single i 1)).aestronglyMeasurable
  have hE : MemLp (fun x => D x - P x) 2 (volume.restrict Ω) :=
    ⟨hD_aesm.sub hP.aestronglyMeasurable, herr.trans_le le_top⟩
  have hsum : (fun x => (D x - P x) + P x) = D := by
    funext x
    exact sub_add_cancel _ _
  have hnormP : eLpNorm P 2 (volume.restrict Ω) ≤ eLpNorm g 2 (volume.restrict Ω) := by
    apply eLpNorm_mono_ae_real
    simpa only [Real.norm_eq_abs] using partition_component_bound ρ W hW hsub G g hG
  constructor
  · have hh := hE.add hP
    change MemLp D 2 (volume.restrict Ω)
    convert hh using 1
    funext x
    exact (sub_add_cancel (D x) (P x)).symm
  · change eLpNorm D 2 (volume.restrict Ω) ≤ _
    calc
      _ = eLpNorm (fun x => (D x - P x) + P x) 2 (volume.restrict Ω) := by rw [hsum]
      _ ≤ eLpNorm (fun x => D x - P x) 2 (volume.restrict Ω) +
          eLpNorm P 2 (volume.restrict Ω) := eLpNorm_add_le hE.aestronglyMeasurable hP.aestronglyMeasurable (by norm_num)
      _ ≤ _ := add_le_add herr.le hnormP
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.OpenDomainRepresentative ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
public def openZeroExtension (D : Set EuclideanPlane) (w : EuclideanPlane → ℝ) : EuclideanPlane → ℝ := by
  classical
  exact D.piecewise w (fun _ => 0)
theorem openZeroExtension_eq {D : Set EuclideanPlane} {w : EuclideanPlane → ℝ}
    {x : EuclideanPlane} (hx : x ∈ D) : openZeroExtension D w x = w x := by
  classical
  exact piecewise_eq_of_mem D w (fun _ => 0) hx
theorem openZeroExtension_measurable {D : Set EuclideanPlane} (hD : IsOpen D)
    {w : EuclideanPlane → ℝ} (hw : ContinuousOn w D) : Measurable (openZeroExtension D w) := by
  classical
  exact hw.measurable_piecewise continuousOn_const hD.measurableSet
theorem openZeroExtension_contDiffOn {D : Set EuclideanPlane}
    {w : EuclideanPlane → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w D) :
    ContDiffOn ℝ (⊤ : ℕ∞) (openZeroExtension D w) D :=
  hw.congr (fun _ hx => openZeroExtension_eq hx)
theorem openZeroExtension_fderiv {D : Set EuclideanPlane} (hD : IsOpen D)
    (w : EuclideanPlane → ℝ) {x : EuclideanPlane} (hx : x ∈ D) :
    fderiv ℝ (openZeroExtension D w) x = fderiv ℝ w x := by
  have he : openZeroExtension D w =ᶠ[𝓝 x] w := by
    filter_upwards [hD.mem_nhds hx] with y hy
    exact openZeroExtension_eq hy
  exact he.fderiv_eq
theorem openZeroExtension_mem_Icc {D : Set EuclideanPlane} {w : EuclideanPlane → ℝ}
    (hw : ∀x ∈ D, w x ∈ Icc 0 1) : ∀x, openZeroExtension D w x ∈ Icc 0 1 := by
  classical
  intro x
  by_cases hx : x ∈ D
  · rw [openZeroExtension_eq hx]
    exact hw x hx
  · change D.piecewise w (fun _ => 0) x ∈ Icc 0 1
    rw [piecewise_eq_of_notMem D w (fun _ => 0) hx]
    exact ⟨le_rfl, zero_le_one⟩
theorem openZeroExtension_gradient_memLp {D : Set EuclideanPlane} (hD : IsOpen D)
    {w : EuclideanPlane → ℝ} {i : Fin 2}
    (hw : MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2 (volume.restrict D)) :
    MemLp (fun x => (fderiv ℝ (openZeroExtension D w) x) (EuclideanSpace.single i 1))
      2 (volume.restrict D) := by
  apply hw.ae_eq
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  rw [openZeroExtension_fderiv hD w hx]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RealGradientNorm ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem real_chart_partial_eLpNorm {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {w : EuclideanPlane → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (euclideanPlaneCoordinates ⁻¹' D))
    (i : Fin 2)
    (hi : MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
      2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' D))) :
    eLpNorm (fun p => (fderiv ℝ (w ∘ euclideanPlaneCoordinates.symm) p)
        (if i = 0 then (1, 0) else (0, 1))) 2 (volume.restrict D) =
      eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
        2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' D)) := by
  have hpre : euclideanPlaneCoordinates.symm ⁻¹' (euclideanPlaneCoordinates ⁻¹' D) = D := by
    ext p; simp
  have hmp : MeasurePreserving euclideanPlaneCoordinates.symm (volume.restrict D)
      (volume.restrict (euclideanPlaneCoordinates ⁻¹' D)) := by
    rw [← hpre]
    exact euclideanPlaneCoordinates_symm_measurePreserving.restrict_preimage
      (hD.preimage euclideanPlaneCoordinates.continuous).measurableSet
  have heq : (fun p => (fderiv ℝ (w ∘ euclideanPlaneCoordinates.symm) p)
        (if i = 0 then (1, 0) else (0, 1))) =ᵐ[volume.restrict D]
      (fun p => (fderiv ℝ w (euclideanPlaneCoordinates.symm p)) (EuclideanSpace.single i 1)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
    exact real_chart_partial_derivative hD hw hp i
  have hcomp : eLpNorm ((fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) ∘
        euclideanPlaneCoordinates.symm) 2 (volume.restrict D) =
      eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
        2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' D)) :=
    eLpNorm_comp_measurePreserving (g := fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
      hi.aestronglyMeasurable hmp
  exact (eLpNorm_congr_ae heq).trans hcomp
theorem real_chart_zeroExtension_partial_eLpNorm {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {w : EuclideanPlane → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (euclideanPlaneCoordinates ⁻¹' D))
    (i : Fin 2)
    (hi : MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
      2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' D))) :
    eLpNorm (fun p =>
        (fderiv ℝ ((openZeroExtension (euclideanPlaneCoordinates ⁻¹' D) w) ∘
          euclideanPlaneCoordinates.symm) p) (if i = 0 then (1, 0) else (0, 1)))
        2 (volume.restrict D) =
      eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
        2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' D)) := by
  have hΩ := hD.preimage euclideanPlaneCoordinates.continuous
  rw [real_chart_partial_eLpNorm hD (openZeroExtension_contDiffOn hw) i
    (openZeroExtension_gradient_memLp hΩ hi)]
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  rw [openZeroExtension_fderiv hΩ w hx]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SliceMeasurability ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {A B : Type*} [MetricSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] [Nonempty A] [MeasurableSpace B]
theorem aestronglyMeasurable_of_dense_measurable_slices
    (μ : Measure A) (ν : Measure B) [SFinite ν] (f : A × B → ℝ)
    (D : Set A) (hD : Dense D)
    (hvertical : ∀x ∈ D, Measurable fun y => f (x, y))
    (hhorizontal : ∀ᵐ y ∂ν, Continuous fun x => f (x, y)) :
    AEStronglyMeasurable f (μ.prod ν) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hD.nonempty
  let q (n : ℕ) : SimpleFunc A A := SimpleFunc.approxOn id measurable_id D x₀ hx₀ n
  have hq (n : ℕ) (x : A) : q n x ∈ D := SimpleFunc.approxOn_mem measurable_id hx₀ n x
  let F (n : ℕ) (p : A × B) := f (q n p.1, p.2)
  have hF (n : ℕ) : Measurable (F n) := by
    let Q := {x : A // x ∈ (q n).range}
    let q' : A → Q := fun x => ⟨q n x, (q n).mem_range_self x⟩
    have hq' : Measurable q' := (q n).measurable.subtype_mk
    have hv : Measurable (fun p : Q × B => f (p.1.val, p.2)) := by
      apply measurable_from_prod_countable_right
      intro x
      apply hvertical x.val
      obtain ⟨a, ha⟩ := SimpleFunc.mem_range.mp x.property
      exact ha ▸ hq n a
    exact hv.comp ((hq'.comp measurable_fst).prodMk measurable_snd)
  apply aestronglyMeasurable_of_tendsto_ae (f := F) atTop
    (fun n => (hF n).stronglyMeasurable.aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hhorizontal] with p hp
  exact hp.tendsto p.1 |>.comp (SimpleFunc.tendsto_approxOn measurable_id hx₀ (hD p.1))
theorem aestronglyMeasurable_of_ae_continuous_slices
    [TopologicalSpace B] [BorelSpace B]
    (μ : Measure A) [μ.IsOpenPosMeasure] (ν : Measure B) [SFinite ν]
    (f : A × B → ℝ)
    (hvertical : ∀ᵐ x ∂μ, Continuous fun y => f (x, y))
    (hhorizontal : ∀ᵐ y ∂ν, Continuous fun x => f (x, y)) :
    AEStronglyMeasurable f (μ.prod ν) := by
  apply aestronglyMeasurable_of_dense_measurable_slices μ ν f
    {x | Continuous fun y => f (x, y)} (μ.dense_of_ae hvertical)
  · intro x hx
    exact hx.measurable
  · exact hhorizontal
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.IntegralLineAbsoluteContinuity ===
section
open Set Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
theorem absolutelyContinuousOnInterval_of_dist_le
    {f : ℝ → X} {g : ℝ → Y} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hfg : ∀x ∈ uIcc a b, ∀y ∈ uIcc a b, dist (f x) (f y) ≤ dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  apply lt_of_le_of_lt _ (h E hE hlen)
  exact Finset.sum_le_sum fun i hi => hfg _ (hE.1 i hi).1 _ (hE.1 i hi).2
theorem absolutelyContinuousOnInterval_of_integral_bound
    {f : ℝ → X} {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hfg : ∀x ∈ uIcc a b, ∀y ∈ uIcc a b,
      dist (f x) (f y) ≤ ∫t in uIoc x y, g t) :
    AbsolutelyContinuousOnInterval f a b := by
  apply absolutelyContinuousOnInterval_of_dist_le
    (hg.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc))
  intro x hx y hy
  apply (hfg x hx y hy).trans
  rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left
    (hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hx)))
    (hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hy))),
    intervalIntegral.abs_intervalIntegral_eq]
  simpa only [uIoc_comm y x] using (le_abs_self (∫t in uIoc x y, g t))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.RectangleMeasurability ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem aestronglyMeasurable_on_rectangle_of_ACL
    (f : ℝ × ℝ → ℝ) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hh : ∀ᵐ y ∂volume.restrict (Icc c d),
      AbsolutelyContinuousOnInterval (fun x => f (x, y)) a b)
    (hv : ∀ᵐ x ∂volume.restrict (Icc a b),
      AbsolutelyContinuousOnInterval (fun y => f (x, y)) c d) :
    AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ Ioo c d)) := by
  let U := Ioo a b
  let V := Ioo c d
  let μ : Measure U := volume.comap ((↑) : U → ℝ)
  let ν : Measure V := volume.comap ((↑) : V → ℝ)
  obtain ⟨u, hau, hub⟩ := exists_between hab
  let : Nonempty U := ⟨⟨u, hau, hub⟩⟩
  let : μ.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hμuniv : μ univ = volume U := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
    simp only [image_univ, Subtype.range_coe]
    rfl
  have hνuniv : ν univ = volume V := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
    simp only [image_univ, Subtype.range_coe]
    rfl
  let : IsFiniteMeasure μ := ⟨by rw [hμuniv]; exact measure_Ioo_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by rw [hνuniv]; exact measure_Ioo_lt_top⟩
  have hhv : ∀ᵐ y ∂ν, Continuous fun x : U => f (x.val, y.val) := by
    have h := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hh
    have h' : ∀ᵐ y : V ∂ν, AbsolutelyContinuousOnInterval (fun x => f (x, y.val)) a b :=
      (ae_restrict_iff_subtype (s := V) measurableSet_Ioo).mp h
    filter_upwards [h'] with y hy
    have hc : ContinuousOn (fun x => f (x, y.val)) (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hy.continuousOn
    exact (hc.mono Ioo_subset_Icc_self).domRestrict
  have hvh : ∀ᵐ x ∂μ, Continuous fun y : V => f (x.val, y.val) := by
    have h := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hv
    have h' : ∀ᵐ x : U ∂μ, AbsolutelyContinuousOnInterval (fun y => f (x.val, y)) c d :=
      (ae_restrict_iff_subtype (s := U) measurableSet_Ioo).mp h
    filter_upwards [h'] with x hx
    have hc : ContinuousOn (fun y => f (x.val, y)) (Icc c d) := by
      simpa only [uIcc_of_le hcd.le] using hx.continuousOn
    exact (hc.mono Ioo_subset_Icc_self).domRestrict
  have hF : AEStronglyMeasurable (fun p : U × V => f (p.1.val, p.2.val)) (μ.prod ν) :=
    aestronglyMeasurable_of_ae_continuous_slices μ ν _ hvh hhv
  have hmap : (μ.prod ν).map (Prod.map ((↑) : U → ℝ) ((↑) : V → ℝ)) =
      volume.restrict (Ioo a b ×ˢ Ioo c d) := by
    rw [← Measure.map_prod_map μ ν measurable_subtype_coe measurable_subtype_coe,
      map_comap_subtype_coe measurableSet_Ioo, map_comap_subtype_coe measurableSet_Ioo,
      Measure.prod_restrict]
    rfl
  rw [← hmap]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Ioo).prodMap
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo)).aestronglyMeasurable_map_iff.mpr hF
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RectangleNeighborhoods ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
namespace CircleDomainRigidity
theorem exists_closed_rectangle_inside_open
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p : ℝ × ℝ} (hp : p ∈ U) :
    ∃a b c d : ℝ, a < b ∧ c < d ∧ p ∈ Ioo a b ×ˢ Ioo c d ∧
      Icc a b ×ˢ Icc c d ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  refine ⟨p.1 - ε/2, p.1 + ε/2, p.2 - ε/2, p.2 + ε/2,
    by linarith, by linarith, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
  intro q hq
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  constructor <;> apply abs_lt.mpr
  · constructor <;> linarith [hq.1.1, hq.1.2]
  · constructor <;> linarith [hq.2.1, hq.2.2]
theorem aestronglyMeasurable_on_open_of_rectangles
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (f : ℝ × ℝ → ℝ)
    (hf : ∀a b c d : ℝ, a < b → c < d → Icc a b ×ˢ Icc c d ⊆ U →
      AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ Ioo c d))) :
    AEStronglyMeasurable f (volume.restrict U) := by
  choose a b c d hab hcd hp hsub using fun p : U => exists_closed_rectangle_inside_open hU p.property
  let R (p : U) := Ioo (a p) (b p) ×ˢ Ioo (c p) (d p)
  have hRo (p : U) : IsOpen (R p) := isOpen_Ioo.prod isOpen_Ioo
  have hRsub (p : U) : R p ⊆ U :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans (hsub p)
  have heq : (⋃p : U, R p) = U := by
    apply Subset.antisymm
    · exact iUnion_subset hRsub
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable R hRo
  let : Countable T := hT.to_subtype
  have hpatch : AEStronglyMeasurable f (volume.restrict (⋃p : T, R p.val)) := by
    apply AEStronglyMeasurable.iUnion
    intro p
    exact hf _ _ _ _ (hab p.val) (hcd p.val) (hsub p.val)
  have hTU : (⋃p : T, R p.val) = U := by
    rw [iUnion_subtype, hcover, heq]
  rwa [hTU] at hpatch
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ShrinkingRectangleCover ===
section
open Set Metric
namespace CircleDomainRigidity
theorem dist_le_infDist_of_small_ball
    {X : Type*} [MetricSpace X] (B : Set X) {c x y : X}
    (hx : x ∈ ball c (infDist c B / 4)) (hy : y ∈ ball c (infDist c B / 4)) :
    dist y x ≤ infDist x B := by
  have hxc : dist c x < infDist c B / 4 := by simpa only [mem_ball, dist_comm] using hx
  have hyc : dist y c < infDist c B / 4 := hy
  have hi := infDist_le_infDist_add_dist (x := c) (y := x) (s := B)
  have ht := dist_triangle y c x
  linarith [infDist_nonneg (x := c) (s := B)]
theorem exists_small_closed_coordinate_rectangle
    {X : Type*} [MetricSpace X] {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    (q : EuclideanPlane → X) (hq : ContinuousOn q Ω)
    (B : Set X) (hB : IsClosed B) (hne : B.Nonempty)
    {x : EuclideanPlane} (hx : x ∈ Ω) (hqx : q x ∉ B) :
    ∃a b c d : ℝ, a < b ∧ c < d ∧
      euclideanPlaneCoordinates x ∈ Ioo a b ×ˢ Ioo c d ∧
      (euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ Ω) ∧
      (∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d),
        ∀z ∈ euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d),
          dist (q y) (q z) ≤ infDist (q z) B) := by
  let V := Ω ∩ q ⁻¹' ball (q x) (infDist (q x) B / 4)
  have hδ : 0 < infDist (q x) B / 4 := div_pos
    ((hB.notMem_iff_infDist_pos hne).1 hqx) (by norm_num)
  have hV : IsOpen V := hq.isOpen_inter_preimage hΩ isOpen_ball
  have hxV : x ∈ V := ⟨hx, mem_ball_self hδ⟩
  have hVe : IsOpen (euclideanPlaneCoordinates '' V) :=
    euclideanPlaneCoordinates.toHomeomorph.isOpenMap V hV
  obtain ⟨a, b, c, d, hab, hcd, hpoint, hrect⟩ := exists_closed_rectangle_inside_open hVe
    (mem_image_of_mem euclideanPlaneCoordinates hxV)
  have hsub : euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ V := by
    intro y hy
    obtain ⟨z, hz, heq⟩ := hrect hy
    exact euclideanPlaneCoordinates.injective heq ▸ hz
  refine ⟨a, b, c, d, hab, hcd, hpoint, hsub.trans inter_subset_left, ?_⟩
  intro y hy z hz
  exact dist_le_infDist_of_small_ball B (hsub hz).2 (hsub hy).2
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ShrinkingRectanglePartition ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_shrinking_rectangle_partition
    {X : Type*} [MetricSpace X] (Ω : TopologicalSpace.Opens EuclideanPlane)
    (q : EuclideanPlane → X) (hq : ContinuousOn q Ω)
    (B : Set X) (hB : IsClosed B) (hne : B.Nonempty) (hqB : ∀x ∈ Ω, q x ∉ B) :
    ∃ (ι : Type) (_ : Countable ι) (ρ : OpenPlanePartition Ω ι)
      (a b c d : ι → ℝ),
      (∀j, a j < b j ∧ c j < d j) ∧
      (∀j, euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)) ⊆ Ω) ∧
      (∀j, tsupport (ρ.weight j) ⊆
        euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (d j))) ∧
      (∀j x, x ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)) →
        ∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)),
          dist (q y) (q x) ≤ Metric.infDist (q x) B) := by
  choose a b c d hab hcd hpoint hrect hpair using
    fun x : Ω => exists_small_closed_coordinate_rectangle Ω.isOpen q hq B hB hne
      x.property (hqB x x.property)
  let U : Ω → Set Ω := fun x => (fun y : Ω => euclideanPlaneCoordinates y) ⁻¹'
    (Ioo (a x) (b x) ×ˢ Ioo (c x) (d x))
  have hU (x : Ω) : U x ∈ 𝓝 x := by
    apply IsOpen.mem_nhds
    · exact (isOpen_Ioo.prod isOpen_Ioo).preimage
        (euclideanPlaneCoordinates.continuous.comp continuous_subtype_val)
    · exact hpoint x
  obtain ⟨ι, hι, ρ, center, hsub⟩ := exists_openPlanePartition Ω U hU
  refine ⟨ι, hι, ρ, a ∘ center, b ∘ center, c ∘ center, d ∘ center,
    fun j => ⟨hab (center j), hcd (center j)⟩, fun j => hrect (center j), ?_, ?_⟩
  · intro j x hx
    obtain ⟨y, hy, rfl⟩ := hsub j hx
    exact hy
  · intro j x hx y hy
    exact hpair (center j) y hy x hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmallShrinkingRectanglePartition ===
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_small_closed_coordinate_rectangle_with_diameter
    {X : Type*} [MetricSpace X] {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    (q : EuclideanPlane → X) (hq : ContinuousOn q Ω)
    (B : Set X) (hB : IsClosed B) (hne : B.Nonempty)
    {x : EuclideanPlane} (hx : x ∈ Ω) (hqx : q x ∉ B) :
    ∃a b c d : ℝ, a < b ∧ c < d ∧
      euclideanPlaneCoordinates x ∈ Ioo a b ×ˢ Ioo c d ∧
      (euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ Ω) ∧
      (∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d),
        ∀z ∈ euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d),
          dist (q y) (q z) ≤ infDist (q z) B) ∧
      (∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d),
        ∀z ∈ euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d),
          dist (⟨y 0, y 1⟩ : ℂ) (⟨z 0, z 1⟩ : ℂ) ≤ 1) := by
  let f : EuclideanPlane → ℂ := fun y => ⟨y 0, y 1⟩
  have hf : Continuous f :=
    Complex.equivRealProdCLM.symm.continuous.comp euclideanPlaneCoordinates.continuous
  let V := (Ω ∩ q ⁻¹' ball (q x) (infDist (q x) B / 4)) ∩ f ⁻¹' ball (f x) (1 / 2)
  have hδ : 0 < infDist (q x) B / 4 := div_pos
    ((hB.notMem_iff_infDist_pos hne).1 hqx) (by norm_num)
  have hV : IsOpen V := (hq.isOpen_inter_preimage hΩ isOpen_ball).inter (isOpen_ball.preimage hf)
  have hxV : x ∈ V := ⟨⟨hx, mem_ball_self hδ⟩, mem_ball_self (by norm_num)⟩
  have hVe : IsOpen (euclideanPlaneCoordinates '' V) :=
    euclideanPlaneCoordinates.toHomeomorph.isOpenMap V hV
  obtain ⟨a, b, c, d, hab, hcd, hpoint, hrect⟩ := exists_closed_rectangle_inside_open hVe
    (mem_image_of_mem euclideanPlaneCoordinates hxV)
  have hsub : euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ V := by
    intro y hy
    obtain ⟨z, hz, heq⟩ := hrect hy
    exact euclideanPlaneCoordinates.injective heq ▸ hz
  refine ⟨a, b, c, d, hab, hcd, hpoint, (hsub.trans inter_subset_left).trans inter_subset_left, ?_, ?_⟩
  · intro y hy z hz
    exact dist_le_infDist_of_small_ball B (hsub hz).1.2 (hsub hy).1.2
  · intro y hy z hz
    have h1 : dist (f y) (f x) < 1 / 2 := (hsub hy).2
    have h2' : dist (f z) (f x) < 1 / 2 := (hsub hz).2
    have h2 : dist (f x) (f z) < 1 / 2 := by simpa only [dist_comm] using h2'
    exact (dist_triangle (f y) (f x) (f z)).trans (by linarith)
theorem exists_small_shrinking_rectangle_partition
    {X : Type*} [MetricSpace X] (Ω : TopologicalSpace.Opens EuclideanPlane)
    (q : EuclideanPlane → X) (hq : ContinuousOn q Ω)
    (B : Set X) (hB : IsClosed B) (hne : B.Nonempty) (hqB : ∀x ∈ Ω, q x ∉ B) :
    ∃ (ι : Type) (_ : Countable ι) (ρ : OpenPlanePartition Ω ι)
      (a b c d : ι → ℝ),
      (∀j, a j < b j ∧ c j < d j) ∧
      (∀j, euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)) ⊆ Ω) ∧
      (∀j, tsupport (ρ.weight j) ⊆
        euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (d j))) ∧
      (∀j x, x ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)) →
        ∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)),
          dist (q y) (q x) ≤ Metric.infDist (q x) B) ∧
      (∀j x, x ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)) →
        ∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)),
          dist (⟨x 0, x 1⟩ : ℂ) (⟨y 0, y 1⟩ : ℂ) ≤ 1) := by
  choose a b c d hab hcd hpoint hrect hpair hdiam using
    fun x : Ω => exists_small_closed_coordinate_rectangle_with_diameter Ω.isOpen q hq B hB hne
      x.property (hqB x x.property)
  let U : Ω → Set Ω := fun x => (fun y : Ω => euclideanPlaneCoordinates y) ⁻¹'
    (Ioo (a x) (b x) ×ˢ Ioo (c x) (d x))
  have hU (x : Ω) : U x ∈ 𝓝 x := by
    apply IsOpen.mem_nhds
    · exact (isOpen_Ioo.prod isOpen_Ioo).preimage
        (euclideanPlaneCoordinates.continuous.comp continuous_subtype_val)
    · exact hpoint x
  obtain ⟨ι, hι, ρ, center, hsub⟩ := exists_openPlanePartition Ω U hU
  refine ⟨ι, hι, ρ, a ∘ center, b ∘ center, c ∘ center, d ∘ center,
    fun j => ⟨hab (center j), hcd (center j)⟩, fun j => hrect (center j), ?_, ?_, ?_⟩
  · intro j x hx
    obtain ⟨y, hy, rfl⟩ := hsub j hx
    exact hy
  · intro j x hx y hy
    exact hpair (center j) y hy x hx
  · intro j x hx y hy
    exact hdiam (center j) x hx y hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SphericalAreaLocalization ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public def sphericalAreaDensity (z : ℂ) : ℝ := 4 / (1 + ‖z‖ ^ 2) ^ 2
theorem sphericalAreaDensity_pos (z : ℂ) : 0 < sphericalAreaDensity z := by
  unfold sphericalAreaDensity
  positivity
theorem continuous_sphericalAreaDensity : Continuous sphericalAreaDensity := by
  unfold sphericalAreaDensity
  exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
    (fun z => by positivity)
public def sphericalArea : Measure Sphere :=
  Measure.map ((↑) : ℂ → Sphere)
    (volume.withDensity (fun z => ENNReal.ofReal (sphericalAreaDensity z)))
theorem lintegral_sphericalArea (g : Sphere → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻x, g x ∂sphericalArea =
      ∫⁻z : ℂ, ENNReal.ofReal (sphericalAreaDensity z) * g (z : Sphere) := by
  rw [sphericalArea, lintegral_map hg OnePoint.continuous_coe.measurable]
  exact lintegral_withDensity_eq_lintegral_mul _
    continuous_sphericalAreaDensity.measurable.ennreal_ofReal
    (hg.comp OnePoint.continuous_coe.measurable)
theorem planar_energy_on_compact_finite {K : Set ℂ} (hK : IsCompact K)
    (g : ℂ → ℝ≥0∞)
    (henergy : (∫⁻z, ENNReal.ofReal (sphericalAreaDensity z) * g z ^ 2) < ∞) :
    (∫⁻z in K, g z ^ 2) < ∞ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne continuous_sphericalAreaDensity.continuousOn
  let c := ENNReal.ofReal (sphericalAreaDensity z₀)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (sphericalAreaDensity_pos z₀)).ne'
  have hcle (z : ℂ) (hz : z ∈ K) : c ≤ ENNReal.ofReal (sphericalAreaDensity z) :=
    ENNReal.ofReal_le_ofReal (hmin hz)
  have hbound : c * (∫⁻z in K, g z ^ 2) < ∞ := by
    rw [← lintegral_const_mul' c _ (by exact ENNReal.ofReal_ne_top)]
    apply lt_of_le_of_lt _ henergy
    calc
      (∫⁻z in K, c * g z ^ 2) ≤
          ∫⁻z in K, ENNReal.ofReal (sphericalAreaDensity z) * g z ^ 2 := by
        apply setLIntegral_mono' hK.measurableSet
        intro z hz
        exact mul_le_mul' (hcle z hz) le_rfl
      _ ≤ ∫⁻z, ENNReal.ofReal (sphericalAreaDensity z) * g z ^ 2 :=
        lintegral_mono' Measure.restrict_le_self le_rfl
  by_contra h
  have heq : (∫⁻z in K, g z ^ 2) = ∞ := top_unique (not_lt.mp h)
  simp [heq, ENNReal.mul_top hc] at hbound
theorem planar_energy_quotient_neighborhood_finite
    (π : Sphere → Sphere) (hπ : Continuous π) {O : Set Sphere}
    (hinfty : π OnePoint.infty ∉ closure O)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) :
    (∫⁻z in (fun z : ℂ => π (z : Sphere)) ⁻¹' O, g (z : Sphere) ^ 2) < ∞ := by
  have hK : IsCompact (((↑) : ℂ → Sphere) ⁻¹' (π ⁻¹' closure O)) :=
    isCompact_finite_preimage (isClosed_closure.preimage hπ) hinfty
  have he := planar_energy_on_compact_finite hK (fun z => g (z : Sphere))
  rw [lintegral_sphericalArea _ (hg.pow_const 2)] at henergy
  exact (lintegral_mono_set (preimage_mono subset_closure)).trans_lt (he henergy)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalDensityIntegrability ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem ennreal_le_one_add_sq (a : ℝ≥0∞) : a ≤ 1 + a ^ 2 := by
  by_cases h : a ≤ 1
  · exact h.trans le_self_add
  · have ha : 1 ≤ a := le_of_not_ge h
    calc
      a = a * 1 := (mul_one a).symm
      _ ≤ a * a := mul_le_mul' le_rfl ha
      _ ≤ 1 + a ^ 2 := by rw [pow_two]; exact le_add_self
theorem lintegral_lt_top_of_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ≥0∞)
    (hg : (∫⁻x, g x ^ 2 ∂μ) < ∞) : (∫⁻x, g x ∂μ) < ∞ := by
  apply lt_of_le_of_lt (lintegral_mono fun x => ennreal_le_one_add_sq (g x))
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ, hg⟩
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem planar_density_on_compact_finite
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    {K : Set ℂ} (hK : IsCompact K) : (∫⁻z in K, g (z : Sphere)) < ∞ := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  apply lintegral_lt_top_of_sq
  apply planar_energy_on_compact_finite hK
  rwa [← lintegral_sphericalArea _ (hg.pow_const 2)]
theorem ae_finite_planar_density_slices
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    {K : Set ℂ} (hK : IsCompact K) :
    (∀ᵐ y : ℝ, (∫⁻x : ℝ, K.indicator (fun z => g (z : Sphere)) ⟨x, y⟩) < ∞) ∧
    (∀ᵐ x : ℝ, (∫⁻y : ℝ, K.indicator (fun z => g (z : Sphere)) ⟨x, y⟩) < ∞) := by
  let f : ℂ → ℝ≥0∞ := K.indicator (fun z => g (z : Sphere))
  have hf : Measurable f := (hg.comp OnePoint.continuous_coe.measurable).indicator hK.measurableSet
  have hfin : (∫⁻z, f z) < ∞ := by
    rw [lintegral_indicator hK.measurableSet]
    exact planar_density_on_compact_finite g hg henergy hK
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => f (Complex.equivRealProd.symm p)
  have hF : Measurable F := hf.comp Complex.measurableEquivRealProd.symm.measurable
  have hFfin : (∫⁻p, F p) < ∞ := by
    calc
      _ = ∫⁻z, f z :=
        (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).lintegral_comp hf
      _ < ∞ := hfin
  constructor
  · apply ae_lt_top hF.lintegral_prod_left'
    rw [← lintegral_prod_symm F hF.aemeasurable]
    exact hFfin.ne
  · apply ae_lt_top hF.lintegral_prod_right'
    rw [← lintegral_prod F hF.aemeasurable]
    exact hFfin.ne
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LineLIntegralAbsoluteContinuity ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace CircleDomainRigidity
open AbsolutelyContinuousOnInterval
variable {X : Type*} [PseudoMetricSpace X]
theorem absolutelyContinuousOnInterval_of_lintegral_bound
    {f : ℝ → X} {g : ℝ → ℝ≥0∞} {a b : ℝ}
    (hg : (∫⁻t in uIoc a b, g t) < ∞)
    (hfg : ∀x ∈ uIcc a b, ∀y ∈ uIcc a b,
      ENNReal.ofReal (dist (f x) (f y)) ≤ ∫⁻t in uIoc x y, g t) :
    AbsolutelyContinuousOnInterval f a b := by
  let S (E : ℕ × (ℕ → ℝ × ℝ)) := ⋃i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2
  have hlim : Tendsto (fun E => ∫⁻t in S E, g t ∂volume.restrict (uIoc a b))
      (totalLengthFilter ⊓ 𝓟 (disjWithin a b)) (𝓝 0) :=
    tendsto_setLIntegral_zero hg.ne (tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero a b)
  have hr := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hlim
  simp only [ENNReal.toReal_zero] at hr
  apply squeeze_zero' (Eventually.of_forall fun E =>
    Finset.sum_nonneg (fun _ _ => dist_nonneg)) _ hr
  have hev : ∀ᶠ E in totalLengthFilter ⊓ 𝓟 (disjWithin a b), E ∈ disjWithin a b :=
    eventually_inf_principal.mpr (by simp)
  filter_upwards [hev] with E hE
  have hfin : (∫⁻t in S E, g t ∂volume.restrict (uIoc a b)) ≠ ∞ :=
    (lt_of_le_of_lt (lintegral_mono_set (subset_univ (S E)))
      (by simpa only [Measure.restrict_univ] using hg)).ne
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  change (∑i ∈ Finset.range E.1, ENNReal.ofReal (dist (f (E.2 i).1) (f (E.2 i).2))) ≤
    ∫⁻t in ⋃i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2,
      g t ∂volume.restrict (uIoc a b)
  rw [lintegral_biUnion_finset hE.2 (fun _ _ => measurableSet_uIoc)]
  apply Finset.sum_le_sum
  intro i hi
  rw [Measure.restrict_restrict_of_subset
    (uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi))]
  exact hfg _ (hE.1 i hi).1 _ (hE.1 i hi).2
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzArclengthBounds ===
section
open Set Function MeasureTheory Metric
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
theorem variation_time_identity {a b : PathTime} (hab : a ≤ b) :
    eVariationOn (id : PathTime → PathTime) (Icc a b) = edist b a := by
  have hm : Monotone (Subtype.val : PathTime → ℝ) := fun _ _ h => h
  have he : eVariationOn (id : PathTime → PathTime) (Icc a b) =
      eVariationOn (Subtype.val : PathTime → ℝ) (Icc a b) := rfl
  rw [he]
  have hv := (hm.monotoneOn univ).eVariationOn_eq (mem_univ a) (mem_univ b)
  rw [univ_inter] at hv
  rw [hv]
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (b : ℝ) - a from sub_nonneg.mpr hab)]
variable {X : Type*} [MetricSpace X]
theorem lipschitz_pathLength_Icc_le (γ : RectifiablePath X) {L : ℝ≥0}
    (hL : LipschitzWith L γ.val) {a b : PathTime} (hab : a ≤ b) :
    pathLengthMeasure γ (Icc a b) ≤ L * edist b a := by
  rw [pathLengthMeasure_Icc γ hab]
  have h := hL.lipschitzOnWith.comp_eVariationOn_le (g := id) (s := Icc a b)
    (fun _ _ => mem_univ _)
  simpa only [Function.comp_id, variation_time_identity hab] using h
theorem lipschitz_pathLength_le_diameter (γ : RectifiablePath X) {L : ℝ≥0}
    (hL : LipschitzWith L γ.val) (s : Set PathTime) :
    pathLengthMeasure γ s ≤ L * ediam s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hc : IsCompact (closure s) := isClosed_closure.isCompact
  obtain ⟨a, ha⟩ := hc.exists_isLeast hne.closure
  obtain ⟨b, hb⟩ := hc.exists_isGreatest hne.closure
  have hab : a ≤ b := ha.2 hb.1
  have hs : s ⊆ Icc a b := fun t ht => ⟨ha.2 (subset_closure ht), hb.2 (subset_closure ht)⟩
  calc
    pathLengthMeasure γ s ≤ pathLengthMeasure γ (Icc a b) := measure_mono hs
    _ ≤ L * edist b a := lipschitz_pathLength_Icc_le γ hL hab
    _ ≤ L * ediam (closure s) := mul_le_mul' le_rfl (edist_le_ediam_of_mem hb.1 ha.1)
    _ = _ := by rw [ediam_closure]
theorem lipschitz_pathLength_le_hausdorff (γ : RectifiablePath X) {L : ℝ≥0}
    (hL : LipschitzWith L γ.val) (hL0 : L ≠ 0) :
    pathLengthMeasure γ ≤ (L : ℝ≥0∞) • (μH[1] : Measure PathTime) := by
  have hL0' : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast hL0
  let μ : Measure PathTime := (L : ℝ≥0∞)⁻¹ • pathLengthMeasure γ
  have hμ : μ ≤ (μH[1] : Measure PathTime) := by
    apply Measure.le_hausdorffMeasure 1 μ ∞ (by simp)
    intro s _
    change (L : ℝ≥0∞)⁻¹ * pathLengthMeasure γ s ≤ ediam s ^ (1 : ℝ)
    rw [ENNReal.rpow_one]
    calc
      _ ≤ (L : ℝ≥0∞)⁻¹ * ((L : ℝ≥0∞) * ediam s) :=
        mul_le_mul' le_rfl (lipschitz_pathLength_le_diameter γ hL s)
      _ = ediam s := by rw [← mul_assoc, ENNReal.inv_mul_cancel hL0' ENNReal.coe_ne_top, one_mul]
  apply Measure.le_iff.mpr
  intro s hs
  have h := mul_le_mul' (le_refl (L : ℝ≥0∞)) (hμ s)
  change (L : ℝ≥0∞) * ((L : ℝ≥0∞)⁻¹ * pathLengthMeasure γ s) ≤
    (L : ℝ≥0∞) * (μH[1] : Measure PathTime) s at h
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hL0' ENNReal.coe_ne_top, one_mul] at h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BilipschitzPathCost ===
section
open Set Function MeasureTheory Metric
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
theorem bilipschitz_pathOccupation_le (γ : RectifiablePath X) {L K : ℝ≥0}
    (hL : LipschitzWith L γ.val) (hL0 : L ≠ 0)
    (hK : AntilipschitzWith K γ.val) :
    pathOccupation γ ≤ ((L : ℝ≥0∞) * K) •
      (μH[1] : Measure X).restrict (range γ.val) := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [pathOccupation_apply γ hs]
  have he : γ.val ⁻¹' s = γ.val ⁻¹' (s ∩ range γ.val) := by
    ext t
    simp only [mem_preimage, mem_inter_iff]
    exact ⟨fun h => ⟨h, mem_range_self t⟩, And.left⟩
  calc
    pathLengthMeasure γ (γ.val ⁻¹' s) ≤
        (L : ℝ≥0∞) * (μH[1] : Measure PathTime) (γ.val ⁻¹' s) :=
      lipschitz_pathLength_le_hausdorff γ hL hL0 _
    _ = (L : ℝ≥0∞) * (μH[1] : Measure PathTime)
        (γ.val ⁻¹' (s ∩ range γ.val)) := by rw [he]
    _ ≤ (L : ℝ≥0∞) * ((K : ℝ≥0∞) * (μH[1] : Measure X) (s ∩ range γ.val)) := by
      apply mul_le_mul' le_rfl
      simpa only [ENNReal.rpow_one] using
        hK.hausdorffMeasure_preimage_le (show (0 : ℝ) ≤ 1 by norm_num) (s ∩ range γ.val)
    _ = _ := by rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, mul_assoc]
theorem bilipschitz_pathCost_lt_top (γ : RectifiablePath X) {L K : ℝ≥0}
    (hL : LipschitzWith L γ.val) (hL0 : L ≠ 0)
    (hK : AntilipschitzWith K γ.val) (g : X → ℝ≥0∞)
    (hfinite : (∫⁻ x in range γ.val, g x ∂(μH[1] : Measure X)) < ∞) :
    (∫⁻ x, g x ∂pathOccupation γ) < ∞ := by
  calc
    (∫⁻ x, g x ∂pathOccupation γ) ≤
        ∫⁻ x, g x ∂(((L : ℝ≥0∞) * K) •
          (μH[1] : Measure X).restrict (range γ.val)) :=
      lintegral_mono' (bilipschitz_pathOccupation_le γ hL hL0 hK) (fun _ => le_rfl)
    _ = ((L : ℝ≥0∞) * K) *
        ∫⁻ x in range γ.val, g x ∂(μH[1] : Measure X) := lintegral_smul_measure _ _
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) hfinite
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzIntervalPaths ===
section
open Set Function Metric
open scoped NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
public def realIntervalPath (a b : ℝ) : C(PathTime, ℝ) where
  toFun s := AffineMap.lineMap a b (s : ℝ)
  continuous_toFun := (lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val
@[simp] theorem realIntervalPath_zero (a b : ℝ) : realIntervalPath a b ⊥ = a := by
  simp [realIntervalPath]
@[simp] theorem realIntervalPath_one (a b : ℝ) : realIntervalPath a b ⊤ = b := by
  simp [realIntervalPath]
theorem realIntervalPath_lipschitz (a b : ℝ) :
    LipschitzWith (nndist a b) (realIntervalPath a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (AffineMap.lineMap a b (s : ℝ)) (AffineMap.lineMap a b (t : ℝ)) ≤ _
  rw [dist_lineMap_lineMap, Subtype.dist_eq, coe_nndist, mul_comm]
theorem realIntervalPath_antilipschitz {a b : ℝ} (hab : a ≠ b) :
    AntilipschitzWith (nndist a b)⁻¹ (realIntervalPath a b) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro s t
  change dist s t ≤ _ * dist (AffineMap.lineMap a b (s : ℝ))
    (AffineMap.lineMap a b (t : ℝ))
  rw [dist_lineMap_lineMap, Subtype.dist_eq, NNReal.coe_inv, coe_nndist,
    mul_left_comm, inv_mul_cancel₀ (dist_ne_zero.mpr hab), mul_one]
theorem realIntervalPath_mem {a b : ℝ} (hab : a ≤ b) (s : PathTime) :
    realIntervalPath a b s ∈ Icc a b := by
  change AffineMap.lineMap a b (s : ℝ) ∈ Icc a b
  rw [AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]
  constructor <;> nlinarith [s.property.1, s.property.2]
theorem range_realIntervalPath {a b : ℝ} (hab : a < b) :
    range (realIntervalPath a b) = Icc a b := by
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact realIntervalPath_mem hab.le s
  · intro y hy
    have hd : 0 < b - a := sub_pos.mpr hab
    let s : PathTime := ⟨(y-a)/(b-a), div_nonneg (sub_nonneg.mpr hy.1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hy.2 a)⟩
    refine ⟨s, ?_⟩
    change AffineMap.lineMap a b ((y-a)/(b-a)) = y
    rw [AffineMap.lineMap_apply_module]
    dsimp
    field_simp
    ring
theorem lipschitz_path_boundedVariation {X : Type*} [MetricSpace X]
    {γ : PathTime → X} {L : ℝ≥0} (hL : LipschitzWith L γ) :
    BoundedVariationOn γ univ := by
  have hid : BoundedVariationOn (id : PathTime → PathTime) univ := by
    change eVariationOn (id : PathTime → PathTime) univ ≠ ∞
    rw [← Icc_bot_top, variation_time_identity (bot_le : (⊥ : PathTime) ≤ ⊤)]
    exact edist_ne_top _ _
  exact hL.comp_boundedVariationOn hid
variable {X : Type*} [MetricSpace X]
theorem intervalChart_lipschitz (φ : ℝ → X) {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) :
    LipschitzWith (L * nndist a b) (φ ∘ realIntervalPath a b) := by
    intro s t
    calc
      edist (φ (realIntervalPath a b s)) (φ (realIntervalPath a b t)) ≤
          L * edist (realIntervalPath a b s) (realIntervalPath a b t) :=
        hL (realIntervalPath_mem hab s) (realIntervalPath_mem hab t)
      _ ≤ (L * nndist a b : ℝ≥0) * edist s t := by
        calc
          _ ≤ (L : ℝ≥0∞) * ((nndist a b : ℝ≥0∞) * edist s t) :=
            mul_le_mul' le_rfl (realIntervalPath_lipschitz a b s t)
          _ = _ := by simp only [ENNReal.coe_mul, mul_assoc]
public def intervalChartPath (φ : ℝ → X) {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) : RectifiablePath X :=
  let hl := intervalChart_lipschitz φ hab hL
  ⟨⟨φ ∘ realIntervalPath a b, hl.continuous⟩, lipschitz_path_boundedVariation hl⟩
theorem intervalChartPath_lipschitz (φ : ℝ → X) {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) :
    LipschitzWith (L * nndist a b) (intervalChartPath φ hab hL).val := by
  exact intervalChart_lipschitz φ hab hL
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteCostChartPaths ===
section
open Set Function MeasureTheory Metric
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem intervalChartPath_antilipschitz (φ : ℝ → X) (ψ : X → ℝ)
    {a b : ℝ} (hab : a < b) {L K : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) {U : Set X}
    (hK : LipschitzOnWith K ψ U) (hU : MapsTo φ (Icc a b) U)
    (hinv : ∀u ∈ Icc a b, ψ (φ u) = u) :
    AntilipschitzWith ((nndist a b)⁻¹ * K) (intervalChartPath φ hab.le hL).val := by
  apply AntilipschitzWith.of_le_mul_dist
  intro s t
  have hs := realIntervalPath_mem hab.le s
  have ht := realIntervalPath_mem hab.le t
  change dist s t ≤ _ * dist (φ (realIntervalPath a b s)) (φ (realIntervalPath a b t))
  calc
    dist s t ≤ ((nndist a b)⁻¹ : ℝ≥0) *
        dist (realIntervalPath a b s) (realIntervalPath a b t) :=
      (realIntervalPath_antilipschitz hab.ne).le_mul_dist s t
    _ = ((nndist a b)⁻¹ : ℝ≥0) *
        dist (ψ (φ (realIntervalPath a b s))) (ψ (φ (realIntervalPath a b t))) := by
      rw [hinv _ hs, hinv _ ht]
    _ ≤ ((nndist a b)⁻¹ : ℝ≥0) *
        (K * dist (φ (realIntervalPath a b s)) (φ (realIntervalPath a b t))) := by
      exact mul_le_mul_of_nonneg_left (hK.dist_le_mul _ (hU hs) _ (hU ht)) (by positivity)
    _ = _ := by simp only [NNReal.coe_mul, mul_assoc]
theorem intervalChartPath_range (φ : ℝ → X) {a b : ℝ} (hab : a < b) {L : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) :
    range (intervalChartPath φ hab.le hL).val = φ '' Icc a b := by
  change range (φ ∘ realIntervalPath a b) = _
  rw [range_comp, range_realIntervalPath hab]
variable [MeasurableSpace X] [BorelSpace X]
theorem intervalChartPath_cost_lt_top (φ : ℝ → X) (ψ : X → ℝ)
    {a b : ℝ} (hab : a < b) {L K : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) (hL0 : L ≠ 0) {U : Set X}
    (hK : LipschitzOnWith K ψ U) (hU : MapsTo φ (Icc a b) U)
    (hinv : ∀u ∈ Icc a b, ψ (φ u) = u)
    {S : Set X} (hS : φ '' Icc a b ⊆ S) (g : X → ℝ≥0∞)
    (hfinite : (∫⁻x in S, g x ∂(μH[1] : Measure X)) < ∞) :
    (∫⁻x, g x ∂pathOccupation (intervalChartPath φ hab.le hL)) < ∞ := by
  apply bilipschitz_pathCost_lt_top _ (intervalChartPath_lipschitz φ hab.le hL)
    (mul_ne_zero hL0 (by simpa only [ne_eq, nndist_eq_zero] using hab.ne))
    (intervalChartPath_antilipschitz φ ψ hab hL hK hU hinv)
  apply lt_of_le_of_lt (lintegral_mono_set (μ := (μH[1] : Measure X)) ?_) hfinite
  rw [intervalChartPath_range φ hab hL]
  exact hS
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzMappedArclength ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
theorem pathLengthMeasure_le_of_interval_bounds
    (α : RectifiablePath X) (β : RectifiablePath Y) (L : ℝ≥0)
    (hI : ∀a b : PathTime, a ≤ b → pathLengthMeasure β (Icc a b) ≤
      (L : ℝ≥0∞) * pathLengthMeasure α (Icc a b)) :
    pathLengthMeasure β ≤ L • pathLengthMeasure α := by
  have hdiff (γ : RectifiablePath X) (a b : PathTime) (hab : a ≤ b) :
      pathLengthMeasure γ (Icc a b) =
        ENNReal.ofReal (pathLengthFunction γ b - pathLengthFunction γ a) := by
    rw [← measure_congr (Ioc_ae_eq_Icc (μ := pathLengthMeasure γ)),
      pathLengthMeasure, StieltjesFunction.measure_Ioc]
  have hdiffβ (a b : PathTime) (hab : a ≤ b) :
      pathLengthMeasure β (Icc a b) =
        ENNReal.ofReal (pathLengthFunction β b - pathLengthFunction β a) := by
    rw [← measure_congr (Ioc_ae_eq_Icc (μ := pathLengthMeasure β)),
      pathLengthMeasure, StieltjesFunction.measure_Ioc]
  have hbound (a b : PathTime) (hab : a ≤ b) :
      pathLengthFunction β b - pathLengthFunction β a ≤
        L * (pathLengthFunction α b - pathLengthFunction α a) := by
    have h := hI a b hab
    rw [hdiff α a b hab, hdiffβ a b hab] at h
    have hnonneg : 0 ≤ (L : ℝ) * (pathLengthFunction α b - pathLengthFunction α a) :=
      mul_nonneg L.property (sub_nonneg.mpr ((pathLengthFunction α).mono hab))
    apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
    rw [ENNReal.ofReal_mul (p := (L : ℝ))
      (q := pathLengthFunction α b - pathLengthFunction α a) L.property,
      ENNReal.ofReal_coe_nnreal]
    exact h
  let F : StieltjesFunction PathTime := {
    toFun := fun t => L * pathLengthFunction α t - pathLengthFunction β t
    mono' := by
      intro a b hab
      have h := hbound a b hab
      dsimp
      linarith
    right_continuous' := fun t =>
      (((continuous_pathLengthFunction α).const_mul (L : ℝ)).sub
        (continuous_pathLengthFunction β)).continuousAt.continuousWithinAt }
  have he : F + pathLengthFunction β = L • pathLengthFunction α := by
    apply StieltjesFunction.ext
    intro t
    change (L : ℝ) * pathLengthFunction α t - pathLengthFunction β t +
      pathLengthFunction β t = (L : ℝ) * pathLengthFunction α t
    ring
  have hmeasure := congrArg (fun f : StieltjesFunction PathTime => f.measure) he
  rw [StieltjesFunction.measure_add, StieltjesFunction.measure_smul] at hmeasure
  change F.measure + pathLengthMeasure β = L • pathLengthMeasure α at hmeasure
  rw [← hmeasure]
  exact le_add_of_nonneg_left bot_le
public def lipschitzMappedPath (α : RectifiablePath X) (f : X → Y) {S : Set X} {L : ℝ≥0}
    (hL : LipschitzOnWith L f S) (hα : ∀t, α.val t ∈ S) : RectifiablePath Y := by
  have hc : Continuous (f ∘ α.val) := by
    apply ContinuousOn.comp_continuous hL.continuousOn α.val.continuous hα
  refine ⟨⟨f ∘ α.val, hc⟩, ?_⟩
  exact hL.comp_boundedVariationOn (fun t _ => hα t) α.property
theorem lipschitzMappedPath_length_le (α : RectifiablePath X) (f : X → Y)
    {S : Set X} {L : ℝ≥0} (hL : LipschitzOnWith L f S) (hα : ∀t, α.val t ∈ S) :
    pathLengthMeasure (lipschitzMappedPath α f hL hα) ≤ L • pathLengthMeasure α := by
  apply pathLengthMeasure_le_of_interval_bounds
  intro a b hab
  rw [pathLengthMeasure_Icc _ hab, pathLengthMeasure_Icc _ hab]
  exact hL.comp_eVariationOn_le (fun t _ => hα t)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzMappedCost ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
theorem lipschitzMappedPath_cost_le (α : RectifiablePath X) (f : X → Y)
    {S : Set X} {L : ℝ≥0} (hL : LipschitzOnWith L f S) (hα : ∀t, α.val t ∈ S)
    (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻y, g y ∂pathOccupation (lipschitzMappedPath α f hL hα)) ≤
      (L : ℝ≥0∞) * ∫⁻t, g (f (α.val t)) ∂pathLengthMeasure α := by
  rw [lintegral_pathOccupation _ hg]
  calc
    _ ≤ ∫⁻t, g (f (α.val t)) ∂(L • pathLengthMeasure α) :=
      lintegral_mono' (lipschitzMappedPath_length_le α f hL hα) (fun _ => le_rfl)
    _ = _ := by rw [lintegral_smul_measure]; rfl
theorem lipschitzMappedPath_cost_lt_top (α : RectifiablePath X) (f : X → Y)
    {S : Set X} {L : ℝ≥0} (hL : LipschitzOnWith L f S) (hα : ∀t, α.val t ∈ S)
    (g : Y → ℝ≥0∞) (hg : Measurable g)
    (hfinite : (∫⁻t, g (f (α.val t)) ∂pathLengthMeasure α) < ∞) :
    (∫⁻y, g y ∂pathOccupation (lipschitzMappedPath α f hL hα)) < ∞ :=
  (lipschitzMappedPath_cost_le α f hL hα g hg).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hfinite)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.IntervalChartCost ===
section
open Set Function MeasureTheory Metric
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
public def realRectifiableInterval (a b : ℝ) : RectifiablePath ℝ :=
  ⟨realIntervalPath a b, lipschitz_path_boundedVariation (realIntervalPath_lipschitz a b)⟩
theorem realRectifiableInterval_occupation_le {a b : ℝ} (hab : a < b) :
    pathOccupation (realRectifiableInterval a b) ≤ volume.restrict (Icc a b) := by
  have h := bilipschitz_pathOccupation_le (realRectifiableInterval a b)
    (realIntervalPath_lipschitz a b) (by simpa only [ne_eq, nndist_eq_zero] using hab.ne)
    (realIntervalPath_antilipschitz hab.ne)
  have hne : nndist a b ≠ 0 := by
    simpa only [ne_eq, nndist_eq_zero] using hab.ne
  have hc : (nndist a b : ℝ≥0∞) * ↑((nndist a b)⁻¹) = 1 := by
    rw [← ENNReal.coe_mul, mul_inv_cancel₀ hne, ENNReal.coe_one]
  rw [hc, one_smul] at h
  simpa only [realRectifiableInterval, range_realIntervalPath hab,
    hausdorffMeasure_real] using h
variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
theorem intervalChartPath_cost_le
    (φ : ℝ → Y) (hφ : Measurable φ) {a b : ℝ} (hab : a < b) {L : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻y, g y ∂pathOccupation (intervalChartPath φ hab.le hL)) ≤
      (L : ℝ≥0∞) * ∫⁻t in Icc a b, g (φ t) := by
  let α := realRectifiableInterval a b
  have hα : ∀t, α.val t ∈ Icc a b := fun t => realIntervalPath_mem hab.le t
  have hcost := lipschitzMappedPath_cost_le α φ hL hα g hg
  change (∫⁻y, g y ∂pathOccupation (intervalChartPath φ hab.le hL)) ≤ _ at hcost
  apply hcost.trans
  apply mul_le_mul' le_rfl
  calc
    _ = ∫⁻t, g (φ t) ∂pathOccupation α := (lintegral_pathOccupation α (hg.comp hφ)).symm
    _ ≤ _ := lintegral_mono' (realRectifiableInterval_occupation_le hab) fun _ => le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DomainPathAdmissibility ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem residualTimes_empty_of_avoids {B : Set X} {Γ : TaggedPath X}
    (h : ∀ t, Γ.1 t ∉ B) : residualTimes B Γ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  exact h t ht.1
theorem residualImage_empty_of_avoids {B : Set X} {Γ : TaggedPath X}
    (h : ∀ t, Γ.1 t ∉ B) : residualImage B Γ = ∅ := by
  rw [residualImage, residualTimes_empty_of_avoids h, image_empty]
theorem residualIncidence_empty_of_avoids {Z : Type*} [TopologicalSpace Z]
    {B : Set X} {Γ : TaggedPath X} (h : ∀ t, Γ.1 t ∉ B)
    (I : Set PathTime) (R : Set (Z × X)) (P : Set X) :
    {z | (Γ, z) ∈ residualIncidence B I R P} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨t, ht, _⟩
  rw [residualTimes_empty_of_avoids h] at ht
  exact ht
theorem residualConstraintFamily_of_avoids {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] {B : Set X} {Γ : TaggedPath X}
    (h : ∀ t, Γ.1 t ∉ B) (R : ℕ → Set (Z × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Z) (m : ℕ → X → ℝ≥0∞) :
    ResidualConstraintFamily B R P ν m Γ := by
  intro i n a b
  unfold ResidualIncidenceBound
  rw [residualIncidence_empty_of_avoids h, measure_empty]
  exact bot_le
variable {Y : Type*} [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
theorem allowedTaggedPath_of_avoids (d : PathCodeData X Y)
    (ν : Measure X) (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) (hfin : physicalDomainLength d.domainEquiv d.basePoint γ < ∞)
    (havoid : ∀ t, γ t ∉ d.dust) : AllowedTaggedPath d ν N (γ, fun _ => inactiveTag) := by
  refine ⟨hfin, ?_, ?_, ?_, ?_⟩
  · intro k
    exact inactiveTag_rules d.levels N γ
  · exact residualConstraintFamily_of_avoids havoid _ _ _ _
  · exact residualConstraintFamily_of_avoids havoid _ _ _ _
  · rw [residualImage_empty_of_avoids havoid, measure_empty]
theorem domainPath_allowed (d : PathCodeData X Y)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X) (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) (hfin : physicalDomainLength d.domainEquiv d.basePoint γ < ∞)
    (hγ : ∀ t, γ t ∈ d.quotientDomain) : AllowedTaggedPath d ν N (γ, fun _ => inactiveTag) :=
  allowedTaggedPath_of_avoids d ν N γ hfin
    (fun t ht => Set.disjoint_left.mp hdisj (hγ t) ht)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DomainPhysicalPaths ===
section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
public def projectDomainPath (e : G ≃ₜ U) (β : C(PathTime, Y)) (hβ : ∀ t, β t ∈ G) :
    C(PathTime, X) where
  toFun t := (e ⟨β t, hβ t⟩).val
  continuous_toFun := continuous_subtype_val.comp (e.continuous.comp (β.continuous.subtype_mk _))
theorem projectDomainPath_mem (e : G ≃ₜ U) (β : C(PathTime, Y)) (hβ : ∀ t, β t ∈ G)
    (t : PathTime) : projectDomainPath e β hβ t ∈ U := (e _).property
theorem physicalDyadicPath_project (e : G ≃ₜ U) (y₀ : Y)
    (β : C(PathTime, Y)) (hβ : ∀ t, β t ∈ G) (n : ℕ) (i : Fin (2 ^ n)) :
    physicalDyadicPath e y₀ n i (projectDomainPath e β hβ) =
      β.comp (timeClip (dyadicLeft n i) (dyadicRight n i)) := by
  have hi : projectDomainPath e β hβ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i) :=
    fun t _ => projectDomainPath_mem e β hβ t
  rw [physicalDyadicPath_of_mem e y₀ n i _ hi]
  ext t
  change (e.symm ⟨(e ⟨β (timeClip _ _ t), hβ _⟩).val, _⟩).val = β (timeClip _ _ t)
  exact congrArg Subtype.val (e.symm_apply_apply _)
theorem physicalStageLength_project (e : G ≃ₜ U) (y₀ : Y)
    (β : RectifiablePath Y) (hβ : ∀ t, β.val t ∈ G) (n : ℕ) :
    physicalStageLength e y₀ n (projectDomainPath e β.val hβ) = eVariationOn β.val univ := by
  have he (i : Fin (2 ^ n)) :
      physicalDyadicLength e y₀ n i (projectDomainPath e β.val hβ) =
        pathLengthMeasure β (Icc (dyadicLeft n i) (dyadicRight n i)) := by
    rw [physicalDyadicLength, physicalDyadicPath_project, variation_timeClip _ (dyadicLeft_le_right n i),
      pathLengthMeasure_Icc β (dyadicLeft_le_right n i)]
  have hsum := congrArg (fun μ : Measure PathTime => μ univ) (sum_dyadic_restrict (pathLengthMeasure β) n)
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.restrict_apply_univ,
    pathLengthMeasure_univ] at hsum
  simpa only [physicalStageLength, he] using hsum
theorem physicalDomainLength_project (e : G ≃ₜ U) (y₀ : Y)
    (β : RectifiablePath Y) (hβ : ∀ t, β.val t ∈ G) :
    physicalDomainLength e y₀ (projectDomainPath e β.val hβ) = eVariationOn β.val univ := by
  simp only [physicalDomainLength, physicalStageLength_project, iSup_const]
variable [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
theorem projected_physical_path_allowed (d : PathCodeData X Y)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X) (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (β : RectifiablePath Y) (hβ : ∀ t, β.val t ∈ d.physicalDomain) :
    AllowedTaggedPath d ν N (projectDomainPath d.domainEquiv β.val hβ, fun _ => inactiveTag) := by
  apply domainPath_allowed d hdisj ν N _ _ (projectDomainPath_mem d.domainEquiv β.val hβ)
  rw [physicalDomainLength_project]
  exact lt_top_iff_ne_top.mpr β.property
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.DomainPhysicalOccupation ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
theorem physicalStageOccupation_project (e : G ≃ₜ U) (y₀ : Y)
    (β : RectifiablePath Y) (hβ : ∀ t, β.val t ∈ G) (n : ℕ) :
    physicalStageOccupation e y₀ n (projectDomainPath e β.val hβ) = pathOccupation β := by
  have he (i : Fin (2 ^ n)) :
      rectifiableOccupationCode (physicalDyadicPath e y₀ n i (projectDomainPath e β.val hβ)) =
        pathPortionOccupation β (dyadicLeft n i) (dyadicRight n i) := by
    rw [physicalDyadicPath_project]
    change rectifiableOccupationCode (clippedPath β (dyadicLeft_le_right n i)).val = _
    rw [rectifiableOccupationCode_eq (clippedPath β (dyadicLeft_le_right n i)).property]
    exact pathOccupation_clipped β (dyadicLeft_le_right n i)
  ext E hE
  have hsum := congrArg (fun ν : Measure PathTime => ν (β.val ⁻¹' E))
    (sum_dyadic_restrict (pathLengthMeasure β) n)
  simp only [Measure.coe_finsetSum, Finset.sum_apply] at hsum
  simpa only [physicalStageOccupation, Measure.coe_finsetSum, Finset.sum_apply, he,
    pathPortionOccupation, Measure.map_apply β.val.continuous.measurable hE,
    pathOccupation_apply β hE] using hsum
public def finiteProjectedPhysicalPath (e : G ≃ₜ U) (y₀ : Y)
    (β : RectifiablePath Y) (hβ : ∀ t, β.val t ∈ G) : FinitePhysicalPath e y₀ :=
  ⟨projectDomainPath e β.val hβ, by
    rw [physicalDomainLength_project]
    exact lt_top_iff_ne_top.mpr β.property⟩
theorem dyadicPhysicalOccupation_project (e : G ≃ₜ U) (y₀ : Y)
    (β : RectifiablePath Y) (hβ : ∀ t, β.val t ∈ G) :
    dyadicPhysicalOccupation e y₀ (finiteProjectedPhysicalPath e y₀ β hβ) = pathOccupation β := by
  ext E hE
  rw [dyadicPhysicalOccupation_apply e y₀ _ hE]
  change (⨆ n, physicalStageOccupation e y₀ n (projectDomainPath e β.val hβ) E) = _
  simp only [physicalStageOccupation_project, iSup_const]
theorem lintegral_projectedPhysicalOccupation (e : G ≃ₜ U) (y₀ : Y)
    (β : RectifiablePath Y) (hβ : ∀ t, β.val t ∈ G) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ (finiteProjectedPhysicalPath e y₀ β hβ)) =
      ∫⁻ t, g (β.val t) ∂pathLengthMeasure β := by
  rw [dyadicPhysicalOccupation_project]
  exact lintegral_pathOccupation β hg
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RationalTimeIntervals ===
section
open Set
noncomputable section
namespace CircleDomainRigidity
theorem rationalTime_toTime_monotone : Monotone RationalPathTime.toTime := by
  intro a b hab
  change (a.val : ℝ) ≤ (b.val : ℝ)
  exact_mod_cast hab
theorem rationalTime_toTime_min (a b : RationalPathTime) :
    (min a b).toTime = min a.toTime b.toTime := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (rationalTime_toTime_monotone h)]
  · rw [min_eq_right h, min_eq_right (rationalTime_toTime_monotone h)]
theorem rationalTime_toTime_max (a b : RationalPathTime) :
    (max a b).toTime = max a.toTime b.toTime := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (rationalTime_toTime_monotone h)]
  · rw [max_eq_left h, max_eq_left (rationalTime_toTime_monotone h)]
public def InnerRationalInterval (a b : PathTime) :=
  {p : RationalPathTime × RationalPathTime | a < p.1.toTime ∧ p.2.toTime < b}
public def innerRationalInterval (a b : PathTime) (p : InnerRationalInterval a b) : Set PathTime :=
  Icc p.val.1.toTime p.val.2.toTime
theorem innerRationalInterval_directed (a b : PathTime) :
    Directed (· ⊆ ·) (innerRationalInterval a b) := by
  intro p q
  let r : InnerRationalInterval a b := ⟨(min p.val.1 q.val.1, max p.val.2 q.val.2), by
    change a < (min p.val.1 q.val.1).toTime ∧ (max p.val.2 q.val.2).toTime < b
    simp only [rationalTime_toTime_min, rationalTime_toTime_max, lt_min_iff, max_lt_iff]
    exact ⟨⟨p.property.1, q.property.1⟩, ⟨p.property.2, q.property.2⟩⟩⟩
  refine ⟨r, ?_, ?_⟩
  · exact Icc_subset_Icc (rationalTime_toTime_monotone (min_le_left _ _))
      (rationalTime_toTime_monotone (le_max_left _ _))
  · exact Icc_subset_Icc (rationalTime_toTime_monotone (min_le_right _ _))
      (rationalTime_toTime_monotone (le_max_right _ _))
theorem iUnion_innerRationalInterval (a b : PathTime) :
    (⋃ p : InnerRationalInterval a b, innerRationalInterval a b p) = Ioo a b := by
  ext t
  constructor
  · intro ht
    obtain ⟨p, hp⟩ := mem_iUnion.mp ht
    exact ⟨p.property.1.trans_le hp.1, hp.2.trans_lt p.property.2⟩
  · intro ht
    obtain ⟨q, haq, hqt⟩ := exists_rat_btwn (show (a : ℝ) < (t : ℝ) from ht.1)
    obtain ⟨r, htr, hrb⟩ := exists_rat_btwn (show (t : ℝ) < (b : ℝ) from ht.2)
    have hq : q ∈ Icc (0 : ℚ) 1 := by
      constructor
      · exact_mod_cast a.property.1.trans haq.le
      · exact_mod_cast hqt.le.trans t.property.2
    have hr : r ∈ Icc (0 : ℚ) 1 := by
      constructor
      · exact_mod_cast t.property.1.trans htr.le
      · exact_mod_cast hrb.le.trans b.property.2
    let p : InnerRationalInterval a b := ⟨(⟨q, hq⟩, ⟨r, hr⟩), ⟨haq, hrb⟩⟩
    exact mem_iUnion.mpr ⟨p, hqt.le, htr.le⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AffinePathTime ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def affinePathTime (a b : PathTime) : C(PathTime, PathTime) where
  toFun := fun t => Set.Icc.convexComb a b t
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun t : PathTime => (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ))
    fun_prop
theorem affinePathTime_coe (a b t : PathTime) :
    (affinePathTime a b t : ℝ) = ((b : ℝ) - a) * t + a := by
  change (1 - (t : ℝ)) * a + (t : ℝ) * b = _
  ring
theorem affinePathTime_zero (a b : PathTime) : affinePathTime a b ⊥ = a := by
  exact Set.Icc.convexComb_zero a b
theorem affinePathTime_one (a b : PathTime) : affinePathTime a b ⊤ = b := by
  exact Set.Icc.convexComb_one a b
theorem affinePathTime_strictMono {a b : PathTime} (hab : a < b) :
    StrictMono (affinePathTime a b) := by
  intro s t hst
  change (affinePathTime a b s : ℝ) < (affinePathTime a b t : ℝ)
  simp only [affinePathTime_coe]
  have h := mul_lt_mul_of_pos_left
    (show (s : ℝ) < t from hst) (sub_pos.mpr (show (a : ℝ) < b from hab))
  linarith
theorem affinePathTime_mem_Icc {a b : PathTime} (hab : a ≤ b) (t : PathTime) :
    affinePathTime a b t ∈ Icc a b := by
  have hmono : Monotone (affinePathTime a b) := by
    rcases hab.eq_or_lt with rfl | hlt
    · intro s t _
      simp [affinePathTime, Set.Icc.convexComb_eq]
    · exact (affinePathTime_strictMono hlt).monotone
  constructor
  · simpa only [affinePathTime_zero] using hmono (bot_le : (⊥ : PathTime) ≤ t)
  · simpa only [affinePathTime_one] using hmono (le_top : t ≤ (⊤ : PathTime))
public def rescalePathTime (a b : PathTime) : C(PathTime, PathTime) where
  toFun := fun t => projIcc 0 1 zero_le_one (((t : ℝ) - a) / ((b : ℝ) - a))
  continuous_toFun := by fun_prop
theorem rescalePathTime_coe (a b t : PathTime) :
    (rescalePathTime a b t : ℝ) = max 0 (min 1 (((t : ℝ) - a) / ((b : ℝ) - a))) := rfl
theorem rescale_affinePathTime {a b : PathTime} (hab : a < b) (t : PathTime) :
    rescalePathTime a b (affinePathTime a b t) = t := by
  apply Subtype.ext
  rw [rescalePathTime_coe, affinePathTime_coe]
  have he : (((b : ℝ) - a) * t + a - a) / ((b : ℝ) - a) = t := by
    field_simp [ne_of_gt (sub_pos.mpr (show (a : ℝ) < b from hab))]
    ring
  rw [he, min_eq_right t.property.2, max_eq_right t.property.1]
theorem affine_rescalePathTime {a b : PathTime} (hab : a < b) {t : PathTime}
    (ht : t ∈ Icc a b) : affinePathTime a b (rescalePathTime a b t) = t := by
  have hden : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have hzero : 0 ≤ ((t : ℝ) - a) / ((b : ℝ) - a) :=
    div_nonneg (sub_nonneg.mpr ht.1) hden.le
  have hone : ((t : ℝ) - a) / ((b : ℝ) - a) ≤ 1 := by
    apply (div_le_one hden).mpr
    exact sub_le_sub_right (show (t : ℝ) ≤ b from ht.2) _
  apply Subtype.ext
  rw [affinePathTime_coe, rescalePathTime_coe, min_eq_right hone, max_eq_right hzero]
  field_simp
  ring
theorem range_affinePathTime {a b : PathTime} (hab : a < b) :
    range (affinePathTime a b) = Icc a b := by
  apply Subset.antisymm
  · rintro t ⟨s, rfl⟩
    exact affinePathTime_mem_Icc hab.le s
  · intro t ht
    exact ⟨rescalePathTime a b t, affine_rescalePathTime hab ht⟩
theorem rescalePathTime_lt_iff {a b : PathTime} (hab : a < b) (s t : PathTime)
    (ht : ⊥ < t ∧ t < ⊤) :
    rescalePathTime a b s < t ↔ s < affinePathTime a b t := by
  change (rescalePathTime a b s : ℝ) < (t : ℝ) ↔ (s : ℝ) < affinePathTime a b t
  rw [rescalePathTime_coe, max_lt_iff, affinePathTime_coe]
  have ht0 : (0 : ℝ) < t := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hd : 0 < (b : ℝ) - a := sub_pos.mpr hab
  rw [and_iff_right ht0, min_lt_iff, or_iff_right (not_lt.mpr ht1.le), div_lt_iff₀ hd]
  constructor <;> intro h <;> nlinarith
theorem lt_rescalePathTime_iff {a b : PathTime} (hab : a < b) (s t : PathTime)
    (ht : ⊥ < t ∧ t < ⊤) :
    t < rescalePathTime a b s ↔ affinePathTime a b t < s := by
  change (t : ℝ) < (rescalePathTime a b s : ℝ) ↔ (affinePathTime a b t : ℝ) < s
  rw [rescalePathTime_coe, lt_max_iff, affinePathTime_coe]
  have ht0 : (0 : ℝ) < t := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hd : 0 < (b : ℝ) - a := sub_pos.mpr hab
  rw [or_iff_right (not_lt.mpr ht0.le), lt_min_iff, and_iff_right ht1, lt_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CountablePathTimes ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def collarTime (n : ℕ) : PathTime :=
  ⟨(1 / 2 : ℝ) ^ n, pow_nonneg (by norm_num) n, pow_le_one₀ (by norm_num) (by norm_num)⟩
theorem collarTime_pos (n : ℕ) : (⊥ : PathTime) < collarTime n := by
  change (0 : ℝ) < (1 / 2 : ℝ) ^ n
  positivity
theorem collarTime_zero : collarTime 0 = ⊤ := by
  apply Subtype.ext
  simp [collarTime]
theorem collarTime_strictAnti : StrictAnti collarTime := by
  apply strictAnti_nat_of_succ_lt
  intro n
  change (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n
  rw [pow_succ]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
theorem collarTime_tendsto : Tendsto collarTime atTop (𝓝 (⊥ : PathTime)) := by
  apply tendsto_subtype_rng.mpr
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem exists_collarTime_cell {t : PathTime} (ht : ⊥ < t) :
    ∃ n, collarTime (n + 1) < t ∧ t ≤ collarTime n := by
  obtain ⟨n, hn⟩ := exists_nat_pow_near_of_lt_one
    (show (0 : ℝ) < t from ht) t.property.2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨n, hn⟩
public def collarCell (n : ℕ) : Set PathTime := Icc (collarTime (n + 1)) (collarTime n)
theorem collarCell_disjoint_interiors :
    Pairwise (Disjoint on (fun n => Ioo (collarTime (n + 1)) (collarTime n))) := by
  intro i j hij
  apply disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hb := collarTime_strictAnti.antitone (Nat.succ_le_of_lt h)
    exact (hi.1.trans hj.2).not_ge hb
  · have hb := collarTime_strictAnti.antitone (Nat.succ_le_of_lt h)
    exact (hj.1.trans hi.2).not_ge hb
theorem collarCell_complement_countable :
    (⋃ n, Ioo (collarTime (n + 1)) (collarTime n))ᶜ.Countable := by
  apply (Set.countable_range collarTime |>.insert ⊥).mono
  intro t ht
  by_cases hzero : t = ⊥
  · exact Or.inl hzero
  · obtain ⟨n, hlow, hhigh⟩ := exists_collarTime_cell (bot_lt_iff_ne_bot.mpr hzero)
    have heq : t = collarTime n := by
      by_contra hne
      have hint : t ∈ Ioo (collarTime (n + 1)) (collarTime n) :=
        ⟨hlow, hhigh.lt_of_ne hne⟩
      exact ht (mem_iUnion.mpr ⟨n, hint⟩)
    exact Or.inr ⟨n, heq.symm⟩
public abbrev PositivePathTime := {t : PathTime // ⊥ < t}
theorem collarCells_locallyFinite :
    LocallyFinite (fun n => (Subtype.val : PositivePathTime → PathTime) ⁻¹' collarCell n) := by
  intro t
  have hevent : ∀ᶠ n in atTop, collarTime n < t.val :=
    collarTime_tendsto.eventually (gt_mem_nhds t.property)
  obtain ⟨N, hN⟩ := hevent.exists
  refine ⟨{s | collarTime N < (s : PathTime)}, ?_, ?_⟩
  · exact (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hN
  · apply (Set.finite_lt_nat N).subset
    rintro n ⟨s, hs, hsn⟩
    change collarTime N < s.val at hsn
    by_contra hn
    have hle := collarTime_strictAnti.antitone (Nat.le_of_not_gt hn)
    exact (hsn.trans_le hs.2).not_ge hle
theorem collarCells_cover_positive :
    (⋃ n, (Subtype.val : PositivePathTime → PathTime) ⁻¹' collarCell n) = univ := by
  apply eq_univ_of_forall
  intro t
  obtain ⟨n, hlow, hhigh⟩ := exists_collarTime_cell t.property
  exact mem_iUnion.mpr ⟨n, hlow.le, hhigh⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CountablePathConcatenation ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X]
public def collarPieceIndex (t : PathTime) : ℕ :=
  if h : ⊥ < t then Classical.choose (exists_collarTime_cell h) else 0
theorem collarPieceIndex_spec {t : PathTime} (ht : ⊥ < t) :
    collarTime (collarPieceIndex t + 1) < t ∧ t ≤ collarTime (collarPieceIndex t) := by
  simp only [collarPieceIndex, dif_pos ht]
  exact Classical.choose_spec (exists_collarTime_cell ht)
public def collarPiece (γ : ℕ → C(PathTime, X)) (n : ℕ) : C(PathTime, X) :=
  (γ n).comp (rescalePathTime (collarTime (n + 1)) (collarTime n))
theorem collarPiece_lower (γ : ℕ → C(PathTime, X)) (n : ℕ) :
    collarPiece γ n (collarTime (n + 1)) = γ n ⊥ := by
  have h := rescale_affinePathTime (collarTime_strictAnti (Nat.lt_succ_self n)) ⊥
  rw [affinePathTime_zero] at h
  change γ n _ = γ n ⊥
  rw [h]
theorem collarPiece_upper (γ : ℕ → C(PathTime, X)) (n : ℕ) :
    collarPiece γ n (collarTime n) = γ n ⊤ := by
  have h := rescale_affinePathTime (collarTime_strictAnti (Nat.lt_succ_self n)) ⊤
  rw [affinePathTime_one] at h
  change γ n _ = γ n ⊤
  rw [h]
theorem collarPieces_agree (γ : ℕ → C(PathTime, X))
    (hjoin : ∀ n, γ (n + 1) ⊤ = γ n ⊥) {i j : ℕ} {t : PathTime}
    (hi : t ∈ collarCell i) (hj : t ∈ collarCell j) :
    collarPiece γ i t = collarPiece γ j t := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (Nat.le_of_not_ge hij)).symm
  rcases hij.eq_or_lt with rfl | hij
  · rfl
  have hji : j ≤ i + 1 := by
    by_contra hn
    have hb := collarTime_strictAnti (Nat.lt_of_not_ge hn)
    exact (hj.2.trans_lt hb).not_ge hi.1
  have heq : j = i + 1 := le_antisymm hji (Nat.succ_le_of_lt hij)
  subst j
  have ht : t = collarTime (i + 1) := le_antisymm hj.2 hi.1
  rw [ht, collarPiece_lower, collarPiece_upper, hjoin]
public def collarConcatenationFun (p : X) (γ : ℕ → C(PathTime, X)) (t : PathTime) : X :=
  if t = ⊥ then p else collarPiece γ (collarPieceIndex t) t
theorem collarConcatenation_on_cell (p : X) (γ : ℕ → C(PathTime, X))
    (hjoin : ∀ n, γ (n + 1) ⊤ = γ n ⊥) (n : ℕ) {t : PathTime}
    (ht : t ∈ collarCell n) :
    collarConcatenationFun p γ t = collarPiece γ n t := by
  have hpos : ⊥ < t := (collarTime_pos (n + 1)).trans_le ht.1
  rw [collarConcatenationFun, if_neg (ne_of_gt hpos)]
  exact collarPieces_agree γ hjoin
    ⟨(collarPieceIndex_spec hpos).1.le, (collarPieceIndex_spec hpos).2⟩ ht
theorem collarConcatenation_continuous_positive (p : X) (γ : ℕ → C(PathTime, X))
    (hjoin : ∀ n, γ (n + 1) ⊤ = γ n ⊥) :
    Continuous (fun t : PositivePathTime => collarConcatenationFun p γ t) := by
  apply collarCells_locallyFinite.continuous collarCells_cover_positive
  · intro n
    exact isClosed_Icc.preimage continuous_subtype_val
  · intro n
    apply ((collarPiece γ n).continuous.comp continuous_subtype_val).continuousOn.congr
    intro t ht
    exact collarConcatenation_on_cell p γ hjoin n ht
theorem collarConcatenation_continuous (p : X) (γ : ℕ → C(PathTime, X))
    (hjoin : ∀ n, γ (n + 1) ⊤ = γ n ⊥)
    (htail : ∀ V ∈ 𝓝 p, ∃ N : ℕ, ∀ n ≥ N, ∀ s, γ n s ∈ V) :
    Continuous (collarConcatenationFun p γ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = ⊥
  · subst t
    change Tendsto _ _ (𝓝 (collarConcatenationFun p γ ⊥))
    have heq : collarConcatenationFun p γ ⊥ = p := by
      simp [collarConcatenationFun]
    rw [heq]
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨N, hN⟩ := htail V hV
    filter_upwards [gt_mem_nhds (collarTime_pos N)] with t ht
    change collarConcatenationFun p γ t ∈ V
    by_cases ht0 : t = ⊥
    · simpa only [collarConcatenationFun, if_pos ht0] using mem_of_mem_nhds hV
    · have hpos : ⊥ < t := bot_lt_iff_ne_bot.mpr ht0
      have hidx : N ≤ collarPieceIndex t := by
        by_contra hn
        have hb := collarTime_strictAnti.antitone
          (Nat.succ_le_of_lt (Nat.lt_of_not_ge hn))
        exact (ht.trans_le hb).not_ge (collarPieceIndex_spec hpos).1.le
      simp only [collarConcatenationFun, if_neg ht0, collarPiece, ContinuousMap.comp_apply]
      exact hN _ hidx _
  · have hpos : t ∈ Ioi (⊥ : PathTime) := bot_lt_iff_ne_bot.mpr ht
    have hcont : ContinuousOn (collarConcatenationFun p γ) (Ioi ⊥) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (collarConcatenation_continuous_positive p γ hjoin)
    exact (hcont t hpos).continuousAt (isOpen_Ioi.mem_nhds hpos)
public def collarConcatenation (p : X) (γ : ℕ → C(PathTime, X))
    (hjoin : ∀ n, γ (n + 1) ⊤ = γ n ⊥)
    (htail : ∀ V ∈ 𝓝 p, ∃ N : ℕ, ∀ n ≥ N, ∀ s, γ n s ∈ V) : C(PathTime, X) :=
  ⟨collarConcatenationFun p γ, collarConcatenation_continuous p γ hjoin htail⟩
theorem collarConcatenation_zero (p : X) (γ : ℕ → C(PathTime, X)) hjoin htail :
    collarConcatenation p γ hjoin htail ⊥ = p := by
  simp [collarConcatenation, collarConcatenationFun]
theorem collarConcatenation_affine (p : X) (γ : ℕ → C(PathTime, X)) hjoin htail
    (n : ℕ) (s : PathTime) :
    collarConcatenation p γ hjoin htail
      (affinePathTime (collarTime (n + 1)) (collarTime n) s) = γ n s := by
  change collarConcatenationFun p γ _ = _
  rw [collarConcatenation_on_cell p γ hjoin n
    (affinePathTime_mem_Icc (collarTime_strictAnti (Nat.lt_succ_self n)).le s)]
  change γ n _ = γ n s
  rw [rescale_affinePathTime (collarTime_strictAnti (Nat.lt_succ_self n))]
theorem collarConcatenation_one (p : X) (γ : ℕ → C(PathTime, X)) hjoin htail :
    collarConcatenation p γ hjoin htail ⊤ = γ 0 ⊤ := by
  have h := collarConcatenation_affine p γ hjoin htail 0 ⊤
  rwa [affinePathTime_one, collarTime_zero] at h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CountableConcatenationLength ===
section
open Set Function Filter
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem collar_variation_partial (γ : PathTime → X) (N : ℕ) :
    (∑ n ∈ Finset.range N, eVariationOn γ (collarCell n)) =
      eVariationOn γ (Icc (collarTime N) ⊤) := by
  induction N with
  | zero => simp [collarTime_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    have he := eVariationOn.Icc_add_Icc γ (s := univ)
      (collarTime_strictAnti (Nat.lt_succ_self N)).le (le_top : collarTime N ≤ ⊤)
      (mem_univ (collarTime N))
    simpa only [univ_inter, collarCell] using he
theorem collar_variation_sum (γ : C(PathTime, X)) :
    eVariationOn γ univ = ∑' n, eVariationOn γ (collarCell n) := by
  apply le_antisymm
  · have he := eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt
      (γ.continuous.continuousAt (x := (⊥ : PathTime))).continuousWithinAt
      (b := (⊤ : PathTime))
    rw [Icc_bot_top] at he
    rw [← he, eVariationOn]
    apply iSup_le
    rintro ⟨k, u, hu, hmem⟩
    obtain ⟨N, hN⟩ := (collarTime_tendsto.eventually (gt_mem_nhds (hmem 0).1)).exists
    have hall : ∀ i, u i ∈ Icc (collarTime N) ⊤ := by
      intro i
      exact ⟨hN.le.trans (hu (Nat.zero_le i)), le_top⟩
    exact (eVariationOn.sum_le hu hall).trans
      ((collar_variation_partial γ N).symm.le.trans (ENNReal.sum_le_tsum _))
  · rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro N
    rw [collar_variation_partial]
    exact eVariationOn.mono γ (subset_univ _)
theorem collarConcatenation_variation (p : X) (γ : ℕ → C(PathTime, X)) hjoin htail :
    eVariationOn (collarConcatenation p γ hjoin htail) univ =
      ∑' n, eVariationOn (γ n) univ := by
  rw [collar_variation_sum]
  apply tsum_congr
  intro n
  let f := affinePathTime (collarTime (n + 1)) (collarTime n)
  have hf := affinePathTime_strictMono (collarTime_strictAnti (Nat.lt_succ_self n))
  have he := eVariationOn.comp_eq_of_monotoneOn
    (collarConcatenation p γ hjoin htail) f (hf.monotone.monotoneOn univ)
  rw [image_univ, range_affinePathTime (collarTime_strictAnti (Nat.lt_succ_self n))] at he
  change eVariationOn _ (Icc (collarTime (n + 1)) (collarTime n)) = _
  rw [← he]
  apply eVariationOn.congr
  intro t _
  exact collarConcatenation_affine p γ hjoin htail n t
theorem collarConcatenation_rectifiable (p : X) (γ : ℕ → C(PathTime, X)) hjoin htail
    (hfinite : (∑' n, eVariationOn (γ n) univ) < ∞) :
    BoundedVariationOn (collarConcatenation p γ hjoin htail) univ := by
  change eVariationOn _ _ ≠ ∞
  rw [collarConcatenation_variation]
  exact hfinite.ne
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MonotoneDyadicMass ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem sum_monotone_dyadic_restrict (μ : Measure PathTime) [NullSingletonClass μ]
    (f : PathTime → PathTime) (hf : Monotone f) (n : ℕ) :
    ∑ i : Fin (2 ^ n), μ.restrict (Icc (f (dyadicLeft n i)) (f (dyadicRight n i))) =
      μ.restrict (Icc (f ⊥) (f ⊤)) := by
  induction n with
  | zero =>
    change (∑ i : Fin 1, μ.restrict (Icc (f (dyadicLeft 0 i)) (f (dyadicRight 0 i)))) = _
    rw [Fin.sum_univ_one]
    have hl : dyadicLeft 0 0 = ⊥ := (dyadicNode_left 0 0).symm.trans (dyadicNode_zero 0)
    have hr : dyadicRight 0 0 = ⊤ := (dyadicNode_right 0 0).symm.trans (dyadicNode_last 0)
    rw [hl, hr]
  | succ n ih =>
    rw [sum_dyadic_children]
    convert ih using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← dyadicRight_even, ← restrict_Icc_add μ (hf (dyadicLeft_le_right _ _))]
    · rw [dyadicLeft_even, dyadicRight_odd]
    · rw [dyadicRight_even]
      exact hf (dyadicLeft_le_right _ _)
theorem sum_monotone_dyadic_mass (μ : Measure PathTime) [NullSingletonClass μ]
    (f : PathTime → PathTime) (hf : Monotone f) (n : ℕ) :
    ∑ i : Fin (2 ^ n), μ (Icc (f (dyadicLeft n i)) (f (dyadicRight n i))) =
      μ (Icc (f ⊥) (f ⊤)) := by
  have h := congrArg (fun ν : Measure PathTime => ν univ) (sum_monotone_dyadic_restrict μ f hf n)
  simpa only [Measure.coe_finsetSum, Finset.sum_apply, Measure.restrict_apply_univ] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ResidualOpenIntervals ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Z : Type*} [MetricSpace X] [MeasurableSpace Z]
omit [MeasurableSpace Z] in
theorem residualIncidence_time_mono (B : Set X) (R : Set (Z × X)) (P : Set X)
    (Γ : TaggedPath X) {I J : Set PathTime} (hIJ : I ⊆ J) :
    {z | (Γ, z) ∈ residualIncidence B I R P} ⊆
      {z | (Γ, z) ∈ residualIncidence B J R P} := by
  rintro z ⟨t, ht, hI, hR, hP⟩
  exact ⟨t, ht, hIJ hI, hR, hP⟩
omit [MeasurableSpace Z] in
theorem residualToll_time_mono (B : Set X) (m : X → ℝ≥0∞) (Γ : TaggedPath X)
    {I J : Set PathTime} (hIJ : I ⊆ J) : residualToll B I m Γ ≤ residualToll B J m Γ := by
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases ht : t ∈ residualTimes B Γ ∧ t ∈ I
  · have htJ : t ∈ residualTimes B Γ ∧ t ∈ J := ⟨ht.1, hIJ ht.2⟩
    simp only [if_pos ht, if_pos htJ]
    exact le_rfl
  · simp only [if_neg ht]
    exact bot_le
omit [MeasurableSpace Z] in
theorem residualIncidence_time_iUnion {ι : Type*} (B : Set X) (R : Set (Z × X))
    (P : Set X) (Γ : TaggedPath X) (I : ι → Set PathTime) :
    {z | (Γ, z) ∈ residualIncidence B (⋃ i, I i) R P} =
      ⋃ i, {z | (Γ, z) ∈ residualIncidence B (I i) R P} := by
  ext z
  constructor
  · rintro ⟨t, ht, hI, hR, hP⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hI
    exact mem_iUnion.mpr ⟨i, t, ht, hi, hR, hP⟩
  · intro h
    obtain ⟨i, t, ht, hi, hR, hP⟩ := mem_iUnion.mp h
    exact ⟨t, ht, mem_iUnion.mpr ⟨i, hi⟩, hR, hP⟩
theorem residualIncidenceBound_directed_union {ι : Type*} [Countable ι]
    (B : Set X) (R : Set (Z × X)) (P : Set X) (ν : Measure Z) (m : X → ℝ≥0∞)
    (Γ : TaggedPath X) (I : ι → Set PathTime) (hd : Directed (· ⊆ ·) I)
    (h : ∀ i, ResidualIncidenceBound B (I i) R P ν m Γ) :
    ResidualIncidenceBound B (⋃ i, I i) R P ν m Γ := by
  have hdir : Directed (· ⊆ ·) (fun i => {z | (Γ, z) ∈ residualIncidence B (I i) R P}) := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := hd i j
    exact ⟨k, residualIncidence_time_mono B R P Γ hik, residualIncidence_time_mono B R P Γ hjk⟩
  unfold ResidualIncidenceBound
  rw [residualIncidence_time_iUnion, hdir.measure_iUnion]
  exact iSup_le fun i => (h i).trans
    (residualToll_time_mono B (deletedWeight P m) Γ (subset_iUnion I i))
theorem residualIncidenceBound_open_of_rational
    (B : Set X) (R : Set (Z × X)) (P : Set X) (ν : Measure Z) (m : X → ℝ≥0∞)
    (Γ : TaggedPath X)
    (h : ∀ a b : RationalPathTime, ResidualIncidenceBound B (Icc a.toTime b.toTime) R P ν m Γ)
    (a b : PathTime) : ResidualIncidenceBound B (Ioo a b) R P ν m Γ := by
  rw [← iUnion_innerRationalInterval a b]
  exact residualIncidenceBound_directed_union B R P ν m Γ (innerRationalInterval a b)
    (innerRationalInterval_directed a b) (fun p => h p.val.1 p.val.2)
theorem residualConstraintFamily_open (B : Set X) (R : ℕ → Set (Z × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Z) (m : ℕ → X → ℝ≥0∞)
    (Γ : TaggedPath X) (h : ResidualConstraintFamily B R P ν m Γ)
    (i n : ℕ) (a b : PathTime) :
    ResidualIncidenceBound B (Ioo a b) (R i) (P i n) (ν i) (m i) Γ :=
  residualIncidenceBound_open_of_rational B (R i) (P i n) (ν i) (m i) Γ (h i n) a b
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ResidualClosedIntervals ===
section
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Z : Type*} [MetricSpace X] [MeasurableSpace Z]
omit [MeasurableSpace Z] in
theorem residualToll_union (B : Set X) (m : X → ℝ≥0∞) (Γ : TaggedPath X)
    {I J : Set PathTime} (hIJ : Disjoint I J) :
    residualToll B (I ∪ J) m Γ = residualToll B I m Γ + residualToll B J m Γ := by
  unfold residualToll
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro t
  by_cases hr : t ∈ residualTimes B Γ
  · by_cases hi : t ∈ I
    · have hj : t ∉ J := fun hj => Set.disjoint_left.mp hIJ hi hj
      simp [hr, hi, hj]
    · simp [hr, hi]
  · simp [hr]
omit [MeasurableSpace Z] in
theorem residualIncidence_time_union (B : Set X) (R : Set (Z × X)) (P : Set X)
    (Γ : TaggedPath X) (I J : Set PathTime) :
    {z | (Γ, z) ∈ residualIncidence B (I ∪ J) R P} =
      {z | (Γ, z) ∈ residualIncidence B I R P} ∪
      {z | (Γ, z) ∈ residualIncidence B J R P} := by
  ext z
  constructor
  · rintro ⟨t, ht, hi | hj, hR, hp⟩
    · exact Or.inl ⟨t, ht, hi, hR, hp⟩
    · exact Or.inr ⟨t, ht, hj, hR, hp⟩
  · rintro (⟨t, ht, hi, hR, hp⟩ | ⟨t, ht, hj, hR, hp⟩)
    · exact ⟨t, ht, Or.inl hi, hR, hp⟩
    · exact ⟨t, ht, Or.inr hj, hR, hp⟩
theorem residualIncidenceBound_union (B : Set X) (R : Set (Z × X)) (P : Set X)
    (ν : Measure Z) (m : X → ℝ≥0∞) (Γ : TaggedPath X) {I J : Set PathTime}
    (hIJ : Disjoint I J) (hI : ResidualIncidenceBound B I R P ν m Γ)
    (hJ : ResidualIncidenceBound B J R P ν m Γ) :
    ResidualIncidenceBound B (I ∪ J) R P ν m Γ := by
  unfold ResidualIncidenceBound at *
  rw [residualIncidence_time_union, residualToll_union B (deletedWeight P m) Γ hIJ]
  exact (measure_union_le _ _).trans (add_le_add hI hJ)
omit [MeasurableSpace Z] in
theorem residualToll_singleton (B : Set X) (m : X → ℝ≥0∞) (Γ : TaggedPath X) (a : PathTime) :
    residualToll B {a} m Γ = if a ∈ residualTimes B Γ then m (Γ.1 a) else 0 := by
  unfold residualToll
  rw [tsum_eq_single a (fun t ht => by simp [ht])]
  simp
theorem residualIncidenceBound_singleton (B : Set X) (R : Set (Z × X)) (P : Set X)
    (ν : Measure Z) (m : X → ℝ≥0∞) (Γ : TaggedPath X)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x) (a : PathTime) :
    ResidualIncidenceBound B {a} R P ν m Γ := by
  by_cases h : a ∈ residualTimes B Γ ∧ Γ.1 a ∉ P
  · unfold ResidualIncidenceBound
    rw [residualToll_singleton, if_pos h.1]
    have hsub : {z | (Γ, z) ∈ residualIncidence B {a} R P} ⊆ {z | (z, Γ.1 a) ∈ R} := by
      rintro z ⟨t, _, ht, hr, _⟩
      have he : t = a := ht
      change (z, Γ.1 a) ∈ R
      simpa only [he] using hr
    exact (measure_mono hsub).trans (by simpa [deletedWeight, h.2] using hpoint (Γ.1 a))
  · have hz : {z | (Γ, z) ∈ residualIncidence B {a} R P} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨t, ht, ha, _, hp⟩
      have he : t = a := ha
      exact h (he ▸ ⟨ht, hp⟩)
    unfold ResidualIncidenceBound
    rw [hz, measure_empty]
    exact bot_le
theorem residualIncidenceBound_closed_of_open
    (B : Set X) (R : Set (Z × X)) (P : Set X) (ν : Measure Z) (m : X → ℝ≥0∞)
    (Γ : TaggedPath X)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x)
    (h : ∀ a b : PathTime, ResidualIncidenceBound B (Ioo a b) R P ν m Γ)
    (a b : PathTime) : ResidualIncidenceBound B (Icc a b) R P ν m Γ := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hleft := residualIncidenceBound_singleton B R P ν m Γ hpoint a
    have hright := residualIncidenceBound_singleton B R P ν m Γ hpoint b
    have hopen := h a b
    have hdis : Disjoint ({a} : Set PathTime) (Ioo a b) := by simp
    have hfirst := residualIncidenceBound_union B R P ν m Γ hdis hleft hopen
    have hdis' : Disjoint (({a} : Set PathTime) ∪ Ioo a b) {b} := by simp [hab.ne']
    have hall := residualIncidenceBound_union B R P ν m Γ hdis' hfirst hright
    have he : (({a} : Set PathTime) ∪ Ioo a b) ∪ {b} = Icc a b := by
      rw [union_comm {a}, Ioo_union_left hab, Ico_union_right hab.le]
    rwa [he] at hall
  · simpa only [Icc_self] using residualIncidenceBound_singleton B R P ν m Γ hpoint a
  · simp [ResidualIncidenceBound, residualIncidence, residualToll, Icc_eq_empty_of_lt hba]
theorem residualIncidenceBound_closed_of_rational
    (B : Set X) (R : Set (Z × X)) (P : Set X) (ν : Measure Z) (m : X → ℝ≥0∞)
    (Γ : TaggedPath X)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x)
    (h : ∀ a b : RationalPathTime, ResidualIncidenceBound B (Icc a.toTime b.toTime) R P ν m Γ)
    (a b : PathTime) : ResidualIncidenceBound B (Icc a b) R P ν m Γ :=
  residualIncidenceBound_closed_of_open B R P ν m Γ hpoint
    (residualIncidenceBound_open_of_rational B R P ν m Γ h) a b
theorem residualConstraintFamily_closed (B : Set X) (R : ℕ → Set (Z × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Z) (m : ℕ → X → ℝ≥0∞)
    (Γ : TaggedPath X) (h : ResidualConstraintFamily B R P ν m Γ)
    (hpoint : ∀ i x, ν i {z | (z, x) ∈ R i} ≤ m i x)
    (i n : ℕ) (a b : PathTime) :
    ResidualIncidenceBound B (Icc a b) (R i) (P i n) (ν i) (m i) Γ :=
  residualIncidenceBound_closed_of_rational B (R i) (P i n) (ν i) (m i) Γ
    (hpoint i) (h i n) a b
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CountableImageIncidence ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {T X Z : Type*}
public def timeIncidence (R : Set (Z × X)) (γ : T → X) (A : Set T) : Set Z :=
  {z | ∃ t ∈ A, (z, γ t) ∈ R}
public def timeToll (γ : T → X) (A : Set T) (m : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : A, m (γ t)
theorem timeToll_eq_indicator (γ : T → X) (A : Set T) (m : X → ℝ≥0∞) :
    timeToll γ A m = ∑' t, if t ∈ A then m (γ t) else 0 := by
  exact tsum_subtype A (fun t => m (γ t))
theorem timeIncidence_iUnion {ι : Type*} (R : Set (Z × X)) (γ : T → X)
    (A : ι → Set T) : timeIncidence R γ (⋃ i, A i) = ⋃ i, timeIncidence R γ (A i) := by
  ext z
  simp only [timeIncidence, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨t, ⟨i, hi⟩, ht⟩
    exact ⟨i, t, hi, ht⟩
  · rintro ⟨i, t, hi, ht⟩
    exact ⟨t, ⟨i, hi⟩, ht⟩
theorem timeToll_mono (γ : T → X) (m : X → ℝ≥0∞) {A C : Set T}
    (h : A ⊆ C) : timeToll γ A m ≤ timeToll γ C m :=
  ENNReal.tsum_mono_subtype (fun t => m (γ t)) h
theorem timeToll_iUnion {ι : Type*} (γ : T → X) (m : X → ℝ≥0∞)
    (A : ι → Set T) (hA : Pairwise (Disjoint on A)) :
    timeToll γ (⋃ i, A i) m = ∑' i, timeToll γ (A i) m := by
  exact ENNReal.tsum_biUnion (f := fun t => m (γ t)) (fun i _ j _ hij => hA hij)
variable [MeasurableSpace Z]
theorem countable_image_incidence_bound (R : Set (Z × X)) (γ : T → X)
    (A : Set T) (ν : Measure Z) (m : X → ℝ≥0∞)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x) (hA : (γ '' A).Countable) :
    ν (timeIncidence R γ A) ≤ timeToll γ A m := by
  let : Countable (γ '' A) := hA.to_subtype
  have he : timeIncidence R γ A = ⋃ x : γ '' A, {z | (z, x.val) ∈ R} := by
    ext z
    constructor
    · rintro ⟨t, ht, hr⟩
      exact mem_iUnion.mpr ⟨⟨γ t, ⟨t, ht, rfl⟩⟩, hr⟩
    · intro hz
      obtain ⟨x, hx⟩ := mem_iUnion.mp hz
      obtain ⟨t, ht, he⟩ := x.property
      exact ⟨t, ht, he ▸ hx⟩
  let f : A → γ '' A := fun t => ⟨γ t, ⟨t, t.property, rfl⟩⟩
  have hf : Surjective f := by
    intro x
    obtain ⟨t, ht, he⟩ := x.property
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  calc
    ν (timeIncidence R γ A) ≤ ∑' x : γ '' A, ν {z | (z, x.val) ∈ R} := by
      rw [he]
      exact measure_iUnion_le _
    _ ≤ ∑' x : γ '' A, m x := ENNReal.tsum_le_tsum fun x => hpoint x
    _ ≤ timeToll γ A m := ENNReal.tsum_le_tsum_comp_of_surjective hf (fun x => m x)
theorem countable_image_deleted_incidence_bound (R : Set (Z × X)) (P : Set X)
    (γ : T → X) (A : Set T) (ν : Measure Z) (m : X → ℝ≥0∞)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x) (hA : (γ '' A).Countable) :
    ν (timeIncidence {q | q ∈ R ∧ q.2 ∉ P} γ A) ≤ timeToll γ A (deletedWeight P m) := by
  apply countable_image_incidence_bound _ γ A ν _ _ hA
  intro x
  by_cases hx : x ∈ P
  · simp [deletedWeight, hx]
  · simpa [deletedWeight, hx] using hpoint x
theorem timeIncidence_bound_of_disjoint_cover {ι : Type*} [Countable ι]
    (R : Set (Z × X)) (γ : T → X) (A : Set T) (C : ι → Set T)
    (ν : Measure Z) (m : X → ℝ≥0∞) (hcover : A ⊆ ⋃ i, C i)
    (hsub : ∀ i, C i ⊆ A) (hdis : Pairwise (Disjoint on C))
    (hbound : ∀ i, ν (timeIncidence R γ (C i)) ≤ timeToll γ (C i) m) :
    ν (timeIncidence R γ A) ≤ timeToll γ A m := by
  have he : A = ⋃ i, C i := hcover.antisymm (iUnion_subset hsub)
  rw [he, timeIncidence_iUnion, timeToll_iUnion γ m C hdis]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hbound)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ResidualPieceAssembly ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {T X Z : Type*}
theorem timeIncidence_union (R : Set (Z × X)) (γ : T → X) (A C : Set T) :
    timeIncidence R γ (A ∪ C) = timeIncidence R γ A ∪ timeIncidence R γ C := by
  ext z
  constructor
  · rintro ⟨t, ht | ht, hr⟩
    · exact Or.inl ⟨t, ht, hr⟩
    · exact Or.inr ⟨t, ht, hr⟩
  · rintro (⟨t, ht, hr⟩ | ⟨t, ht, hr⟩)
    · exact ⟨t, Or.inl ht, hr⟩
    · exact ⟨t, Or.inr ht, hr⟩
theorem timeToll_union (γ : T → X) (m : X → ℝ≥0∞) {A C : Set T}
    (hdis : Disjoint A C) : timeToll γ (A ∪ C) m = timeToll γ A m + timeToll γ C m := by
  simp only [timeToll_eq_indicator]
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro t
  by_cases ha : t ∈ A
  · have hc : t ∉ C := fun hc => disjoint_left.mp hdis ha hc
    simp [ha, hc]
  · simp [ha]
variable [MeasurableSpace Z]
theorem timeIncidence_bound_with_countable_remainder {ι : Type*} [Countable ι]
    (R : Set (Z × X)) (P : Set X) (γ : T → X) (A A₀ : Set T) (C : ι → Set T)
    (ν : Measure Z) (m : X → ℝ≥0∞)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x)
    (hcover : A = A₀ ∪ ⋃ i, C i)
    (hdis : Pairwise (Disjoint on C)) (hdis₀ : Disjoint A₀ (⋃ i, C i))
    (hcount : (γ '' A₀).Countable)
    (hbound : ∀ i, ν (timeIncidence {q | q ∈ R ∧ q.2 ∉ P} γ (C i)) ≤
      timeToll γ (C i) (deletedWeight P m)) :
    ν (timeIncidence {q | q ∈ R ∧ q.2 ∉ P} γ A) ≤
      timeToll γ A (deletedWeight P m) := by
  rw [hcover, timeIncidence_union, timeToll_union γ _ hdis₀,
    timeIncidence_iUnion, timeToll_iUnion γ _ C hdis]
  exact (measure_union_le _ _).trans (add_le_add
    (countable_image_deleted_incidence_bound R P γ A₀ ν m hpoint hcount)
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hbound)))
variable [MetricSpace X]
omit [MeasurableSpace Z] in
theorem residualIncidence_eq_timeIncidence (B : Set X) (I : Set PathTime)
    (R : Set (Z × X)) (P : Set X) (Γ : TaggedPath X) :
    {z | (Γ, z) ∈ residualIncidence B I R P} =
      timeIncidence {q | q ∈ R ∧ q.2 ∉ P} Γ.1 (residualTimes B Γ ∩ I) := by
  ext z
  constructor
  · rintro ⟨t, ht, hi, hr, hp⟩
    exact ⟨t, ⟨ht, hi⟩, hr, hp⟩
  · rintro ⟨t, ⟨ht, hi⟩, hr, hp⟩
    exact ⟨t, ht, hi, hr, hp⟩
omit [MeasurableSpace Z] in
theorem residualToll_eq_timeToll (B : Set X) (I : Set PathTime)
    (m : X → ℝ≥0∞) (Γ : TaggedPath X) :
    residualToll B I m Γ = timeToll Γ.1 (residualTimes B Γ ∩ I) m := by
  rw [timeToll_eq_indicator]
  unfold residualToll
  apply tsum_congr
  intro t
  by_cases h : t ∈ residualTimes B Γ ∧ t ∈ I <;> simp [h]
theorem residualIncidenceBound_of_countable_image (B : Set X) (I : Set PathTime)
    (R : Set (Z × X)) (P : Set X) (Γ : TaggedPath X) (ν : Measure Z) (m : X → ℝ≥0∞)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x)
    (hcount : (Γ.1 '' (residualTimes B Γ ∩ I)).Countable) :
    ResidualIncidenceBound B I R P ν m Γ := by
  unfold ResidualIncidenceBound
  rw [residualIncidence_eq_timeIncidence, residualToll_eq_timeToll]
  exact countable_image_deleted_incidence_bound R P Γ.1 _ ν m hpoint hcount
theorem residualIncidenceBound_of_disjoint_pieces {ι : Type*} [Countable ι]
    (B : Set X) (I : Set PathTime) (R : Set (Z × X)) (P : Set X)
    (Γ : TaggedPath X) (ν : Measure Z) (m : X → ℝ≥0∞)
    (A₀ : Set PathTime) (C : ι → Set PathTime)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x)
    (hcover : residualTimes B Γ ∩ I = A₀ ∪ ⋃ i, C i)
    (hdis : Pairwise (Disjoint on C)) (hdis₀ : Disjoint A₀ (⋃ i, C i))
    (hcount : (Γ.1 '' A₀).Countable)
    (hbound : ∀ i, ν (timeIncidence {q | q ∈ R ∧ q.2 ∉ P} Γ.1 (C i)) ≤
      timeToll Γ.1 (C i) (deletedWeight P m)) :
    ResidualIncidenceBound B I R P ν m Γ := by
  unfold ResidualIncidenceBound
  rw [residualIncidence_eq_timeIncidence, residualToll_eq_timeToll]
  exact timeIncidence_bound_with_countable_remainder R P Γ.1 _ A₀ C ν m
    hpoint hcover hdis hdis₀ hcount hbound
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.NarrowedTags ===
section
open Set Function MeasureTheory
open scoped Classical
noncomputable section
namespace CircleDomainRigidity
public def clipTag (a b : PathTime) : TagSlot → TagSlot
  | Sum.inl u => Sum.inl u
  | Sum.inr t => Sum.inr ⟨t.1, t.2.1, t.2.2.1,
      max a t.2.2.2.1, min b t.2.2.2.2⟩
theorem tagLeft_clipTag (a b : PathTime) (τ : TagSlot) :
    tagLeft (clipTag a b τ) = max a (tagLeft τ) := by
  cases τ <;> simp [clipTag, tagLeft]
theorem tagRight_clipTag (a b : PathTime) (τ : TagSlot) :
    tagRight (clipTag a b τ) = min b (tagRight τ) := by
  cases τ <;> simp [clipTag, tagRight]
theorem mem_clippedTagInterval (a b t : PathTime) (τ : TagSlot) :
    t ∈ Ioo (tagLeft (clipTag a b τ)) (tagRight (clipTag a b τ)) ↔
      t ∈ Ioo a b ∧ t ∈ Ioo (tagLeft τ) (tagRight τ) := by
  rw [tagLeft_clipTag, tagRight_clipTag]
  simp only [mem_Ioo, max_lt_iff, lt_min_iff]
  tauto
variable {X : Type*} [MetricSpace X]
public def narrowTag (γ : C(PathTime, X)) (a b : PathTime) (τ : TagSlot) : TagSlot :=
  if (γ, clipTag a b τ) ∈ nonconstantTagSegment then clipTag a b τ else inactiveTag
public def narrowTaggedPath (a b : PathTime) (Γ : TaggedPath X) : TaggedPath X :=
  (Γ.1, fun k => narrowTag Γ.1 a b (Γ.2 k))
theorem narrowTag_interval_subset (γ : C(PathTime, X)) (a b : PathTime) (τ : TagSlot) :
    Ioo (tagLeft (narrowTag γ a b τ)) (tagRight (narrowTag γ a b τ)) ⊆
      Ioo a b ∩ Ioo (tagLeft τ) (tagRight τ) := by
  intro t ht
  by_cases h : (γ, clipTag a b τ) ∈ nonconstantTagSegment
  · rw [narrowTag, if_pos h] at ht
    exact (mem_clippedTagInterval a b t τ).mp ht
  · rw [narrowTag, if_neg h] at ht
    exact False.elim (not_lt_of_ge le_top ht.1)
theorem residualTimes_subset_narrow (B : Set X) (a b : PathTime) (Γ : TaggedPath X) :
    residualTimes B Γ ⊆ residualTimes B (narrowTaggedPath a b Γ) := by
  rw [residualTimes_eq, residualTimes_eq]
  rintro t ⟨ht, hnot⟩
  refine ⟨ht, ?_⟩
  intro h
  obtain ⟨k, hk⟩ := mem_iUnion.mp h
  exact hnot (mem_iUnion.mpr ⟨k, (narrowTag_interval_subset Γ.1 a b (Γ.2 k) hk).2⟩)
theorem discarded_clip_image_countable (γ : C(PathTime, X)) (a b : PathTime)
    (τ : TagSlot) (h : (γ, clipTag a b τ) ∉ nonconstantTagSegment) :
    (γ '' Ioo (tagLeft (clipTag a b τ)) (tagRight (clipTag a b τ))).Countable := by
  apply Set.Subsingleton.countable
  rintro x ⟨s, hs, rfl⟩ y ⟨t, ht, rfl⟩
  by_contra hne
  exact h ⟨s, t, hs.1, hs.2, ht.1, ht.2, hne⟩
theorem newly_exposed_narrow_image_countable (B : Set X) (a b : PathTime)
    (Γ : TaggedPath X) :
    (Γ.1 '' ((residualTimes B (narrowTaggedPath a b Γ) ∩ Ioo a b) \
      residualTimes B Γ)).Countable := by
  let A : ℕ → Set X := fun k => if (Γ.1, clipTag a b (Γ.2 k)) ∈ nonconstantTagSegment
    then ∅ else Γ.1 '' Ioo (tagLeft (clipTag a b (Γ.2 k)))
      (tagRight (clipTag a b (Γ.2 k)))
  have hA : (⋃ k, A k).Countable := by
    apply Set.countable_iUnion
    intro k
    dsimp only [A]
    split_ifs with hk
    · exact countable_empty
    · exact discarded_clip_image_countable Γ.1 a b (Γ.2 k) hk
  apply hA.mono
  rintro x ⟨t, ⟨⟨ht, hab⟩, hold⟩, rfl⟩
  have hdust : Γ.1 t ∈ B := ht.1
  have hcovered : ∃ k, t ∈ Ioo (tagLeft (Γ.2 k)) (tagRight (Γ.2 k)) := by
    by_contra h
    apply hold
    refine ⟨hdust, fun k => ?_⟩
    have hk : ¬ (tagLeft (Γ.2 k) < t ∧ t < tagRight (Γ.2 k)) :=
      fun hk => h ⟨k, hk⟩
    exact (not_and_or.mp hk).imp le_of_not_gt le_of_not_gt
  obtain ⟨k, hk⟩ := hcovered
  have hc : t ∈ Ioo (tagLeft (clipTag a b (Γ.2 k)))
      (tagRight (clipTag a b (Γ.2 k))) :=
    (mem_clippedTagInterval a b t (Γ.2 k)).mpr ⟨hab, hk⟩
  have hn : (Γ.1, clipTag a b (Γ.2 k)) ∉ nonconstantTagSegment := by
    intro hn
    have ht' := ht.2 k
    change t ≤ tagLeft (narrowTag Γ.1 a b (Γ.2 k)) ∨
      tagRight (narrowTag Γ.1 a b (Γ.2 k)) ≤ t at ht'
    rw [narrowTag, if_pos hn] at ht'
    exact ht'.elim (not_le_of_gt hc.1) (not_le_of_gt hc.2)
  apply mem_iUnion.mpr
  refine ⟨k, ?_⟩
  dsimp only [A]
  rw [if_neg hn]
  exact ⟨t, hc, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.NarrowedTagRules ===
section
open Set
open scoped Classical
noncomputable section
namespace CircleDomainRigidity
theorem active_mem_tagTupleExcluded_iff
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (q : TagData) : (Sum.inr q : TagSlot) ∈ tagTupleExcluded N ↔ q.2.2.1 ∈ N q.1 q.2.1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    obtain ⟨l, p, hp, he⟩ := mem_iUnion.mp hn
    have hq : (⟨n, l, p⟩ : TagData) = q := Sum.inr.inj he
    cases hq
    exact hp.1
  · intro h
    exact mem_iUnion.mpr ⟨q.1, mem_iUnion.mpr ⟨q.2.1, q.2.2, ⟨h, mem_univ _⟩, rfl⟩⟩
theorem clipTag_tuple_excluded_iff
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (a b : PathTime) (τ : TagSlot) :
    clipTag a b τ ∈ tagTupleExcluded N ↔ τ ∈ tagTupleExcluded N := by
  cases τ with
  | inl u => rfl
  | inr q =>
    exact (active_mem_tagTupleExcluded_iff N
      ⟨q.1, q.2.1, q.2.2.1, max a q.2.2.2.1, min b q.2.2.2.2⟩).trans
        (active_mem_tagTupleExcluded_iff N q).symm
variable {X : Type*} [MetricSpace X]
omit [MetricSpace X] in
theorem clipTag_level_iff (H : ℕ → Set (UnitAddCircle × X))
    (a b : PathTime) (τ : TagSlot) (x : X) :
    (clipTag a b τ, x) ∈ tagLevelGraph H ↔ (τ, x) ∈ tagLevelGraph H := by
  cases τ <;> rfl
theorem narrowTag_rules (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) (a b : PathTime) (τ : TagSlot)
    (hc : (γ, τ) ∈ tagContainment H) (hn : τ ∉ tagTupleExcluded N) :
    (γ, narrowTag γ a b τ) ∈ validTagShape ∧
      (γ, narrowTag γ a b τ) ∈ tagContainment H ∧
      narrowTag γ a b τ ∉ tagTupleExcluded N := by
  by_cases h : (γ, clipTag a b τ) ∈ nonconstantTagSegment
  · rw [narrowTag, if_pos h]
    refine ⟨Or.inr h, ?_, fun hN => hn ((clipTag_tuple_excluded_iff N a b τ).mp hN)⟩
    intro t hl hr
    have ht := (mem_clippedTagInterval a b t τ).mp ⟨hl, hr⟩
    exact (clipTag_level_iff H a b τ (γ t)).mpr (hc t ht.2.1 ht.2.2)
  · rw [narrowTag, if_neg h]
    exact inactiveTag_rules H N γ
theorem tagRules_narrow (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (a b : PathTime) (Γ : TaggedPath X) (hΓ : TagRules H N Γ) :
    TagRules H N (narrowTaggedPath a b Γ) := by
  intro k
  exact narrowTag_rules H N Γ.1 a b (Γ.2 k) (hΓ k).2.1 (hΓ k).2.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AffineTagRestriction ===
section
open Set Function
open scoped Classical
noncomputable section
namespace CircleDomainRigidity
public def affineRawTag (a b : PathTime) : TagSlot → TagSlot
  | Sum.inl u => Sum.inl u
  | Sum.inr q => Sum.inr ⟨q.1, q.2.1, q.2.2.1,
      rescalePathTime a b q.2.2.2.1, rescalePathTime a b q.2.2.2.2⟩
theorem affineRawTag_interval {a b : PathTime} (hab : a < b) (τ : TagSlot)
    {t : PathTime} (ht : ⊥ < t ∧ t < ⊤) :
    t ∈ Ioo (tagLeft (affineRawTag a b τ)) (tagRight (affineRawTag a b τ)) ↔
      affinePathTime a b t ∈ Ioo (tagLeft τ) (tagRight τ) := by
  cases τ with
  | inl u => simp [affineRawTag, tagLeft, tagRight]
  | inr q =>
    exact and_congr (rescalePathTime_lt_iff hab _ t ht) (lt_rescalePathTime_iff hab _ t ht)
theorem affineRawTag_tuple_excluded_iff
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (a b : PathTime) (τ : TagSlot) :
    affineRawTag a b τ ∈ tagTupleExcluded N ↔ τ ∈ tagTupleExcluded N := by
  cases τ with
  | inl u => rfl
  | inr q =>
    exact (active_mem_tagTupleExcluded_iff N
      ⟨q.1, q.2.1, q.2.2.1, rescalePathTime a b q.2.2.2.1,
        rescalePathTime a b q.2.2.2.2⟩).trans (active_mem_tagTupleExcluded_iff N q).symm
variable {X : Type*} [MetricSpace X]
public def affineRestrictedPath (a b : PathTime) (γ : C(PathTime, X)) : C(PathTime, X) :=
  γ.comp (affinePathTime a b)
public def affineRestrictedTag (a b : PathTime) (γ : C(PathTime, X)) (τ : TagSlot) : TagSlot :=
  if (affineRestrictedPath a b γ, affineRawTag a b τ) ∈ nonconstantTagSegment
  then affineRawTag a b τ else inactiveTag
public def affineRestrictedTaggedPath (a b : PathTime) (Γ : TaggedPath X) : TaggedPath X :=
  (affineRestrictedPath a b Γ.1, fun k => affineRestrictedTag a b Γ.1 (Γ.2 k))
omit [MetricSpace X] in
theorem affineRawTag_level_iff (H : ℕ → Set (UnitAddCircle × X))
    (a b : PathTime) (τ : TagSlot) (x : X) :
    (affineRawTag a b τ, x) ∈ tagLevelGraph H ↔ (τ, x) ∈ tagLevelGraph H := by
  cases τ <;> rfl
theorem affineRestrictedTag_rules (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    {a b : PathTime} (hab : a < b) (γ : C(PathTime, X)) (τ : TagSlot)
    (hc : (γ, τ) ∈ tagContainment H) (hn : τ ∉ tagTupleExcluded N) :
    (affineRestrictedPath a b γ, affineRestrictedTag a b γ τ) ∈ validTagShape ∧
      (affineRestrictedPath a b γ, affineRestrictedTag a b γ τ) ∈ tagContainment H ∧
      affineRestrictedTag a b γ τ ∉ tagTupleExcluded N := by
  by_cases h : (affineRestrictedPath a b γ, affineRawTag a b τ) ∈ nonconstantTagSegment
  · rw [affineRestrictedTag, if_pos h]
    refine ⟨Or.inr h, ?_, fun hN => hn ((affineRawTag_tuple_excluded_iff N a b τ).mp hN)⟩
    intro t hl hr
    have ht : ⊥ < t ∧ t < ⊤ := ⟨lt_of_le_of_lt bot_le hl, lt_of_lt_of_le hr le_top⟩
    have hold := (affineRawTag_interval hab τ ht).mp ⟨hl, hr⟩
    exact (affineRawTag_level_iff H a b τ _).mpr (hc _ hold.1 hold.2)
  · rw [affineRestrictedTag, if_neg h]
    exact inactiveTag_rules H N _
theorem tagRules_affineRestricted (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    {a b : PathTime} (hab : a < b) (Γ : TaggedPath X) (hΓ : TagRules H N Γ) :
    TagRules H N (affineRestrictedTaggedPath a b Γ) := by
  intro k
  exact affineRestrictedTag_rules H N hab Γ.1 (Γ.2 k) (hΓ k).2.1 (hΓ k).2.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AffinePhysicalRestriction ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
theorem affinePathTime_clip {a b : PathTime} (hab : a < b) (c d t : PathTime) :
    affinePathTime a b (timeClip c d t) =
      timeClip (affinePathTime a b c) (affinePathTime a b d) (affinePathTime a b t) := by
  change affinePathTime a b (max c (min d t)) =
    max (affinePathTime a b c) (min (affinePathTime a b d) (affinePathTime a b t))
  rw [(affinePathTime_strictMono hab).monotone.map_max,
    (affinePathTime_strictMono hab).monotone.map_min]
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
theorem pathsInsideOn_affine_image {a b : PathTime} (hab : a < b)
    (γ : C(PathTime, X)) {c d : PathTime}
    (hγ : affineRestrictedPath a b γ ∈ pathsInsideOn U c d) :
    γ ∈ pathsInsideOn U (affinePathTime a b c) (affinePathTime a b d) := by
  intro t ht
  have he := (affinePathTime a b).continuous.image_Icc_of_strictMono
    (affinePathTime_strictMono hab) (a := c) (b := d)
  rw [← he] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact hγ hs
theorem physicalSubpath_affine (e : G ≃ₜ U) {a b : PathTime} (hab : a < b)
    (γ : C(PathTime, X)) {c d : PathTime} (hcd : c ≤ d)
    (hγ : affineRestrictedPath a b γ ∈ pathsInsideOn U c d) :
    physicalSubpath e hcd ⟨affineRestrictedPath a b γ, hγ⟩ =
      (physicalSubpath e ((affinePathTime_strictMono hab).monotone hcd)
        ⟨γ, pathsInsideOn_affine_image hab γ hγ⟩).comp (affinePathTime a b) := by
  apply ContinuousMap.ext
  intro t
  change (e.symm ⟨γ (affinePathTime a b (timeClip c d t)), _⟩).val =
    (e.symm ⟨γ (timeClip (affinePathTime a b c) (affinePathTime a b d)
      (affinePathTime a b t)), _⟩).val
  apply congrArg Subtype.val
  apply congrArg e.symm
  apply Subtype.ext
  exact congrArg γ (affinePathTime_clip hab c d t)
theorem physicalSubpath_affine_length_le (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b)
    {c d : PathTime} (hcd : c ≤ d)
    (hγ : affineRestrictedPath a b γ.val ∈ pathsInsideOn U c d) :
    eVariationOn (physicalSubpath e hcd ⟨affineRestrictedPath a b γ.val, hγ⟩) univ ≤
      physicalTimeLength e y₀ γ (Icc (affinePathTime a b c) (affinePathTime a b d)) := by
  rw [physicalSubpath_affine e hab γ.val hcd hγ,
    physicalTimeLength_compact_mass e hU y₀ γ ((affinePathTime_strictMono hab).monotone hcd)
      (pathsInsideOn_affine_image hab γ.val hγ)]
  exact eVariationOn.comp_le_of_monotoneOn
    (physicalSubpath e ((affinePathTime_strictMono hab).monotone hcd)
      ⟨γ.val, pathsInsideOn_affine_image hab γ.val hγ⟩) (affinePathTime a b)
    ((affinePathTime_strictMono hab).monotone.monotoneOn _) (fun _ _ => mem_univ _)
theorem physicalDyadicLength_affine_le (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b)
    (n : ℕ) (i : Fin (2 ^ n)) :
    physicalDyadicLength e y₀ n i (affineRestrictedPath a b γ.val) ≤
      physicalTimeLength e y₀ γ
        (Icc (affinePathTime a b (dyadicLeft n i)) (affinePathTime a b (dyadicRight n i))) := by
  by_cases hi : affineRestrictedPath a b γ.val ∈
      pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
  · rw [physicalDyadicLength, physicalDyadicPath_of_mem e y₀ n i _ hi]
    exact physicalSubpath_affine_length_le e hU y₀ γ hab (dyadicLeft_le_right n i) hi
  · simp only [physicalDyadicLength, physicalDyadicPath, totalPhysicalSubpath, dif_neg hi]
    have hz : eVariationOn (ContinuousMap.const PathTime y₀) univ = 0 :=
      (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ => edist_self _
    rw [hz]
    exact bot_le
theorem physicalDomainLength_affine_le (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b) :
    physicalDomainLength e y₀ (affineRestrictedPath a b γ.val) ≤
      physicalTimeLength e y₀ γ (Icc a b) := by
  apply iSup_le
  intro n
  calc
    physicalStageLength e y₀ n (affineRestrictedPath a b γ.val) ≤
        ∑ i : Fin (2 ^ n), physicalTimeLength e y₀ γ
          (Icc (affinePathTime a b (dyadicLeft n i)) (affinePathTime a b (dyadicRight n i))) :=
      Finset.sum_le_sum fun i _ => physicalDyadicLength_affine_le e hU y₀ γ hab n i
    _ = _ := by rw [sum_monotone_dyadic_mass _ _ (affinePathTime_strictMono hab).monotone,
      affinePathTime_zero, affinePathTime_one]
theorem physicalDomainLength_affine_finite (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b) :
    physicalDomainLength e y₀ (affineRestrictedPath a b γ.val) < ∞ :=
  (physicalDomainLength_affine_le e hU y₀ γ hab).trans_lt
    ((measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AffineClippedIntervals ===
section
open Set Function
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem affine_rescale_eq_clip {a b : PathTime} (hab : a < b) (t : PathTime) :
    affinePathTime a b (rescalePathTime a b t) = timeClip a b t := by
  rcases le_total t a with hta | hat
  · have hr : rescalePathTime a b t = ⊥ := by
      apply Subtype.ext
      rw [rescalePathTime_coe]
      have hq : ((t : ℝ) - a) / ((b : ℝ) - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) (sub_nonneg.mpr hab.le)
      change max 0 (min 1 _) = 0
      exact max_eq_left ((min_le_right _ _).trans hq)
    rw [hr, affinePathTime_zero]
    change a = max a (min b t)
    exact (max_eq_left ((min_le_right _ _).trans hta)).symm
  · rcases le_total b t with hbt | htb
    · have hr : rescalePathTime a b t = ⊤ := by
        apply Subtype.ext
        rw [rescalePathTime_coe]
        have hq : 1 ≤ ((t : ℝ) - a) / ((b : ℝ) - a) := by
          apply (le_div_iff₀ (sub_pos.mpr (show (a : ℝ) < b from hab))).mpr
          linarith [show (b : ℝ) ≤ t from hbt]
        change max 0 (min 1 _) = 1
        rw [min_eq_left hq]
        norm_num
      rw [hr, affinePathTime_one]
      change b = max a (min b t)
      rw [min_eq_left hbt, max_eq_right hab.le]
    · rw [affine_rescalePathTime hab ⟨hat, htb⟩]
      change t = max a (min b t)
      rw [min_eq_right htb, max_eq_right hat]
theorem timeClip_comp_of_overlap {a b c d : PathTime}
    (hcb : c ≤ b) (t : PathTime) :
    timeClip a b (timeClip c d t) = timeClip (max a c) (min b d) t := by
  change max a (min b (max c (min d t))) = max (max a c) (min (min b d) t)
  rw [min_max_distrib_left, min_eq_right hcb, max_assoc, min_assoc]
theorem affine_clip_rescaled {a b : PathTime} (hab : a < b) {c d : PathTime}
    (hc : c ≤ b) (hd : a ≤ d) (t : PathTime) :
    affinePathTime a b (timeClip (rescalePathTime a b c) (rescalePathTime a b d) t) =
      timeClip c d (affinePathTime a b t) := by
  rw [affinePathTime_clip hab, affine_rescale_eq_clip hab, affine_rescale_eq_clip hab]
  have hm := affinePathTime_mem_Icc hab.le t
  change max (max a (min b c)) (min (max a (min b d)) _) = max c (min d _)
  rw [min_eq_right hc, min_max_distrib_right, min_eq_left hm.1,
    min_assoc, min_left_comm b d _, min_eq_right hm.2,
    ← max_assoc, max_right_comm a c a, max_self, max_assoc, max_left_comm a c _,
    max_eq_right (le_min hd hm.1)]
theorem rescalePathTime_monotone {a b : PathTime} (hab : a < b) :
    Monotone (rescalePathTime a b) := by
  intro s t hst
  change (rescalePathTime a b s : ℝ) ≤ (rescalePathTime a b t : ℝ)
  simp only [rescalePathTime_coe]
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_right (sub_le_sub_right (show (s : ℝ) ≤ t from hst) _) (sub_nonneg.mpr hab.le)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PhysicalPieceLength ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
theorem physicalSubpath_piece_length (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (η : C(PathTime, X))
    {a b : PathTime} (hab : a < b)
    (hmatch : ∀ s, η (affinePathTime a b s) = γ.val s)
    {c d : PathTime} (hcd : c ≤ d) (hη : η ∈ pathsInsideOn U c d) :
    eVariationOn (physicalSubpath e hcd ⟨η, hη⟩) (Icc a b) ≤
      physicalTimeLength e y₀ γ (Icc (rescalePathTime a b c) (rescalePathTime a b d)) := by
  by_cases hi : (Icc c d ∩ Icc a b).Nonempty
  · obtain ⟨t, ht, htab⟩ := hi
    have hc : c ≤ b := ht.1.trans htab.2
    have hd : a ≤ d := htab.1.trans ht.2
    have hκ := rescalePathTime_monotone hab hcd
    have hγ : γ.val ∈ pathsInsideOn U (rescalePathTime a b c) (rescalePathTime a b d) := by
      intro s hs
      rw [← hmatch]
      apply hη
      constructor
      · have hh := (affinePathTime_strictMono hab).monotone hs.1
        rw [affine_rescale_eq_clip hab] at hh
        have hlo : c ≤ timeClip a b c := by
          change c ≤ max a (min b c)
          rw [min_eq_right hc]
          exact le_max_right _ _
        exact hlo.trans hh
      · have hh := (affinePathTime_strictMono hab).monotone hs.2
        rw [affine_rescale_eq_clip hab] at hh
        exact hh.trans (max_le hd (min_le_right _ _))
    have heq : (physicalSubpath e hcd ⟨η, hη⟩).comp (affinePathTime a b) =
        physicalSubpath e hκ ⟨γ.val, hγ⟩ := by
      apply ContinuousMap.ext
      intro s
      apply congrArg Subtype.val
      apply congrArg e.symm
      apply Subtype.ext
      change η (timeClip c d (affinePathTime a b s)) =
        γ.val (timeClip (rescalePathTime a b c) (rescalePathTime a b d) s)
      rw [← hmatch, affine_clip_rescaled hab hc hd]
    have hv := eVariationOn.comp_eq_of_monotoneOn
      (physicalSubpath e hcd ⟨η, hη⟩) (affinePathTime a b)
      ((affinePathTime_strictMono hab).monotone.monotoneOn univ)
    rw [image_univ, range_affinePathTime hab] at hv
    have hv' : eVariationOn ((physicalSubpath e hcd ⟨η, hη⟩).comp
        (affinePathTime a b)) univ = eVariationOn (physicalSubpath e hcd ⟨η, hη⟩) (Icc a b) := hv
    rw [← hv', heq, ← physicalTimeLength_compact_mass e hU y₀ γ hκ hγ]
  · have hconst := timeClip_eq_const_of_disjoint hcd hab.le hi
    have hz : eVariationOn (physicalSubpath e hcd ⟨η, hη⟩) (Icc a b) = 0 := by
      apply (eVariationOn.eq_zero_iff _).mpr
      intro s hs t ht
      have hst : timeClip c d s = timeClip c d t := by
        rcases hconst with hconst | hconst <;> exact (hconst hs).trans (hconst ht).symm
      have heq : physicalSubpath e hcd ⟨η, hη⟩ s = physicalSubpath e hcd ⟨η, hη⟩ t := by
        apply congrArg Subtype.val
        apply congrArg e.symm
        exact Subtype.ext (congrArg η hst)
      rw [heq, edist_self]
    rw [hz]
    exact bot_le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CountablePhysicalLength ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
theorem physicalDyadicLength_collarPieces_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : ℕ → FinitePhysicalPath e y₀) (η : C(PathTime, X))
    (hmatch : ∀ n s, η (affinePathTime (collarTime (n + 1)) (collarTime n) s) = (γ n).val s)
    (k : ℕ) (i : Fin (2 ^ k)) :
    physicalDyadicLength e y₀ k i η ≤
      ∑' n, physicalTimeLength e y₀ (γ n)
        (Icc (rescalePathTime (collarTime (n + 1)) (collarTime n) (dyadicLeft k i))
          (rescalePathTime (collarTime (n + 1)) (collarTime n) (dyadicRight k i))) := by
  by_cases hη : η ∈ pathsInsideOn U (dyadicLeft k i) (dyadicRight k i)
  · rw [physicalDyadicLength, physicalDyadicPath_of_mem e y₀ k i η hη,
      collar_variation_sum]
    apply ENNReal.tsum_le_tsum
    intro n
    exact physicalSubpath_piece_length e hU y₀ (γ n) η
      (collarTime_strictAnti (Nat.lt_succ_self n)) (hmatch n) (dyadicLeft_le_right k i) hη
  · simp only [physicalDyadicLength, physicalDyadicPath, totalPhysicalSubpath, dif_neg hη]
    have hz : eVariationOn (ContinuousMap.const PathTime y₀) univ = 0 :=
      (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ => edist_self _
    rw [hz]
    exact bot_le
theorem physicalDomainLength_collarPieces_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : ℕ → FinitePhysicalPath e y₀) (η : C(PathTime, X))
    (hmatch : ∀ n s, η (affinePathTime (collarTime (n + 1)) (collarTime n) s) = (γ n).val s) :
    physicalDomainLength e y₀ η ≤ ∑' n, physicalDomainLength e y₀ (γ n).val := by
  apply iSup_le
  intro k
  calc
    physicalStageLength e y₀ k η ≤
        ∑ i : Fin (2 ^ k), ∑' n, physicalTimeLength e y₀ (γ n)
          (Icc (rescalePathTime (collarTime (n + 1)) (collarTime n) (dyadicLeft k i))
            (rescalePathTime (collarTime (n + 1)) (collarTime n) (dyadicRight k i))) :=
      Finset.sum_le_sum fun i _ => physicalDyadicLength_collarPieces_le e hU y₀ γ η hmatch k i
    _ = ∑' n, ∑ i : Fin (2 ^ k), physicalTimeLength e y₀ (γ n)
          (Icc (rescalePathTime (collarTime (n + 1)) (collarTime n) (dyadicLeft k i))
            (rescalePathTime (collarTime (n + 1)) (collarTime n) (dyadicRight k i))) := by
      simpa only [tsum_fintype] using (ENNReal.tsum_comm (f := fun i : Fin (2 ^ k) =>
        fun n => physicalTimeLength e y₀ (γ n)
          (Icc (rescalePathTime (collarTime (n + 1)) (collarTime n) (dyadicLeft k i))
            (rescalePathTime (collarTime (n + 1)) (collarTime n) (dyadicRight k i)))))
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [sum_monotone_dyadic_mass _ _
        (rescalePathTime_monotone (collarTime_strictAnti (Nat.lt_succ_self n))),
        ← physicalTimeLength_univ e y₀ (γ n)]
      exact measure_mono (subset_univ _)
public def finitePhysicalCollarConcatenation (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (p : X) (γ : ℕ → FinitePhysicalPath e y₀)
    (hjoin : ∀ n, (γ (n + 1)).val ⊤ = (γ n).val ⊥)
    (htail : ∀ V ∈ 𝓝 p, ∃ N : ℕ, ∀ n ≥ N, ∀ s, (γ n).val s ∈ V)
    (hfinite : (∑' n, physicalDomainLength e y₀ (γ n).val) < ∞) :
    FinitePhysicalPath e y₀ :=
  ⟨collarConcatenation p (fun n => (γ n).val) hjoin htail,
    (physicalDomainLength_collarPieces_le e hU y₀ γ _
      (collarConcatenation_affine p (fun n => (γ n).val) hjoin htail)).trans_lt hfinite⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CollarTimeMeasures ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem collarCells_union : (⋃ n, collarCell n) = Ioi (⊥ : PathTime) := by
  ext t
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact (collarTime_pos (n + 1)).trans_le hn.1
  · intro ht
    obtain ⟨n, hl, hr⟩ := exists_collarTime_cell ht
    exact mem_iUnion.mpr ⟨n, hl.le, hr⟩
theorem collarCells_aeDisjoint (μ : Measure PathTime) [NullSingletonClass μ] :
    Pairwise (AEDisjoint μ on collarCell) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (Nat.le_of_not_gt hlt) hij.symm)).symm
  change μ (collarCell i ∩ collarCell j) = 0
  apply measure_mono_null (t := {collarTime (i + 1)}) _ (measure_singleton _)
  intro t ht
  apply mem_singleton_iff.mpr
  exact le_antisymm (ht.2.2.trans
    (collarTime_strictAnti.antitone (Nat.succ_le_of_lt hlt))) ht.1.1
theorem sum_collar_restrict (μ : Measure PathTime) [NullSingletonClass μ] :
    Measure.sum (fun n => μ.restrict (collarCell n)) = μ := by
  rw [← Measure.restrict_iUnion_ae (collarCells_aeDisjoint μ)
    (fun _ => measurableSet_Icc.nullMeasurableSet), collarCells_union]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have he : (Ioi (⊥ : PathTime))ᶜ = {⊥} := by
    ext t
    simp only [mem_compl_iff, mem_Ioi, not_lt, le_bot_iff, mem_singleton_iff]
  change μ (Ioi (⊥ : PathTime))ᶜ = 0
  rw [he, measure_singleton]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AffineIntervalImages ===
section
open Set
noncomputable section
namespace CircleDomainRigidity
theorem rescalePathTime_mem_Ioo {a b : PathTime} (hab : a < b) {t : PathTime}
    (ht : t ∈ Ioo a b) : rescalePathTime a b t ∈ Ioo (⊥ : PathTime) ⊤ := by
  have hf := affinePathTime_strictMono hab
  have he := affine_rescalePathTime hab ⟨ht.1.le, ht.2.le⟩
  constructor
  · apply hf.lt_iff_lt.mp
    rw [affinePathTime_zero, he]
    exact ht.1
  · apply hf.lt_iff_lt.mp
    rw [affinePathTime_one, he]
    exact ht.2
theorem affinePathTime_mem_Ioo {a b : PathTime} (hab : a < b) {t : PathTime}
    (ht : t ∈ Ioo (⊥ : PathTime) ⊤) : affinePathTime a b t ∈ Ioo a b := by
  change a < affinePathTime a b t ∧ affinePathTime a b t < b
  simpa only [affinePathTime_zero, affinePathTime_one] using
    And.intro (affinePathTime_strictMono hab ht.1) (affinePathTime_strictMono hab ht.2)
theorem affine_image_rescaled_Ioo {a b : PathTime} (hab : a < b) (c d : PathTime) :
    affinePathTime a b '' Ioo (rescalePathTime a b c) (rescalePathTime a b d) =
      Ioo a b ∩ Ioo c d := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hti : t ∈ Ioo (⊥ : PathTime) ⊤ :=
      ⟨lt_of_le_of_lt bot_le ht.1, lt_of_lt_of_le ht.2 le_top⟩
    exact ⟨affinePathTime_mem_Ioo hab hti,
      (rescalePathTime_lt_iff hab c t hti).mp ht.1,
      (lt_rescalePathTime_iff hab d t hti).mp ht.2⟩
  · rintro ⟨hx, htest⟩
    have hti := rescalePathTime_mem_Ioo hab hx
    have he := affine_rescalePathTime hab ⟨hx.1.le, hx.2.le⟩
    refine ⟨rescalePathTime a b x, ?_, he⟩
    constructor
    · apply (rescalePathTime_lt_iff hab c _ hti).mpr
      rw [he]
      exact htest.1
    · apply (lt_rescalePathTime_iff hab d _ hti).mpr
      rw [he]
      exact htest.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.AffineTimeMeasure ===
section
open Set MeasureTheory
noncomputable section
namespace CircleDomainRigidity
theorem preimage_rescale_Icc {a b : PathTime} (hab : a < b) (c d : PathTime) :
    rescalePathTime a b ⁻¹' Icc c d ∩ Icc a b =
      Icc (affinePathTime a b c) (affinePathTime a b d) := by
  have hf := affinePathTime_strictMono hab
  ext t
  constructor
  · rintro ⟨ht, habt⟩
    have he := affine_rescalePathTime hab habt
    constructor
    · simpa only [he] using hf.monotone ht.1
    · simpa only [he] using hf.monotone ht.2
  · intro ht
    have hct := affinePathTime_mem_Icc hab.le c
    have hdt := affinePathTime_mem_Icc hab.le d
    have htab : t ∈ Icc a b := ⟨hct.1.trans ht.1, ht.2.trans hdt.2⟩
    have he := affine_rescalePathTime hab htab
    refine ⟨⟨?_, ?_⟩, htab⟩
    · apply hf.le_iff_le.mp
      rw [he]
      exact ht.1
    · apply hf.le_iff_le.mp
      rw [he]
      exact ht.2
theorem map_rescale_restrict_Icc (μ : Measure PathTime) {a b : PathTime}
    (hab : a < b) (c d : PathTime) :
    ((μ.restrict (Icc a b)).map (rescalePathTime a b)) (Icc c d) =
      μ (Icc (affinePathTime a b c) (affinePathTime a b d)) := by
  rw [Measure.map_apply (rescalePathTime a b).continuous.measurable measurableSet_Icc,
    Measure.restrict_apply ((rescalePathTime a b).continuous.measurable measurableSet_Icc),
    preimage_rescale_Icc hab]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.AffineRectifiableLength ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def affineRectifiablePath (γ : RectifiablePath X) {a b : PathTime} (hab : a < b) :
    RectifiablePath X :=
  ⟨affineRestrictedPath a b γ.val,
    lt_top_iff_ne_top.mp ((eVariationOn.comp_le_of_monotoneOn γ.val (affinePathTime a b)
      ((affinePathTime_strictMono hab).monotone.monotoneOn _) (fun _ _ => mem_univ _)).trans_lt
        (lt_top_iff_ne_top.mpr γ.property))⟩
theorem pathLengthMeasure_affine_Icc (γ : RectifiablePath X) {a b : PathTime}
    (hab : a < b) {c d : PathTime} (hcd : c ≤ d) :
    pathLengthMeasure (affineRectifiablePath γ hab) (Icc c d) =
      pathLengthMeasure γ (Icc (affinePathTime a b c) (affinePathTime a b d)) := by
  rw [pathLengthMeasure_Icc _ hcd,
    pathLengthMeasure_Icc _ ((affinePathTime_strictMono hab).monotone hcd)]
  change eVariationOn (γ.val ∘ affinePathTime a b) (Icc c d) = _
  rw [eVariationOn.comp_eq_of_monotoneOn γ.val (affinePathTime a b)
    ((affinePathTime_strictMono hab).monotone.monotoneOn _),
    (affinePathTime a b).continuous.image_Icc_of_strictMono (affinePathTime_strictMono hab)]
theorem pathLengthMeasure_affine (γ : RectifiablePath X) {a b : PathTime} (hab : a < b) :
    pathLengthMeasure (affineRectifiablePath γ hab) =
      ((pathLengthMeasure γ).restrict (Icc a b)).map (rescalePathTime a b) := by
  apply Measure.ext_of_Icc
  intro c d hcd
  rw [pathLengthMeasure_affine_Icc γ hab hcd, map_rescale_restrict_Icc _ hab]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.AffinePhysicalArclength ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
theorem physicalSubpath_affine_lengthCode (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b)
    {c d : PathTime} (hcd : c ≤ d)
    (hγ : affineRestrictedPath a b γ.val ∈ pathsInsideOn U c d) :
    rectifiableLengthCode (physicalSubpath e hcd ⟨affineRestrictedPath a b γ.val, hγ⟩) =
      (rectifiableLengthCode (physicalSubpath e ((affinePathTime_strictMono hab).monotone hcd)
        ⟨γ.val, pathsInsideOn_affine_image hab γ.val hγ⟩)).map (rescalePathTime a b) := by
  let β : RectifiablePath Y :=
    ⟨physicalSubpath e ((affinePathTime_strictMono hab).monotone hcd)
      ⟨γ.val, pathsInsideOn_affine_image hab γ.val hγ⟩,
      physicalSubpath_rectifiable e hU _ γ.val _ y₀ γ.property⟩
  have hfun : physicalSubpath e hcd ⟨affineRestrictedPath a b γ.val, hγ⟩ =
      (affineRectifiablePath β hab).val := physicalSubpath_affine e hab γ.val hcd hγ
  have hportion : pathLengthMeasure β =
      (pathLengthMeasure β).restrict
        (Icc (affinePathTime a b c) (affinePathTime a b d)) := by
    have h := physicalSubpath_timeLength_portion e
      ((affinePathTime_strictMono hab).monotone hcd)
      ⟨γ.val, pathsInsideOn_affine_image hab γ.val hγ⟩ β.property
    rw [rectifiableLengthCode_eq β.property] at h
    exact h
  have hsub : Icc (affinePathTime a b c) (affinePathTime a b d) ⊆ Icc a b := by
    intro t ht
    exact ⟨(affinePathTime_mem_Icc hab.le c).1.trans ht.1,
      ht.2.trans (affinePathTime_mem_Icc hab.le d).2⟩
  have hsupport : (pathLengthMeasure β).restrict (Icc a b) = pathLengthMeasure β := by
    nth_rw 1 [hportion]
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr hsub, ← hportion]
  rw [hfun, rectifiableLengthCode_eq (affineRectifiablePath β hab).property,
    pathLengthMeasure_affine, hsupport, rectifiableLengthCode_eq β.property]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.AffinePhysicalTimeMeasure ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
public def affineFinitePhysicalPath (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b) : FinitePhysicalPath e y₀ :=
  ⟨affineRestrictedPath a b γ.val, physicalDomainLength_affine_finite e hU y₀ γ hab⟩
theorem physicalTimeLength_affine (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b) :
    physicalTimeLength e y₀ (affineFinitePhysicalPath e hU y₀ γ hab) =
      ((physicalTimeLength e y₀ γ).restrict (Icc a b)).map (rescalePathTime a b) := by
  symm
  apply physicalTimeLength_unique e hU y₀ (affineFinitePhysicalPath e hU y₀ γ hab)
  · change (((physicalTimeLength e y₀ γ).restrict (Icc a b)).map (rescalePathTime a b))
      ((affineRestrictedPath a b γ.val) ⁻¹' U)ᶜ = 0
    have hmeas : MeasurableSet ((affineRestrictedPath a b γ.val) ⁻¹' U)ᶜ :=
      (hU.preimage (affineRestrictedPath a b γ.val).continuous).measurableSet.compl
    rw [Measure.map_apply (rescalePathTime a b).continuous.measurable hmeas,
      Measure.restrict_apply ((rescalePathTime a b).continuous.measurable hmeas)]
    apply measure_mono_null _ (physicalTimeLength_compl e hU y₀ γ)
    rintro t ⟨ht, htab⟩ hmem
    apply ht
    change γ.val (affinePathTime a b (rescalePathTime a b t)) ∈ U
    rwa [affine_rescalePathTime hab htab]
  · intro c d hcd hγ
    rw [Measure.restrict_map (rescalePathTime a b).continuous.measurable measurableSet_Icc,
      Measure.restrict_restrict ((rescalePathTime a b).continuous.measurable measurableSet_Icc),
      preimage_rescale_Icc hab,
      physicalTimeLength_restrict_compact e hU y₀ γ
        ((affinePathTime_strictMono hab).monotone hcd)
        (pathsInsideOn_affine_image hab γ.val hγ)]
    exact (physicalSubpath_affine_lengthCode e hU y₀ γ hab hcd hγ).symm
theorem physicalDomainLength_affine_eq (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b) :
    physicalDomainLength e y₀ (affineRestrictedPath a b γ.val) =
      physicalTimeLength e y₀ γ (Icc a b) := by
  change physicalDomainLength e y₀ (affineFinitePhysicalPath e hU y₀ γ hab).val = _
  rw [← physicalTimeLength_univ e y₀ (affineFinitePhysicalPath e hU y₀ γ hab),
    physicalTimeLength_affine e hU y₀ γ hab,
    Measure.map_apply (rescalePathTime a b).continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalPieceTimeMeasure ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
theorem physicalTimeLength_piece (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (η γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b)
    (hmatch : ∀ s, η.val (affinePathTime a b s) = γ.val s) :
    (physicalTimeLength e y₀ η).restrict (Icc a b) =
      (physicalTimeLength e y₀ γ).map (affinePathTime a b) := by
  have heq : affineFinitePhysicalPath e hU y₀ η hab = γ := by
    apply Subtype.ext
    exact ContinuousMap.ext hmatch
  have hm : physicalTimeLength e y₀ γ =
      ((physicalTimeLength e y₀ η).restrict (Icc a b)).map (rescalePathTime a b) := by
    rw [← heq]
    exact physicalTimeLength_affine e hU y₀ η hab
  rw [hm, Measure.map_map (affinePathTime a b).continuous.measurable
    (rescalePathTime a b).continuous.measurable]
  have hid : (fun t => affinePathTime a b (rescalePathTime a b t)) =ᵐ[
      (physicalTimeLength e y₀ η).restrict (Icc a b)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact affine_rescalePathTime hab ht
  simp only [Function.comp_def]
  rw [Measure.map_congr hid, Measure.map_id]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CountablePhysicalCost ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
theorem physicalTimeLength_collarPieces (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (η : FinitePhysicalPath e y₀) (γ : ℕ → FinitePhysicalPath e y₀)
    (hmatch : ∀ n s, η.val (affinePathTime (collarTime (n + 1)) (collarTime n) s) = (γ n).val s) :
    physicalTimeLength e y₀ η = Measure.sum (fun n =>
      (physicalTimeLength e y₀ (γ n)).map (affinePathTime (collarTime (n + 1)) (collarTime n))) := by
  rw [← sum_collar_restrict (physicalTimeLength e y₀ η)]
  congr 1
  funext n
  exact physicalTimeLength_piece e hU y₀ η (γ n)
    (collarTime_strictAnti (Nat.lt_succ_self n)) (hmatch n)
theorem physicalDomainLength_collarPieces (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (η : FinitePhysicalPath e y₀) (γ : ℕ → FinitePhysicalPath e y₀)
    (hmatch : ∀ n s, η.val (affinePathTime (collarTime (n + 1)) (collarTime n) s) = (γ n).val s) :
    physicalDomainLength e y₀ η.val = ∑' n, physicalDomainLength e y₀ (γ n).val := by
  rw [← physicalTimeLength_univ e y₀ η, physicalTimeLength_collarPieces e hU y₀ η γ hmatch,
    Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (affinePathTime _ _).continuous.measurable MeasurableSet.univ,
    preimage_univ, physicalTimeLength_univ]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
theorem physicalCost_collarPieces (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (η : FinitePhysicalPath e y₀) (γ : ℕ → FinitePhysicalPath e y₀)
    (hmatch : ∀ n s, η.val (affinePathTime (collarTime (n + 1)) (collarTime n) s) = (γ n).val s)
    (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ η) =
      ∑' n, ∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ (γ n) := by
  rw [physicalOccupation_integral e hU y₀ η g hg,
    physicalTimeLength_collarPieces e hU y₀ η γ hmatch, lintegral_sum_measure]
  apply tsum_congr
  intro n
  have hmeas : Measurable (fun t : PathTime => g (physicalValue e y₀ (η.val t))) :=
    hg.comp ((measurable_physicalValue e hU y₀).comp η.val.continuous.measurable)
  rw [lintegral_map hmeas
    (affinePathTime _ _).continuous.measurable, physicalOccupation_integral e hU y₀ (γ n) g hg]
  apply lintegral_congr
  intro t
  simp only [hmatch]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PositivePhysicalCost ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
theorem physicalCost_ge_length (e : G ≃ₜ U) (hG : IsOpen G) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (g : Y → ℝ≥0∞) (c : ℝ≥0∞)
    (hpos : ∀ y ∈ G, c ≤ g y) :
    c * physicalDomainLength e y₀ γ.val ≤ ∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ γ := by
  rw [← dyadicPhysicalOccupation_univ e y₀ γ, ← lintegral_const]
  apply lintegral_mono_ae
  have hmem : ∀ᵐ y ∂dyadicPhysicalOccupation e y₀ γ, y ∈ G := by
    rw [ae_iff]
    exact dyadicPhysicalOccupation_compl e hG y₀ γ
  filter_upwards [hmem] with y hy
  exact hpos y hy
theorem sum_physicalLength_finite_of_cost (e : G ≃ₜ U) (hG : IsOpen G) (y₀ : Y)
    (γ : ℕ → FinitePhysicalPath e y₀) (g : Y → ℝ≥0∞) (c : ℝ≥0∞)
    (hc : c ≠ 0) (hpos : ∀ y ∈ G, c ≤ g y)
    (hcost : (∑' n, ∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ (γ n)) < ∞) :
    (∑' n, physicalDomainLength e y₀ (γ n).val) < ∞ := by
  have hbound : c * (∑' n, physicalDomainLength e y₀ (γ n).val) ≤
      ∑' n, ∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ (γ n) := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => physicalCost_ge_length e hG y₀ (γ n) g c hpos
  by_contra hn
  have htop : (∑' n, physicalDomainLength e y₀ (γ n).val) = ∞ :=
    top_le_iff.mp (not_lt.mp hn)
  rw [htop, ENNReal.mul_top hc] at hbound
  exact hcost.not_ge hbound
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TimeIncidenceReparametrization ===
section
open Set Function
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {S T X Z : Type*}
theorem timeIncidence_image (R : Set (Z × X)) (γ : T → X) (f : S → T) (A : Set S) :
    timeIncidence R γ (f '' A) = timeIncidence R (γ ∘ f) A := by
  ext z
  constructor
  · rintro ⟨t, ⟨s, hs, rfl⟩, hr⟩
    exact ⟨s, hs, hr⟩
  · rintro ⟨s, hs, hr⟩
    exact ⟨f s, ⟨s, hs, rfl⟩, hr⟩
theorem timeToll_image (γ : T → X) (f : S → T) (hf : Injective f)
    (A : Set S) (m : X → ℝ≥0∞) :
    timeToll γ (f '' A) m = timeToll (γ ∘ f) A m := by
  exact ((Equiv.Set.image f A hf).tsum_eq (fun t => m (γ t))).symm
theorem image_preimage_inter_eq (f : S → T) (A : Set T) (I : Set S) :
    f '' (f ⁻¹' A ∩ I) = A ∩ f '' I := by
  ext t
  constructor
  · rintro ⟨s, ⟨hs, hi⟩, rfl⟩
    exact ⟨hs, s, hi, rfl⟩
  · rintro ⟨ht, s, hi, rfl⟩
    exact ⟨s, ⟨ht, hi⟩, rfl⟩
theorem timeIncidence_restrict (R : Set (Z × X)) (γ : T → X)
    (f : S → T) (A : Set T) (I : Set S) :
    timeIncidence R γ (A ∩ f '' I) = timeIncidence R (γ ∘ f) (f ⁻¹' A ∩ I) := by
  rw [← image_preimage_inter_eq, timeIncidence_image]
theorem timeToll_restrict (γ : T → X) (f : S → T) (hf : Injective f)
    (A : Set T) (I : Set S) (m : X → ℝ≥0∞) :
    timeToll γ (A ∩ f '' I) m = timeToll (γ ∘ f) (f ⁻¹' A ∩ I) m := by
  rw [← image_preimage_inter_eq, timeToll_image γ f hf]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableTagAssembly ===
section
open Set Function
open scoped Classical
noncomputable section
namespace CircleDomainRigidity
public def assembleTags {ι : Type*} [Encodable ι] (θ : ι → ℕ → TagSlot) (k : ℕ) : TagSlot :=
  match Encodable.decode (α := ι × ℕ) k with
  | none => inactiveTag
  | some p => θ p.1 p.2
theorem assembleTags_at {ι : Type*} [Encodable ι] (θ : ι → ℕ → TagSlot) (i : ι) (k : ℕ) :
    assembleTags θ (Encodable.encode (i, k)) = θ i k := by
  simp only [assembleTags, Encodable.encodek]
theorem assembleTags_value {ι : Type*} [Encodable ι] (θ : ι → ℕ → TagSlot) (k : ℕ) :
    assembleTags θ k = inactiveTag ∨ ∃ i j, assembleTags θ k = θ i j := by
  unfold assembleTags
  cases Encodable.decode (α := ι × ℕ) k with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
variable {X : Type*} [MetricSpace X]
theorem tagRules_assemble {ι : Type*} [Encodable ι]
    (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) (θ : ι → ℕ → TagSlot)
    (hθ : ∀ i, TagRules H N (γ, θ i)) : TagRules H N (γ, assembleTags θ) := by
  intro k
  rcases assembleTags_value θ k with hk | ⟨i, j, hk⟩
  · change (γ, assembleTags θ k) ∈ validTagShape ∧
      (γ, assembleTags θ k) ∈ tagContainment H ∧ assembleTags θ k ∉ tagTupleExcluded N
    rw [hk]
    exact inactiveTag_rules H N γ
  · change (γ, assembleTags θ k) ∈ validTagShape ∧
      (γ, assembleTags θ k) ∈ tagContainment H ∧ assembleTags θ k ∉ tagTupleExcluded N
    rw [hk]
    exact hθ i j
theorem residualTimes_assemble_iff {ι : Type*} [Encodable ι]
    (B : Set X) (γ : C(PathTime, X)) (θ : ι → ℕ → TagSlot) (t : PathTime) :
    t ∈ residualTimes B (γ, assembleTags θ) ↔
      γ t ∈ B ∧ ∀ i j, t ≤ tagLeft (θ i j) ∨ tagRight (θ i j) ≤ t := by
  constructor
  · rintro ⟨ht, htags⟩
    refine ⟨ht, fun i j => ?_⟩
    simpa only [assembleTags_at] using htags (Encodable.encode (i, j))
  · rintro ⟨ht, htags⟩
    refine ⟨ht, fun k => ?_⟩
    rcases assembleTags_value θ k with hk | ⟨i, j, hk⟩
    · change t ≤ tagLeft (assembleTags θ k) ∨ tagRight (assembleTags θ k) ≤ t
      rw [hk]
      exact Or.inl le_top
    · change t ≤ tagLeft (assembleTags θ k) ∨ tagRight (assembleTags θ k) ≤ t
      rw [hk]
      exact htags i j
theorem residualTimes_assemble_on_piece {ι : Type*} [Encodable ι]
    (B : Set X) (γ : C(PathTime, X)) (θ : ι → ℕ → TagSlot)
    (J : ι → Set PathTime) (hJ : Pairwise (Disjoint on J))
    (hθ : ∀ i k, Ioo (tagLeft (θ i k)) (tagRight (θ i k)) ⊆ J i)
    (i : ι) {t : PathTime} (ht : t ∈ J i) :
    t ∈ residualTimes B (γ, assembleTags θ) ↔ t ∈ residualTimes B (γ, θ i) := by
  rw [residualTimes_assemble_iff]
  constructor
  · rintro ⟨hdust, htags⟩
    exact ⟨hdust, htags i⟩
  · rintro ⟨hdust, htags⟩
    refine ⟨hdust, fun j k => ?_⟩
    by_cases hij : j = i
    · subst j
      exact htags k
    · have hn : t ∉ Ioo (tagLeft (θ j k)) (tagRight (θ j k)) :=
        fun h => disjoint_left.mp (hJ hij) (hθ j k h) ht
      exact (not_and_or.mp hn).imp le_of_not_gt le_of_not_gt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.EmbeddedPathTags ===
section
open Set Function
open scoped Classical
noncomputable section
namespace CircleDomainRigidity
public def embeddedTag (a b : PathTime) : TagSlot → TagSlot
  | Sum.inl u => Sum.inl u
  | Sum.inr q => Sum.inr ⟨q.1, q.2.1, q.2.2.1,
      affinePathTime a b q.2.2.2.1, affinePathTime a b q.2.2.2.2⟩
theorem embeddedTag_interval {a b : PathTime} (hab : a < b) (τ : TagSlot) :
    Ioo (tagLeft (embeddedTag a b τ)) (tagRight (embeddedTag a b τ)) =
      affinePathTime a b '' Ioo (tagLeft τ) (tagRight τ) := by
  cases τ with
  | inl u => simp [embeddedTag, tagLeft, tagRight]
  | inr q => exact ((affinePathTime a b).continuous.image_Ioo_of_strictMono
      (affinePathTime_strictMono hab)).symm
theorem embeddedTag_interval_subset {a b : PathTime} (hab : a < b) (τ : TagSlot) :
    Ioo (tagLeft (embeddedTag a b τ)) (tagRight (embeddedTag a b τ)) ⊆ Ioo a b := by
  rw [embeddedTag_interval hab]
  rintro t ⟨s, hs, rfl⟩
  have hleft : (⊥ : PathTime) < s := lt_of_le_of_lt bot_le hs.1
  have hright : s < (⊤ : PathTime) := lt_of_lt_of_le hs.2 le_top
  change a < affinePathTime a b s ∧ affinePathTime a b s < b
  simpa only [affinePathTime_zero, affinePathTime_one] using
    And.intro (affinePathTime_strictMono hab hleft) (affinePathTime_strictMono hab hright)
theorem embeddedTag_tuple_excluded_iff
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (a b : PathTime) (τ : TagSlot) :
    embeddedTag a b τ ∈ tagTupleExcluded N ↔ τ ∈ tagTupleExcluded N := by
  cases τ with
  | inl u => rfl
  | inr q =>
    exact (active_mem_tagTupleExcluded_iff N
      ⟨q.1, q.2.1, q.2.2.1, affinePathTime a b q.2.2.2.1,
        affinePathTime a b q.2.2.2.2⟩).trans (active_mem_tagTupleExcluded_iff N q).symm
variable {X : Type*} [MetricSpace X]
omit [MetricSpace X] in
theorem embeddedTag_level_iff (H : ℕ → Set (UnitAddCircle × X))
    (a b : PathTime) (τ : TagSlot) (x : X) :
    (embeddedTag a b τ, x) ∈ tagLevelGraph H ↔ (τ, x) ∈ tagLevelGraph H := by
  cases τ <;> rfl
theorem embeddedTag_rules (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    {a b : PathTime} (hab : a < b) (γ η : C(PathTime, X))
    (he : ∀ t ∈ Ioo (⊥ : PathTime) ⊤, η (affinePathTime a b t) = γ t)
    (τ : TagSlot) (hshape : (γ, τ) ∈ validTagShape)
    (hcontain : (γ, τ) ∈ tagContainment H) (hN : τ ∉ tagTupleExcluded N) :
    (η, embeddedTag a b τ) ∈ validTagShape ∧
      (η, embeddedTag a b τ) ∈ tagContainment H ∧
      embeddedTag a b τ ∉ tagTupleExcluded N := by
  refine ⟨?_, ?_, fun hn => hN ((embeddedTag_tuple_excluded_iff N a b τ).mp hn)⟩
  · rcases hshape with hinactive | hnonconstant
    · obtain ⟨u, rfl⟩ := hinactive
      exact Or.inl ⟨u, rfl⟩
    · obtain ⟨s, t, hsl, hsr, htl, htr, hne⟩ := hnonconstant
      have hs : s ∈ Ioo (⊥ : PathTime) ⊤ :=
        ⟨lt_of_le_of_lt bot_le hsl, lt_of_lt_of_le hsr le_top⟩
      have ht : t ∈ Ioo (⊥ : PathTime) ⊤ :=
        ⟨lt_of_le_of_lt bot_le htl, lt_of_lt_of_le htr le_top⟩
      have hsi : affinePathTime a b s ∈
          Ioo (tagLeft (embeddedTag a b τ)) (tagRight (embeddedTag a b τ)) := by
        rw [embeddedTag_interval hab]
        exact ⟨s, ⟨hsl, hsr⟩, rfl⟩
      have hti : affinePathTime a b t ∈
          Ioo (tagLeft (embeddedTag a b τ)) (tagRight (embeddedTag a b τ)) := by
        rw [embeddedTag_interval hab]
        exact ⟨t, ⟨htl, htr⟩, rfl⟩
      exact Or.inr ⟨_, _, hsi.1, hsi.2, hti.1, hti.2, by rwa [he s hs, he t ht]⟩
  · intro t hl hr
    have ht : t ∈ Ioo (tagLeft (embeddedTag a b τ)) (tagRight (embeddedTag a b τ)) := ⟨hl, hr⟩
    rw [embeddedTag_interval hab] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have hsi : s ∈ Ioo (⊥ : PathTime) ⊤ :=
      ⟨lt_of_le_of_lt bot_le hs.1, lt_of_lt_of_le hs.2 le_top⟩
    rw [he s hsi]
    exact (embeddedTag_level_iff H a b τ _).mpr (hcontain s hs.1 hs.2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ConcatenatedTags ===
section
open Set Function
open scoped Classical
noncomputable section
namespace CircleDomainRigidity
variable {ι X : Type*} [Encodable ι] [MetricSpace X]
public def concatenatedTaggedPath (γ : C(PathTime, X)) (a b : ι → PathTime)
    (Γ : ι → TaggedPath X) : TaggedPath X :=
  (γ, assembleTags (fun i k => embeddedTag (a i) (b i) ((Γ i).2 k)))
theorem tagRules_concatenated (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (Γ : ι → TaggedPath X)
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t)
    (hΓ : ∀ i, TagRules H N (Γ i)) :
    TagRules H N (concatenatedTaggedPath γ a b Γ) := by
  apply tagRules_assemble
  intro i k
  exact embeddedTag_rules H N (hab i) (Γ i).1 γ (hmatch i) ((Γ i).2 k)
    (hΓ i k).1 (hΓ i k).2.1 (hΓ i k).2.2
theorem residualTimes_embedded_piece (B : Set X)
    (γ : C(PathTime, X)) {a b : PathTime} (hab : a < b) (Γ : TaggedPath X)
    (hmatch : ∀ t ∈ Ioo (⊥ : PathTime) ⊤, γ (affinePathTime a b t) = Γ.1 t)
    {t : PathTime} (ht : t ∈ Ioo a b) :
    t ∈ residualTimes B (γ, fun k => embeddedTag a b (Γ.2 k)) ↔
      rescalePathTime a b t ∈ residualTimes B Γ := by
  have hti := rescalePathTime_mem_Ioo hab ht
  have he := affine_rescalePathTime hab ⟨ht.1.le, ht.2.le⟩
  have hv : γ t = Γ.1 (rescalePathTime a b t) := by simpa only [he] using hmatch _ hti
  constructor
  · rintro ⟨hdust, htags⟩
    refine ⟨hv ▸ hdust, fun k => ?_⟩
    by_contra h
    push Not at h
    have himage : t ∈ Ioo (tagLeft (embeddedTag a b (Γ.2 k)))
        (tagRight (embeddedTag a b (Γ.2 k))) := by
      rw [embeddedTag_interval hab]
      exact ⟨rescalePathTime a b t, h, he⟩
    exact (htags k).elim (not_le_of_gt himage.1) (not_le_of_gt himage.2)
  · rintro ⟨hdust, htags⟩
    refine ⟨hv.symm ▸ hdust, fun k => ?_⟩
    by_contra h
    push Not at h
    have himage : t ∈ affinePathTime a b '' Ioo (tagLeft (Γ.2 k)) (tagRight (Γ.2 k)) := by
      rwa [← embeddedTag_interval hab]
    obtain ⟨s, hs, hsval⟩ := himage
    have hst : s = rescalePathTime a b t := (affinePathTime_strictMono hab).injective
      (hsval.trans he.symm)
    subst s
    exact (htags k).elim (not_le_of_gt hs.1) (not_le_of_gt hs.2)
theorem residualTimes_concatenated_piece (B : Set X)
    (γ : C(PathTime, X)) (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ioo (a i) (b i))))
    (Γ : ι → TaggedPath X)
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t)
    (i : ι) {t : PathTime} (ht : t ∈ Ioo (a i) (b i)) :
    t ∈ residualTimes B (concatenatedTaggedPath γ a b Γ) ↔
      rescalePathTime (a i) (b i) t ∈ residualTimes B (Γ i) := by
  exact (residualTimes_assemble_on_piece B γ _ (fun i => Ioo (a i) (b i)) hdis
    (fun i k => embeddedTag_interval_subset (hab i) ((Γ i).2 k)) i ht).trans
      (residualTimes_embedded_piece B γ (hab i) (Γ i) (hmatch i) ht)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ConcatenatedResidualPieces ===
section
open Set Function
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem timeIncidence_congr_path {T X Z : Type*} (R : Set (Z × X))
    {γ η : T → X} {A : Set T} (h : EqOn γ η A) :
    timeIncidence R γ A = timeIncidence R η A := by
  ext z
  constructor
  · rintro ⟨t, ht, hr⟩
    exact ⟨t, ht, (h ht) ▸ hr⟩
  · rintro ⟨t, ht, hr⟩
    exact ⟨t, ht, (h ht).symm ▸ hr⟩
theorem timeToll_congr_path {T X : Type*} (m : X → ℝ≥0∞)
    {γ η : T → X} {A : Set T} (h : EqOn γ η A) :
    timeToll γ A m = timeToll η A m := by
  exact tsum_congr fun t => congrArg m (h t.property)
variable {ι X : Type*} [Encodable ι] [MetricSpace X]
theorem concatenated_piece_times (B : Set X)
    (γ : C(PathTime, X)) (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ioo (a i) (b i))))
    (Γ : ι → TaggedPath X)
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t)
    (i : ι) (c d : PathTime) :
    residualTimes B (concatenatedTaggedPath γ a b Γ) ∩ (Ioo (a i) (b i) ∩ Ioo c d) =
      affinePathTime (a i) (b i) '' (residualTimes B (Γ i) ∩
        Ioo (rescalePathTime (a i) (b i) c) (rescalePathTime (a i) (b i) d)) := by
  ext t
  constructor
  · rintro ⟨hr, hj, ht⟩
    have himage : t ∈ affinePathTime (a i) (b i) ''
        Ioo (rescalePathTime (a i) (b i) c) (rescalePathTime (a i) (b i) d) := by
      rw [affine_image_rescaled_Ioo (hab i)]
      exact ⟨hj, ht⟩
    obtain ⟨s, hs, he⟩ := himage
    refine ⟨s, ⟨?_, hs⟩, he⟩
    have hold := (residualTimes_concatenated_piece B γ a b hab hdis Γ hmatch i hj).mp hr
    rwa [← he, rescale_affinePathTime (hab i)] at hold
  · rintro ⟨s, ⟨hr, hs⟩, rfl⟩
    have hpiece : affinePathTime (a i) (b i) s ∈ Ioo (a i) (b i) ∩ Ioo c d := by
      rw [← affine_image_rescaled_Ioo (hab i)]
      exact ⟨s, hs, rfl⟩
    refine ⟨?_, hpiece⟩
    apply (residualTimes_concatenated_piece B γ a b hab hdis Γ hmatch i hpiece.1).mpr
    rwa [rescale_affinePathTime (hab i)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AffineBoundaryTolls ===
section
open Set Function
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem preterminalToll_eq_timeToll (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    preterminalToll γ m = timeToll γ (Iio (⊤ : PathTime)) m := by
  rw [timeToll_eq_indicator]
  unfold preterminalToll
  apply tsum_congr
  intro t
  by_cases ht : t = ⊤ <;> simp [ht, lt_top_iff_ne_top]
theorem boundaryToll_eq_timeToll (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    boundaryToll γ m = timeToll γ univ m := by
  rw [timeToll_eq_indicator]
  simp only [mem_univ, ite_true]
  rfl
theorem affine_image_preterminal {a b : PathTime} (hab : a < b) :
    affinePathTime a b '' Iio (⊤ : PathTime) = Ico a b := by
  have he : Iio (⊤ : PathTime) = Ico ⊥ ⊤ := by
    ext t
    simp only [mem_Iio, mem_Ico, bot_le, true_and]
  rw [he, (affinePathTime a b).continuous.image_Ico_of_strictMono
    (affinePathTime_strictMono hab), affinePathTime_zero, affinePathTime_one]
theorem preterminalToll_affine (γ : C(PathTime, X)) (m : X → ℝ≥0∞)
    {a b : PathTime} (hab : a < b) :
    preterminalToll (affineRestrictedPath a b γ) m = timeToll γ (Ico a b) m := by
  rw [preterminalToll_eq_timeToll, ← affine_image_preterminal hab,
    timeToll_image γ _ (affinePathTime_strictMono hab).injective]
  rfl
theorem boundaryToll_affine (γ : C(PathTime, X)) (m : X → ℝ≥0∞)
    {a b : PathTime} (hab : a < b) :
    boundaryToll (affineRestrictedPath a b γ) m = timeToll γ (Icc a b) m := by
  rw [boundaryToll_eq_timeToll, ← range_affinePathTime hab, ← image_univ,
    timeToll_image γ _ (affinePathTime_strictMono hab).injective]
  rfl
theorem interiorToll_affine (γ : C(PathTime, X)) (m : X → ℝ≥0∞)
    {a b : PathTime} (hab : a < b) :
    timeToll (affineRestrictedPath a b γ) (Ioo (⊥ : PathTime) ⊤) m =
      timeToll γ (Ioo a b) m := by
  have he := (affinePathTime a b).continuous.image_Ioo_of_strictMono
    (affinePathTime_strictMono hab) (a := ⊥) (b := ⊤)
  rw [affinePathTime_zero, affinePathTime_one] at he
  rw [← he, timeToll_image γ _ (affinePathTime_strictMono hab).injective]
  rfl
theorem sum_restricted_preterminalToll_le {ι : Type*} (γ : C(PathTime, X))
    (m : X → ℝ≥0∞) (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ico (a i) (b i)))) :
    (∑' i, preterminalToll (affineRestrictedPath (a i) (b i) γ) m) ≤ preterminalToll γ m := by
  simp_rw [preterminalToll_affine γ m (hab _)]
  rw [← timeToll_iUnion γ m _ hdis, preterminalToll_eq_timeToll]
  apply timeToll_mono
  intro t ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  exact lt_of_lt_of_le hi.2 le_top
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableConcatenationTolls ===
section
open Set Function
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
omit [MetricSpace X] in
theorem timeToll_eq_of_zero_difference {T : Type*} (γ : T → X) (m : X → ℝ≥0∞)
    {A B : Set T} (hBA : B ⊆ A) (hz : ∀ t ∈ A \ B, m (γ t) = 0) :
    timeToll γ A m = timeToll γ B m := by
  rw [timeToll_eq_indicator, timeToll_eq_indicator]
  apply tsum_congr
  intro t
  by_cases ht : t ∈ B
  · simp only [ht, hBA ht, ite_true]
  · by_cases ha : t ∈ A
    · simp only [ha, ht, ite_true, ite_false, hz t ⟨ha, ht⟩]
    · simp only [ha, ht, ite_false]
theorem timeToll_eq_interior_of_zero_endpoints (γ : C(PathTime, X))
    (m : X → ℝ≥0∞) (hzero : m (γ ⊥) = 0) (hone : m (γ ⊤) = 0) :
    boundaryToll γ m = timeToll γ (Ioo (⊥ : PathTime) ⊤) m := by
  rw [boundaryToll_eq_timeToll]
  apply timeToll_eq_of_zero_difference γ m (subset_univ _)
  intro t ht
  have he : t = ⊥ ∨ t = ⊤ := by
    by_contra h
    push Not at h
    exact ht.2 ⟨bot_lt_iff_ne_bot.mpr h.1, lt_top_iff_ne_top.mpr h.2⟩
  rcases he with rfl | rfl
  · exact hzero
  · exact hone
theorem collarConcatenation_cell_toll (p : X) (γ : ℕ → C(PathTime, X)) hjoin htail
    (m : X → ℝ≥0∞) (n : ℕ) :
    timeToll (collarConcatenation p γ hjoin htail)
        (Ioo (collarTime (n + 1)) (collarTime n)) m =
      timeToll (γ n) (Ioo (⊥ : PathTime) ⊤) m := by
  have he := interiorToll_affine (collarConcatenation p γ hjoin htail) m
    (collarTime_strictAnti (Nat.lt_succ_self n))
  rw [← he]
  apply timeToll_congr_path
  intro t _
  exact collarConcatenation_affine p γ hjoin htail n t
theorem collarConcatenation_interior_toll (p : X) (γ : ℕ → C(PathTime, X)) hjoin htail
    (m : X → ℝ≥0∞) (hzero : ∀ n, m (γ n ⊥) = 0) (hone : ∀ n, m (γ n ⊤) = 0) :
    timeToll (collarConcatenation p γ hjoin htail) (Ioo (⊥ : PathTime) ⊤) m =
      ∑' n, boundaryToll (γ n) m := by
  let η := collarConcatenation p γ hjoin htail
  have hsub : (⋃ n, Ioo (collarTime (n + 1)) (collarTime n)) ⊆ Ioo (⊥ : PathTime) ⊤ := by
    intro t ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact ⟨(collarTime_pos (n + 1)).trans hn.1, hn.2.trans_le le_top⟩
  have hz : ∀ t ∈ Ioo (⊥ : PathTime) ⊤ \ (⋃ n, Ioo (collarTime (n + 1)) (collarTime n)),
      m (η t) = 0 := by
    intro t ht
    obtain ⟨n, hl, hr⟩ := exists_collarTime_cell ht.1.1
    have he : t = collarTime n := by
      by_contra hne
      exact ht.2 (mem_iUnion.mpr ⟨n, hl, hr.lt_of_ne hne⟩)
    have hf := collarConcatenation_affine p γ hjoin htail n ⊤
    rw [affinePathTime_one] at hf
    change m (collarConcatenation p γ hjoin htail t) = 0
    rw [he, hf]
    exact hone n
  rw [timeToll_eq_of_zero_difference η m hsub hz,
    timeToll_iUnion η m _ collarCell_disjoint_interiors]
  apply tsum_congr
  intro n
  exact (collarConcatenation_cell_toll p γ hjoin htail m n).trans
    (timeToll_eq_interior_of_zero_endpoints (γ n) m (hzero n) (hone n)).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ConcatenatedIncidenceBounds ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {ι X Z : Type*} [Encodable ι] [MetricSpace X] [MeasurableSpace Z]
theorem concatenated_piece_incidence_bound (B : Set X) (R : Set (Z × X)) (P : Set X)
    (ν : Measure Z) (m : X → ℝ≥0∞)
    (γ : C(PathTime, X)) (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ioo (a i) (b i))))
    (Γ : ι → TaggedPath X)
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t)
    (i : ι) (c d : PathTime)
    (hbound : ResidualIncidenceBound B
      (Ioo (rescalePathTime (a i) (b i) c) (rescalePathTime (a i) (b i) d)) R P ν m (Γ i)) :
    ν (timeIncidence {q | q ∈ R ∧ q.2 ∉ P} γ
      (residualTimes B (concatenatedTaggedPath γ a b Γ) ∩ (Ioo (a i) (b i) ∩ Ioo c d))) ≤
      timeToll γ (residualTimes B (concatenatedTaggedPath γ a b Γ) ∩
        (Ioo (a i) (b i) ∩ Ioo c d)) (deletedWeight P m) := by
  rw [concatenated_piece_times B γ a b hab hdis Γ hmatch i c d,
    timeIncidence_image, timeToll_image γ _ (affinePathTime_strictMono (hab i)).injective]
  have he : EqOn (γ ∘ affinePathTime (a i) (b i)) (Γ i).1
      (residualTimes B (Γ i) ∩
        Ioo (rescalePathTime (a i) (b i) c) (rescalePathTime (a i) (b i) d)) := by
    intro t ht
    exact hmatch i t ⟨lt_of_le_of_lt bot_le ht.2.1, lt_of_lt_of_le ht.2.2 le_top⟩
  rw [timeIncidence_congr_path _ he, timeToll_congr_path _ he]
  simpa only [ResidualIncidenceBound, residualIncidence_eq_timeIncidence,
    residualToll_eq_timeToll] using hbound
theorem residualIncidenceBound_concatenated_open (B : Set X) (R : Set (Z × X)) (P : Set X)
    (ν : Measure Z) (m : X → ℝ≥0∞)
    (γ : C(PathTime, X)) (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ioo (a i) (b i))))
    (hcount : (⋃ i, Ioo (a i) (b i))ᶜ.Countable)
    (Γ : ι → TaggedPath X)
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x)
    (hΓ : ∀ i c d, ResidualIncidenceBound B (Ioo c d) R P ν m (Γ i))
    (c d : PathTime) :
    ResidualIncidenceBound B (Ioo c d) R P ν m (concatenatedTaggedPath γ a b Γ) := by
  let S := residualTimes B (concatenatedTaggedPath γ a b Γ) ∩ Ioo c d
  let J := fun i => Ioo (a i) (b i)
  let A₀ := S \ ⋃ i, J i
  let C := fun i => S ∩ J i
  have hcover : S = A₀ ∪ ⋃ i, C i := by
    ext t
    simp only [A₀, C, mem_union, mem_sdiff, mem_iUnion, mem_inter_iff]
    tauto
  have hC : Pairwise (Disjoint on C) := by
    intro i j hij
    exact (hdis hij).mono inter_subset_right inter_subset_right
  have hd₀ : Disjoint A₀ (⋃ i, C i) := by
    apply disjoint_left.mpr
    rintro t ht hc
    obtain ⟨i, hi⟩ := mem_iUnion.mp hc
    exact ht.2 (mem_iUnion.mpr ⟨i, hi.2⟩)
  have hc₀ : (γ '' A₀).Countable := (hcount.mono (fun _ ht => ht.2)).image γ
  unfold ResidualIncidenceBound
  rw [residualIncidence_eq_timeIncidence, residualToll_eq_timeToll]
  apply timeIncidence_bound_with_countable_remainder R P γ S A₀ C ν m hpoint hcover hC hd₀ hc₀
  intro i
  have he : C i = residualTimes B (concatenatedTaggedPath γ a b Γ) ∩ (J i ∩ Ioo c d) := by
    ext t
    simp only [C, S, mem_inter_iff]
    tauto
  rw [he]
  exact concatenated_piece_incidence_bound B R P ν m γ a b hab hdis Γ hmatch i c d (hΓ i _ _)
theorem residualConstraintFamily_concatenated (B : Set X) (R : ℕ → Set (Z × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Z) (m : ℕ → X → ℝ≥0∞)
    (γ : C(PathTime, X)) (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ioo (a i) (b i))))
    (hcount : (⋃ i, Ioo (a i) (b i))ᶜ.Countable)
    (Γ : ι → TaggedPath X)
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t)
    (hpoint : ∀ k x, ν k {z | (z, x) ∈ R k} ≤ m k x)
    (hΓ : ∀ i, ResidualConstraintFamily B R P ν m (Γ i)) :
    ResidualConstraintFamily B R P ν m (concatenatedTaggedPath γ a b Γ) := by
  intro k n c d
  apply residualIncidenceBound_closed_of_open B (R k) (P k n) (ν k) (m k)
    (concatenatedTaggedPath γ a b Γ) (hpoint k) _ c.toTime d.toTime
  intro s t
  exact residualIncidenceBound_concatenated_open B (R k) (P k n) (ν k) (m k)
    γ a b hab hdis hcount Γ hmatch (hpoint k)
      (fun i => residualConstraintFamily_open B R P ν m (Γ i) (hΓ i) k n) s t
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ConcatenatedResidualNull ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {ι X : Type*} [Encodable ι] [MetricSpace X]
theorem residualImage_concatenated_subset (B : Set X)
    (γ : C(PathTime, X)) (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ioo (a i) (b i))))
    (Γ : ι → TaggedPath X)
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t) :
    residualImage B (concatenatedTaggedPath γ a b Γ) ⊆
      γ '' (⋃ i, Ioo (a i) (b i))ᶜ ∪ ⋃ i, residualImage B (Γ i) := by
  rintro x ⟨t, ht, rfl⟩
  by_cases hpiece : t ∈ ⋃ i, Ioo (a i) (b i)
  · right
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpiece
    apply mem_iUnion.mpr
    refine ⟨i, rescalePathTime (a i) (b i) t, ?_, ?_⟩
    · exact (residualTimes_concatenated_piece B γ a b hab hdis Γ hmatch i hi).mp ht
    · have he := hmatch i _ (rescalePathTime_mem_Ioo (hab i) hi)
      rw [affine_rescalePathTime (hab i) ⟨hi.1.le, hi.2.le⟩] at he
      exact he.symm
  · exact Or.inl ⟨t, hpiece, rfl⟩
theorem residualImage_concatenated_null [MeasurableSpace X] [MeasurableSingletonClass X]
    (B : Set X) (ν : Measure X) [NullSingletonClass ν]
    (γ : C(PathTime, X)) (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ioo (a i) (b i))))
    (hcount : (⋃ i, Ioo (a i) (b i))ᶜ.Countable)
    (Γ : ι → TaggedPath X)
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t)
    (hnull : ∀ i, ν (residualImage B (Γ i)) = 0) :
    ν (residualImage B (concatenatedTaggedPath γ a b Γ)) = 0 :=
  measure_mono_null (residualImage_concatenated_subset B γ a b hab hdis Γ hmatch)
    (measure_union_null ((hcount.image γ).measure_zero ν) (measure_iUnion_null hnull))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AllowedCountableConcatenation ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {ι X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace C(PathTime, X)]
theorem allowedTaggedPath_concatenated [Encodable ι]
    (d : PathCodeData X Y) (ν : Measure X) [NullSingletonClass ν]
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) (hfinite : physicalDomainLength d.domainEquiv d.basePoint γ < ∞)
    (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ioo (a i) (b i))))
    (hcount : (⋃ i, Ioo (a i) (b i))ᶜ.Countable)
    (Γ : ι → TaggedPath X) (hΓ : ∀ i, AllowedTaggedPath d ν N (Γ i))
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    AllowedTaggedPath d ν N (concatenatedTaggedPath γ a b Γ) := by
  refine ⟨hfinite, tagRules_concatenated d.levels N γ a b hab Γ hmatch
    (fun i => (hΓ i).2.1), ?_, ?_, ?_⟩
  · apply residualConstraintFamily_concatenated d.dust (fun _ => pathHitSet)
      d.priorDeletions d.priorLaws (fun i => priorHitMass (d.priorLaws i))
      γ a b hab hdis hcount Γ hmatch _ (fun i => (hΓ i).2.2.1)
    intro i x
    exact le_rfl
  · exact residualConstraintFamily_concatenated d.dust d.levels (fun _ => d.flagDeletions)
      (fun _ => volume) d.levelWeights γ a b hab hdis hcount Γ hmatch hpoint
        (fun i => (hΓ i).2.2.2.1)
  · exact residualImage_concatenated_null d.dust ν γ a b hab hdis hcount Γ hmatch
      (fun i => (hΓ i).2.2.2.2)
theorem exists_allowed_countable_concatenation [Countable ι]
    (d : PathCodeData X Y) (ν : Measure X) [NullSingletonClass ν]
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) (hfinite : physicalDomainLength d.domainEquiv d.basePoint γ < ∞)
    (a b : ι → PathTime) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (Disjoint on (fun i => Ioo (a i) (b i))))
    (hcount : (⋃ i, Ioo (a i) (b i))ᶜ.Countable)
    (Γ : ι → TaggedPath X) (hΓ : ∀ i, AllowedTaggedPath d ν N (Γ i))
    (hmatch : ∀ i t, t ∈ Ioo (⊥ : PathTime) ⊤ →
      γ (affinePathTime (a i) (b i) t) = (Γ i).1 t)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ θ : ℕ → TagSlot, AllowedTaggedPath d ν N (γ, θ) := by
  let : Encodable ι := Encodable.ofCountable ι
  exact ⟨_, allowedTaggedPath_concatenated d ν N γ hfinite a b hab hdis hcount Γ hΓ hmatch hpoint⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AllowedCollarConcatenation ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace C(PathTime, X)]
public def collarTaggedPath (p : X) (Γ : ℕ → TaggedPath X)
    (hjoin : ∀ n, (Γ (n + 1)).1 ⊤ = (Γ n).1 ⊥)
    (htail : ∀ V ∈ 𝓝 p, ∃ N : ℕ, ∀ n ≥ N, ∀ s, (Γ n).1 s ∈ V) : TaggedPath X :=
  concatenatedTaggedPath (collarConcatenation p (fun n => (Γ n).1) hjoin htail)
    (fun n => collarTime (n + 1)) collarTime Γ
theorem allowedTaggedPath_collar (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (p : X) (Γ : ℕ → TaggedPath X)
    (hjoin : ∀ n, (Γ (n + 1)).1 ⊤ = (Γ n).1 ⊥)
    (htail : ∀ V ∈ 𝓝 p, ∃ k : ℕ, ∀ n ≥ k, ∀ s, (Γ n).1 s ∈ V)
    (hΓ : ∀ n, AllowedTaggedPath d ν N (Γ n))
    (hfinite : (∑' n, physicalDomainLength d.domainEquiv d.basePoint (Γ n).1) < ∞)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    AllowedTaggedPath d ν N (collarTaggedPath p Γ hjoin htail) := by
  let γ : ℕ → FinitePhysicalPath d.domainEquiv d.basePoint := fun n => ⟨(Γ n).1, (hΓ n).1⟩
  apply allowedTaggedPath_concatenated d ν N
    (collarConcatenation p (fun n => (Γ n).1) hjoin htail)
    ((physicalDomainLength_collarPieces_le d.domainEquiv hU d.basePoint γ _
      (collarConcatenation_affine p (fun n => (Γ n).1) hjoin htail)).trans_lt hfinite)
    (fun n => collarTime (n + 1)) collarTime
    (fun n => collarTime_strictAnti (Nat.lt_succ_self n))
    collarCell_disjoint_interiors collarCell_complement_countable Γ hΓ
  · intro n s _
    exact collarConcatenation_affine p (fun n => (Γ n).1) hjoin htail n s
  · exact hpoint
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CollarConcatenationCost ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_collar_of_summable_cost
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (p : X) (γ : ℕ → FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → ℕ → TagSlot)
    (hΓ : ∀ n, AllowedTaggedPath d ν N ((γ n).val, θ n))
    (hjoin : ∀ n, (γ (n + 1)).val ⊤ = (γ n).val ⊥)
    (htail : ∀ V ∈ 𝓝 p, ∃ k : ℕ, ∀ n ≥ k, ∀ s, (γ n).val s ∈ V)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (c : ℝ≥0∞) (hc : c ≠ 0) (hpos : ∀ y ∈ d.physicalDomain, c ≤ g y)
    (hzero : ∀ n, m ((γ n).val ⊥) = 0) (hone : ∀ n, m ((γ n).val ⊤) = 0)
    (hcost : (∑' n, ((∫⁻ y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint (γ n)) +
      boundaryToll (γ n).val m)) < ∞)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ (η : FinitePhysicalPath d.domainEquiv d.basePoint) (tags : ℕ → TagSlot),
      AllowedTaggedPath d ν N (η.val, tags) ∧ η.val ⊥ = p ∧ η.val ⊤ = (γ 0).val ⊤ ∧
      (∫⁻ y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint η) +
        timeToll η.val (Ioo (⊥ : PathTime) ⊤) m =
      ∑' n, ((∫⁻ y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint (γ n)) +
        boundaryToll (γ n).val m) := by
  have hphys : (∑' n, ∫⁻ y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint (γ n)) < ∞ :=
    (ENNReal.tsum_le_tsum (fun n => show
      (∫⁻ y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint (γ n)) ≤
        (∫⁻ y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint (γ n)) +
          boundaryToll (γ n).val m from le_self_add)).trans_lt hcost
  have hlen := sum_physicalLength_finite_of_cost d.domainEquiv hG d.basePoint γ g c hc hpos hphys
  let η := finitePhysicalCollarConcatenation d.domainEquiv hU d.basePoint p γ hjoin htail hlen
  let Γ : ℕ → TaggedPath X := fun n => ((γ n).val, θ n)
  refine ⟨η, (collarTaggedPath p Γ hjoin htail).2, ?_, ?_, ?_, ?_⟩
  · exact allowedTaggedPath_collar d hU ν N p Γ hjoin htail hΓ hlen hpoint
  · exact collarConcatenation_zero p (fun n => (γ n).val) hjoin htail
  · exact collarConcatenation_one p (fun n => (γ n).val) hjoin htail
  · have hmatch : ∀ n s, η.val (affinePathTime (collarTime (n + 1)) (collarTime n) s) =
        (γ n).val s := collarConcatenation_affine p (fun n => (γ n).val) hjoin htail
    rw [physicalCost_collarPieces d.domainEquiv hU d.basePoint η γ hmatch g hg]
    change (∑' n, ∫⁻ y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint (γ n)) +
      timeToll (collarConcatenation p (fun n => (γ n).val) hjoin htail) (Ioo ⊥ ⊤) m = _
    rw [collarConcatenation_interior_toll p (fun n => (γ n).val) hjoin htail m hzero hone,
      ENNReal.tsum_add]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.InterleavedCollarPieces ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
public def interleavePieces {α : Type*} (a b : ℕ → α) (n : ℕ) : α :=
  if n % 2 = 0 then a (n / 2) else b (n / 2)
@[simp] theorem interleavePieces_even {α : Type*} (a b : ℕ → α) (n : ℕ) :
    interleavePieces a b (2*n) = a n := by simp [interleavePieces]
@[simp] theorem interleavePieces_odd {α : Type*} (a b : ℕ → α) (n : ℕ) :
    interleavePieces a b (2*n+1) = b n := by simp [interleavePieces, Nat.add_div]
theorem interleavePieces_join {X : Type*}
    (a b : ℕ → PathTime → X)
    (hleft : ∀n, b n ⊥ = a (n+1) ⊤) (hright : ∀n, b n ⊤ = a n ⊥) :
    ∀n, interleavePieces a b (n+1) ⊤ = interleavePieces a b n ⊥ := by
  intro n
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hn : n = 2 * (n/2) := by omega
    rw [hn]
    simpa only [interleavePieces_odd, interleavePieces_even] using hright (n/2)
  · have hn : n = 2 * (n/2)+1 := by omega
    rw [hn]
    have he : 2*(n/2)+1+1 = 2*(n/2+1) := by omega
    rw [he]
    simpa only [interleavePieces_even, interleavePieces_odd] using (hleft (n/2)).symm
theorem interleavePieces_tail {X : Type*} [TopologicalSpace X]
    (a b : ℕ → PathTime → X) (p : X)
    (ha : ∀V ∈ 𝓝 p, ∃N : ℕ, ∀n ≥ N, ∀t, a n t ∈ V)
    (hb : ∀V ∈ 𝓝 p, ∃N : ℕ, ∀n ≥ N, ∀t, b n t ∈ V) :
    ∀V ∈ 𝓝 p, ∃N : ℕ, ∀n ≥ N, ∀t, interleavePieces a b n t ∈ V := by
  intro V hV
  obtain ⟨N, hN⟩ := ha V hV
  obtain ⟨M, hM⟩ := hb V hV
  refine ⟨2 * max N M, ?_⟩
  intro n hn t
  have hNn : N ≤ n/2 := by omega
  have hMn : M ≤ n/2 := by omega
  unfold interleavePieces
  split
  · exact hN _ hNn t
  · exact hM _ hMn t
theorem tsum_interleavePieces (a b : ℕ → ℝ≥0∞) :
    (∑' n, interleavePieces a b n) = (∑' n, a n) + ∑' n, b n := by
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  simp only [interleavePieces_even, interleavePieces_odd]
theorem tsum_cost_interleavePieces {α : Type*} (a b : ℕ → α) (c : α → ℝ≥0∞) :
    (∑' n, c (interleavePieces a b n)) = (∑'n, c (a n)) + ∑'n, c (b n) := by
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  simp only [interleavePieces_even, interleavePieces_odd]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.InterleavedCollarCost ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
public abbrev TaggedPhysicalPath (d : PathCodeData X Y) :=
  FinitePhysicalPath d.domainEquiv d.basePoint × (ℕ → TagSlot)
public def physicalTollCost (d : PathCodeData X Y) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) : ℝ≥0∞ :=
  (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint γ) + boundaryToll γ.val m
theorem exists_allowed_interleaved_collar
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (p : X) (a b : ℕ → TaggedPhysicalPath d)
    (ha : ∀n, AllowedTaggedPath d ν N ((a n).1.val, (a n).2))
    (hb : ∀n, AllowedTaggedPath d ν N ((b n).1.val, (b n).2))
    (hleft : ∀n, (b n).1.val ⊥ = (a (n+1)).1.val ⊤)
    (hright : ∀n, (b n).1.val ⊤ = (a n).1.val ⊥)
    (hatail : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, ∀s, (a n).1.val s ∈ V)
    (hbtail : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, ∀s, (b n).1.val s ∈ V)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (c : ℝ≥0∞) (hc : c ≠ 0) (hpos : ∀y ∈ d.physicalDomain, c ≤ g y)
    (ha0 : ∀n, m ((a n).1.val ⊥) = 0) (ha1 : ∀n, m ((a n).1.val ⊤) = 0)
    (hb0 : ∀n, m ((b n).1.val ⊥) = 0) (hb1 : ∀n, m ((b n).1.val ⊤) = 0)
    (A E : ℝ≥0∞) (hA : A < ∞) (hE : E < ∞)
    (hacost : (∑'n, physicalTollCost d g m (a n).1) ≤ A)
    (hbcost : (∑'n, physicalTollCost d g m (b n).1) ≤ E)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ (η : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (η.val, θ) ∧ η.val ⊥ = p ∧ η.val ⊤ = (a 0).1.val ⊤ ∧
      (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint η) +
        timeToll η.val (Ioo (⊥ : PathTime) ⊤) m ≤ A + E := by
  let Γ := interleavePieces a b
  have hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2) := by
    intro n
    dsimp [Γ, interleavePieces]
    split
    · exact ha _
    · exact hb _
  have hΓ0 : ∀n, m ((Γ n).1.val ⊥) = 0 := by
    intro n
    dsimp [Γ, interleavePieces]
    split
    · exact ha0 _
    · exact hb0 _
  have hΓ1 : ∀n, m ((Γ n).1.val ⊤) = 0 := by
    intro n
    dsimp [Γ, interleavePieces]
    split
    · exact ha1 _
    · exact hb1 _
  have hpath (n : ℕ) (s : PathTime) : (Γ n).1.val s =
      interleavePieces (fun n => ((a n).1.val : PathTime → X))
        (fun n => ((b n).1.val : PathTime → X)) n s := by
    dsimp [Γ, interleavePieces]
    split <;> rfl
  have hsum : (∑'n, physicalTollCost d g m (Γ n).1) ≤ A + E := by
    have he := tsum_cost_interleavePieces a b (fun γ => physicalTollCost d g m γ.1)
    exact he.le.trans (add_le_add hacost hbcost)
  have hjoin : ∀n, (Γ (n+1)).1.val ⊤ = (Γ n).1.val ⊥ := by
    intro n
    rw [hpath, hpath]
    exact interleavePieces_join (fun n => (a n).1.val) (fun n => (b n).1.val) hleft hright n
  have htail : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, ∀s, (Γ n).1.val s ∈ V := by
    intro V hV
    obtain ⟨k, hk⟩ := interleavePieces_tail
      (fun n => (a n).1.val) (fun n => (b n).1.val) p hatail hbtail V hV
    refine ⟨k, ?_⟩
    intro n hn s
    rw [hpath]
    exact hk n hn s
  obtain ⟨η, θ, hη, hη0, hη1, hcost⟩ := exists_allowed_collar_of_summable_cost d hU hG ν N
    p (fun n => (Γ n).1) (fun n => (Γ n).2) hΓ hjoin htail g hg m c hc hpos hΓ0 hΓ1
    (hsum.trans_lt (ENNReal.add_lt_top.mpr ⟨hA, hE⟩)) hpoint
  refine ⟨η, θ, hη, hη0, ?_, hcost.le.trans hsum⟩
  simpa [Γ, interleavePieces] using hη1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.AffinePhysicalOccupation ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {G : Set Y} {U : Set X}
theorem physicalOccupation_affine (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b) :
    dyadicPhysicalOccupation e y₀ (affineFinitePhysicalPath e hU y₀ γ hab) =
      ((physicalTimeLength e y₀ γ).restrict (Icc a b)).map (physicalValue e y₀ ∘ γ.val) := by
  have hf := (measurable_physicalValue e hU y₀).comp
    (affineRestrictedPath a b γ.val).continuous.measurable
  rw [← physicalTimeLength_map e hU y₀, physicalTimeLength_affine e hU y₀ γ hab]
  change (((physicalTimeLength e y₀ γ).restrict (Icc a b)).map (rescalePathTime a b)).map
    (physicalValue e y₀ ∘ affineRestrictedPath a b γ.val) = _
  rw [Measure.map_map hf (rescalePathTime a b).continuous.measurable]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change physicalValue e y₀ (γ.val (affinePathTime a b (rescalePathTime a b t))) =
    physicalValue e y₀ (γ.val t)
  rw [affine_rescalePathTime hab ht]
theorem physicalCost_affine (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) {a b : PathTime} (hab : a < b)
    (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ (affineFinitePhysicalPath e hU y₀ γ hab)) =
      ∫⁻ t in Icc a b, g (physicalValue e y₀ (γ.val t)) ∂physicalTimeLength e y₀ γ := by
  rw [physicalOccupation_affine e hU y₀ γ hab]
  exact lintegral_map hg ((measurable_physicalValue e hU y₀).comp γ.val.continuous.measurable)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RestrictedFragmentCosts ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(PathTime, X)] in
theorem timeToll_Icc_eq_Ioo (γ : C(PathTime, X)) (m : X → ℝ≥0∞)
    {a b : PathTime} (ha : m (γ a) = 0) (hb : m (γ b) = 0) :
    timeToll γ (Icc a b) m = timeToll γ (Ioo a b) m := by
  apply timeToll_eq_of_zero_difference γ m Ioo_subset_Icc_self
  intro t ht
  by_cases hta : t = a
  · simpa only [hta] using ha
  by_cases htb : t = b
  · simpa only [htb] using hb
  exact (ht.2 ⟨lt_of_le_of_ne ht.1.1 (Ne.symm hta), lt_of_le_of_ne ht.1.2 htb⟩).elim
theorem physicalTollCost_affine (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) {a b : PathTime} (hab : a < b)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (ha : m (γ.val a) = 0) (hb : m (γ.val b) = 0) :
    physicalTollCost d g m (affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ hab) =
      (∫⁻t in Ioo a b, g (physicalValue d.domainEquiv d.basePoint (γ.val t))
        ∂physicalTimeLength d.domainEquiv d.basePoint γ) + timeToll γ.val (Ioo a b) m := by
  unfold physicalTollCost
  rw [physicalCost_affine d.domainEquiv hU d.basePoint γ hab g hg]
  have hphys : (∫⁻t in Icc a b, g (physicalValue d.domainEquiv d.basePoint (γ.val t))
        ∂physicalTimeLength d.domainEquiv d.basePoint γ) =
      ∫⁻t in Ioo a b, g (physicalValue d.domainEquiv d.basePoint (γ.val t))
        ∂physicalTimeLength d.domainEquiv d.basePoint γ :=
    setLIntegral_congr (Ioo_ae_eq_Icc.symm)
  rw [hphys]
  change _ + boundaryToll (affineRestrictedPath a b γ.val) m = _
  rw [boundaryToll_affine γ.val m hab, timeToll_Icc_eq_Ioo γ.val m ha hb]
theorem sum_restricted_physicalTollCost_le {ι : Type*} [Countable ι]
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) (a b : ι → PathTime)
    (hab : ∀i, a i < b i) (hdis : Pairwise (Disjoint on fun i => Ioo (a i) (b i)))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (ha : ∀i, m (γ.val (a i)) = 0) (hb : ∀i, m (γ.val (b i)) = 0) :
    (∑'i, physicalTollCost d g m
      (affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ (hab i))) ≤
      physicalTollCost d g m γ := by
  simp_rw [physicalTollCost_affine d hU γ (hab _) g hg m (ha _) (hb _)]
  rw [ENNReal.tsum_add,
    ← lintegral_iUnion (fun _ => measurableSet_Ioo) hdis,
    ← timeToll_iUnion γ.val m _ hdis]
  unfold physicalTollCost
  rw [physicalOccupation_integral d.domainEquiv hU d.basePoint γ g hg,
    boundaryToll_eq_timeToll]
  apply add_le_add
  · simpa only [Measure.restrict_univ] using
      (lintegral_mono_set (μ := physicalTimeLength d.domainEquiv d.basePoint γ)
        (f := fun t => g (physicalValue d.domainEquiv d.basePoint (γ.val t))) (subset_univ _))
  · exact timeToll_mono γ.val m (subset_univ _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AffineResidualExposure ===
section
open Set Function
open scoped Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem affine_old_residual_subset (B : Set X) {a b : PathTime} (hab : a < b)
    (Γ : TaggedPath X) :
    affinePathTime a b ⁻¹' residualTimes B Γ ⊆
      residualTimes B (affineRestrictedTaggedPath a b Γ) := by
  intro t ht
  refine ⟨ht.1, fun k => ?_⟩
  by_cases hn : (affineRestrictedPath a b Γ.1, affineRawTag a b (Γ.2 k)) ∈ nonconstantTagSegment
  · change t ≤ tagLeft (affineRestrictedTag a b Γ.1 (Γ.2 k)) ∨
      tagRight (affineRestrictedTag a b Γ.1 (Γ.2 k)) ≤ t
    rw [affineRestrictedTag, if_pos hn]
    by_contra h
    push Not at h
    have htime : ⊥ < t ∧ t < ⊤ := ⟨lt_of_le_of_lt bot_le h.1, lt_of_lt_of_le h.2 le_top⟩
    have hold := (affineRawTag_interval hab (Γ.2 k) htime).mp h
    exact (ht.2 k).elim (not_le_of_gt hold.1) (not_le_of_gt hold.2)
  · left
    change t ≤ tagLeft (affineRestrictedTag a b Γ.1 (Γ.2 k))
    rw [affineRestrictedTag, if_neg hn]
    exact le_top
theorem affine_discarded_image_countable (a b : PathTime) (Γ : TaggedPath X)
    (k : ℕ)
    (hn : (affineRestrictedPath a b Γ.1, affineRawTag a b (Γ.2 k)) ∉ nonconstantTagSegment) :
    (affineRestrictedPath a b Γ.1 '' Ioo (tagLeft (affineRawTag a b (Γ.2 k)))
      (tagRight (affineRawTag a b (Γ.2 k)))).Countable := by
  apply Set.Subsingleton.countable
  rintro x ⟨s, hs, rfl⟩ y ⟨t, ht, rfl⟩
  by_contra hne
  exact hn ⟨s, t, hs.1, hs.2, ht.1, ht.2, hne⟩
theorem affine_exposed_image_countable (B : Set X) {a b : PathTime} (hab : a < b)
    (Γ : TaggedPath X) :
    (affineRestrictedPath a b Γ.1 ''
      ((residualTimes B (affineRestrictedTaggedPath a b Γ) ∩ Ioo ⊥ ⊤) \
        (affinePathTime a b ⁻¹' residualTimes B Γ))).Countable := by
  let A : ℕ → Set X := fun k =>
    if (affineRestrictedPath a b Γ.1, affineRawTag a b (Γ.2 k)) ∈ nonconstantTagSegment
    then ∅ else affineRestrictedPath a b Γ.1 ''
      Ioo (tagLeft (affineRawTag a b (Γ.2 k))) (tagRight (affineRawTag a b (Γ.2 k)))
  have hA : (⋃ k, A k).Countable := by
    apply Set.countable_iUnion
    intro k
    dsimp only [A]
    split_ifs with hk
    · exact countable_empty
    · exact affine_discarded_image_countable a b Γ k hk
  apply hA.mono
  rintro x ⟨t, ⟨⟨ht, htime⟩, hold⟩, rfl⟩
  have hdust : Γ.1 (affinePathTime a b t) ∈ B := ht.1
  have hcovered : ∃ k, affinePathTime a b t ∈ Ioo (tagLeft (Γ.2 k)) (tagRight (Γ.2 k)) := by
    by_contra h
    apply hold
    refine ⟨hdust, fun k => ?_⟩
    have hk : ¬ (tagLeft (Γ.2 k) < affinePathTime a b t ∧
        affinePathTime a b t < tagRight (Γ.2 k)) := fun hk => h ⟨k, hk⟩
    exact (not_and_or.mp hk).imp le_of_not_gt le_of_not_gt
  obtain ⟨k, hk⟩ := hcovered
  have hc := (affineRawTag_interval hab (Γ.2 k) htime).mpr hk
  have hn : (affineRestrictedPath a b Γ.1, affineRawTag a b (Γ.2 k)) ∉ nonconstantTagSegment := by
    intro hn
    have ht' := ht.2 k
    change t ≤ tagLeft (affineRestrictedTag a b Γ.1 (Γ.2 k)) ∨
      tagRight (affineRestrictedTag a b Γ.1 (Γ.2 k)) ≤ t at ht'
    rw [affineRestrictedTag, if_pos hn] at ht'
    exact ht'.elim (not_le_of_gt hc.1) (not_le_of_gt hc.2)
  apply mem_iUnion.mpr
  refine ⟨k, ?_⟩
  dsimp only [A]
  rw [if_neg hn]
  exact ⟨t, hc, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.AffineResidualNull ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem affine_exposed_full_image_countable (B : Set X) {a b : PathTime}
    (hab : a < b) (Γ : TaggedPath X) :
    (affineRestrictedPath a b Γ.1 ''
      (residualTimes B (affineRestrictedTaggedPath a b Γ) \
        (affinePathTime a b ⁻¹' residualTimes B Γ))).Countable := by
  have hc := (affine_exposed_image_countable B hab Γ).union
    (toFinite ({affineRestrictedPath a b Γ.1 ⊥, affineRestrictedPath a b Γ.1 ⊤} : Set X)).countable
  apply hc.mono
  rintro x ⟨t, ⟨ht, hold⟩, rfl⟩
  by_cases hzero : t = ⊥
  · right
    simp [hzero]
  by_cases hone : t = ⊤
  · right
    simp [hone]
  left
  exact ⟨t, ⟨⟨ht, bot_lt_iff_ne_bot.mpr hzero, lt_top_iff_ne_top.mpr hone⟩, hold⟩, rfl⟩
theorem residualImage_affine_null [MeasurableSpace X] [MeasurableSingletonClass X]
    (B : Set X) {a b : PathTime} (hab : a < b) (Γ : TaggedPath X)
    (ν : Measure X) [NullSingletonClass ν] (hnull : ν (residualImage B Γ) = 0) :
    ν (residualImage B (affineRestrictedTaggedPath a b Γ)) = 0 := by
  have hsub : residualImage B (affineRestrictedTaggedPath a b Γ) ⊆
      residualImage B Γ ∪ affineRestrictedPath a b Γ.1 ''
        (residualTimes B (affineRestrictedTaggedPath a b Γ) \
          (affinePathTime a b ⁻¹' residualTimes B Γ)) := by
    rintro x ⟨t, ht, rfl⟩
    by_cases hold : affinePathTime a b t ∈ residualTimes B Γ
    · exact Or.inl ⟨affinePathTime a b t, hold, rfl⟩
    · exact Or.inr ⟨t, ⟨ht, hold⟩, rfl⟩
  exact measure_mono_null hsub (measure_union_null hnull
    ((affine_exposed_full_image_countable B hab Γ).measure_zero ν))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.NarrowedResidualBounds ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {T X Z : Type*} [MeasurableSpace Z]
theorem timeIncidence_bound_of_countable_difference
    (R : Set (Z × X)) (P : Set X) (γ : T → X) (A C : Set T)
    (ν : Measure Z) (m : X → ℝ≥0∞)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x) (hAC : A ⊆ C)
    (hcount : (γ '' (C \ A)).Countable)
    (hbound : ν (timeIncidence {q | q ∈ R ∧ q.2 ∉ P} γ A) ≤
      timeToll γ A (deletedWeight P m)) :
    ν (timeIncidence {q | q ∈ R ∧ q.2 ∉ P} γ C) ≤
      timeToll γ C (deletedWeight P m) := by
  have he : (C \ A) ∪ A = C := sdiff_union_of_subset hAC
  rw [← he, timeIncidence_union, timeToll_union γ _ disjoint_sdiff_left]
  exact (measure_union_le _ _).trans (add_le_add
    (countable_image_deleted_incidence_bound R P γ (C \ A) ν m hpoint hcount) hbound)
variable [MetricSpace X]
theorem residualIncidenceBound_narrow (B : Set X) (R : Set (Z × X)) (P : Set X)
    (Γ : TaggedPath X) (ν : Measure Z) (m : X → ℝ≥0∞) (a b : PathTime)
    (I : Set PathTime) (hI : I ⊆ Ioo a b)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x)
    (hbound : ResidualIncidenceBound B I R P ν m Γ) :
    ResidualIncidenceBound B I R P ν m (narrowTaggedPath a b Γ) := by
  unfold ResidualIncidenceBound at *
  rw [residualIncidence_eq_timeIncidence, residualToll_eq_timeToll] at hbound ⊢
  apply timeIncidence_bound_of_countable_difference R P Γ.1
    (residualTimes B Γ ∩ I) (residualTimes B (narrowTaggedPath a b Γ) ∩ I)
    ν m hpoint _ _ hbound
  · exact inter_subset_inter_left I (residualTimes_subset_narrow B a b Γ)
  · apply (newly_exposed_narrow_image_countable B a b Γ).mono
    rintro x ⟨t, ⟨ht, hnot⟩, rfl⟩
    exact ⟨t, ⟨⟨ht.1, hI ht.2⟩, fun hold => hnot ⟨hold, ht.2⟩⟩, rfl⟩
omit [MeasurableSpace Z] in
theorem residualImage_narrow_null [MeasurableSpace X] (B : Set X) (Γ : TaggedPath X)
    (a b : PathTime) (ν : Measure X) [MeasurableSingletonClass X] [NullSingletonClass ν]
    (hnull : ν (residualImage B Γ) = 0) :
    ν (Γ.1 '' (residualTimes B (narrowTaggedPath a b Γ) ∩ Ioo a b)) = 0 := by
  have hsub : Γ.1 '' (residualTimes B (narrowTaggedPath a b Γ) ∩ Ioo a b) ⊆
      residualImage B Γ ∪
        Γ.1 '' ((residualTimes B (narrowTaggedPath a b Γ) ∩ Ioo a b) \ residualTimes B Γ) := by
    rintro x ⟨t, ht, rfl⟩
    by_cases hold : t ∈ residualTimes B Γ
    · exact Or.inl ⟨t, hold, rfl⟩
    · exact Or.inr ⟨t, ⟨ht, hold⟩, rfl⟩
  apply le_antisymm _ bot_le
  exact (measure_mono hsub).trans (by
    rw [measure_union_null hnull ((newly_exposed_narrow_image_countable B a b Γ).measure_zero ν)]
    exact le_rfl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AffineResidualBounds ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Z : Type*} [MetricSpace X] [MeasurableSpace Z]
theorem residualIncidenceBound_affine_open (B : Set X) (R : Set (Z × X)) (P : Set X)
    (Γ : TaggedPath X) (ν : Measure Z) (m : X → ℝ≥0∞)
    {a b : PathTime} (hab : a < b) (c d : PathTime)
    (hpoint : ∀ x, ν {z | (z, x) ∈ R} ≤ m x)
    (hbound : ResidualIncidenceBound B
      (Ioo (affinePathTime a b c) (affinePathTime a b d)) R P ν m Γ) :
    ResidualIncidenceBound B (Ioo c d) R P ν m (affineRestrictedTaggedPath a b Γ) := by
  have hi : Ioo c d ⊆ Ioo (⊥ : PathTime) ⊤ := fun _ ht =>
    ⟨lt_of_le_of_lt bot_le ht.1, lt_of_lt_of_le ht.2 le_top⟩
  have he := (affinePathTime a b).continuous.image_Ioo_of_strictMono
    (affinePathTime_strictMono hab) (a := c) (b := d)
  unfold ResidualIncidenceBound at hbound ⊢
  rw [residualIncidence_eq_timeIncidence, residualToll_eq_timeToll] at hbound ⊢
  rw [← he, timeIncidence_restrict, timeToll_restrict _ _ (affinePathTime_strictMono hab).injective]
    at hbound
  apply timeIncidence_bound_of_countable_difference R P (affineRestrictedPath a b Γ.1)
    ((affinePathTime a b ⁻¹' residualTimes B Γ) ∩ Ioo c d)
    (residualTimes B (affineRestrictedTaggedPath a b Γ) ∩ Ioo c d) ν m hpoint _ _ hbound
  · exact inter_subset_inter_left _ (affine_old_residual_subset B hab Γ)
  · apply (affine_exposed_image_countable B hab Γ).mono
    rintro x ⟨t, ⟨ht, hnot⟩, rfl⟩
    exact ⟨t, ⟨⟨ht.1, hi ht.2⟩, fun hold => hnot ⟨hold, ht.2⟩⟩, rfl⟩
theorem residualConstraintFamily_affine (B : Set X) (R : ℕ → Set (Z × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Z) (m : ℕ → X → ℝ≥0∞)
    (Γ : TaggedPath X) (hΓ : ResidualConstraintFamily B R P ν m Γ)
    (hpoint : ∀ i x, ν i {z | (z, x) ∈ R i} ≤ m i x)
    {a b : PathTime} (hab : a < b) :
    ResidualConstraintFamily B R P ν m (affineRestrictedTaggedPath a b Γ) := by
  intro i n c d
  apply residualIncidenceBound_closed_of_open B (R i) (P i n) (ν i) (m i)
    (affineRestrictedTaggedPath a b Γ) (hpoint i) _ c.toTime d.toTime
  intro s t
  exact residualIncidenceBound_affine_open B (R i) (P i n) Γ (ν i) (m i) hab s t
    (hpoint i) (residualConstraintFamily_open B R P ν m Γ hΓ i n _ _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AllowedPathRestriction ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace C(PathTime, X)]
theorem allowedTaggedPath_affine (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (Γ : TaggedPath X) (hΓ : AllowedTaggedPath d ν N Γ)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    {a b : PathTime} (hab : a < b) :
    AllowedTaggedPath d ν N (affineRestrictedTaggedPath a b Γ) := by
  refine ⟨physicalDomainLength_affine_finite d.domainEquiv hU d.basePoint
    ⟨Γ.1, hΓ.1⟩ hab, tagRules_affineRestricted d.levels N hab Γ hΓ.2.1, ?_, ?_, ?_⟩
  · apply residualConstraintFamily_affine d.dust (fun _ => pathHitSet) d.priorDeletions
      d.priorLaws (fun i => priorHitMass (d.priorLaws i)) Γ hΓ.2.2.1 _ hab
    intro i x
    exact le_rfl
  · exact residualConstraintFamily_affine d.dust d.levels (fun _ => d.flagDeletions)
      (fun _ => volume) d.levelWeights Γ hΓ.2.2.2.1 hpoint hab
  · exact residualImage_affine_null d.dust hab Γ ν hΓ.2.2.2.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TaggedPhysicalRestriction ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
public def restrictTaggedPhysicalPath (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : TaggedPhysicalPath d) {a b : PathTime} (hab : a < b) : TaggedPhysicalPath d :=
  (affineFinitePhysicalPath d.domainEquiv hU d.basePoint Γ.1 hab,
    fun k => affineRestrictedTag a b Γ.1.val (Γ.2 k))
omit [MeasurableSpace X] in
@[simp] theorem restrictTaggedPhysicalPath_zero (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (Γ : TaggedPhysicalPath d)
    {a b : PathTime} (hab : a < b) :
    (restrictTaggedPhysicalPath d hU Γ hab).1.val ⊥ = Γ.1.val a := by
  change Γ.1.val (affinePathTime a b ⊥) = _
  rw [affinePathTime_zero]
omit [MeasurableSpace X] in
@[simp] theorem restrictTaggedPhysicalPath_one (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (Γ : TaggedPhysicalPath d)
    {a b : PathTime} (hab : a < b) :
    (restrictTaggedPhysicalPath d hU Γ hab).1.val ⊤ = Γ.1.val b := by
  change Γ.1.val (affinePathTime a b ⊤) = _
  rw [affinePathTime_one]
omit [MeasurableSpace X] in
theorem restrictTaggedPhysicalPath_range (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (Γ : TaggedPhysicalPath d)
    {a b : PathTime} (hab : a < b) :
    range (restrictTaggedPhysicalPath d hU Γ hab).1.val = Γ.1.val '' Icc a b := by
  change range (Γ.1.val ∘ affinePathTime a b) = _
  rw [range_comp, range_affinePathTime hab]
variable [MeasurableSingletonClass X]
theorem restrictTaggedPhysicalPath_allowed (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : TaggedPhysicalPath d) (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    {a b : PathTime} (hab : a < b) :
    AllowedTaggedPath d ν N ((restrictTaggedPhysicalPath d hU Γ hab).1.val,
      (restrictTaggedPhysicalPath d hU Γ hab).2) :=
  allowedTaggedPath_affine d hU ν N (Γ.1.val, Γ.2) hΓ hpoint hab
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PotentialPhysicalPaths ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem potential_physical_path_bound
    (d : PathCodeData X Y) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (β : RectifiablePath Y) (hβ : ∀t, β.val t ∈ d.physicalDomain) :
    ENNReal.ofReal |u (d.domainEquiv ⟨β.val ⊤, hβ ⊤⟩).val -
      u (d.domainEquiv ⟨β.val ⊥, hβ ⊥⟩).val| ≤ 4 * ∫⁻y, g y ∂pathOccupation β := by
  let γ := finiteProjectedPhysicalPath d.domainEquiv d.basePoint β hβ
  let Γ : TaggedPhysicalPath d := (γ, fun _ => inactiveTag)
  have hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2) :=
    projected_physical_path_allowed d hdisj ν N β hβ
  have htoll : boundaryToll γ.val m = 0 := by
    have hz (t : PathTime) : m (γ.val t) = 0 :=
      hm _ (projectDomainPath_mem d.domainEquiv β.val hβ t)
    simp only [boundaryToll, hz, tsum_zero]
  have hi := hpath Γ hΓ (projectDomainPath_mem d.domainEquiv β.val hβ ⊥)
    (projectDomainPath_mem d.domainEquiv β.val hβ ⊤)
  change ENNReal.ofReal |u (d.domainEquiv ⟨β.val ⊤, hβ ⊤⟩).val -
      u (d.domainEquiv ⟨β.val ⊥, hβ ⊥⟩).val| ≤
    4 * ((∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint γ) + boundaryToll γ.val m) at hi
  rwa [htoll, add_zero, dyadicPhysicalOccupation_project] at hi
theorem potential_chart_interval_bound
    (d : PathCodeData X Y) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Y → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    (φ : ℝ → Y) (hφ : Measurable φ) {a b : ℝ} (hab : a < b) {L : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) (hdom : MapsTo φ (Icc a b) d.physicalDomain) :
    ENNReal.ofReal |v (φ b) - v (φ a)| ≤
      4 * ((L : ℝ≥0∞) * ∫⁻t in Icc a b, g (φ t)) := by
  let β := intervalChartPath φ hab.le hL
  have hβ : ∀t, β.val t ∈ d.physicalDomain :=
    fun t => hdom (realIntervalPath_mem hab.le t)
  have hi := potential_physical_path_bound d hdisj ν N u g m hm hpath β hβ
  rw [← hv (β.val ⊤) (hβ ⊤), ← hv (β.val ⊥) (hβ ⊥)] at hi
  have hi' : ENNReal.ofReal |v (φ b) - v (φ a)| ≤
      4 * ∫⁻y, g y ∂pathOccupation β := by
    simpa only [β, intervalChartPath, ContinuousMap.coe_mk, Function.comp_apply,
      realIntervalPath_zero, realIntervalPath_one] using hi
  exact hi'.trans (mul_le_mul' le_rfl (intervalChartPath_cost_le φ hφ hab hL g hg))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PotentialLineRegularity ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem potential_chart_absolutelyContinuousOnInterval
    (d : PathCodeData X Y) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Y → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    (φ : ℝ → Y) (hφ : Measurable φ) {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hL : LipschitzOnWith L φ (Icc a b)) (hdom : MapsTo φ (Icc a b) d.physicalDomain)
    (hfinite : (∫⁻t in Icc a b, g (φ t)) < ∞) :
    AbsolutelyContinuousOnInterval (v ∘ φ) a b := by
  let ρ : ℝ → ℝ≥0∞ := fun t => 4 * ((L : ℝ≥0∞) * g (φ t))
  have hfρ : (∫⁻t in uIoc a b, ρ t) < ∞ := by
    apply lt_of_le_of_lt (lintegral_mono_set (show uIoc a b ⊆ Icc a b from by
      rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self))
    dsimp [ρ]
    rw [lintegral_const_mul' 4 (fun t => (L : ℝ≥0∞) * g (φ t)) (by norm_num),
      lintegral_const_mul' (L : ℝ≥0∞) (fun t => g (φ t)) ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.coe_lt_top hfinite)
  have hseg (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      ENNReal.ofReal |v (φ y) - v (φ x)| ≤ ∫⁻t in uIoc x y, ρ t := by
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hi := potential_chart_interval_bound d hdisj ν N u g hg m hm hpath v hv
      φ hφ hxy (hL.mono hsub) (fun t ht => hdom (hsub ht))
    rw [uIoc_of_le hxy.le]
    dsimp [ρ]
    rw [lintegral_const_mul' 4 (fun t => (L : ℝ≥0∞) * g (φ t)) (by norm_num),
      lintegral_const_mul' (L : ℝ≥0∞) (fun t => g (φ t)) ENNReal.coe_ne_top]
    have he : (∫⁻t in Ioc x y, g (φ t)) = ∫⁻t in Icc x y, g (φ t) :=
      setLIntegral_congr Ioc_ae_eq_Icc
    rwa [he]
  apply absolutelyContinuousOnInterval_of_lintegral_bound hfρ
  intro x hx y hy
  rw [uIcc_of_le hab] at hx hy
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · simpa only [Function.comp_apply, Real.dist_eq, abs_sub_comm] using hseg x y hx hy hxy
  · subst y
    simp only [dist_self, ENNReal.ofReal_zero]
    exact bot_le
  · simpa only [Function.comp_apply, Real.dist_eq, abs_sub_comm, uIoc_comm y x] using hseg y x hy hx hyx
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SphereChartLipschitz ===
section
open Set Function Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
public abbrev RoundAmbient := EuclideanSpace ℝ (Fin 3)
theorem contDiff_roundSphere_finite_chart :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) := by
  classical
  have hlin (W : Submodule ℝ RoundAmbient) (e : ℂ ≃L[ℝ] W) :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z => (e z : RoundAmbient)) :=
    W.subtypeL.contDiff.comp e.contDiff
  simp only [roundSphereEquiv, onePointEquivSphereOfFinrankEq, Homeomorph.trans_apply,
    Homeomorph.onePointCongr_apply, OnePoint.map_some, onePointHyperplaneHomeoUnitSphere,
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]
  change ContDiff ℝ (↑(⊤ : ℕ∞)) (stereoInvFunAux _ ∘ _)
  apply contDiff_stereoInvFunAux.comp
  exact hlin _ _
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem finite_sphere_chart_locally_lipschitz (z : ℂ) :
    ∃ L : ℝ≥0, ∃ V ∈ 𝓝 z, LipschitzOnWith L ((↑) : ℂ → Sphere) V := by
  obtain ⟨L, V, hV, hL⟩ :=
    (contDiff_roundSphere_finite_chart.contDiffAt.of_le (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)).exists_lipschitzOnWith
  refine ⟨L, V, hV, ?_⟩
  intro a ha b hb
  exact hL ha hb
theorem finite_sphere_chart_lipschitz_on_compact {K : Set ℂ} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L ((↑) : ℂ → Sphere) K := by
  obtain ⟨R, _, hKR⟩ := hK.isBounded.exists_pos_norm_lt
  let F : ℂ → RoundAmbient := fun z => roundSphereEquiv (z : Sphere)
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := contDiff_roundSphere_finite_chart
  have hd : Continuous (fun z => ‖fderiv ℝ F z‖₊) :=
    (hF.continuous_fderiv (by simp)).nnnorm
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hd.continuousOn
  have hLip : LipschitzOnWith L F (closedBall (0 : ℂ) R) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun _ _ => (hF.differentiable (by simp)).differentiableAt)
      (fun z hz => hL ⟨z, hz, rfl⟩) (convex_closedBall _ _)
  refine ⟨L, ?_⟩
  intro z hz w hw
  apply hLip
  · simpa only [mem_closedBall, dist_zero_right] using (hKR z hz).le
  · simpa only [mem_closedBall, dist_zero_right] using (hKR w hw).le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PotentialRectangleACL ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public def closedComplexRectangle (a b c e : ℝ) : Set ℂ :=
  Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c e)
theorem isCompact_closedComplexRectangle (a b c e : ℝ) :
    IsCompact (closedComplexRectangle a b c e) :=
  (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
theorem mk_mem_closedComplexRectangle {a b c e x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c e) :
    (⟨x, y⟩ : ℂ) ∈ closedComplexRectangle a b c e :=
  ⟨(x, y), ⟨hx, hy⟩, rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace C(PathTime, X)]
theorem potential_rectangle_ACL
    (d : PathCodeData X Sphere) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (u : X → ℝ) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpath : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (v : Sphere → ℝ) (hv : ∀y (hy : y ∈ d.physicalDomain),
      v y = u (d.domainEquiv ⟨y, hy⟩).val)
    {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (hrect : ∀z ∈ closedComplexRectangle a b c e, (z : Sphere) ∈ d.physicalDomain) :
    (∀ᵐ y ∂volume.restrict (Icc c e),
      AbsolutelyContinuousOnInterval (fun x => v ((⟨x, y⟩ : ℂ) : Sphere)) a b) ∧
    (∀ᵐ x ∂volume.restrict (Icc a b),
      AbsolutelyContinuousOnInterval (fun y => v ((⟨x, y⟩ : ℂ) : Sphere)) c e) := by
  let K := closedComplexRectangle a b c e
  have hK : IsCompact K := isCompact_closedComplexRectangle a b c e
  obtain ⟨L, hL⟩ := finite_sphere_chart_lipschitz_on_compact hK
  obtain ⟨hh, hvv⟩ := ae_finite_planar_density_slices g hg henergy hK
  constructor
  · filter_upwards [ae_restrict_of_ae hh, ae_restrict_mem measurableSet_Icc] with y hy hyI
    let φ : ℝ → Sphere := fun x => ((⟨x, y⟩ : ℂ) : Sphere)
    have hφ : Measurable φ := by
      have hc : Continuous (fun t : ℝ => (⟨t, y⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
      exact (OnePoint.continuous_coe.comp hc).measurable
    have hLip : LipschitzOnWith L φ (Icc a b) := by
      intro x hx x' hx'
      have h := hL (mk_mem_closedComplexRectangle hx hyI) (mk_mem_closedComplexRectangle hx' hyI)
      simpa only [Complex.edist_of_im_eq (show (⟨x, y⟩ : ℂ).im = (⟨x', y⟩ : ℂ).im from rfl)] using h
    have hfin : (∫⁻x in Icc a b, g (φ x)) < ∞ := by
      have he : (∫⁻x in Icc a b, g (φ x)) =
          ∫⁻x in Icc a b, K.indicator (fun z => g (z : Sphere)) ⟨x, y⟩ := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro x hx
        exact (indicator_of_mem (mk_mem_closedComplexRectangle hx hyI)
          (fun z : ℂ => g (z : Sphere))).symm
      rw [he]
      exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans_lt hy
    exact potential_chart_absolutelyContinuousOnInterval d hdisj ν N u g hg m hm hpath
      v hv φ hφ hab hLip (fun x hx => hrect _ (mk_mem_closedComplexRectangle hx hyI)) hfin
  · filter_upwards [ae_restrict_of_ae hvv, ae_restrict_mem measurableSet_Icc] with x hx hxI
    let φ : ℝ → Sphere := fun y => ((⟨x, y⟩ : ℂ) : Sphere)
    have hφ : Measurable φ := by
      have hc : Continuous (fun t : ℝ => (⟨x, t⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
      exact (OnePoint.continuous_coe.comp hc).measurable
    have hLip : LipschitzOnWith L φ (Icc c e) := by
      intro y hy y' hy'
      have h := hL (mk_mem_closedComplexRectangle hxI hy) (mk_mem_closedComplexRectangle hxI hy')
      simpa only [Complex.edist_of_re_eq (show (⟨x, y⟩ : ℂ).re = (⟨x, y'⟩ : ℂ).re from rfl)] using h
    have hfin : (∫⁻y in Icc c e, g (φ y)) < ∞ := by
      have he : (∫⁻y in Icc c e, g (φ y)) =
          ∫⁻y in Icc c e, K.indicator (fun z => g (z : Sphere)) ⟨x, y⟩ := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro y hy
        exact (indicator_of_mem (mk_mem_closedComplexRectangle hxI hy)
          (fun z : ℂ => g (z : Sphere))).symm
      rw [he]
      exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans_lt hx
    exact potential_chart_absolutelyContinuousOnInterval d hdisj ν N u g hg m hm hpath
      v hv φ hφ hce hLip (fun y hy => hrect _ (mk_mem_closedComplexRectangle hxI hy)) hfin
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PhysicalPlaneCoordinates ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
public def complexPlaneCoordinates : EuclideanPlane ≃L[ℝ] ℂ :=
  euclideanPlaneCoordinates.trans Complex.equivRealProdCLM.symm
@[simp] theorem complexPlaneCoordinates_apply (x : EuclideanPlane) :
    complexPlaneCoordinates x = (⟨x 0, x 1⟩ : ℂ) := rfl
public def planeSphere (x : EuclideanPlane) : Sphere := (complexPlaneCoordinates x : Sphere)
theorem continuous_planeSphere : Continuous planeSphere :=
  OnePoint.continuous_coe.comp complexPlaneCoordinates.continuous
public def physicalPlaneDomain (G : Set Sphere) : Set EuclideanPlane := planeSphere ⁻¹' G
theorem isOpen_physicalPlaneDomain {G : Set Sphere} (hG : IsOpen G) :
    IsOpen (physicalPlaneDomain G) := hG.preimage continuous_planeSphere
theorem exists_planeSphere_eq {p : Sphere} (hp : p ≠ OnePoint.infty) :
    ∃x : EuclideanPlane, planeSphere x = p := by
  cases p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z =>
    refine ⟨complexPlaneCoordinates.symm z, ?_⟩
    exact congrArg ((↑) : ℂ → Sphere) (complexPlaneCoordinates.apply_symm_apply z)
theorem physical_closed_rectangle_of_coordinate_subset
    {G : Set Sphere} {a b c d : ℝ}
    (hsub : euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d) ⊆ physicalPlaneDomain G) :
    ∀z ∈ closedComplexRectangle a b c d, (z : Sphere) ∈ G := by
  rintro z ⟨p, hp, rfl⟩
  have h := hsub (show euclideanPlaneCoordinates.symm p ∈
      euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d) by
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hp)
  change planeSphere (euclideanPlaneCoordinates.symm p) ∈ G at h
  simpa only [planeSphere, complexPlaneCoordinates, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply] using h
theorem complex_rectangle_diameter_of_coordinate_diameter {a b c d : ℝ}
    (hdiam : ∀x ∈ euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d),
      ∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d),
        dist (⟨x 0, x 1⟩ : ℂ) (⟨y 0, y 1⟩ : ℂ) ≤ 1) :
    ∀x ∈ closedComplexRectangle a b c d,
      ∀y ∈ closedComplexRectangle a b c d, dist x y ≤ 1 := by
  rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩
  have hx : euclideanPlaneCoordinates.symm p ∈
      euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d) := by
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hp
  have hy : euclideanPlaneCoordinates.symm q ∈
      euclideanPlaneCoordinates ⁻¹' (Icc a b ×ˢ Icc c d) := by
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hq
  have h := hdiam _ hx _ hy
  change dist (complexPlaneCoordinates (euclideanPlaneCoordinates.symm p))
    (complexPlaneCoordinates (euclideanPlaneCoordinates.symm q)) ≤ 1 at h
  simpa only [complexPlaneCoordinates, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalSamplingPartition ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)]
public def physicalPlaneOpens (G : Set Sphere) (hG : IsOpen G) : TopologicalSpace.Opens EuclideanPlane :=
  ⟨physicalPlaneDomain G, isOpen_physicalPlaneDomain hG⟩
theorem exists_physical_sampling_partition
    (d : PathCodeData X Sphere) (hG : IsOpen d.physicalDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → X) (hπ : Continuous π)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hne : d.dust.Nonempty) :
    ∃ (ι : Type) (_ : Countable ι)
      (ρ : OpenPlanePartition (physicalPlaneOpens d.physicalDomain hG) ι)
      (a b c e : ι → ℝ),
      (∀j, a j < b j ∧ c j < e j) ∧
      (∀j z, z ∈ closedComplexRectangle (a j) (b j) (c j) (e j) →
        (z : Sphere) ∈ d.physicalDomain) ∧
      (∀j, tsupport (ρ.weight j) ⊆
        euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (e j))) ∧
      (∀j x, x ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)) →
        ∀y ∈ euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (e j)),
          dist (π (planeSphere y)) (π (planeSphere x)) ≤ Metric.infDist (π (planeSphere x)) d.dust) ∧
      (∀j x, x ∈ closedComplexRectangle (a j) (b j) (c j) (e j) →
        ∀y ∈ closedComplexRectangle (a j) (b j) (c j) (e j), dist x y ≤ 1) := by
  let Ω := physicalPlaneOpens d.physicalDomain hG
  let q : EuclideanPlane → X := π ∘ planeSphere
  have hq : ContinuousOn q Ω := (hπ.comp continuous_planeSphere).continuousOn
  have havoid (x : EuclideanPlane) (hx : x ∈ Ω) : q x ∉ d.dust := by
    have hp : planeSphere x ∈ d.physicalDomain := hx
    have hu : q x ∈ d.quotientDomain := by
      change π (planeSphere x) ∈ d.quotientDomain
      rw [← he ⟨planeSphere x, hp⟩]
      exact (d.domainEquiv ⟨planeSphere x, hp⟩).property
    exact fun hb => Set.disjoint_left.mp hdisj hu hb
  obtain ⟨ι, hι, ρ, a, b, c, e, hlt, hrect, hsub, hpair, hdiam⟩ :=
    exists_small_shrinking_rectangle_partition Ω q hq d.dust hB hne havoid
  refine ⟨ι, hι, ρ, a, b, c, e, hlt, ?_, hsub, hpair, ?_⟩
  · intro j
    exact physical_closed_rectangle_of_coordinate_subset (hrect j)
  · intro j
    exact complex_rectangle_diameter_of_coordinate_diameter (hdiam j)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlaneQuotientRepresentative ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)]
public def sphereFromPlaneFunction (w : EuclideanPlane → ℝ) (p : Sphere) : ℝ := by
  classical
  exact if p = OnePoint.infty then 0 else w (complexPlaneCoordinates.symm (finiteCoord p))
@[simp] theorem sphereFromPlaneFunction_coe (w : EuclideanPlane → ℝ) (z : ℂ) :
    sphereFromPlaneFunction w (z : Sphere) = w (complexPlaneCoordinates.symm z) := by
  simp [sphereFromPlaneFunction, finiteCoord]
public def quotientPlaneRepresentative (d : PathCodeData X Sphere) (w : EuclideanPlane → ℝ)
    (x : X) : ℝ := by
  classical
  exact if hx : x ∈ d.quotientDomain then
    sphereFromPlaneFunction w (d.domainEquiv.symm ⟨x, hx⟩).val else 0
theorem quotientPlaneRepresentative_on_domain
    (d : PathCodeData X Sphere) (w : EuclideanPlane → ℝ)
    (p : Sphere) (hp : p ∈ d.physicalDomain) :
    quotientPlaneRepresentative d w (d.domainEquiv ⟨p, hp⟩).val =
      sphereFromPlaneFunction w p := by
  simp only [quotientPlaneRepresentative, dif_pos (d.domainEquiv ⟨p, hp⟩).property]
  have he : (⟨(d.domainEquiv ⟨p, hp⟩).val, (d.domainEquiv ⟨p, hp⟩).property⟩ :
      d.quotientDomain) = d.domainEquiv ⟨p, hp⟩ := rfl
  rw [he, Homeomorph.symm_apply_apply]
theorem quotientPlaneRepresentative_plane
    (d : PathCodeData X Sphere) (w : EuclideanPlane → ℝ) (π : Sphere → X)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    {x : EuclideanPlane} (hx : x ∈ physicalPlaneDomain d.physicalDomain) :
    quotientPlaneRepresentative d w (π (planeSphere x)) = w x := by
  have hp : planeSphere x ∈ d.physicalDomain := hx
  rw [← he ⟨planeSphere x, hp⟩, quotientPlaneRepresentative_on_domain d w _ hp]
  change sphereFromPlaneFunction w (complexPlaneCoordinates x : Sphere) = w x
  rw [sphereFromPlaneFunction_coe, ContinuousLinearEquiv.symm_apply_apply]
theorem quotient_finite_plane_covers
    (d : PathCodeData X Sphere) (π : Sphere → X)
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val) :
    d.quotientDomain \ {π OnePoint.infty} ⊆ (π ∘ planeSphere) '' physicalPlaneDomain d.physicalDomain := by
  intro y hy
  let p : d.physicalDomain := d.domainEquiv.symm ⟨y, hy.1⟩
  have hπp : π p.val = y := by
    rw [← he p]
    exact congrArg Subtype.val (d.domainEquiv.apply_symm_apply ⟨y, hy.1⟩)
  have hp : p.val ≠ OnePoint.infty := by
    intro hinf
    exact hy.2 (by simpa only [mem_singleton_iff, hinf] using hπp.symm)
  obtain ⟨x, hx⟩ := exists_planeSphere_eq hp
  refine ⟨x, ?_, ?_⟩
  · change planeSphere x ∈ d.physicalDomain
    rw [hx]
    exact p.property
  · change π (planeSphere x) = y
    rwa [hx]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealPhysicalRepresentative ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
theorem exists_real_physical_representative
    (d : PathCodeData X Sphere) (hG : IsOpen d.physicalDomain)
    (π : Sphere → X) (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (w : EuclideanPlane → ℝ) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (physicalPlaneDomain d.physicalDomain))
    (henergy : ∀i : Fin 2, MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
      2 (volume.restrict (physicalPlaneDomain d.physicalDomain))) :
    ∃v : (ℝ × ℝ) → ℝ,
      Measurable v ∧ ContDiffOn ℝ (⊤ : ℕ∞) v (FiniteTransfer.realChartDomain d.physicalDomain) ∧
      MemLp (FiniteTransfer.planarGradient v) 2
        (volume.restrict (FiniteTransfer.realChartDomain d.physicalDomain)) ∧
      (∀i : Fin 2, eLpNorm (fun p => (fderiv ℝ v p)
        (if i = 0 then (1, 0) else (0, 1))) 2
          (volume.restrict (FiniteTransfer.realChartDomain d.physicalDomain)) =
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2
          (volume.restrict (physicalPlaneDomain d.physicalDomain))) ∧
      ∀z : ℂ, (z : Sphere) ∈ d.physicalDomain →
        v (Complex.equivRealProdCLM z) = quotientPlaneRepresentative d w (π z) := by
  let Ω := physicalPlaneDomain d.physicalDomain
  let D := FiniteTransfer.realChartDomain d.physicalDomain
  have hΩ : IsOpen Ω := isOpen_physicalPlaneDomain hG
  have hD : IsOpen D := FiniteTransfer.isOpen_realChartDomain hG
  let w₀ := openZeroExtension Ω w
  let v : (ℝ × ℝ) → ℝ := w₀ ∘ euclideanPlaneCoordinates.symm
  have hmeas : Measurable w₀ := openZeroExtension_measurable hΩ hw.continuousOn
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) w₀ (euclideanPlaneCoordinates ⁻¹' D) :=
    openZeroExtension_contDiffOn hw
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) v D := by
    apply hs.comp euclideanPlaneCoordinates.symm.contDiff.contDiffOn
    intro p hp
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hp
  have hgrad : ∀i : Fin 2, MemLp (fun x => (fderiv ℝ w₀ x) (EuclideanSpace.single i 1))
      2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' D)) :=
    fun i => openZeroExtension_gradient_memLp hΩ (henergy i)
  refine ⟨v, hmeas.comp euclideanPlaneCoordinates.symm.continuous.measurable, hsm,
    real_chart_gradient_memLp hD hs hgrad, ?_, ?_⟩
  · intro i
    exact real_chart_zeroExtension_partial_eLpNorm hD hw i (henergy i)
  intro z hz
  let x := euclideanPlaneCoordinates.symm (Complex.equivRealProdCLM z)
  have heq : planeSphere x = (z : Sphere) := by
    apply congrArg ((↑) : ℂ → Sphere)
    change Complex.equivRealProdCLM.symm
      (euclideanPlaneCoordinates (euclideanPlaneCoordinates.symm (Complex.equivRealProdCLM z))) = z
    simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hx : x ∈ Ω := by
    change planeSphere x ∈ d.physicalDomain
    rwa [heq]
  change openZeroExtension Ω w x = quotientPlaneRepresentative d w (π z)
  rw [openZeroExtension_eq hx, ← heq]
  exact (quotientPlaneRepresentative_plane d w π he hx).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlaneRepresentativeBounds ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
theorem sphereFromPlaneFunction_mem_Icc {G : Set Sphere} {w : EuclideanPlane → ℝ}
    (hw : ∀x ∈ physicalPlaneDomain G, w x ∈ Icc 0 1) :
    ∀p ∈ G, sphereFromPlaneFunction w p ∈ Icc 0 1 := by
  intro p hp
  cases p using OnePoint.rec with
  | infty => simp [sphereFromPlaneFunction]
  | coe z =>
    rw [sphereFromPlaneFunction_coe]
    apply hw
    change (complexPlaneCoordinates (complexPlaneCoordinates.symm z) : Sphere) ∈ G
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp
theorem quotientPlaneRepresentative_mem_Icc (d : PathCodeData X Sphere) {w : EuclideanPlane → ℝ}
    (hw : ∀x ∈ physicalPlaneDomain d.physicalDomain, w x ∈ Icc 0 1) :
    ∀x, quotientPlaneRepresentative d w x ∈ Icc 0 1 := by
  classical
  intro x
  by_cases hx : x ∈ d.quotientDomain
  · rw [quotientPlaneRepresentative, dif_pos hx]
    exact sphereFromPlaneFunction_mem_Icc hw _ (d.domainEquiv.symm ⟨x, hx⟩).property
  · simp only [quotientPlaneRepresentative, dif_neg hx, mem_Icc, le_refl, zero_le_one, and_self]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SpherePlaneContinuity ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
theorem sphereFromPlaneFunction_continuousAt_coe
    {w : EuclideanPlane → ℝ} {z : ℂ}
    (hw : ContinuousAt w (complexPlaneCoordinates.symm z)) :
    ContinuousAt (sphereFromPlaneFunction w) (z : Sphere) := by
  apply OnePoint.continuousAt_coe.mpr
  have he : sphereFromPlaneFunction w ∘ ((↑) : ℂ → Sphere) =
      w ∘ complexPlaneCoordinates.symm := by
    funext z
    exact sphereFromPlaneFunction_coe w z
  rw [he]
  exact hw.comp complexPlaneCoordinates.symm.continuous.continuousAt
theorem sphereFromPlaneFunction_continuousAt_infty
    {w : EuclideanPlane → ℝ} {K : Set EuclideanPlane} (hK : IsCompact K)
    (hw : ∀x ∉ K, w x = 0) :
    ContinuousAt (sphereFromPlaneFunction w) OnePoint.infty := by
  apply OnePoint.continuousAt_infty.mpr
  intro S hS
  have hK' : IsCompact (complexPlaneCoordinates '' K) := hK.image complexPlaneCoordinates.continuous
  refine ⟨complexPlaneCoordinates '' K, hK'.isClosed, hK', ?_⟩
  intro z hz
  change sphereFromPlaneFunction w (z : Sphere) ∈ S
  rw [sphereFromPlaneFunction_coe, hw _ ?_]
  · apply mem_of_mem_nhds
    simpa [sphereFromPlaneFunction] using hS
  · intro hx
    exact hz ⟨complexPlaneCoordinates.symm z, hx, complexPlaneCoordinates.apply_symm_apply z⟩
theorem sphereFromPlaneFunction_continuousOn
    {G : Set Sphere} (hG : IsOpen G) {w : EuclideanPlane → ℝ}
    (hw : ContinuousOn w (physicalPlaneDomain G))
    {K : Set EuclideanPlane} (hK : IsCompact K) (hzero : ∀x ∉ K, w x = 0) :
    ContinuousOn (sphereFromPlaneFunction w) G := by
  intro p hp
  cases p using OnePoint.rec with
  | infty => exact (sphereFromPlaneFunction_continuousAt_infty hK hzero).continuousWithinAt
  | coe z =>
    have hx : complexPlaneCoordinates.symm z ∈ physicalPlaneDomain G := by
      change (complexPlaneCoordinates (complexPlaneCoordinates.symm z) : Sphere) ∈ G
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp
    exact (sphereFromPlaneFunction_continuousAt_coe
      (hw.continuousAt ((isOpen_physicalPlaneDomain hG).mem_nhds hx))).continuousWithinAt
theorem quotientPlaneRepresentative_continuousOn
    (d : PathCodeData X Sphere) (w : EuclideanPlane → ℝ)
    (hw : ContinuousOn (sphereFromPlaneFunction w) d.physicalDomain) :
    ContinuousOn (quotientPlaneRepresentative d w) d.quotientDomain := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hh : Continuous (fun x : d.quotientDomain =>
      sphereFromPlaneFunction w (d.domainEquiv.symm x).val) :=
    hw.domRestrict.comp d.domainEquiv.symm.continuous
  convert hh using 1
  funext x
  change quotientPlaneRepresentative d w x.val = _
  exact dif_pos x.property
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalRealCoordinate ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
public structure PhysicalRealCoordinate (d : PathCodeData X Sphere) (π : Sphere → X) where
  quotient : X → ℝ
  quotient_continuous : ContinuousOn quotient d.quotientDomain
  quotient_unit : ∀x, quotient x ∈ Icc 0 1
  physical : (ℝ × ℝ) → ℝ
  physical_measurable : Measurable physical
  physical_smooth : ContDiffOn ℝ (⊤ : ℕ∞) physical (FiniteTransfer.realChartDomain d.physicalDomain)
  physical_energy : MemLp (FiniteTransfer.planarGradient physical) 2
    (volume.restrict (FiniteTransfer.realChartDomain d.physicalDomain))
  pullback : ∀z : ℂ, (z : Sphere) ∈ d.physicalDomain → physical (Complex.equivRealProdCLM z) = quotient (π z)
theorem physicalRealCoordinate_of_plane_smoothing
    (d : PathCodeData X Sphere) (hG : IsOpen d.physicalDomain)
    (π : Sphere → X) (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (w : EuclideanPlane → ℝ) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (physicalPlaneDomain d.physicalDomain))
    (hunit : ∀x ∈ physicalPlaneDomain d.physicalDomain, w x ∈ Icc 0 1)
    (henergy : ∀i : Fin 2, MemLp (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
      2 (volume.restrict (physicalPlaneDomain d.physicalDomain)))
    {K : Set EuclideanPlane} (hK : IsCompact K) (hzero : ∀x ∉ K, w x = 0) :
    ∃Q : PhysicalRealCoordinate d π, Q.quotient = quotientPlaneRepresentative d w ∧
      ∀i : Fin 2, eLpNorm (fun p => (fderiv ℝ Q.physical p)
        (if i = 0 then (1, 0) else (0, 1))) 2
          (volume.restrict (FiniteTransfer.realChartDomain d.physicalDomain)) =
        eLpNorm (fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1)) 2
          (volume.restrict (physicalPlaneDomain d.physicalDomain)) := by
  obtain ⟨v, hm, hs, hew, hnorm, hp⟩ := exists_real_physical_representative d hG π he w hw henergy
  refine ⟨{
    quotient := quotientPlaneRepresentative d w
    quotient_continuous := quotientPlaneRepresentative_continuousOn d w
      (sphereFromPlaneFunction_continuousOn hG hw.continuousOn hK hzero)
    quotient_unit := quotientPlaneRepresentative_mem_Icc d hunit
    physical := v
    physical_measurable := hm
    physical_smooth := hs
    physical_energy := hew
    pullback := hp }, rfl, hnorm⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoordinateGradientSize ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem spherical_gradient_norm_le_partial_norms
    {μ : Measure (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hf : MemLp (FiniteTransfer.planarGradient f) 2 μ) :
    Real.sqrt (∫x, FiniteTransfer.gradientEnergy f
      (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x ∂μ) ≤
      (eLpNorm (fun x => (fderiv ℝ f x) (1, 0)) 2 μ).toReal +
      (eLpNorm (fun x => (fderiv ℝ f x) (0, 1)) 2 μ).toReal := by
  rw [spherical_gradient_energy_eq_norms hf, Real.sqrt_le_iff]
  constructor
  · positivity
  · have hx := ENNReal.toReal_nonneg
      (a := eLpNorm (fun x => (fderiv ℝ f x) (1, 0)) 2 μ)
    have hy := ENNReal.toReal_nonneg
      (a := eLpNorm (fun x => (fderiv ℝ f x) (0, 1)) 2 μ)
    nlinarith [mul_nonneg hx hy]
theorem physical_coordinate_gradient_size_le
    {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Sphere) (π : Sphere → X) (Q : PhysicalRealCoordinate d π)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ FiniteTransfer.realChartDomain d.physicalDomain)
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hbound : ∀i : Fin 2, eLpNorm (fun x => (fderiv ℝ Q.physical x)
      (if i = 0 then (1, 0) else (0, 1))) 2 (volume.restrict S) ≤ A) :
    Real.sqrt (∫x in S, FiniteTransfer.gradientEnergy Q.physical
      (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x) ≤ 2 * A.toReal := by
  have henergy := Q.physical_energy.mono_measure (Measure.restrict_mono_set volume hS)
  have hzero := ENNReal.toReal_mono hA (hbound 0)
  have hone := ENNReal.toReal_mono hA (hbound 1)
  have hroot := spherical_gradient_norm_le_partial_norms henergy
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at hzero hone
  linarith
theorem coordinate_band_counting_norm_le
    {X : Type*} [TopologicalSpace X] (U B : Set X) (u : X → ℝ)
    (m : X → ℝ≥0∞)
    (hband : ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[U] s) - liminf u (𝓝[U] s)) ≤ 4 * m s) :
    countingSquareNorm (B.indicator (fun s =>
      ENNReal.ofReal (limsup u (𝓝[U] s) - liminf u (𝓝[U] s)))) ≤
      4 * countingSquareNorm m := by
  classical
  rw [← countingSquareNorm_mul]
  apply countingSquareNorm_mono
  intro s
  by_cases hs : s ∈ B
  · simpa only [Set.indicator_of_mem hs] using hband s hs
  · simp only [Set.indicator_of_notMem hs]
    positivity
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExtendedWeightedCoarea ===
section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace CircleDomainRigidity
theorem ennreal_mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have h : (a : ℝ) * (b : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ)), sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
  exact_mod_cast h
theorem weighted_circle_coarea_extended_finite_energy
    (hcoarea : WeightedPlanarScalarCoarea) {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) (q : ℂ → ℝ≥0∞) (hq : Measurable q)
    (hq2 : (∫⁻z in D, q z ^ 2) < ∞)
    (hf2 : (∫⁻z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) < ∞) :
    AEMeasurable (weightedCircleLevelLength D f q) (volume.restrict (Ico (0 : ℝ) 1)) ∧
      (∫⁻t in Ico (0 : ℝ) 1, weightedCircleLevelLength D f q t) =
        (∫⁻z in D, q z * ENNReal.ofReal ‖fderiv ℝ f z‖) ∧
      ∀ᵐt ∂volume.restrict (Ico (0 : ℝ) 1), weightedCircleLevelLength D f q t < ∞ := by
  obtain ⟨hmeas, heq⟩ := weighted_circle_coarea hD hf.continuousOn q (hcoarea D hD f hf q hq)
  have hfinite : (∫⁻t in Ico (0 : ℝ) 1, weightedCircleLevelLength D f q t) < ∞ := by
    rw [heq]
    calc
      _ ≤ ∫⁻z in D, (q z ^ 2 + ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) := by
        apply lintegral_mono
        intro z
        simpa only [ENNReal.ofReal_pow (norm_nonneg _)] using
          ennreal_mul_le_sq_add_sq (q z) (ENNReal.ofReal ‖fderiv ℝ f z‖)
      _ = (∫⁻z in D, q z ^ 2) + ∫⁻z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) :=
        lintegral_add_left (hq.pow_const 2) _
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨hq2, hf2⟩
  exact ⟨hmeas, heq, ae_lt_top' hmeas hfinite.ne⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SimpleArcToll ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public def atomicBoundaryMeasure {X : Type*} [MeasurableSpace X] (m : X → ℝ≥0∞) : Measure X :=
  Measure.sum (fun x => m x • Measure.dirac x)
theorem atomicBoundaryMeasure_apply {X : Type*} [MeasurableSpace X]
    (m : X → ℝ≥0∞) {S : Set X} (hS : MeasurableSet S) :
    atomicBoundaryMeasure m S = ∑'x, S.indicator m x := by
  classical
  rw [atomicBoundaryMeasure, Measure.sum_apply _ hS]
  apply tsum_congr
  intro x
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS]
  by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
theorem atomicBoundaryMeasure_null {X : Type*} [MeasurableSpace X]
    (m : X → ℝ≥0∞) {S : Set X} (hS : MeasurableSet S)
    (hm : ∀x ∈ S, m x = 0) : atomicBoundaryMeasure m S = 0 := by
  rw [atomicBoundaryMeasure_apply m hS]
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, hm x hx]
  · exact indicator_of_notMem hx m
theorem simple_arc_boundary_toll_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (γ : C(PathTime, X)) (hinj : Injective γ) (m : X → ℝ≥0∞)
    {S : Set X} (hS : MeasurableSet S) (hγ : range γ ⊆ S) :
    boundaryToll γ m ≤ atomicBoundaryMeasure m S := by
  rw [boundaryToll, atomicBoundaryMeasure_apply m hS]
  calc
    (∑'t, m (γ t)) = ∑'t, S.indicator m (γ t) := by
      apply tsum_congr
      intro t
      rw [indicator_of_mem (hγ (mem_range_self t))]
    _ ≤ ∑'x, S.indicator m x := ENNReal.tsum_comp_le_tsum_of_injective hinj _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AtomicLevelFiniteness ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
theorem ae_finite_atomic_level_payment
    {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    (ν : Measure T) (H : T → Set X)
    (hH : ∀t, MeasurableSet (H t))
    (hsection : ∀x, MeasurableSet {t | x ∈ H t})
    (m a : X → ℝ≥0∞)
    (hm : (∑'x, m x ^ 2) ≠ ∞) (ha : (∑'x, a x ^ 2) ≠ ∞)
    (hincidence : ∀x, ν {t | x ∈ H t} ≤ a x) :
    ∀ᵐt ∂ν, atomicBoundaryMeasure m (H t) < ∞ := by
  have hcount : (support m).Countable := by
    simpa only [support, ne_eq, sq_eq_zero_iff] using
      (Summable.countable_support_ennreal hm)
  let : Countable (support m) := hcount.to_subtype
  let L : T → ℝ≥0∞ := fun t => ∑'x : support m,
    ({t | x.val ∈ H t}).indicator (fun _ => m x.val) t
  have hL : Measurable L := Measurable.tsum fun x =>
    measurable_const.indicator (hsection x.val)
  have hmass (t : T) : atomicBoundaryMeasure m (H t) = L t := by
    rw [atomicBoundaryMeasure_apply m (hH t)]
    have he : (∑'x : support m, (H t).indicator m x.val) = ∑'x, (H t).indicator m x := by
      apply tsum_subtype_eq_of_support_subset
      intro x hx
      by_contra hmzero
      have hz : m x = 0 := not_not.mp hmzero
      simp only [mem_support] at hx
      exact hx (by simp [hz])
    rw [← he]
    apply tsum_congr
    intro x
    by_cases hx : x.val ∈ H t <;> simp [hx]
  have hfinite : (∫⁻t, L t ∂ν) < ∞ := by
    calc
      _ = ∑'x : support m, m x.val * ν {t | x.val ∈ H t} := by
        rw [show (∫⁻t, L t ∂ν) =
          ∫⁻t, ∑'x : support m, ({t | x.val ∈ H t}).indicator (fun _ => m x.val) t ∂ν from rfl,
          lintegral_tsum]
        · exact tsum_congr fun x => lintegral_indicator_const (hsection x.val) _
        · intro x
          exact (measurable_const.indicator (hsection x.val)).aemeasurable
      _ ≤ ∑'x : support m, (m x.val ^ 2 + a x.val ^ 2) := by
        apply ENNReal.tsum_le_tsum
        intro x
        exact (mul_le_mul_right (hincidence x.val) (m x.val)).trans
          (ennreal_mul_le_sq_add_sq (m x.val) (a x.val))
      _ = (∑'x : support m, m x.val ^ 2) + ∑'x : support m, a x.val ^ 2 :=
        ENNReal.tsum_add
      _ ≤ (∑'x, m x ^ 2) + ∑'x, a x ^ 2 := add_le_add
        (ENNReal.tsum_comp_le_tsum_of_injective
          (f := fun x : support m => (x.val : X)) Subtype.val_injective (fun x => m x ^ 2))
        (ENNReal.tsum_comp_le_tsum_of_injective
          (f := fun x : support m => (x.val : X)) Subtype.val_injective (fun x => a x ^ 2))
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨hm.lt_top, ha.lt_top⟩
  filter_upwards [ae_lt_top hL hfinite.ne] with t ht
  rwa [hmass]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoareaLevels ===
section
open Set MeasureTheory Metric Function
open scoped ENNReal NNReal
namespace CircleDomainRigidity
public def finiteLevelUnion {X J Λ : Type*} (H : Λ → ℝ → Set X) (labels : J → Λ)
    (θ : J → ℝ) : Set X :=
  ⋃ j, H (labels j) (θ j)
theorem ae_finite_hausdorffMeasure_level_union
    {Y J Λ : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Fintype J]
    (μ : Measure ℝ) [SigmaFinite μ] (A : Λ → ℝ → Set Y) (labels : J → Λ)
    (hfinite : ∀ l, ∀ᵐ t ∂μ, (μH[1] : Measure Y) (A l t) < ∞) :
    ∀ᵐ θ ∂Measure.pi (fun _ : J => μ),
      (μH[1] : Measure Y) (finiteLevelUnion A labels θ) < ∞ := by
  have hcoordinate (j : J) : ∀ᵐ θ ∂Measure.pi (fun _ : J => μ),
      (μH[1] : Measure Y) (A (labels j) (θ j)) < ∞ :=
    (Measure.quasiMeasurePreserving_eval (fun _ : J => μ) j).ae (hfinite (labels j))
  filter_upwards [ae_all_iff.mpr hcoordinate] with θ hθ
  apply lt_of_le_of_lt (measure_iUnion_le _)
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun j _ => hθ j)
theorem ae_finite_physical_levels_of_planar_coarea
    {Y ι : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Fintype ι]
    (hcoarea : PlanarScalarCoarea)
    (D : ι → Set ℂ) (f : ι → ℂ → ℝ) (χ : ι → ℂ → Y) (K : ι → ℝ≥0)
    (hD : ∀ i, IsOpen (D i)) (hf : ∀ i, ContDiffOn ℝ 1 (f i) (D i))
    (hχ : ∀ i, LipschitzWith (K i) (χ i))
    (harea : ∀ i, volume (D i) < ∞)
    (henergy : ∀ i, (∫⁻ z in D i, ENNReal.ofReal (‖fderiv ℝ (f i) z‖ ^ 2)) < ∞)
    (A : ℝ → Set Y)
    (hcover : ∀ t, A t ⊆ ⋃ i, χ i ''
      (D i ∩ {z | (f i z : UnitAddCircle) = (t : UnitAddCircle)})) :
    ∀ᵐ (t : ℝ) ∂volume.restrict (Ico (0 : ℝ) 1), (μH[1] : Measure Y) (A t) < ∞ := by
  have hlength (i : ι) := ae_finite_planar_mod_one_levels
    (hcoarea (D i) (hD i) (f i) (hf i)) (harea i) (henergy i)
  filter_upwards [ae_all_iff.mpr hlength] with t ht
  apply lt_of_le_of_lt (measure_mono (hcover t))
  apply lt_of_le_of_lt (measure_iUnion_le _)
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  apply lt_of_le_of_lt ((hχ i).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) _)
  simpa only [ENNReal.rpow_one] using ENNReal.mul_lt_top ENNReal.coe_lt_top (ht i)
theorem ae_level_topology_of_planar_coarea
    {X Y ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [Fintype ι]
    (hcoarea : PlanarScalarCoarea)
    (π : Y → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    {G : Set Y} (hG : IsOpen G) {B : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B) (hdust : π '' Gᶜ ⊆ B)
    (D : ι → Set ℂ) (f : ι → ℂ → ℝ) (χ : ι → ℂ → Y) (K : ι → ℝ≥0)
    (hD : ∀ i, IsOpen (D i)) (hf : ∀ i, ContDiffOn ℝ 1 (f i) (D i))
    (hχ : ∀ i, LipschitzWith (K i) (χ i))
    (harea : ∀ i, volume (D i) < ∞)
    (henergy : ∀ i, (∫⁻ z in D i, ENNReal.ofReal (‖fderiv ℝ (f i) z‖ ^ 2)) < ∞)
    (H : ℝ → Set X) (hH : ∀ t, IsCompact (H t))
    (hcover : ∀ t, (π ⁻¹' H t) ∩ G ⊆ ⋃ i, χ i ''
      (D i ∩ {z | (f i z : UnitAddCircle) = (t : UnitAddCircle)})) :
    ∀ᵐ (t : ℝ) ∂volume.restrict (Ico (0 : ℝ) 1),
      HasFiniteLargeContinuumBound (H t) ∧
        {C : Set (H t) | (∃ x, C = connectedComponent x) ∧ C.Nontrivial}.Countable ∧
        ∀ C : Set (H t), IsCompact C → IsConnected C → LocallyConnectedSpace C := by
  filter_upwards [ae_finite_physical_levels_of_planar_coarea hcoarea D f χ K
    hD hf hχ harea henergy (fun t => (π ⁻¹' H t) ∩ G) hcover] with t ht
  exact level_topology_of_finite_physical_length π hπ hsurj hfiber
    hG hB hTD hdust (hH t) ht
theorem ae_finite_level_union_topology_of_planar_coarea
    {X Y J Λ ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [Fintype J] [Fintype ι]
    (hcoarea : PlanarScalarCoarea)
    (π : Y → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    {G : Set Y} (hG : IsOpen G) {B : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B) (hdust : π '' Gᶜ ⊆ B)
    (D : Λ → ι → Set ℂ) (f : Λ → ι → ℂ → ℝ)
    (χ : Λ → ι → ℂ → Y) (K : Λ → ι → ℝ≥0)
    (hD : ∀ l i, IsOpen (D l i))
    (hf : ∀ l i, ContDiffOn ℝ 1 (f l i) (D l i))
    (hχ : ∀ l i, LipschitzWith (K l i) (χ l i))
    (harea : ∀ l i, volume (D l i) < ∞)
    (henergy : ∀ l i,
      (∫⁻ z in D l i, ENNReal.ofReal (‖fderiv ℝ (f l i) z‖ ^ 2)) < ∞)
    (H : Λ → ℝ → Set X) (hH : ∀ l t, IsCompact (H l t))
    (hcover : ∀ l t, (π ⁻¹' H l t) ∩ G ⊆ ⋃ i, χ l i ''
      (D l i ∩ {z | (f l i z : UnitAddCircle) = (t : UnitAddCircle)}))
    (labels : J → Λ) :
    ∀ᵐ θ ∂Measure.pi (fun _ : J => volume.restrict (Ico (0 : ℝ) 1)),
      (μH[1] : Measure Y) ((π ⁻¹' finiteLevelUnion H labels θ) ∩ G) < ∞ ∧
      HasFiniteLargeContinuumBound (finiteLevelUnion H labels θ) ∧
      {C : Set (finiteLevelUnion H labels θ) |
        (∃ x, C = connectedComponent x) ∧ C.Nontrivial}.Countable ∧
      ∀ C : Set (finiteLevelUnion H labels θ),
        IsCompact C → IsConnected C → LocallyConnectedSpace C := by
  have hlength (l : Λ) := ae_finite_physical_levels_of_planar_coarea hcoarea
    (D l) (f l) (χ l) (K l) (hD l) (hf l) (hχ l) (harea l) (henergy l)
    (fun t => (π ⁻¹' H l t) ∩ G) (hcover l)
  filter_upwards [ae_finite_hausdorffMeasure_level_union
    (volume.restrict (Ico (0 : ℝ) 1))
    (fun l t => (π ⁻¹' H l t) ∩ G) labels hlength] with θ hθ
  have hphysical : (μH[1] : Measure Y)
      ((π ⁻¹' finiteLevelUnion H labels θ) ∩ G) < ∞ := by
    simpa only [finiteLevelUnion, preimage_iUnion, iUnion_inter] using hθ
  have hcompact : IsCompact (finiteLevelUnion H labels θ) :=
    isCompact_iUnion (fun j => hH (labels j) (θ j))
  exact ⟨hphysical, level_topology_of_finite_physical_length π hπ hsurj hfiber
    hG hB hTD hdust hcompact hphysical⟩
theorem weighted_level_bound_of_planar_coarea
    {S : Type*} [Countable S]
    (hcoarea : WeightedPlanarScalarCoarea) {D : Set ℂ} (hD : IsOpen D)
    {f q : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (hq : Measurable q) (hq0 : ∀ z, 0 ≤ q z)
    (hq2 : (∫⁻ z in D, ENNReal.ofReal (q z ^ 2)) < ∞)
    (hf2 : (∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) < ∞)
    (E : S → Set ℝ) (m a : S → ℝ)
    (hE : ∀ s, MeasurableSet (E s)) (hm : ∀ s, 0 ≤ m s) (ha : ∀ s, 0 ≤ a s)
    (hband : ∀ s, (volume.restrict (Ico (0 : ℝ) 1)) (E s) ≤ ENNReal.ofReal (a s))
    (hm2 : Summable (fun s => m s ^ 2)) (ha2 : Summable (fun s => a s ^ 2)) :
    (∫⁻ t in Ico (0 : ℝ) 1,
      (weightedCircleLevelLength D f (fun z => ENNReal.ofReal (q z)) t +
        weightedBandIncidence E m t)) ≤
      (∫⁻ z in D, ENNReal.ofReal (q z) * ENNReal.ofReal ‖fderiv ℝ f z‖) +
        ENNReal.ofReal (∑' s, m s * a s) ∧
    (∫⁻ t in Ico (0 : ℝ) 1,
      (weightedCircleLevelLength D f (fun z => ENNReal.ofReal (q z)) t +
        weightedBandIncidence E m t)) < ∞ := by
  obtain ⟨hmeas, heq, hfinite, _⟩ :=
    weighted_circle_coarea_of_finite_energy hcoarea hD hf hq hq0 hq2 hf2
  have hbound := lintegral_weightedBandIncidence_le
    (volume.restrict (Ico (0 : ℝ) 1)) E m a hE hm ha hband hm2 ha2
  have htotal : (∫⁻ t in Ico (0 : ℝ) 1,
      (weightedCircleLevelLength D f (fun z => ENNReal.ofReal (q z)) t +
        weightedBandIncidence E m t)) ≤
      (∫⁻ z in D, ENNReal.ofReal (q z) * ENNReal.ofReal ‖fderiv ℝ f z‖) +
        ENNReal.ofReal (∑' s, m s * a s) := by
    rw [lintegral_add_left' hmeas, heq]
    exact add_le_add le_rfl hbound
  refine ⟨htotal, htotal.trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ENNReal.ofReal_lt_top⟩)⟩
  rwa [← heq]
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteLevelPayments ===
section
open Set Function MeasureTheory
open scoped ENNReal
namespace CircleDomainRigidity
theorem ae_finite_lintegral_level_union
    {X T J Λ : Type*} [MeasurableSpace X] [MeasurableSpace T] [Fintype J]
    (μ : Measure X) (ν : Measure T) [SigmaFinite ν]
    (A : Λ → T → Set X) (g : X → ℝ≥0∞) (labels : J → Λ)
    (hfinite : ∀l, ∀ᵐt ∂ν, (∫⁻x in A l t, g x ∂μ) < ∞) :
    ∀ᵐθ ∂Measure.pi (fun _ : J => ν),
      (∫⁻x in ⋃j, A (labels j) (θ j), g x ∂μ) < ∞ := by
  have hcoordinate (j : J) : ∀ᵐθ ∂Measure.pi (fun _ : J => ν),
      (∫⁻x in A (labels j) (θ j), g x ∂μ) < ∞ :=
    (Measure.quasiMeasurePreserving_eval (fun _ : J => ν) j).ae (hfinite (labels j))
  filter_upwards [ae_all_iff.mpr hcoordinate] with θ hθ
  apply lt_of_le_of_lt (lintegral_iUnion_le _ _)
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun j _ => hθ j
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SimpleArcDomainDensity ===
section
open Set Function
open scoped Topology
namespace CircleDomainRigidity
theorem simple_arc_domain_preimage_dense
    {X : Type*} [TopologicalSpace X] {U B : Set X}
    (hB : IsTotallyDisconnected B) (hBU : Bᶜ ⊆ U)
    (γ : unitInterval → X) (hγ : Continuous γ) (hinj : Injective γ) :
    Dense (γ ⁻¹' U) := by
  apply dense_of_exists_between
  intro a b hab
  by_contra hn
  push Not at hn
  have hsub : γ '' Ioo a b ⊆ B := by
    rintro z ⟨t, ht, rfl⟩
    by_contra htB
    exact hn t (hBU htB) ht
  have hsingle := hB (γ '' Ioo a b) hsub
    (isPreconnected_Ioo.image γ hγ.continuousOn)
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  have heq : γ c = γ d := hsingle ⟨c, ⟨hac, hcb⟩, rfl⟩
    ⟨d, ⟨hac.trans hcd, hdb⟩, rfl⟩
  exact hcd.ne (hinj heq)
theorem simple_arc_point_mem_closure_domain
    {X : Type*} [TopologicalSpace X] {U B : Set X}
    (hB : IsTotallyDisconnected B) (hBU : Bᶜ ⊆ U)
    (γ : unitInterval → X) (hγ : Continuous γ) (hinj : Injective γ) (t : unitInterval) :
    γ t ∈ closure (range γ ∩ U) := by
  have hd := simple_arc_domain_preimage_dense hB hBU γ hγ hinj
  have ht : t ∈ closure (γ ⁻¹' U) := by rw [hd.closure_eq]; trivial
  have him := image_closure_subset_closure_image hγ ⟨t, ht, rfl⟩
  apply closure_mono (fun z hz => ?_) him
  obtain ⟨s, hs, rfl⟩ := hz
  exact ⟨mem_range_self s, hs⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ArcBoundaryPayment ===
section
open Set Function Filter
open scoped Topology
namespace CircleDomainRigidity
theorem trace_payment_of_domain_closure
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S U : Set X} (hSU : S ⊆ U) {x y : X}
    (hx : x ∈ closure S) (hy : y ∈ closure S)
    (u : X → ℝ) {a b A : ℝ}
    (ha : Tendsto u (𝓝[U] x) (𝓝 a)) (hb : Tendsto u (𝓝[U] y) (𝓝 b))
    (hpay : ∀p ∈ S, ∀q ∈ S, |u p - u q| ≤ A) : |a - b| ≤ A := by
  obtain ⟨p, hp, hpx⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨q, hq, hqy⟩ := mem_closure_iff_seq_limit.mp hy
  have hpU : Tendsto p atTop (𝓝[U] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpx, Eventually.of_forall (fun n => hSU (hp n))⟩
  have hqU : Tendsto q atTop (𝓝[U] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqy, Eventually.of_forall (fun n => hSU (hq n))⟩
  have hlim : Tendsto (fun n => |u (p n) - u (q n)|) atTop (𝓝 |a - b|) :=
    ((ha.comp hpU).sub (hb.comp hqU)).abs
  exact le_of_tendsto hlim (Eventually.of_forall (fun n => hpay _ (hp n) _ (hq n)))
theorem simple_arc_boundary_payment
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {U B : Set X} (hB : IsTotallyDisconnected B) (hBU : Bᶜ ⊆ U)
    {x y : X} (γ : Path x y) (hinj : Injective γ)
    (u : X → ℝ) {a b A : ℝ}
    (ha : Tendsto u (𝓝[U] x) (𝓝 a)) (hb : Tendsto u (𝓝[U] y) (𝓝 b))
    (hpay : ∀p ∈ range γ ∩ U, ∀q ∈ range γ ∩ U, |u p - u q| ≤ A) :
    |a - b| ≤ A := by
  apply trace_payment_of_domain_closure inter_subset_right ?_ ?_ u ha hb hpay
  · simpa only [γ.source] using
      simple_arc_point_mem_closure_domain hB hBU γ γ.continuous hinj 0
  · simpa only [γ.target] using
      simple_arc_point_mem_closure_domain hB hBU γ γ.continuous hinj 1
end CircleDomainRigidity
end
-- === MOD: OAI.Analysis.CircleDomains.Probability.LevelPaymentMeasure ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public def levelPaymentMeasure {X Y : Type*} [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (π : Y → X) (G : Set Y) (H : Set X) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) : Measure X :=
  (((μH[1] : Measure Y).restrict (G ∩ π ⁻¹' H)).withDensity g).map π +
    (atomicBoundaryMeasure m).restrict H
theorem levelPaymentMeasure_finite {X Y : Type*}
    [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (π : Y → X) (hπ : Measurable π) (G : Set Y) (H : Set X)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (hg : (∫⁻y in G ∩ π ⁻¹' H, g y ∂(μH[1] : Measure Y)) < ∞)
    (hm : atomicBoundaryMeasure m H < ∞) :
    IsFiniteMeasure (levelPaymentMeasure π G H g m) := by
  constructor
  rw [levelPaymentMeasure, Measure.add_apply, Measure.map_apply hπ MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_apply_univ, setLIntegral_univ]
  exact ENNReal.add_lt_top.mpr ⟨hg, hm⟩
theorem levelPaymentMeasure_free_null {X Y : Type*}
    [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (π : Y → X) (hπ : Measurable π) {G : Set Y} {U B H F : Set X}
    (hF : MeasurableSet F)
    (hπG : MapsTo π G U) (hUB : Disjoint U B) (hFB : F ⊆ B)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (hm : ∀x ∈ F, m x = 0) :
    levelPaymentMeasure π G H g m F = 0 := by
  have he : π ⁻¹' F ∩ (G ∩ π ⁻¹' H) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hyF, hyG, _⟩
    exact Set.disjoint_left.mp hUB (hπG hyG) (hFB hyF)
  have hphysical : (((μH[1] : Measure Y).restrict (G ∩ π ⁻¹' H)).withDensity g).map π F = 0 := by
    rw [Measure.map_apply hπ hF, withDensity_apply _ (hF.preimage hπ),
      Measure.restrict_restrict (hF.preimage hπ), he, Measure.restrict_empty, lintegral_zero_measure]
  have hatomic : (atomicBoundaryMeasure m).restrict H F = 0 := by
    apply le_antisymm ?_ bot_le
    calc
      _ ≤ atomicBoundaryMeasure m F := Measure.restrict_apply_le _ _
      _ = 0 := atomicBoundaryMeasure_null m hF hm
  rw [levelPaymentMeasure, Measure.add_apply, hphysical, hatomic, zero_add]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SimpleArcLength ===
section
open Set Function MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem simple_arc_edist_le_length_Ioc
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : PathTime → X) {s : Set PathTime} (hs : OrdConnected s)
    (hf : ContinuousOn f s) {a b : PathTime} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≤ b) : edist (f b) (f a) ≤ (μH[1] : Measure X) (f '' Ioc a b) := by
  let : NullSingletonClass (μH[1] : Measure X) :=
    Measure.nullSingletonClass_hausdorff X (by norm_num)
  have hsub : Icc a b ⊆ s := hs.out ha hb
  have hc : IsPreconnected (f '' Icc a b) :=
    isPreconnected_Icc.image f (hf.mono hsub)
  have hd := dist_le_hausdorffMeasure_one_of_preconnected hc
    (mem_image_of_mem f (left_mem_Icc.mpr hab))
    (mem_image_of_mem f (right_mem_Icc.mpr hab))
  rw [edist_dist]
  apply hd.trans
  have hi : f '' Icc a b ⊆ insert (f a) (f '' Ioc a b) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl (congrArg f h.symm)
    · exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩
  calc
    _ ≤ (μH[1] : Measure X) (insert (f a) (f '' Ioc a b)) := measure_mono hi
    _ ≤ (μH[1] : Measure X) {f a} + (μH[1] : Measure X) (f '' Ioc a b) :=
      measure_union_le _ _
    _ = _ := by rw [measure_singleton, zero_add]
theorem simple_arc_variation_le_length
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : PathTime → X) {s : Set PathTime} (hs : OrdConnected s)
    (hf : ContinuousOn f s) (hinj : InjOn f s) :
    eVariationOn f s ≤ (μH[1] : Measure X) (f '' s) := by
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  let A : ℕ → Set X := fun i => f '' Ioc (u i) (u (i + 1))
  have hA (i : ℕ) : MeasurableSet (A i) := by
    have hsub : Icc (u i) (u (i + 1)) ⊆ s := hs.out (hus i) (hus (i + 1))
    have hcompact : IsCompact (f '' Icc (u i) (u (i + 1))) :=
      isCompact_Icc.image_of_continuousOn (hf.mono hsub)
    have he : A i = f '' Icc (u i) (u (i + 1)) \ {f (u i)} := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, Ioc_subset_Icc_self ht, rfl⟩, ?_⟩
        intro heq
        exact ht.1.ne' (hinj (hsub (Ioc_subset_Icc_self ht)) (hus i) heq)
      · rintro ⟨⟨t, ht, rfl⟩, hne⟩
        refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
        intro heq
        exact hne (congrArg f heq.symm)
    rw [he]
    exact hcompact.isClosed.measurableSet.diff (measurableSet_singleton _)
  have hdis : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ ⟨v, hv, heq⟩
    have hts : t ∈ s := hs.out (hus i) (hus (i + 1)) (Ioc_subset_Icc_self ht)
    have hvs : v ∈ s := hs.out (hus j) (hus (j + 1)) (Ioc_subset_Icc_self hv)
    have htv : t = v := hinj hts hvs heq.symm
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (not_lt_of_ge (ht.2.trans (hu (Nat.succ_le_of_lt hij)))) (htv ▸ hv.1)
    · exact (not_lt_of_ge (hv.2.trans (hu (Nat.succ_le_of_lt hji)))) (htv.symm ▸ ht.1)
  calc
    _ ≤ ∑ i ∈ Finset.range n, (μH[1] : Measure X) (A i) := by
      apply Finset.sum_le_sum
      intro i _
      exact simple_arc_edist_le_length_Ioc f hs hf (hus i) (hus (i + 1))
        (hu (Nat.le_succ i))
    _ = (μH[1] : Measure X) (⋃ i ∈ Finset.range n, A i) := by
      rw [measure_biUnion_finset (fun i _ j _ hij => hdis hij) (fun i _ => hA i)]
    _ ≤ (μH[1] : Measure X) (f '' s) := by
      apply measure_mono
      intro x hx
      obtain ⟨i, _, t, ht, rfl⟩ := mem_iUnion₂.mp hx
      exact ⟨t, hs.out (hus i) (hus (i + 1)) (Ioc_subset_Icc_self ht), rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PathHausdorffLength ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_small_dyadic_images {X : Type*} [MetricSpace X]
    (γ : C(PathTime, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ i : Fin (2 ^ n),
      ediam (γ '' Icc (dyadicLeft n i) (dyadicRight n i)) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) ε hε
  have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hz : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hp)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hz).2 δ hδ).exists
  refine ⟨n, fun i => ediam_le ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hd ((dyadicCell_dist_le n i hs ht).trans_lt hn)).le
theorem path_hausdorff_length_le_variation {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (γ : C(PathTime, X)) :
    (μH[1] : Measure X) (range γ) ≤ eVariationOn γ univ := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  choose k hk using fun n => exists_small_dyadic_images γ (hr n)
  let A : ∀ n : ℕ, Fin (2 ^ k n) → Set X :=
    fun n i => γ '' Icc (dyadicLeft (k n) i) (dyadicRight (k n) i)
  have hcover (n : ℕ) : range γ ⊆ ⋃ i, A n i := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := exists_dyadicCell_mem (k n) t
    exact mem_iUnion.mpr ⟨i, t, hi, rfl⟩
  have hrad : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    simpa only [r, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
  apply (Measure.hausdorffMeasure_le_liminf_sum 1 (range γ)
    (fun n => ENNReal.ofReal (r n)) hrad A
    (Eventually.of_forall hk) (Eventually.of_forall hcover)).trans
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  filter_upwards [] with n
  simp only [ENNReal.rpow_one]
  calc
    ∑ i, ediam (A n i) ≤
        ∑ i : Fin (2 ^ k n), eVariationOn γ (Icc (dyadicLeft (k n) i) (dyadicRight (k n) i)) := by
      apply Finset.sum_le_sum
      intro i _
      apply ediam_le
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      exact eVariationOn.edist_le γ hs ht
    _ = _ := sum_dyadic_variations γ (k n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SimpleArcOccupation ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem arc_variation_eq_hausdorff_interval
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : C(PathTime, X)) {a b : PathTime} (hab : a ≤ b)
    (hinj : InjOn γ (Icc a b)) :
    eVariationOn γ (Icc a b) = (μH[1] : Measure X) (γ '' Icc a b) := by
  apply le_antisymm
  · exact simple_arc_variation_le_length γ ordConnected_Icc γ.continuous.continuousOn hinj
  · have h := path_hausdorff_length_le_variation (γ.comp (timeClip a b))
    rw [variation_timeClip γ hab] at h
    convert h using 1
    congr 1
    rw [ContinuousMap.coe_comp, range_comp, range_timeClip hab]
theorem simple_arc_length_measure
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : RectifiablePath X) (hinj : Injective γ.val) :
    pathLengthMeasure γ = (μH[1] : Measure X).comap γ.val := by
  have he : MeasurableEmbedding γ.val := γ.val.continuous.isClosedEmbedding hinj |>.measurableEmbedding
  apply Measure.ext_of_Icc
  intro a b hab
  rw [pathLengthMeasure_Icc γ hab, he.comap_apply]
  exact arc_variation_eq_hausdorff_interval γ.val hab hinj.injOn
theorem simple_arc_occupation
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : RectifiablePath X) (hinj : Injective γ.val) :
    pathOccupation γ = (μH[1] : Measure X).restrict (range γ.val) := by
  have he : MeasurableEmbedding γ.val := γ.val.continuous.isClosedEmbedding hinj |>.measurableEmbedding
  rw [pathOccupation, simple_arc_length_measure γ hinj]
  exact he.map_comap _
theorem simple_arc_weighted_cost
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : RectifiablePath X) (hinj : Injective γ.val) (g : X → ℝ≥0∞) :
    (∫⁻x, g x ∂pathOccupation γ) = ∫⁻x in range γ.val, g x ∂(μH[1] : Measure X) := by
  rw [simple_arc_occupation γ hinj]
theorem simple_arc_rectifiable_of_finite_length
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : C(PathTime, X)) (hinj : Injective γ)
    (hlen : (μH[1] : Measure X) (range γ) < ∞) : BoundedVariationOn γ univ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (simple_arc_variation_le_length γ ordConnected_univ
    γ.continuous.continuousOn hinj.injOn)
  simpa only [image_univ] using hlen
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.DisjointArcLengths ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem simple_arc_Ioc_image_measurable
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Set PathTime} (f : PathTime → X) (hf : ContinuousOn f V) (hinj : InjOn f V)
    {a b : PathTime} (hab : a ≤ b) (hsub : Icc a b ⊆ V) :
    MeasurableSet (f '' Ioc a b) := by
  have hcompact : IsCompact (f '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (hf.mono hsub)
  have he : f '' Ioc a b = f '' Icc a b \ {f a} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, Ioc_subset_Icc_self ht, rfl⟩, ?_⟩
      intro heq
      exact ht.1.ne' (hinj (hsub (Ioc_subset_Icc_self ht))
        (hsub (left_mem_Icc.mpr hab)) heq)
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
      intro heq
      exact hne (congrArg f heq.symm)
  rw [he]
  exact hcompact.isClosed.measurableSet.diff (measurableSet_singleton _)
theorem simple_arc_variation_le_Ioc_image
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Set PathTime} (f : PathTime → X) (hf : ContinuousOn f V) (hinj : InjOn f V)
    {a b : PathTime} (_hab : a ≤ b) (hsub : Icc a b ⊆ V) :
    eVariationOn f (Icc a b) ≤ (μH[1] : Measure X) (f '' Ioc a b) := by
  let : NullSingletonClass (μH[1] : Measure X) :=
    Measure.nullSingletonClass_hausdorff X (by norm_num)
  have hi : f '' Icc a b ⊆ {f a} ∪ (f '' Ioc a b) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl (congrArg f h.symm)
    · exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩
  calc
    _ ≤ (μH[1] : Measure X) (f '' Icc a b) :=
      simple_arc_variation_le_length f ordConnected_Icc (hf.mono hsub) (hinj.mono hsub)
    _ ≤ (μH[1] : Measure X) ({f a} ∪ (f '' Ioc a b)) := measure_mono hi
    _ ≤ (μH[1] : Measure X) {f a} + (μH[1] : Measure X) (f '' Ioc a b) := measure_union_le _ _
    _ = _ := by rw [measure_singleton, zero_add]
theorem sum_disjoint_arc_variations_le {ι X : Type*} [Fintype ι]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Set PathTime} (f : PathTime → X) (hf : ContinuousOn f V) (hinj : InjOn f V)
    (a b : ι → PathTime) (hab : ∀ i, a i ≤ b i)
    (hsub : ∀ i, Icc (a i) (b i) ⊆ V)
    (hdis : Pairwise (fun i j => Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)))) :
    (∑ i, eVariationOn f (Icc (a i) (b i))) ≤ (μH[1] : Measure X) (f '' V) := by
  have himdis : Pairwise (fun i j => Disjoint
      (f '' Ioc (a i) (b i)) (f '' Ioc (a j) (b j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, heq⟩
    have hts := hinj (hsub i (Ioc_subset_Icc_self ht)) (hsub j (Ioc_subset_Icc_self hs)) heq.symm
    exact Set.disjoint_left.mp (hdis hij) ht (hts.symm ▸ hs)
  calc
    _ ≤ ∑ i, (μH[1] : Measure X) (f '' Ioc (a i) (b i)) :=
      Finset.sum_le_sum (fun i _ => simple_arc_variation_le_Ioc_image f hf hinj (hab i) (hsub i))
    _ = (μH[1] : Measure X) (⋃ i, f '' Ioc (a i) (b i)) := by
      rw [measure_iUnion himdis (fun i => simple_arc_Ioc_image_measurable f hf hinj (hab i) (hsub i)),
        tsum_fintype]
    _ ≤ _ := measure_mono (iUnion_subset fun i => image_mono (Ioc_subset_Icc_self.trans (hsub i)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ArcImageMeasures ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem arc_image_Icc_ae_eq_Ioc {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NullSingletonClass μ] (f : PathTime → X) (a b : PathTime) :
    f '' Icc a b =ᵐ[μ] f '' Ioc a b := by
  filter_upwards [μ.ae_ne (f a)] with x hx
  apply propext
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
    intro heq
    exact hx (congrArg f heq.symm)
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, Ioc_subset_Icc_self ht, rfl⟩
theorem sum_disjoint_arc_image_measures_le {ι X : Type*} [Fintype ι]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [NullSingletonClass μ]
    {V : Set PathTime} (f : PathTime → X) (hf : ContinuousOn f V) (hinj : InjOn f V)
    (a b : ι → PathTime) (hab : ∀ i, a i ≤ b i)
    (hsub : ∀ i, Icc (a i) (b i) ⊆ V)
    (hdis : Pairwise (fun i j => Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)))) :
    (∑ i, μ.restrict (f '' Icc (a i) (b i))) ≤ μ.restrict (f '' V) := by
  have himdis : Pairwise (fun i j => Disjoint
      (f '' Ioc (a i) (b i)) (f '' Ioc (a j) (b j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, heq⟩
    have hts := hinj (hsub i (Ioc_subset_Icc_self ht)) (hsub j (Ioc_subset_Icc_self hs)) heq.symm
    exact Set.disjoint_left.mp (hdis hij) ht (hts.symm ▸ hs)
  calc
    _ = ∑ i, μ.restrict (f '' Ioc (a i) (b i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Measure.restrict_congr_set (arc_image_Icc_ae_eq_Ioc μ f (a i) (b i))
    _ = μ.restrict (⋃ i, f '' Ioc (a i) (b i)) := by
      rw [Measure.restrict_iUnion himdis
        (fun i => simple_arc_Ioc_image_measurable f hf hinj (hab i) (hsub i)),
        Measure.sum_fintype]
    _ ≤ _ := Measure.restrict_mono
      (iUnion_subset fun i => image_mono (Ioc_subset_Icc_self.trans (hsub i))) le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PartialSimpleArcLength ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
theorem partial_simple_arc_dyadic_sum_le
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {V : Set PathTime} (f : PathTime → Y) (hf : ContinuousOn f V) (hinj : InjOn f V)
    (n : ℕ) :
    (∑ i : Fin (2 ^ n), if Icc (dyadicLeft n i) (dyadicRight n i) ⊆ V then
      eVariationOn f (Icc (dyadicLeft n i) (dyadicRight n i)) else 0) ≤
      (μH[1] : Measure Y) (f '' V) := by
  let J := {i : Fin (2 ^ n) | Icc (dyadicLeft n i) (dyadicRight n i) ⊆ V}
  have hdis : Pairwise (fun i j : J => Disjoint
      (Ioc (dyadicLeft n i.val) (dyadicRight n i.val))
      (Ioc (dyadicLeft n j.val) (dyadicRight n j.val))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t ht hs
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have hsep : dyadicRight n i.val ≤ dyadicLeft n j.val :=
        dyadicReal_mono n (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (ht.2.trans hsep)) hs.1
    · have hsep : dyadicRight n j.val ≤ dyadicLeft n i.val :=
        dyadicReal_mono n (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (hs.2.trans hsep)) ht.1
  have h := sum_disjoint_arc_variations_le f hf hinj
    (fun i : J => dyadicLeft n i.val) (fun i : J => dyadicRight n i.val)
    (fun i => dyadicLeft_le_right n i.val) (fun i => i.property) hdis
  have he : (∑ i : J, eVariationOn f (Icc (dyadicLeft n i.val) (dyadicRight n i.val))) =
      ∑ i : Fin (2 ^ n), if Icc (dyadicLeft n i) (dyadicRight n i) ⊆ V then
        eVariationOn f (Icc (dyadicLeft n i) (dyadicRight n i)) else 0 := by
    simpa only [tsum_fintype, J, Set.indicator_apply, Set.mem_ofPred_eq] using
      tsum_subtype J (fun i => eVariationOn f (Icc (dyadicLeft n i) (dyadicRight n i)))
  rwa [he] at h
theorem physicalValue_path_continuousOn
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
    (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) :
    ContinuousOn (physicalValue e y₀ ∘ γ) (γ ⁻¹' U) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h : Continuous (fun t : γ ⁻¹' U => (e.symm ⟨γ t.val, t.property⟩).val) :=
    continuous_subtype_val.comp (e.symm.continuous.comp
      ((γ.continuous.comp continuous_subtype_val).subtype_mk _))
  apply h.congr
  intro t
  change (e.symm ⟨γ t.val, t.property⟩).val = physicalValue e y₀ (γ t.val)
  rw [physicalValue, dif_pos (show γ t.val ∈ U from t.property)]
theorem physicalValue_path_injOn
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
    (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) (hγ : Injective γ) :
    InjOn (physicalValue e y₀ ∘ γ) (γ ⁻¹' U) := by
  intro s hs t ht heq
  change γ s ∈ U at hs
  change γ t ∈ U at ht
  apply hγ
  simp only [Function.comp_apply, physicalValue, dif_pos hs, dif_pos ht] at heq
  have hsub : e.symm ⟨γ s, hs⟩ = e.symm ⟨γ t, ht⟩ := Subtype.ext heq
  exact congrArg Subtype.val (e.symm.injective hsub)
theorem physicalSubpath_variation_eq_value
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
    (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) {a b : PathTime}
    (hab : a ≤ b) (hγ : γ ∈ pathsInsideOn U a b) :
    eVariationOn (physicalSubpath e hab ⟨γ, hγ⟩) univ =
      eVariationOn (physicalValue e y₀ ∘ γ) (Icc a b) := by
  have he : (physicalSubpath e hab ⟨γ, hγ⟩ : PathTime → Y) =
      (physicalValue e y₀ ∘ γ) ∘ timeClip a b := by
    funext t
    have ht : timeClip a b t ∈ Icc a b := by
      rw [← range_timeClip hab]
      exact mem_range_self t
    simp only [Function.comp_apply, physicalSubpath, ContinuousMap.coe_mk,
      physicalValue, dif_pos (hγ ht)]
  rw [he, eVariationOn.comp_eq_of_monotoneOn _ _
    ((monotone_timeClip a b).monotoneOn univ), image_univ, range_timeClip hab]
theorem simple_quotient_arc_physical_length_le
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
    (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) (hγ : Injective γ) :
    physicalDomainLength e y₀ γ ≤
      (μH[1] : Measure Y) ((physicalValue e y₀ ∘ γ) '' (γ ⁻¹' U)) := by
  apply iSup_le
  intro n
  have he : physicalStageLength e y₀ n γ =
      ∑ i : Fin (2 ^ n), if Icc (dyadicLeft n i) (dyadicRight n i) ⊆ γ ⁻¹' U then
        eVariationOn (physicalValue e y₀ ∘ γ) (Icc (dyadicLeft n i) (dyadicRight n i)) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
    · have hi' : Icc (dyadicLeft n i) (dyadicRight n i) ⊆ γ ⁻¹' U := hi
      rw [physicalDyadicLength, physicalDyadicPath_of_mem e y₀ n i γ hi,
        physicalSubpath_variation_eq_value e y₀ γ _ hi, if_pos hi']
    · have hi' : ¬ Icc (dyadicLeft n i) (dyadicRight n i) ⊆ γ ⁻¹' U := hi
      simp only [physicalDyadicLength, physicalDyadicPath, totalPhysicalSubpath,
        dif_neg hi, if_neg hi']
      exact (eVariationOn.eq_zero_iff _).mpr (fun _ _ _ _ => edist_self _)
  rw [he]
  exact partial_simple_arc_dyadic_sum_le _ (physicalValue_path_continuousOn e y₀ γ)
    (physicalValue_path_injOn e y₀ γ hγ) n
theorem simple_quotient_arc_physical_length_le_preimage
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
    (e : G ≃ₜ U) (y₀ : Y) (π : Y → X)
    (hπ : ∀y : G, π y.val = (e y).val)
    (γ : C(PathTime, X)) (hγ : Injective γ) {H : Set X} (hγH : range γ ⊆ H) :
    physicalDomainLength e y₀ γ ≤ (μH[1] : Measure Y) (π ⁻¹' H ∩ G) := by
  apply (simple_quotient_arc_physical_length_le e y₀ γ hγ).trans
  apply measure_mono
  rintro y ⟨t, ht, rfl⟩
  change γ t ∈ U at ht
  change π (physicalValue e y₀ (γ t)) ∈ H ∧ physicalValue e y₀ (γ t) ∈ G
  simp only [physicalValue, dif_pos ht]
  refine ⟨?_, (e.symm ⟨γ t, ht⟩).property⟩
  rw [hπ]
  simpa only [Homeomorph.apply_symm_apply] using hγH (mem_range_self t)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ReversedTags ===
section
open Set Function
open scoped Classical
noncomputable section
namespace CircleDomainRigidity
public def reversedTag : TagSlot → TagSlot
  | Sum.inl u => Sum.inl u
  | Sum.inr q => Sum.inr ⟨q.1, q.2.1, q.2.2.1,
      unitInterval.symm q.2.2.2.2, unitInterval.symm q.2.2.2.1⟩
theorem tagLeft_reversed (τ : TagSlot) :
    tagLeft (reversedTag τ) = unitInterval.symm (tagRight τ) := by
  cases τ with
  | inl u =>
    apply Subtype.ext
    change (1 : ℝ) = 1 - 0
    norm_num
  | inr q => rfl
theorem tagRight_reversed (τ : TagSlot) :
    tagRight (reversedTag τ) = unitInterval.symm (tagLeft τ) := by
  cases τ with
  | inl u =>
    apply Subtype.ext
    change (0 : ℝ) = 1 - 1
    norm_num
  | inr q => rfl
theorem reversedTag_tuple_excluded_iff
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (τ : TagSlot) : reversedTag τ ∈ tagTupleExcluded N ↔ τ ∈ tagTupleExcluded N := by
  cases τ with
  | inl u => rfl
  | inr q =>
    exact (active_mem_tagTupleExcluded_iff N
      ⟨q.1, q.2.1, q.2.2.1, unitInterval.symm q.2.2.2.2,
        unitInterval.symm q.2.2.2.1⟩).trans (active_mem_tagTupleExcluded_iff N q).symm
variable {X : Type*} [MetricSpace X]
public def reversedPath (γ : C(PathTime, X)) : C(PathTime, X) :=
  γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
public def reversedTaggedPath (Γ : TaggedPath X) : TaggedPath X :=
  (reversedPath Γ.1, fun k => reversedTag (Γ.2 k))
omit [MetricSpace X] in
theorem reversedTag_level_iff (H : ℕ → Set (UnitAddCircle × X)) (τ : TagSlot) (x : X) :
    (reversedTag τ, x) ∈ tagLevelGraph H ↔ (τ, x) ∈ tagLevelGraph H := by
  cases τ <;> rfl
theorem tagRules_reversed (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (Γ : TaggedPath X) (hΓ : TagRules H N Γ) : TagRules H N (reversedTaggedPath Γ) := by
  intro k
  refine ⟨?_, ?_, fun hn => (hΓ k).2.2 ((reversedTag_tuple_excluded_iff N (Γ.2 k)).mp hn)⟩
  · rcases (hΓ k).1 with hinactive | hnonconstant
    · obtain ⟨u, hu⟩ := hinactive
      change (Sum.inl u : TagSlot) = Γ.2 k at hu
      change (reversedPath Γ.1, reversedTag (Γ.2 k)) ∈ validTagShape
      rw [← hu]
      exact Or.inl ⟨u, rfl⟩
    · obtain ⟨s, t, hsl, hsr, htl, htr, hne⟩ := hnonconstant
      refine Or.inr ⟨unitInterval.symm s, unitInterval.symm t, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [reversedTaggedPath, tagLeft_reversed, unitInterval.symm_lt_symm] using hsr
      · simpa only [reversedTaggedPath, tagRight_reversed, unitInterval.symm_lt_symm] using hsl
      · simpa only [reversedTaggedPath, tagLeft_reversed, unitInterval.symm_lt_symm] using htr
      · simpa only [reversedTaggedPath, tagRight_reversed, unitInterval.symm_lt_symm] using htl
      · simpa only [reversedTaggedPath, reversedPath, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, unitInterval.symm_symm] using hne
  · intro t hl hr
    change tagLeft (reversedTag (Γ.2 k)) < t at hl
    change t < tagRight (reversedTag (Γ.2 k)) at hr
    rw [tagLeft_reversed, unitInterval.symm_lt_comm] at hl
    rw [tagRight_reversed, unitInterval.lt_symm_comm] at hr
    exact (reversedTag_level_iff H (Γ.2 k) _).mpr ((hΓ k).2.1 _ hr hl)
theorem residualTimes_reversed (B : Set X) (Γ : TaggedPath X) :
    residualTimes B (reversedTaggedPath Γ) = unitInterval.symm ⁻¹' residualTimes B Γ := by
  ext t
  change (Γ.1 (unitInterval.symm t) ∈ B ∧ ∀ k,
    t ≤ tagLeft (reversedTag (Γ.2 k)) ∨ tagRight (reversedTag (Γ.2 k)) ≤ t) ↔
    (Γ.1 (unitInterval.symm t) ∈ B ∧ ∀ k,
      unitInterval.symm t ≤ tagLeft (Γ.2 k) ∨ tagRight (Γ.2 k) ≤ unitInterval.symm t)
  simp only [tagLeft_reversed, tagRight_reversed, unitInterval.le_symm_comm,
    unitInterval.symm_le_comm, or_comm]
theorem residualImage_reversed (B : Set X) (Γ : TaggedPath X) :
    residualImage B (reversedTaggedPath Γ) = residualImage B Γ := by
  rw [residualImage, residualTimes_reversed]
  ext x
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨unitInterval.symm t, ht, hx⟩
  · rintro ⟨t, ht, hx⟩
    refine ⟨unitInterval.symm t, ?_, ?_⟩
    · simpa only [mem_preimage, unitInterval.symm_symm] using ht
    · simpa only [reversedTaggedPath, reversedPath, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, unitInterval.symm_symm] using hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ReversedResidualBounds ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem image_symm_Icc (a b : PathTime) :
    unitInterval.symm '' Icc a b = Icc (unitInterval.symm b) (unitInterval.symm a) := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨unitInterval.symm_le_symm.mpr hs.2, unitInterval.symm_le_symm.mpr hs.1⟩
  · intro ht
    refine ⟨unitInterval.symm t, ?_, unitInterval.symm_symm t⟩
    exact ⟨unitInterval.le_symm_comm.mpr ht.2, unitInterval.symm_le_comm.mpr ht.1⟩
variable {X Z : Type*} [MetricSpace X] [MeasurableSpace Z]
theorem residualIncidenceBound_reversed (B : Set X) (R : Set (Z × X)) (P : Set X)
    (ν : Measure Z) (m : X → ℝ≥0∞) (Γ : TaggedPath X) (a b : PathTime)
    (h : ResidualIncidenceBound B (Icc (unitInterval.symm b) (unitInterval.symm a)) R P ν m Γ) :
    ResidualIncidenceBound B (Icc a b) R P ν m (reversedTaggedPath Γ) := by
  unfold ResidualIncidenceBound at h ⊢
  rw [residualIncidence_eq_timeIncidence, residualToll_eq_timeToll] at h ⊢
  rw [← image_symm_Icc, timeIncidence_restrict,
    timeToll_restrict _ _ unitInterval.symm_bijective.injective] at h
  rw [residualTimes_reversed]
  exact h
theorem residualConstraintFamily_reversed (B : Set X) (R : ℕ → Set (Z × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Z) (m : ℕ → X → ℝ≥0∞)
    (Γ : TaggedPath X) (hΓ : ResidualConstraintFamily B R P ν m Γ)
    (hpoint : ∀ i x, ν i {z | (z, x) ∈ R i} ≤ m i x) :
    ResidualConstraintFamily B R P ν m (reversedTaggedPath Γ) := by
  intro i n a b
  exact residualIncidenceBound_reversed B (R i) (P i n) (ν i) (m i) Γ a.toTime b.toTime
    (residualConstraintFamily_closed B R P ν m Γ hΓ hpoint i n _ _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ReversedPhysicalLength ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
theorem symm_timeClip {a b : PathTime} (hab : a ≤ b) (t : PathTime) :
    unitInterval.symm (timeClip a b t) =
      timeClip (unitInterval.symm b) (unitInterval.symm a) (unitInterval.symm t) := by
  change unitInterval.symm (max a (min b t)) =
    max (unitInterval.symm b) (min (unitInterval.symm a) (unitInterval.symm t))
  rw [unitInterval.strictAnti_symm.antitone.map_max,
    unitInterval.strictAnti_symm.antitone.map_min, min_max_distrib_left,
    min_eq_right (unitInterval.symm_le_symm.mpr hab)]
theorem symm_dyadicLeft (n : ℕ) (i : Fin (2 ^ n)) :
    unitInterval.symm (dyadicLeft n i) = dyadicRight n i.rev := by
  have hs : i.val + (i.rev.val + 1) = 2 ^ n := by
    rw [Fin.val_rev]
    omega
  have hr : (i.val : ℝ) + ((i.rev.val + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hs
  apply Subtype.ext
  change 1 - (i.val : ℝ) / (2 : ℝ) ^ n = ((i.rev.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
  field_simp
  linarith
theorem symm_dyadicRight (n : ℕ) (i : Fin (2 ^ n)) :
    unitInterval.symm (dyadicRight n i) = dyadicLeft n i.rev := by
  have h := congrArg unitInterval.symm (symm_dyadicLeft n i.rev)
  simpa only [Fin.rev_rev, unitInterval.symm_symm] using h.symm
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
theorem pathsInsideOn_reversed_iff (γ : C(PathTime, X)) (a b : PathTime) :
    reversedPath γ ∈ pathsInsideOn U a b ↔
      γ ∈ pathsInsideOn U (unitInterval.symm b) (unitInterval.symm a) := by
  constructor
  · intro h t ht
    have hs : unitInterval.symm t ∈ Icc a b :=
      ⟨unitInterval.le_symm_comm.mpr ht.2, unitInterval.symm_le_comm.mpr ht.1⟩
    simpa only [reversedPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      unitInterval.symm_symm] using h hs
  · intro h t ht
    exact h ⟨unitInterval.symm_le_symm.mpr ht.2, unitInterval.symm_le_symm.mpr ht.1⟩
theorem physicalDyadicPath_reversed (e : G ≃ₜ U) (y₀ : Y)
    (γ : C(PathTime, X)) (n : ℕ) (i : Fin (2 ^ n)) :
    physicalDyadicPath e y₀ n i (reversedPath γ) =
      reversedPath (physicalDyadicPath e y₀ n i.rev γ) := by
  by_cases hnew : reversedPath γ ∈ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i)
  · have hold : γ ∈ pathsInsideOn U (dyadicLeft n i.rev) (dyadicRight n i.rev) := by
      simpa only [symm_dyadicRight, symm_dyadicLeft] using
        (pathsInsideOn_reversed_iff γ _ _).mp hnew
    rw [physicalDyadicPath_of_mem e y₀ n i _ hnew,
      physicalDyadicPath_of_mem e y₀ n i.rev _ hold]
    apply ContinuousMap.ext
    intro t
    change (e.symm ⟨γ (unitInterval.symm (timeClip (dyadicLeft n i) (dyadicRight n i) t)), _⟩).val =
      (e.symm ⟨γ (timeClip (dyadicLeft n i.rev) (dyadicRight n i.rev) (unitInterval.symm t)), _⟩).val
    apply congrArg Subtype.val
    apply congrArg e.symm
    apply Subtype.ext
    apply congrArg γ
    rw [symm_timeClip (dyadicLeft_le_right n i), symm_dyadicRight, symm_dyadicLeft]
  · have hold : γ ∉ pathsInsideOn U (dyadicLeft n i.rev) (dyadicRight n i.rev) := by
      intro h
      apply hnew
      apply (pathsInsideOn_reversed_iff γ _ _).mpr
      simpa only [symm_dyadicRight, symm_dyadicLeft] using h
    simp only [physicalDyadicPath, totalPhysicalSubpath, dif_neg hnew, dif_neg hold]
    rfl
theorem variation_reversedPath {Z : Type*} [MetricSpace Z] (γ : C(PathTime, Z)) :
    eVariationOn (reversedPath γ) univ = eVariationOn γ univ := by
  change eVariationOn (γ ∘ unitInterval.symm) univ = _
  rw [eVariationOn.comp_eq_of_antitoneOn γ unitInterval.symm
    (unitInterval.strictAnti_symm.antitone.antitoneOn _), image_univ,
    unitInterval.symm_bijective.surjective.range_eq]
theorem physicalDomainLength_reversed (e : G ≃ₜ U) (y₀ : Y) (γ : C(PathTime, X)) :
    physicalDomainLength e y₀ (reversedPath γ) = physicalDomainLength e y₀ γ := by
  unfold physicalDomainLength
  congr 1
  funext n
  unfold physicalStageLength physicalDyadicLength
  simp_rw [physicalDyadicPath_reversed, variation_reversedPath]
  exact Equiv.sum_comp (Fin.revPerm (n := 2 ^ n))
    (fun i => eVariationOn (physicalDyadicPath e y₀ n i γ) univ)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ReversedArclength ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def reversedRectifiablePath (γ : RectifiablePath X) : RectifiablePath X :=
  ⟨reversedPath γ.val, by
    change eVariationOn (reversedPath γ.val) univ ≠ ∞
    rw [variation_reversedPath]
    exact γ.property⟩
theorem preimage_symm_Icc (a b : PathTime) :
    unitInterval.symm ⁻¹' Icc a b = Icc (unitInterval.symm b) (unitInterval.symm a) := by
  ext s
  simp only [mem_preimage, mem_Icc, unitInterval.le_symm_comm, unitInterval.symm_le_comm,
    and_comm]
theorem pathLengthMeasure_reversed (γ : RectifiablePath X) :
    pathLengthMeasure (reversedRectifiablePath γ) =
      (pathLengthMeasure γ).map unitInterval.symm := by
  apply Measure.ext_of_Icc
  intro a b hab
  rw [pathLengthMeasure_Icc _ hab,
    Measure.map_apply unitInterval.continuous_symm.measurable measurableSet_Icc,
    preimage_symm_Icc, pathLengthMeasure_Icc _ (unitInterval.symm_le_symm.mpr hab)]
  change eVariationOn (γ.val ∘ unitInterval.symm) (Icc a b) = _
  rw [eVariationOn.comp_eq_of_antitoneOn γ.val unitInterval.symm
    (unitInterval.strictAnti_symm.antitone.antitoneOn _), image_symm_Icc]
variable [MeasurableSpace X] [BorelSpace X]
theorem pathOccupation_reversed (γ : RectifiablePath X) :
    pathOccupation (reversedRectifiablePath γ) = pathOccupation γ := by
  rw [pathOccupation, pathLengthMeasure_reversed]
  change ((pathLengthMeasure γ).map unitInterval.symm).map (reversedPath γ.val) = _
  rw [Measure.map_map (reversedPath γ.val).continuous.measurable unitInterval.continuous_symm.measurable]
  change (pathLengthMeasure γ).map ((reversedPath γ.val) ∘ unitInterval.symm) = _
  have he : ((reversedPath γ.val) ∘ unitInterval.symm) = γ.val := by
    funext t
    change γ.val (unitInterval.symm (unitInterval.symm t)) = γ.val t
    rw [unitInterval.symm_symm]
  rw [he]
  rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SmallWeightedArcs ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_small_time_interval (μ : Measure PathTime) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (r : PathTime) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : PathTime, dist s r < δ → dist t r < δ →
      μ (Icc (min s t) (max s t)) < ε := by
  obtain ⟨V, hrV, hV, hμV⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) {r} ε (by simpa using hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hrV (mem_singleton r)))
  refine ⟨δ, hδ, fun s t hs ht => (measure_mono ?_).trans_lt hμV⟩
  intro u hu
  apply hball
  change |(u : ℝ) - r| < δ
  change |(s : ℝ) - r| < δ at hs
  change |(t : ℝ) - r| < δ at ht
  rw [abs_lt] at hs ht ⊢
  have hlo : (r : ℝ) - δ < min (s : ℝ) t := lt_min (by linarith [hs.1]) (by linarith [ht.1])
  have hhi : max (s : ℝ) t < (r : ℝ) + δ := max_lt (by linarith [hs.2]) (by linarith [ht.2])
  change min (s : ℝ) t ≤ (u : ℝ) ∧ (u : ℝ) ≤ max (s : ℝ) t at hu
  constructor <;> linarith
variable {X : Type*} [MetricSpace X]
theorem exists_small_weighted_arcs (γ : RectifiablePath X) (g : X → ℝ≥0∞)
    (hfinite : (∫⁻ t, g (γ.val t) ∂pathLengthMeasure γ) < ∞)
    (r : PathTime) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : PathTime, dist s r < δ → dist t r < δ →
      (∫⁻ v in Icc (min s t) (max s t), g (γ.val v) ∂pathLengthMeasure γ) < ε := by
  let μ := (pathLengthMeasure γ).withDensity (fun t => g (γ.val t))
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity hfinite.ne
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_time_interval μ r hε
  refine ⟨δ, hδ, fun s t hs ht => ?_⟩
  simpa only [μ, withDensity_apply _ measurableSet_Icc] using hsmall s t hs ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FirstExitCuts ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X]
public def firstExitTime (γ : C(PathTime, X)) (V : Set X) : PathTime :=
  sInf {t | γ t ∉ V}
theorem firstExitTime_le (γ : C(PathTime, X)) (V : Set X) {t : PathTime}
    (ht : γ t ∉ V) : firstExitTime γ V ≤ t :=
  sInf_le ht
theorem mem_before_firstExit (γ : C(PathTime, X)) (V : Set X) {t : PathTime}
    (ht : t < firstExitTime γ V) : γ t ∈ V := by
  by_contra hn
  exact ht.not_ge (firstExitTime_le γ V hn)
theorem firstExit_notMem (γ : C(PathTime, X)) {V : Set X} (hV : IsOpen V)
    (hend : γ ⊤ ∉ V) : γ (firstExitTime γ V) ∉ V := by
  exact (hV.isClosed_compl.preimage γ.continuous).isCompact.sInf_mem ⟨⊤, hend⟩
theorem firstExit_pos (γ : C(PathTime, X)) {V : Set X} (hV : IsOpen V)
    (hstart : γ ⊥ ∈ V) (hend : γ ⊤ ∉ V) : ⊥ < firstExitTime γ V := by
  apply bot_lt_iff_ne_bot.mpr
  intro he
  exact firstExit_notMem γ hV hend (he ▸ hstart)
theorem firstExit_frontier (γ : C(PathTime, X)) {V : Set X} (hV : IsOpen V)
    (hstart : γ ⊥ ∈ V) (hend : γ ⊤ ∉ V) : γ (firstExitTime γ V) ∈ frontier V := by
  have hpos := firstExit_pos γ hV hstart hend
  have hcl : firstExitTime γ V ∈ closure (Iio (firstExitTime γ V)) := by
    rw [closure_Iio' ⟨⊥, hpos⟩]
    exact (le_rfl : firstExitTime γ V ≤ firstExitTime γ V)
  have hmap : MapsTo γ (Iio (firstExitTime γ V)) V := fun _ ht => mem_before_firstExit γ V ht
  rw [frontier, hV.interior_eq]
  exact ⟨hmap.closure γ.continuous hcl, firstExit_notMem γ hV hend⟩
theorem firstExit_initial_segment (γ : C(PathTime, X)) {V : Set X} (hV : IsOpen V)
    (hstart : γ ⊥ ∈ V) (hend : γ ⊤ ∉ V) :
    MapsTo γ (Iic (firstExitTime γ V)) (closure V) := by
  intro t ht
  change t ≤ firstExitTime γ V at ht
  rcases ht.eq_or_lt with rfl | hlt
  · exact frontier_subset_closure (firstExit_frontier γ hV hstart hend)
  · exact subset_closure (mem_before_firstExit γ V hlt)
theorem firstExit_nested (γ : C(PathTime, X)) {V W : Set X}
    (hW : IsOpen W) (hVW : V ⊆ W) (hend : γ ⊤ ∉ W) :
    firstExitTime γ V ≤ firstExitTime γ W := by
  apply firstExitTime_le
  exact fun h => firstExit_notMem γ hW hend (hVW h)
theorem firstExit_strict_nested (γ : C(PathTime, X)) {V W : Set X}
    (hV : IsOpen V) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hstart : γ ⊥ ∈ V) (hend : γ ⊤ ∉ W) :
    firstExitTime γ V < firstExitTime γ W := by
  have hsub : V ⊆ W := subset_closure.trans hVW
  have hvend : γ ⊤ ∉ V := fun h => hend (hsub h)
  apply lt_of_le_of_ne (firstExit_nested γ hW hsub hend)
  intro he
  have hv := hVW (frontier_subset_closure (firstExit_frontier γ hV hstart hvend))
  rw [he] at hv
  exact firstExit_notMem γ hW hend hv
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LastEntryCuts ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem reversedPath_zero (γ : C(PathTime, X)) : reversedPath γ ⊥ = γ ⊤ := by
  apply congrArg γ
  apply Subtype.ext
  change (1 : ℝ) - 0 = 1
  norm_num
theorem reversedPath_one (γ : C(PathTime, X)) : reversedPath γ ⊤ = γ ⊥ := by
  apply congrArg γ
  apply Subtype.ext
  change (1 : ℝ) - 1 = 0
  norm_num
public def lastEntryTime (γ : C(PathTime, X)) (V : Set X) : PathTime :=
  unitInterval.symm (firstExitTime (reversedPath γ) V)
theorem lastEntry_frontier (γ : C(PathTime, X)) {V : Set X} (hV : IsOpen V)
    (hstart : γ ⊥ ∉ V) (hend : γ ⊤ ∈ V) : γ (lastEntryTime γ V) ∈ frontier V := by
  exact firstExit_frontier (reversedPath γ) hV
    ((reversedPath_zero γ).symm ▸ hend) ((reversedPath_one γ).symm ▸ hstart)
theorem lastEntry_final_segment (γ : C(PathTime, X)) {V : Set X} (hV : IsOpen V)
    (hstart : γ ⊥ ∉ V) (hend : γ ⊤ ∈ V) :
    MapsTo γ (Ici (lastEntryTime γ V)) (closure V) := by
  intro t ht
  have hle : unitInterval.symm t ≤ firstExitTime (reversedPath γ) V :=
    unitInterval.symm_le_comm.mpr ht
  have hm := firstExit_initial_segment (reversedPath γ) hV
    ((reversedPath_zero γ).symm ▸ hend) ((reversedPath_one γ).symm ▸ hstart) hle
  change γ (unitInterval.symm (unitInterval.symm t)) ∈ closure V at hm
  simpa only [unitInterval.symm_symm] using hm
theorem lastEntry_strict_nested (γ : C(PathTime, X)) {V W : Set X}
    (hV : IsOpen V) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hstart : γ ⊥ ∉ W) (hend : γ ⊤ ∈ V) :
    lastEntryTime γ W < lastEntryTime γ V := by
  exact unitInterval.symm_lt_symm.mpr
    (firstExit_strict_nested (reversedPath γ) hV hW hVW
      ((reversedPath_zero γ).symm ▸ hend) ((reversedPath_one γ).symm ▸ hstart))
theorem firstExit_lt_lastEntry (γ : C(PathTime, X)) {V W : Set X}
    (hV : IsOpen V) (hW : IsOpen W) (hdis : Disjoint (closure V) (closure W))
    (hstart : γ ⊥ ∈ V) (hend : γ ⊤ ∈ W) :
    firstExitTime γ V < lastEntryTime γ W := by
  have hstartW : γ ⊥ ∉ W := by
    intro h
    exact disjoint_left.mp hdis (subset_closure hstart) (subset_closure h)
  have hendV : γ ⊤ ∉ V := by
    intro h
    exact disjoint_left.mp hdis (subset_closure h) (subset_closure hend)
  by_contra hn
  exact disjoint_left.mp hdis
    (frontier_subset_closure (firstExit_frontier γ hV hstart hendV))
    (lastEntry_final_segment γ hW hstartW hend (le_of_not_gt hn))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RectifiableSubarcs ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
theorem pathOccupation_affine (γ : RectifiablePath X) {a b : PathTime} (hab : a < b) :
    pathOccupation (affineRectifiablePath γ hab) =
      ((pathLengthMeasure γ).restrict (Icc a b)).map γ.val := by
  rw [pathOccupation, pathLengthMeasure_affine]
  change (((pathLengthMeasure γ).restrict (Icc a b)).map (rescalePathTime a b)).map
    (affineRestrictedPath a b γ.val) = _
  rw [Measure.map_map (affineRestrictedPath a b γ.val).continuous.measurable
    (rescalePathTime a b).continuous.measurable]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change γ.val (affinePathTime a b (rescalePathTime a b t)) = γ.val t
  rw [affine_rescalePathTime hab ht]
theorem pathCost_affine (γ : RectifiablePath X) {a b : PathTime} (hab : a < b)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂pathOccupation (affineRectifiablePath γ hab)) =
      ∫⁻ t in Icc a b, g (γ.val t) ∂pathLengthMeasure γ := by
  rw [pathOccupation_affine γ hab]
  exact lintegral_map hg γ.val.continuous.measurable
public def constantRectifiablePath (x : X) : RectifiablePath X :=
  ⟨ContinuousMap.const PathTime x, by
    change eVariationOn _ _ ≠ ∞
    have hz : eVariationOn (ContinuousMap.const PathTime x) univ = 0 :=
      (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ => edist_self _
    rw [hz]
    exact ENNReal.zero_ne_top⟩
theorem pathOccupation_constant (x : X) : pathOccupation (constantRectifiablePath x) = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [pathOccupation_univ]
  exact (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ => edist_self _
theorem exists_rectifiable_subarc (γ : RectifiablePath X) (a b : PathTime)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    ∃ ρ : RectifiablePath X, ρ.val ⊥ = γ.val a ∧ ρ.val ⊤ = γ.val b ∧
      range ρ.val ⊆ γ.val '' Icc (min a b) (max a b) ∧
      (∫⁻ x, g x ∂pathOccupation ρ) =
        ∫⁻ t in Icc (min a b) (max a b), g (γ.val t) ∂pathLengthMeasure γ := by
  have hforward {s t : PathTime} (hst : s < t) :
      ∃ ρ : RectifiablePath X, ρ.val ⊥ = γ.val s ∧ ρ.val ⊤ = γ.val t ∧
        range ρ.val ⊆ γ.val '' Icc s t ∧
        (∫⁻ x, g x ∂pathOccupation ρ) =
          ∫⁻ u in Icc s t, g (γ.val u) ∂pathLengthMeasure γ := by
    refine ⟨affineRectifiablePath γ hst, ?_, ?_, ?_, pathCost_affine γ hst g hg⟩
    · exact congrArg γ.val (affinePathTime_zero s t)
    · exact congrArg γ.val (affinePathTime_one s t)
    · rintro x ⟨u, rfl⟩
      exact ⟨affinePathTime s t u, affinePathTime_mem_Icc hst.le u, rfl⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · simpa only [min_eq_left hab.le, max_eq_right hab.le] using hforward hab
  · refine ⟨constantRectifiablePath (γ.val a), rfl, rfl, ?_, ?_⟩
    · rintro x ⟨u, rfl⟩
      exact ⟨a, by simp, rfl⟩
    · simp only [pathOccupation_constant, lintegral_zero_measure, min_self, max_self, Icc_self,
        Measure.restrict_singleton, measure_singleton, zero_smul]
  · obtain ⟨ρ, hρ0, hρ1, hρrange, hρcost⟩ := hforward hba
    refine ⟨reversedRectifiablePath ρ, ?_, ?_, ?_, ?_⟩
    · exact (reversedPath_zero ρ.val).trans hρ1
    · exact (reversedPath_one ρ.val).trans hρ0
    · rintro x ⟨u, rfl⟩
      change ρ.val (unitInterval.symm u) ∈ γ.val '' Icc (min a b) (max a b)
      simpa only [min_eq_right hba.le, max_eq_left hba.le] using
        hρrange (mem_range_self (unitInterval.symm u))
    · simpa only [pathOccupation_reversed, min_eq_right hba.le, max_eq_left hba.le] using hρcost
theorem exists_small_rectifiable_subarcs (γ : RectifiablePath X) (g : X → ℝ≥0∞)
    (hg : Measurable g) (hfinite : (∫⁻ t, g (γ.val t) ∂pathLengthMeasure γ) < ∞)
    (r : PathTime) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : PathTime, dist a r < δ → dist b r < δ →
      ∃ ρ : RectifiablePath X, ρ.val ⊥ = γ.val a ∧ ρ.val ⊤ = γ.val b ∧
        range ρ.val ⊆ range γ.val ∧ (∫⁻ x, g x ∂pathOccupation ρ) < ε := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_weighted_arcs γ g hfinite r hε
  refine ⟨δ, hδ, fun a b ha hb => ?_⟩
  obtain ⟨ρ, hρa, hρb, hρrange, hρcost⟩ := exists_rectifiable_subarc γ a b g hg
  refine ⟨ρ, hρa, hρb, hρrange.trans (image_subset_range _ _), ?_⟩
  rw [hρcost]
  exact hsmall a b ha hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ClippedArcOccupation ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem simple_arc_portion_occupation
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : RectifiablePath X) {a b : PathTime} (hab : a < b)
    (hinj : InjOn γ.val (Icc a b)) :
    pathPortionOccupation γ a b = (μH[1] : Measure X).restrict (γ.val '' Icc a b) := by
  let β := affineRectifiablePath γ hab
  have hβ : Injective β.val := by
    intro s t h
    exact (affinePathTime_strictMono hab).injective
      (hinj (affinePathTime_mem_Icc hab.le s) (affinePathTime_mem_Icc hab.le t) h)
  have hrange : range β.val = γ.val '' Icc a b := by
    change range (γ.val ∘ affinePathTime a b) = _
    rw [range_comp, range_affinePathTime hab]
  change ((pathLengthMeasure γ).restrict (Icc a b)).map γ.val = _
  rw [← pathOccupation_affine γ hab, simple_arc_occupation β hβ, hrange]
theorem clipped_simple_arc_occupation
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (γ : RectifiablePath X) {a b : PathTime} (hab : a < b)
    (hinj : InjOn γ.val (Icc a b)) :
    pathOccupation (clippedPath γ hab.le) =
      (μH[1] : Measure X).restrict (γ.val '' Icc a b) := by
  rw [pathOccupation_clipped γ hab.le, simple_arc_portion_occupation γ hab hinj]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PhysicalSimpleArcPortion ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem physical_simple_arc_portion_occupation
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) (γ : FinitePhysicalPath e y₀)
    (hinj : Injective γ.val) {a b : PathTime} (hab : a < b)
    (hγ : γ.val ∈ pathsInsideOn U a b) :
    rectifiableOccupationCode (physicalSubpath e hab.le ⟨γ.val, hγ⟩) =
      (μH[1] : Measure Y).restrict ((physicalValue e y₀ ∘ γ.val) '' Icc a b) := by
  let β : RectifiablePath Y := ⟨physicalSubpath e hab.le ⟨γ.val, hγ⟩,
    physicalSubpath_rectifiable e hU hab.le γ.val hγ y₀ γ.property⟩
  have hβ : InjOn β.val (Icc a b) := by
    intro s hs t ht heq
    apply physicalValue_path_injOn e y₀ γ.val hinj (hγ hs) (hγ ht)
    exact (physicalValue_subpath e y₀ hab.le ⟨γ.val, hγ⟩ hs).trans
      (heq.trans (physicalValue_subpath e y₀ hab.le ⟨γ.val, hγ⟩ ht).symm)
  have hclip : clippedPath β hab.le = β := by
    apply Subtype.ext
    exact physicalSubpath_comp_clip e hab.le ⟨γ.val, hγ⟩
  have himage : β.val '' Icc a b = (physicalValue e y₀ ∘ γ.val) '' Icc a b := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨t, ht, physicalValue_subpath e y₀ hab.le ⟨γ.val, hγ⟩ ht⟩
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨t, ht, (physicalValue_subpath e y₀ hab.le ⟨γ.val, hγ⟩ ht).symm⟩
  rw [rectifiableOccupationCode_eq β.property]
  change pathOccupation β = _
  rw [← hclip, clipped_simple_arc_occupation β hab hβ, himage]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SimplePhysicalArcOccupation ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
theorem simple_arc_physical_stage_occupation_le
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) (γ : FinitePhysicalPath e y₀)
    (hinj : Injective γ.val) (n : ℕ) :
    physicalStageOccupation e y₀ n γ.val ≤ (μH[1] : Measure Y).restrict
      ((physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U)) := by
  let f := physicalValue e y₀ ∘ γ.val
  let J := {i : Fin (2 ^ n) | Icc (dyadicLeft n i) (dyadicRight n i) ⊆ γ.val ⁻¹' U}
  let : NullSingletonClass (μH[1] : Measure Y) :=
    Measure.nullSingletonClass_hausdorff Y (by norm_num)
  have hdis : Pairwise (fun i j : J => Disjoint
      (Ioc (dyadicLeft n i.val) (dyadicRight n i.val))
      (Ioc (dyadicLeft n j.val) (dyadicRight n j.val))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t ht hs
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have hsep : dyadicRight n i.val ≤ dyadicLeft n j.val :=
        dyadicReal_mono n (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (ht.2.trans hsep)) hs.1
    · have hsep : dyadicRight n j.val ≤ dyadicLeft n i.val :=
        dyadicReal_mono n (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (hs.2.trans hsep)) ht.1
  have he : physicalStageOccupation e y₀ n γ.val =
      ∑ i : J, (μH[1] : Measure Y).restrict
        (f '' Icc (dyadicLeft n i.val) (dyadicRight n i.val)) := by
    apply Finset.sum_congr_set J
    · intro i hi
      rw [physicalDyadicPath_of_mem e y₀ n i γ.val hi]
      apply physical_simple_arc_portion_occupation e hU y₀ γ hinj _ hi
      change (i.val : ℝ) / (2 : ℝ) ^ n < ((i.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i.val) (by positivity)
    · intro i hi
      have hi' : γ.val ∉ pathsInsideOn U (dyadicLeft n i) (dyadicRight n i) := hi
      simp only [physicalDyadicPath, totalPhysicalSubpath, dif_neg hi',
        rectifiableOccupationCode_const]
  rw [he]
  exact sum_disjoint_arc_image_measures_le (μH[1] : Measure Y) f
    (physicalValue_path_continuousOn e y₀ γ.val) (physicalValue_path_injOn e y₀ γ.val hinj)
    (fun i : J => dyadicLeft n i.val) (fun i : J => dyadicRight n i.val)
    (fun i => dyadicLeft_le_right n i.val) (fun i => i.property) hdis
theorem simple_arc_physical_occupation_le
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) (γ : FinitePhysicalPath e y₀)
    (hinj : Injective γ.val) :
    dyadicPhysicalOccupation e y₀ γ ≤ (μH[1] : Measure Y).restrict
      ((physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U)) := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [dyadicPhysicalOccupation_apply e y₀ γ hS]
  exact iSup_le fun n => Measure.le_iff.mp
    (simple_arc_physical_stage_occupation_le e hU y₀ γ hinj n) S hS
theorem simple_arc_physical_integral_le
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
    (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y) (γ : FinitePhysicalPath e y₀)
    (hinj : Injective γ.val) (g : Y → ℝ≥0∞) :
    ∫⁻ y, g y ∂dyadicPhysicalOccupation e y₀ γ ≤
      ∫⁻ y in (physicalValue e y₀ ∘ γ.val) '' (γ.val ⁻¹' U), g y ∂(μH[1] : Measure Y) :=
  lintegral_mono' (simple_arc_physical_occupation_le e hU y₀ γ hinj) le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SimpleArcPayment ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem simple_arc_cost_le_levelPaymentMeasure
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (π : Y → X) (hπ : Measurable π)
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {H : Set X} (hH : MeasurableSet H) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) (hinj : Injective γ.val)
    {S : Set X} (hS : MeasurableSet S) (hγS : range γ.val ⊆ S)
    (hγH : range γ.val ⊆ H) :
    physicalTollCost d g m γ ≤ levelPaymentMeasure π d.physicalDomain H g m S := by
  have himage : (physicalValue d.domainEquiv d.basePoint ∘ γ.val) ''
      (γ.val ⁻¹' d.quotientDomain) ⊆ π ⁻¹' S ∩ (d.physicalDomain ∩ π ⁻¹' H) := by
    rintro y ⟨t, ht, rfl⟩
    change γ.val t ∈ d.quotientDomain at ht
    simp only [Function.comp_apply, physicalValue, dif_pos ht]
    have hproj : π (d.domainEquiv.symm ⟨γ.val t, ht⟩).val = γ.val t := by
      rw [he]
      exact congrArg Subtype.val (d.domainEquiv.apply_symm_apply ⟨γ.val t, ht⟩)
    refine ⟨?_, (d.domainEquiv.symm ⟨γ.val t, ht⟩).property, ?_⟩
    · change π (d.domainEquiv.symm ⟨γ.val t, ht⟩).val ∈ S
      rw [hproj]
      exact hγS (mem_range_self t)
    · change π (d.domainEquiv.symm ⟨γ.val t, ht⟩).val ∈ H
      rw [hproj]
      exact hγH (mem_range_self t)
  have hphysical : (∫⁻ y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint γ) ≤
      (((μH[1] : Measure Y).restrict (d.physicalDomain ∩ π ⁻¹' H)).withDensity g).map π S := by
    rw [Measure.map_apply hπ hS, withDensity_apply _ (hS.preimage hπ),
      Measure.restrict_restrict (hS.preimage hπ)]
    exact (simple_arc_physical_integral_le d.domainEquiv hU d.basePoint γ hinj g).trans
      (lintegral_mono' (Measure.restrict_mono himage le_rfl) le_rfl)
  have hatomic : boundaryToll γ.val m ≤ (atomicBoundaryMeasure m).restrict H S := by
    rw [Measure.restrict_apply hS]
    exact simple_arc_boundary_toll_le γ.val hinj m (hS.inter hH)
      (fun x hx => ⟨hγS hx, hγH hx⟩)
  rw [physicalTollCost, levelPaymentMeasure, Measure.add_apply]
  exact add_le_add hphysical hatomic
theorem simple_arc_cost_le_own_range
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (π : Y → X) (hπ : Measurable π)
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {H : Set X} (hH : MeasurableSet H) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) (hinj : Injective γ.val)
    (hγH : range γ.val ⊆ H) :
    physicalTollCost d g m γ ≤ levelPaymentMeasure π d.physicalDomain H g m (range γ.val) := by
  have hmeas : MeasurableSet (range γ.val) :=
    (isCompact_range γ.val.continuous).isClosed.measurableSet
  exact simple_arc_cost_le_levelPaymentMeasure d hU π hπ he (H := H) hH g m γ hinj
    (S := range γ.val) hmeas (fun _ hx => hx) hγH
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FullIntervalTag ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public def fullIntervalTag (n : ℕ) (labels : Fin (n + 1) → ℕ)
    (levels : Fin (n + 1) → UnitAddCircle) : TagSlot :=
  Sum.inr ⟨n, labels, levels, ⊥, ⊤⟩
public def fullIntervalTaggedPath {X : Type*} [TopologicalSpace X]
    (γ : C(PathTime, X)) (n : ℕ) (labels : Fin (n + 1) → ℕ)
    (levels : Fin (n + 1) → UnitAddCircle) : TaggedPath X :=
  (γ, fun k => if k = 0 then fullIntervalTag n labels levels else inactiveTag)
theorem fullIntervalTag_rules {X : Type*} [MetricSpace X]
    (H : ℕ → Set (UnitAddCircle × X))
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) (hinj : Injective γ)
    (n : ℕ) (labels : Fin (n + 1) → ℕ) (levels : Fin (n + 1) → UnitAddCircle)
    (hN : levels ∉ N n labels)
    (hlevel : ∀ t, ∃ i, (levels i, γ t) ∈ H (labels i)) :
    TagRules H N (fullIntervalTaggedPath γ n labels levels) := by
  intro k
  by_cases hk : k = 0
  · subst k
    change (γ, fullIntervalTag n labels levels) ∈ validTagShape ∧
      (γ, fullIntervalTag n labels levels) ∈ tagContainment H ∧
      fullIntervalTag n labels levels ∉ tagTupleExcluded N
    refine ⟨Or.inr ?_, ?_, ?_⟩
    · let s : PathTime := ⟨1 / 3, by constructor <;> norm_num⟩
      let t : PathTime := ⟨2 / 3, by constructor <;> norm_num⟩
      refine ⟨s, t, ?_, ?_, ?_, ?_, ?_⟩
      · change (0 : ℝ) < 1 / 3; norm_num
      · change (1 / 3 : ℝ) < 1; norm_num
      · change (0 : ℝ) < 2 / 3; norm_num
      · change (2 / 3 : ℝ) < 1; norm_num
      · intro heq
        have := congrArg Subtype.val (hinj heq)
        norm_num [s, t] at this
    · intro t _ _
      exact hlevel t
    · exact fun h => hN ((active_mem_tagTupleExcluded_iff N _).mp h)
  · simpa only [fullIntervalTaggedPath, hk, ite_false] using inactiveTag_rules H N γ
theorem residualTimes_fullIntervalTaggedPath {X : Type*} [TopologicalSpace X]
    {B : Set X} (γ : C(PathTime, X))
    (n : ℕ) (labels : Fin (n + 1) → ℕ) (levels : Fin (n + 1) → UnitAddCircle)
    (h0 : γ ⊥ ∉ B) (h1 : γ ⊤ ∉ B) :
    residualTimes B (fullIntervalTaggedPath γ n labels levels) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨htB, ht⟩
  change γ t ∈ B at htB
  have ht0 := ht 0
  change t ≤ (⊥ : PathTime) ∨ (⊤ : PathTime) ≤ t at ht0
  rcases ht0 with ht0 | ht1
  · exact h0 (by simpa only [le_bot_iff.mp ht0] using htB)
  · exact h1 (by simpa only [top_le_iff.mp ht1] using htB)
theorem residualConstraintFamily_of_empty {X Z : Type*} [MetricSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] {B : Set X} {Γ : TaggedPath X}
    (h : residualTimes B Γ = ∅) (R : ℕ → Set (Z × X))
    (P : ℕ → ℕ → Finset X) (ν : ℕ → Measure Z) (m : ℕ → X → ℝ≥0∞) :
    ResidualConstraintFamily B R P ν m Γ := by
  intro i n a b
  unfold ResidualIncidenceBound
  have he : {z | (Γ, z) ∈ residualIncidence B (Icc a.toTime b.toTime) (R i) (P i n)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨t, ht, _⟩
    rw [h] at ht
    exact ht
  rw [he, measure_empty]
  exact bot_le
theorem fullIntervalTaggedPath_allowed {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (γ : C(PathTime, X)) (hinj : Injective γ)
    (hfin : physicalDomainLength d.domainEquiv d.basePoint γ < ∞)
    (n : ℕ) (labels : Fin (n + 1) → ℕ) (levels : Fin (n + 1) → UnitAddCircle)
    (hN : levels ∉ N n labels)
    (hlevel : ∀ t, ∃ i, (levels i, γ t) ∈ d.levels (labels i))
    (h0 : γ ⊥ ∉ d.dust) (h1 : γ ⊤ ∉ d.dust) :
    AllowedTaggedPath d ν N (fullIntervalTaggedPath γ n labels levels) := by
  have he := residualTimes_fullIntervalTaggedPath γ n labels levels h0 h1
  refine ⟨hfin, fullIntervalTag_rules d.levels N γ hinj n labels levels hN hlevel,
    residualConstraintFamily_of_empty he _ _ _ _,
    residualConstraintFamily_of_empty he _ _ _ _, ?_⟩
  rw [residualImage, he, image_empty, measure_empty]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RawArcPayment ===
section
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem raw_simple_physical_arc_domain_payment
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Y → X) (hπ : Measurable π)
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {H : Set X} (hH : MeasurableSet H)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u : X → ℝ)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hinj : Injective γ.val) (hγH : range γ.val ⊆ H)
    (n : ℕ) (labels : Fin (n + 1) → ℕ) (levels : Fin (n + 1) → UnitAddCircle)
    (hN : levels ∉ N n labels) (hlevel : ∀t, ∃i, (levels i, γ.val t) ∈ d.levels (labels i))
    (h0 : γ.val ⊥ ∈ d.quotientDomain) (h1 : γ.val ⊤ ∈ d.quotientDomain) :
    ENNReal.ofReal |u (γ.val ⊤) - u (γ.val ⊥)| ≤
      4 * levelPaymentMeasure π d.physicalDomain H g m (range γ.val) := by
  let Γ : TaggedPhysicalPath d := (γ, (fullIntervalTaggedPath γ.val n labels levels).2)
  have hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2) :=
    fullIntervalTaggedPath_allowed d ν N γ.val hinj γ.property n labels levels hN hlevel
      (fun h => Set.disjoint_left.mp hdisj h0 h)
      (fun h => Set.disjoint_left.mp hdisj h1 h)
  have hcost : physicalTollCost d g m γ ≤
      levelPaymentMeasure π d.physicalDomain H g m (range γ.val) :=
    simple_arc_cost_le_own_range d hU π hπ he hH g m γ hinj hγH
  have hp : ENNReal.ofReal |u (γ.val ⊤) - u (γ.val ⊥)| ≤ 4 * physicalTollCost d g m γ :=
    hpay Γ hΓ h0 h1
  exact hp.trans (mul_le_mul_right hcost 4)
theorem raw_simple_arc_domain_payment
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Y → X) (hπ : Measurable π)
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {H : Set X} (hH : MeasurableSet H)
    (hlength : (μH[1] : Measure Y) (π ⁻¹' H ∩ d.physicalDomain) < ∞)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u : X → ℝ)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (γ : C(PathTime, X)) (hinj : Injective γ) (hγH : range γ ⊆ H)
    (n : ℕ) (labels : Fin (n + 1) → ℕ) (levels : Fin (n + 1) → UnitAddCircle)
    (hN : levels ∉ N n labels) (hlevel : ∀t, ∃i, (levels i, γ t) ∈ d.levels (labels i))
    (h0 : γ ⊥ ∈ d.quotientDomain) (h1 : γ ⊤ ∈ d.quotientDomain) :
    ENNReal.ofReal |u (γ ⊤) - u (γ ⊥)| ≤
      4 * levelPaymentMeasure π d.physicalDomain H g m (range γ) := by
  have hfin : physicalDomainLength d.domainEquiv d.basePoint γ < ∞ :=
    (simple_quotient_arc_physical_length_le_preimage d.domainEquiv d.basePoint π he
      γ hinj hγH).trans_lt hlength
  exact raw_simple_physical_arc_domain_payment d hU hdisj π hπ he hH g m ν N u hpay
    ⟨γ, hfin⟩ hinj hγH n labels levels hN hlevel h0 h1
theorem raw_simple_arc_domain_pair_payment
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Y → X) (hπ : Measurable π)
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {H : Set X} (hH : MeasurableSet H)
    (hlength : (μH[1] : Measure Y) (π ⁻¹' H ∩ d.physicalDomain) < ∞)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (hfinite : IsFiniteMeasure (levelPaymentMeasure π d.physicalDomain H g m))
    (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u : X → ℝ)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (γ : C(PathTime, X)) (hinj : Injective γ) (hγH : range γ ⊆ H)
    (n : ℕ) (labels : Fin (n + 1) → ℕ) (levels : Fin (n + 1) → UnitAddCircle)
    (hN : levels ∉ N n labels) (hlevel : ∀t, ∃i, (levels i, γ t) ∈ d.levels (labels i)) :
    ∀p ∈ range γ ∩ d.quotientDomain, ∀q ∈ range γ ∩ d.quotientDomain,
      |u p - u q| ≤ 4 * (levelPaymentMeasure π d.physicalDomain H g m).real (range γ) := by
  let := hfinite
  let μ := levelPaymentMeasure π d.physicalDomain H g m
  have hforward : ∀a b : PathTime, a < b → γ a ∈ d.quotientDomain →
      γ b ∈ d.quotientDomain → |u (γ a) - u (γ b)| ≤ 4 * μ.real (range γ) := by
    intro a b hab ha hb
    let ρ := affineRestrictedPath a b γ
    have hρinj : Injective ρ := hinj.comp (affinePathTime_strictMono hab).injective
    have hρsub : range ρ ⊆ range γ := by
      rintro _ ⟨t, rfl⟩
      exact mem_range_self (affinePathTime a b t)
    have hρ0 : ρ ⊥ = γ a := congrArg γ (affinePathTime_zero a b)
    have hρ1 : ρ ⊤ = γ b := congrArg γ (affinePathTime_one a b)
    have hp := raw_simple_arc_domain_payment d hU hdisj π hπ he hH hlength g m ν N u
      hpay ρ hρinj (hρsub.trans hγH) n labels levels hN
      (fun t => hlevel (affinePathTime a b t)) (hρ0.symm ▸ ha) (hρ1.symm ▸ hb)
    rw [hρ0, hρ1, abs_sub_comm] at hp
    have hbound : ENNReal.ofReal |u (γ a) - u (γ b)| ≤ 4 * μ (range γ) :=
      hp.trans (mul_le_mul_right (measure_mono hρsub) 4)
    have hr := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _))).mp hbound
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, measureReal_def] using hr
  rintro p ⟨⟨a, rfl⟩, ha⟩ q ⟨⟨b, rfl⟩, hb⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hforward a b hab ha hb
  · simpa only [sub_self, abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (measureReal_nonneg (μ := μ) (s := range γ))
  · simpa only [abs_sub_comm] using hforward b a hba hb ha
theorem raw_simple_arc_trace_payment
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Y → X) (hπ : Measurable π)
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {H B : Set X} (hH : MeasurableSet H) (hB : IsTotallyDisconnected B)
    (hBU : Bᶜ ⊆ d.quotientDomain)
    (hlength : (μH[1] : Measure Y) (π ⁻¹' H ∩ d.physicalDomain) < ∞)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (hfinite : IsFiniteMeasure (levelPaymentMeasure π d.physicalDomain H g m))
    (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u : X → ℝ)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    {x y : X} (γ : Path x y) (hinj : Injective γ) (hγH : range γ ⊆ H)
    (n : ℕ) (labels : Fin (n + 1) → ℕ) (levels : Fin (n + 1) → UnitAddCircle)
    (hN : levels ∉ N n labels) (hlevel : ∀t, ∃i, (levels i, γ t) ∈ d.levels (labels i))
    {a b : ℝ} (ha : Tendsto u (𝓝[d.quotientDomain] x) (𝓝 a))
    (hb : Tendsto u (𝓝[d.quotientDomain] y) (𝓝 b)) :
    |a - b| ≤ 4 * (levelPaymentMeasure π d.physicalDomain H g m).real (range γ) := by
  apply simple_arc_boundary_payment hB hBU γ hinj u ha hb
  exact raw_simple_arc_domain_pair_payment d hU hdisj π hπ he hH hlength g m hfinite
    ν N u hpay γ.toContinuousMap hinj hγH n labels levels hN hlevel
end
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RawArcNullTrace ===
section
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem raw_barrier_null_trace_on_continuum
    {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Y → X) (hπ : Measurable π)
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {H B F C : Set X} (hH : MeasurableSet H) (hB : IsTotallyDisconnected B)
    (hBU : Bᶜ ⊆ d.quotientDomain) (hUB : Disjoint d.quotientDomain B)
    (hF : MeasurableSet F) (hFB : F ⊆ B) (hC : IsCompact C) (hCH : C ⊆ H)
    [LocallyConnectedSpace C] (harcs : HasSimpleArcsInConnectedOpens C)
    (hlength : (μH[1] : Measure Y) (π ⁻¹' H ∩ d.physicalDomain) < ∞)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (hg : (∫⁻y in d.physicalDomain ∩ π ⁻¹' H, g y ∂(μH[1] : Measure Y)) < ∞)
    (hm : atomicBoundaryMeasure m H < ∞) (hmF : ∀x ∈ F, m x = 0)
    (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u v : X → ℝ)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (htrace : ∀x ∈ F, Tendsto u (𝓝[d.quotientDomain] x) (𝓝 (v x)))
    (n : ℕ) (labels : Fin (n + 1) → ℕ) (levels : Fin (n + 1) → UnitAddCircle)
    (hN : levels ∉ N n labels)
    (hlevel : ∀x ∈ H, ∃i, (levels i, x) ∈ d.levels (labels i)) :
    volume (v '' (F ∩ C)) = 0 := by
  let μ := levelPaymentMeasure π d.physicalDomain H g m
  let : IsFiniteMeasure μ := levelPaymentMeasure_finite π hπ d.physicalDomain H g m hg hm
  have hπG : MapsTo π d.physicalDomain d.quotientDomain := by
    intro y hy
    rw [he ⟨y, hy⟩]
    exact (d.domainEquiv ⟨y, hy⟩).property
  have hμF : μ F = 0 := levelPaymentMeasure_free_null π hπ hF hπG hUB hFB g m hmF
  let μC : Measure C := μ.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : C → X) :=
    MeasurableEmbedding.subtype_coe hC.isClosed.measurableSet
  let : IsFiniteMeasure μC := ⟨by
    change μ.comap Subtype.val univ < ∞
    rw [hemb.comap_apply]
    exact measure_lt_top μ _⟩
  have hμCF : μC (Subtype.val ⁻¹' F) = 0 := by
    rw [show μC (Subtype.val ⁻¹' F) = μ (Subtype.val '' (Subtype.val ⁻¹' F)) from
      hemb.comap_apply μ _]
    exact measure_mono_null (image_preimage_subset _ _) hμF
  have hn : volume ((fun x : C => v x.val) '' (Subtype.val ⁻¹' F)) = 0 := by
    suffices h : volume ((fun x : C => v x.val) '' ((Subtype.val ⁻¹' F) ∩ univ)) = 0 by
      simpa only [inter_univ] using h
    apply null_image_of_simple_arc_payment (μ := μC) harcs isOpen_univ
      (by simpa only [inter_univ] using hμCF) (fun x : C => v x.val) (by norm_num : (0 : ℝ) ≤ 4)
    intro x hx y hy γ hγ _
    let δ : Path x.val y.val := γ.map continuous_subtype_val
    have hδ : Injective δ := Subtype.val_injective.comp hγ
    have hδH : range δ ⊆ H := by
      rintro z ⟨t, rfl⟩
      exact hCH (γ t).property
    have hp := raw_simple_arc_trace_payment d hU hdisj π hπ he hH hB hBU hlength
      g m inferInstance ν N u hpay δ hδ hδH n labels levels hN
      (fun t => hlevel _ (hCH (γ t).property)) (htrace x.val hx.1) (htrace y.val hy.1)
    have hmass : μC.real (range γ) = μ.real (range δ) := by
      rw [measureReal_def, measureReal_def, hemb.comap_apply]
      congr 1
      apply congrArg μ
      change Subtype.val '' range γ = range (Subtype.val ∘ γ)
      exact (range_comp _ _).symm
    rwa [hmass]
  have himage : (fun x : C => v x.val) '' (Subtype.val ⁻¹' F) = v '' (F ∩ C) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩
    · rintro ⟨x, ⟨hxF, hxC⟩, rfl⟩
      exact ⟨⟨x, hxC⟩, hxF, rfl⟩
  rwa [himage] at hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RawLevelNullTrace ===
section
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem raw_barrier_null_component_traces
    {X Y : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MeasurableSpace C(PathTime, X)]
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Y → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {H B F : Set X} (hH : IsCompact H) (hB : IsCompact B)
    (hTD : IsTotallyDisconnected B)
    (hbad : π '' d.physicalDomainᶜ ⊆ B)
    (hBU : Bᶜ ⊆ d.quotientDomain) (hUB : Disjoint d.quotientDomain B)
    (hF : MeasurableSet F) (hFB : F ⊆ B)
    (harcs : ∀C : Set X, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hlength : (μH[1] : Measure Y) (π ⁻¹' H ∩ d.physicalDomain) < ∞)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (hg : (∫⁻y in d.physicalDomain ∩ π ⁻¹' H, g y ∂(μH[1] : Measure Y)) < ∞)
    (hm : atomicBoundaryMeasure m H < ∞) (hmF : ∀x ∈ F, m x = 0)
    (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u v : X → ℝ)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (htrace : ∀x ∈ F, Tendsto u (𝓝[d.quotientDomain] x) (𝓝 (v x)))
    (n : ℕ) (labels : Fin (n + 1) → ℕ) (levels : Fin (n + 1) → UnitAddCircle)
    (hN : levels ∉ N n labels)
    (hlevel : ∀x ∈ H, ∃i, (levels i, x) ∈ d.levels (labels i)) :
    HasFiniteLargeContinuumBound H ∧
      ∀ C : Set H, (∃x, C = connectedComponent x) → C.Nontrivial →
        volume ((fun x : H => (v x.val : UnitAddCircle)) ''
          ((Subtype.val ⁻¹' F) ∩ C)) = 0 := by
  obtain ⟨hbound, _, hloc⟩ := level_topology_of_finite_physical_length
    π hπ hsurj hfiber hG hB hTD hbad hH hlength
  refine ⟨hbound, ?_⟩
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  rintro C ⟨x, rfl⟩ _
  let C := connectedComponent x
  have hC : IsCompact C := isClosed_connectedComponent.isCompact
  let : LocallyConnectedSpace C := hloc C hC isConnected_connectedComponent
  let A : Set X := Subtype.val '' C
  have hA : IsCompact A := hC.image continuous_subtype_val
  have hAH : A ⊆ H := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  let e : C ≃ₜ A := Topology.IsEmbedding.subtypeVal.homeomorphImage C
  let : LocallyConnectedSpace A := e.symm.isOpenEmbedding.locallyConnectedSpace
  have hn := raw_barrier_null_trace_on_continuum d hU hdisj π hπ.measurable he
    hH.isClosed.measurableSet hTD hBU hUB hF hFB hA hAH (harcs A hA inferInstance)
    hlength g m hg hm hmF ν N u v hpay htrace n labels levels hN hlevel
  have himage : (fun z : H => (v z.val : UnitAddCircle)) ''
      ((Subtype.val ⁻¹' F) ∩ C) =
      ((↑) : ℝ → UnitAddCircle) '' (v '' (F ∩ A)) := by
    ext t
    constructor
    · rintro ⟨z, ⟨hzF, hzC⟩, rfl⟩
      exact ⟨v z.val, ⟨z.val, ⟨hzF, z, hzC, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨z, ⟨hzF, y, hyC, rfl⟩, rfl⟩, rfl⟩
      exact ⟨y, ⟨hzF, hyC⟩, rfl⟩
  rw [himage]
  exact volume_addCircle_image_eq_zero hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceBandLevel ===
section
open Set Filter
open scoped Topology
namespace CircleDomainRigidity
theorem circleBandGraph_of_trace
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] [T2Space X] {G : Set X} {u : X → ℝ} {M : ℝ}
    (hM : ∀x ∈ G, |u x| ≤ M) {x : X} (hx : x ∈ closure G) {v : ℝ}
    (htrace : Tendsto u (𝓝[G] x) (𝓝 v)) {t : AddCircle (1 : ℝ)} :
    (x, t) ∈ circleBandGraph G u ↔ (v : AddCircle (1 : ℝ)) = t := by
  let : NeBot (𝓝[G] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hband : ∀r : ℝ, (x, r) ∈ intervalFiberHull (clusterGraph G u) ↔ r = v := by
    intro r
    have he := intervalFiberHull_clusterGraph_eq_boundary_band hM hx
    have hr := Set.ext_iff.mp he r
    simpa only [mem_ofPred_eq, htrace.liminf_eq, htrace.limsup_eq, Icc_self,
      mem_singleton_iff] using hr
  constructor
  · rintro ⟨⟨y, r⟩, hr, heq⟩
    obtain ⟨rfl, ht⟩ := Prod.mk.inj heq
    rwa [(hband r).mp hr] at ht
  · intro ht
    exact ⟨(x, v), (hband v).mpr rfl, Prod.ext rfl ht⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RawBarrierCompatibility ===
section
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem freeComponentFailure_empty_labels
    {X T Λ : Type*} [TopologicalSpace X]
    (F : Set X) (Rnew : Set (X × T)) (R : Λ → Set (X × T)) (labels : Fin 0 → Λ) :
    freeComponentFailure F Rnew R labels = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro z ⟨⟨x, t, θ⟩, hx, _⟩
  have he : {y | (y, θ) ∈ finiteLevelUnionGraph R labels} = ∅ := by
    simp [finiteLevelUnionGraph]
  have hh := hx.2.2
  change (connectedComponentIn {y | (y, θ) ∈ finiteLevelUnionGraph R labels} x).Nontrivial at hh
  rw [he, connectedComponentIn_eq_empty (by simp)] at hh
  exact not_nontrivial_empty hh
theorem raw_barrier_compatibility_of_finite_level_payments
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MeasurableSpace C(PathTime, X)]
    (hLusin : FiniteTorusAnalyticMeasurability)
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Y → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {B F : Set X} (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    (hbad : π '' d.physicalDomainᶜ ⊆ B)
    (hBU : Bᶜ ⊆ d.quotientDomain) (hUB : Disjoint d.quotientDomain B)
    (hF : MeasurableSet F) (hFB : F ⊆ B) (hFU : F ⊆ closure d.quotientDomain)
    (harcs : ∀C : Set X, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (R : ℕ → Set (X × UnitAddCircle)) (hR : ∀i, IsClosed (R i))
    (hRlevels : ∀i x t, (x, t) ∈ R i ↔ (t, x) ∈ d.levels i)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (hlength : ∀i, ∀ᵐt ∂volume,
      (μH[1] : Measure Y) (d.physicalDomain ∩ π ⁻¹' {x | (x, t) ∈ R i}) < ∞)
    (hg : ∀i, ∀ᵐt ∂volume,
      (∫⁻y in d.physicalDomain ∩ π ⁻¹' {x | (x, t) ∈ R i}, g y
        ∂(μH[1] : Measure Y)) < ∞)
    (hm : (∑'x, m x ^ 2) ≠ ∞) (hmF : ∀x ∈ F, m x = 0)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hincidence : ∀i x, volume {t | (x, t) ∈ R i} ≤ d.levelWeights i x)
    (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u v : X → ℝ) (hu : ∀x ∈ d.quotientDomain, |u x| ≤ 1)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (htrace : ∀x ∈ F, Tendsto u (𝓝[d.quotientDomain] x) (𝓝 (v x)))
    (n : ℕ) (labels : Fin (n + 1) → ℕ)
    (hN : (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle)))
      (N n labels) = 0) :
    (volume.prod (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle))))
      (freeComponentFailure F (circleBandGraph d.quotientDomain u) R labels) = 0 := by
  let A : ℕ → UnitAddCircle → Set X := fun i t => {x | (x, t) ∈ R i}
  let H : (Fin (n + 1) → UnitAddCircle) → Set X :=
    fun θ => {x | (x, θ) ∈ finiteLevelUnionGraph R labels}
  have hHA (θ) : H θ = ⋃j, A (labels j) (θ j) := by
    ext x
    simp [H, A, finiteLevelUnionGraph]
  have hphysical (θ) : d.physicalDomain ∩ π ⁻¹' H θ =
      ⋃j, d.physicalDomain ∩ π ⁻¹' A (labels j) (θ j) := by
    rw [hHA, preimage_iUnion, inter_iUnion]
  have hlen := ae_finite_lintegral_level_union (μH[1] : Measure Y) volume
    (fun i t => d.physicalDomain ∩ π ⁻¹' A i t) (fun _ => 1) labels
    (by simpa only [lintegral_one, Measure.restrict_apply_univ] using hlength)
  have hweighted := ae_finite_lintegral_level_union (μH[1] : Measure Y) volume
    (fun i t => d.physicalDomain ∩ π ⁻¹' A i t) g labels hg
  have hatom (i : ℕ) : ∀ᵐt ∂volume, atomicBoundaryMeasure m (A i t) < ∞ := by
    apply ae_finite_atomic_level_payment volume (A i)
      (fun t => ((hR i).preimage (continuous_id.prodMk continuous_const)).measurableSet)
      (fun x => ((hR i).preimage (continuous_const.prodMk continuous_id)).measurableSet)
      m (d.levelWeights i) hm (hweights i) (hincidence i)
  have hatoms := ae_finite_lintegral_level_union (atomicBoundaryMeasure m) volume A
    (fun _ => 1) labels (by simpa only [lintegral_one, Measure.restrict_apply_univ] using hatom)
  have hgoodN : ∀ᵐθ ∂Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle)),
      θ ∉ N n labels := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hN
  apply measure_freeComponentFailure_eq_zero hLusin (n + 1) hF
    (isCompact_circleBandGraph hu).isClosed hR labels (fun x => (v x : UnitAddCircle))
    (fun x hx _ => circleBandGraph_of_trace hu (hFU hx) (htrace x hx))
  filter_upwards [hlen, hweighted, hatoms, hgoodN] with θ hlenθ hgθ hmθ hNθ
  have hH : IsCompact (H θ) :=
    ((isClosed_finiteLevelUnionGraph hR labels).preimage
      (continuous_id.prodMk continuous_const)).isCompact
  have hlenH : (μH[1] : Measure Y) (π ⁻¹' H θ ∩ d.physicalDomain) < ∞ := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, ← hphysical, inter_comm] using hlenθ
  have hgH : (∫⁻y in d.physicalDomain ∩ π ⁻¹' H θ, g y ∂(μH[1] : Measure Y)) < ∞ := by
    rwa [← hphysical] at hgθ
  have hmH : atomicBoundaryMeasure m (H θ) < ∞ := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, ← hHA] using hmθ
  exact raw_barrier_null_component_traces d hU hG hdisj π hπ hsurj hfiber he hH hB hTD
    hbad hBU hUB hF hFB harcs hlenH g m hgH hmH hmF ν N u v hpay htrace n labels θ hNθ
    (by intro x hx; obtain ⟨j, hj⟩ := mem_iUnion.mp (hHA θ ▸ hx)
        exact ⟨j, (hRlevels _ _ _).mp hj⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.BoundaryTrace ===
section
open Set Filter
open scoped Topology
namespace CircleDomainRigidity
public noncomputable def realBoundaryTrace {X : Type*} [TopologicalSpace X]
    (G : Set X) (f : X → ℝ) (x : X) : ℝ := liminf f (𝓝[G] x)
theorem tendsto_boundaryTrace_of_zero_band
    {X : Type*} [TopologicalSpace X] {G : Set X} {f : X → ℝ} {M : ℝ}
    (hM : ∀ y ∈ G, |f y| ≤ M) {x : X} (hx : x ∈ closure G)
    (hband : limsup f (𝓝[G] x) - liminf f (𝓝[G] x) ≤ 0) :
    Tendsto f (𝓝[G] x) (𝓝 (realBoundaryTrace G f x)) := by
  let : NeBot (𝓝[G] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hbounds : ∀ᶠ y in 𝓝[G] x, -M ≤ f y ∧ f y ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact abs_le.mp (hM y hy)
  have hlower : IsBoundedUnder (· ≥ ·) (𝓝[G] x) f :=
    isBoundedUnder_of_eventually_ge (hbounds.mono (fun _ hy => hy.1))
  have hupper : IsBoundedUnder (· ≤ ·) (𝓝[G] x) f :=
    isBoundedUnder_of_eventually_le (hbounds.mono (fun _ hy => hy.2))
  have hle := liminf_le_limsup hupper hlower
  exact tendsto_of_liminf_eq_limsup rfl (by dsimp [realBoundaryTrace]; linarith)
    hupper hlower
theorem countable_band_support {X : Type*} {a : X → ℝ}
    (ha : Summable (fun x => a x ^ 2)) : {x | a x ≠ 0}.Countable := by
  simpa only [Function.support, ne_eq, sq_eq_zero_iff] using ha.countable_support
theorem boundaryTrace_outside_countable_set
    {X : Type*} [TopologicalSpace X] {G B : Set X} {f a : X → ℝ} {M : ℝ}
    (hM : ∀ y ∈ G, |f y| ≤ M) (hB : B ⊆ closure G)
    (ha : Summable (fun x => a x ^ 2))
    (hband : ∀ x ∈ B, limsup f (𝓝[G] x) - liminf f (𝓝[G] x) ≤ a x) :
    ∃ S : Set X, S.Countable ∧ ∀ x ∈ B \ S,
      Tendsto f (𝓝[G] x) (𝓝 (realBoundaryTrace G f x)) := by
  refine ⟨{x | a x ≠ 0}, countable_band_support ha, ?_⟩
  intro x hx
  apply tendsto_boundaryTrace_of_zero_band hM (hB hx.1)
  have hxzero : a x = 0 := by simpa only [mem_ofPred_eq, not_not] using hx.2
  simpa only [hxzero] using hband x hx.1
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ShrinkingJumpTolls ===
section
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X] [T1Space X]
omit [TopologicalSpace X] [T1Space X] in
theorem finite_toll_superlevel {m : X → ℝ≥0∞} (hm : (∑' x, m x ^ 2) ≠ ∞)
    {a : ℝ≥0∞} (ha : a ≠ 0) : {x | a ≤ m x}.Finite := by
  apply (ENNReal.finite_const_le_of_tsum_ne_top hm (pow_ne_zero 2 ha)).subset
  intro x hx
  change a ≤ m x at hx
  exact pow_le_pow_left' hx 2
theorem square_summable_toll_upperSemicontinuous {m : X → ℝ≥0∞}
    (hm : (∑' x, m x ^ 2) ≠ ∞) : UpperSemicontinuous m := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  by_cases ha : a = 0
  · simp [ha]
  · exact (finite_toll_superlevel hm ha).isClosed
public def neighborhoodTollSup (m : X → ℝ≥0∞) (U : Set X) : ℝ≥0∞ := ⨆ x ∈ U, m x
omit [T1Space X] in
theorem eventually_neighborhoodTollSup_le {m : X → ℝ≥0∞}
    (hm : UpperSemicontinuous m) {s : X} {U : ℕ → Set X}
    (hU : ∀ V ∈ 𝓝 s, ∀ᶠ j in atTop, U j ⊆ V)
    {a : ℝ≥0∞} (ha : m s < a) :
    ∀ᶠ j in atTop, neighborhoodTollSup m (U j) ≤ a := by
  have hv : {x | m x < a} ∈ 𝓝 s := hm s a ha
  filter_upwards [hU _ hv] with j hj
  exact iSup_le fun x => iSup_le fun hx => (hj hx).le
theorem shrinking_jump_toll_limsup {m : X → ℝ≥0∞}
    (hm : (∑' x, m x ^ 2) ≠ ∞) {s : X} {U : ℕ → Set X}
    (hU : ∀ V ∈ 𝓝 s, ∀ᶠ j in atTop, U j ⊆ V)
    {ρ : ℕ → ℝ≥0∞} (hρ : Tendsto ρ atTop (𝓝 0)) :
    limsup (fun j => max (ρ j) (neighborhoodTollSup m (U j))) atTop ≤ m s := by
  apply le_of_forall_gt
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  have ht := eventually_neighborhoodTollSup_le
    (square_summable_toll_upperSemicontinuous hm) hU hb
  have hr : ∀ᶠ j in atTop, ρ j < b := hρ.eventually (gt_mem_nhds (lt_of_le_of_lt bot_le hb))
  apply lt_of_le_of_lt (limsup_le_of_le (a := b) (h := ?_)) hba
  filter_upwards [ht, hr] with j hj hρj
  exact max_le hρj.le hj
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ENNRealBoundaryTrace ===
section
open Set Filter
open scoped Topology ENNReal
namespace CircleDomainRigidity
theorem countable_square_toll_support {X : Type*} {m : X → ℝ≥0∞}
    (hm : (∑' x, m x ^ 2) ≠ ∞) : {x | m x ≠ 0}.Countable := by
  simpa only [Function.support, ne_eq, sq_eq_zero_iff] using
    (Summable.countable_support_ennreal hm)
theorem boundaryTrace_of_ennreal_budget
    {X : Type*} [TopologicalSpace X] {G B : Set X} {u : X → ℝ} {m : X → ℝ≥0∞}
    (hu : ∀x ∈ G, u x ∈ Icc 0 1) (hB : B ⊆ closure G)
    (hm : (∑' x, m x ^ 2) ≠ ∞)
    (hband : ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[G] s) - liminf u (𝓝[G] s)) ≤ 4 * m s) :
    {x | m x ≠ 0}.Countable ∧ ∀s ∈ B, m s = 0 →
      Tendsto u (𝓝[G] s) (𝓝 (realBoundaryTrace G u s)) := by
  refine ⟨countable_square_toll_support hm, ?_⟩
  intro s hs hzero
  apply tendsto_boundaryTrace_of_zero_band (M := 1)
  · intro x hx
    rw [abs_of_nonneg (hu x hx).1]
    exact (hu x hx).2
  · exact hB hs
  · have h := hband s hs
    rw [hzero, mul_zero] at h
    exact ENNReal.ofReal_eq_zero.mp (le_antisymm h bot_le)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.BandContraction ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem real_band_subset_of_liminf_limsup
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X]
    (U : Set X) (u v : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1) (hv : ∀x, v x ∈ Icc 0 1)
    {x : X} (hx : x ∈ closure U)
    (hlo : liminf u (𝓝[U] x) ≤ liminf v (𝓝[U] x))
    (hhi : limsup v (𝓝[U] x) ≤ limsup u (𝓝[U] x)) :
    {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph U v)} ⊆
      {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph U u)} := by
  have hu' : ∀x ∈ U, |u x| ≤ 1 := fun x _ => abs_le.mpr ⟨by linarith [(hu x).1], (hu x).2⟩
  have hv' : ∀x ∈ U, |v x| ≤ 1 := fun x _ => abs_le.mpr ⟨by linarith [(hv x).1], (hv x).2⟩
  rw [intervalFiberHull_clusterGraph_eq_boundary_band hv' hx,
    intervalFiberHull_clusterGraph_eq_boundary_band hu' hx]
  exact Icc_subset_Icc hlo hhi
theorem circle_band_subset_of_real_band
    {X : Type*} [TopologicalSpace X] (U : Set X) (u v : X → ℝ) {x : X}
    (h : {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph U v)} ⊆
      {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph U u)}) :
    ∀t, (x, t) ∈ circleBandGraph U v → (x, t) ∈ circleBandGraph U u := by
  intro t ht
  obtain ⟨⟨y, r⟩, hr, heq⟩ := ht
  have hy : y = x := congrArg Prod.fst heq
  subst y
  exact ⟨(x, r), h hr, heq⟩
theorem freeComponentFailure_mono_new
    {X T J Λ : Type*} [TopologicalSpace X]
    (F : Set X) (Rnew Snew : Set (X × T)) (R : Λ → Set (X × T)) (labels : J → Λ)
    (hsub : ∀x ∈ F, ∀t, (x, t) ∈ Rnew → (x, t) ∈ Snew) :
    freeComponentFailure F Rnew R labels ⊆ freeComponentFailure F Snew R labels := by
  rintro t ⟨⟨x, s⟩, hx, heq⟩
  exact ⟨(x, s), ⟨hx.1, hsub x hx.1 s.1 hx.2.1, hx.2.2⟩, heq⟩
theorem band_contraction_preserves_compatibility
    {X T J Λ : Type*} [TopologicalSpace X]
    [TopologicalSpace T] [MeasurableSpace (T × (J → T))]
    (μ : Measure (T × (J → T))) (F : Set X)
    (Rnew Snew : Set (X × T)) (R : Λ → Set (X × T)) (labels : J → Λ)
    (hsub : ∀x ∈ F, ∀t, (x, t) ∈ Rnew → (x, t) ∈ Snew)
    (hzero : μ (freeComponentFailure F Snew R labels) = 0) :
    μ (freeComponentFailure F Rnew R labels) = 0 :=
  measure_mono_null (freeComponentFailure_mono_new F Rnew Snew R labels hsub) hzero
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FiniteSphericalArea ===
section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem integrable_sphericalAreaDensity : Integrable sphericalAreaDensity := by
  have h : Integrable (fun z : ℂ => ((1 : ℝ) + ‖z‖^2) ^ (-(4 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num)
  apply (h.const_mul 4).congr
  filter_upwards with z
  have he : -(4 : ℝ) / 2 = -(2 : ℝ) := by norm_num
  rw [he, Real.rpow_neg (by positivity), Real.rpow_two]
  rfl
public instance finiteSphericalArea : IsFiniteMeasure sphericalArea := by
  let : IsFiniteMeasure (volume.withDensity (fun z => ENNReal.ofReal (sphericalAreaDensity z))) :=
    isFiniteMeasure_withDensity integrable_sphericalAreaDensity.lintegral_lt_top.ne
  unfold sphericalArea
  infer_instance
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PlanarDifferentialEnergy ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem norm_complex_real_linear_le (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ≤ |L 1| + |L Complex.I| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hsplit : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    ‖L z‖ = ‖z.re • L 1 + z.im • L Complex.I‖ := by
      conv_lhs => rw [hsplit, map_add, map_smul, map_smul]
    _ ≤ ‖z.re • L 1‖ + ‖z.im • L Complex.I‖ := norm_add_le _ _
    _ = |z.re| * |L 1| + |z.im| * |L Complex.I| := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖z‖ * |L 1| + ‖z‖ * |L Complex.I| :=
      add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg _))
    _ = (|L 1| + |L Complex.I|) * ‖z‖ := by ring
theorem complex_chart_differential_energy_finite
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {f : (ℝ × ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f D)
    (henergy : MemLp (FiniteTransfer.planarGradient f) 2 (volume.restrict D)) :
    (∫⁻z in Complex.equivRealProdCLM ⁻¹' D,
      ENNReal.ofReal (‖fderiv ℝ (f ∘ Complex.equivRealProdCLM) z‖ ^ 2)) < ∞ := by
  let e := Complex.equivRealProdCLM
  let μ : Measure ℂ := volume.restrict (e ⁻¹' D)
  have hmp : MeasurePreserving e μ (volume.restrict D) :=
    Complex.volume_preserving_equiv_real_prod.restrict_preimage hD.measurableSet
  have hx := henergy.fst.comp_measurePreserving hmp
  have hy := henergy.snd.comp_measurePreserving hmp
  have hi : Integrable (fun z : ℂ =>
      2 * ((fderiv ℝ f (e z)) (1, 0) ^ 2 + (fderiv ℝ f (e z)) (0, 1) ^ 2)) μ := by
    simpa only [FiniteTransfer.planarGradient, Function.comp_apply, Pi.add_apply] using
      (hx.integrable_sq.add hy.integrable_sq).const_mul 2
  have hfinite : (∫⁻z, ENNReal.ofReal
      (2 * ((fderiv ℝ f (e z)) (1, 0) ^ 2 + (fderiv ℝ f (e z)) (0, 1) ^ 2)) ∂μ) < ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => by positivity)).2 hi |>.lt_top
  apply lt_of_le_of_lt (lintegral_mono_ae ?_) hfinite
  filter_upwards [ae_restrict_mem (hD.preimage e.continuous).measurableSet] with z hz
  apply ENNReal.ofReal_le_ofReal
  have hdiff : DifferentiableAt ℝ f (e z) :=
    (hf.differentiableOn (by norm_num) _ hz).differentiableAt (hD.mem_nhds hz)
  have heq : fderiv ℝ (f ∘ e) z = (fderiv ℝ f (e z)).comp e.toContinuousLinearMap := by
    rw [fderiv_comp z hdiff e.differentiableAt, e.fderiv]
  have hn := norm_complex_real_linear_le ((fderiv ℝ f (e z)).comp e.toContinuousLinearMap)
  have hnorm : ‖fderiv ℝ (f ∘ e) z‖ ≤
      |(fderiv ℝ f (e z)) (1, 0)| + |(fderiv ℝ f (e z)) (0, 1)| := by
    rw [heq]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e, Complex.equivRealProdCLM_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im] using hn
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [sq_abs ((fderiv ℝ f (e z)) (1, 0)), sq_abs ((fderiv ℝ f (e z)) (0, 1)),
    sq_nonneg (|(fderiv ℝ f (e z)) (1, 0)| - |(fderiv ℝ f (e z)) (0, 1)|)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedHausdorffImage ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
theorem lipschitzOn_hausdorff_restrict_le_map
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Measurable f) {K : ℝ≥0} {S : Set X}
    (hK : LipschitzOnWith K f S) :
    (μH[1] : Measure Y).restrict (f '' S) ≤
      (K : ℝ≥0∞) • ((μH[1] : Measure X).restrict S).map f := by
  apply Measure.le_iff.mpr
  intro T hT
  rw [Measure.restrict_apply hT, Measure.smul_apply, Measure.map_apply hf hT,
    Measure.restrict_apply (hf hT)]
  have heq : T ∩ f '' S = f '' (f ⁻¹' T ∩ S) := by
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨hy, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      exact ⟨hx, x, hxS, rfl⟩
  rw [heq]
  simpa only [ENNReal.rpow_one, smul_eq_mul] using
    (hK.mono inter_subset_right).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
theorem lipschitzOn_lintegral_hausdorff_image_le
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Measurable f) {K : ℝ≥0} {S : Set X}
    (hK : LipschitzOnWith K f S) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻y in f '' S, g y ∂(μH[1] : Measure Y)) ≤
      (K : ℝ≥0∞) * ∫⁻x in S, g (f x) ∂(μH[1] : Measure X) := by
  calc
    _ ≤ ∫⁻y, g y ∂((K : ℝ≥0∞) • ((μH[1] : Measure X).restrict S).map f) :=
      lintegral_mono' (lipschitzOn_hausdorff_restrict_le_map hf hK) le_rfl
    _ = _ := by rw [lintegral_smul_measure, lintegral_map hg hf, smul_eq_mul]
theorem lintegral_hausdorff_image_le_of_partition
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Measurable f) (A : ℕ → Set X)
    (hA : ∀n, MeasurableSet (A n)) (hdisj : Pairwise (Disjoint on A))
    (hcover : ⋃n, A n = univ) (K : ℕ → ℝ≥0)
    (hK : ∀n, LipschitzOnWith (K n) f (A n))
    (w : X → ℝ≥0∞)
    (hweight : ∀n x, x ∈ A n → (K n : ℝ≥0∞) ≤ w x)
    {S : Set X} (hS : MeasurableSet S) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻y in f '' S, g y ∂(μH[1] : Measure Y)) ≤
      ∫⁻x in S, w x * g (f x) ∂(μH[1] : Measure X) := by
  have hsets : ⋃n, S ∩ A n = S := by rw [← inter_iUnion, hcover, inter_univ]
  calc
    _ = ∫⁻y in ⋃n, f '' (S ∩ A n), g y ∂(μH[1] : Measure Y) := by
      rw [← image_iUnion, hsets]
    _ ≤ ∑'n, ∫⁻y in f '' (S ∩ A n), g y ∂(μH[1] : Measure Y) :=
      lintegral_iUnion_le _ _
    _ ≤ ∑'n, ∫⁻x in S ∩ A n, w x * g (f x) ∂(μH[1] : Measure X) := by
      apply ENNReal.tsum_le_tsum
      intro n
      calc
        _ ≤ (K n : ℝ≥0∞) * ∫⁻x in S ∩ A n, g (f x) ∂(μH[1] : Measure X) :=
          lipschitzOn_lintegral_hausdorff_image_le hf ((hK n).mono inter_subset_right) g hg
        _ = ∫⁻x in S ∩ A n, (K n : ℝ≥0∞) * g (f x) ∂(μH[1] : Measure X) :=
          (lintegral_const_mul _ (hg.comp hf)).symm
        _ ≤ _ := setLIntegral_mono' (hS.inter (hA n)) fun x hx =>
          mul_le_mul' (hweight n x hx.2) le_rfl
    _ = _ := by
      rw [← lintegral_iUnion (fun n => hS.inter (hA n))
        (fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right), hsets]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.DensityL2 ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem memLp_two_toReal_of_lintegral_sq_ne_top
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {g : X → ℝ≥0∞}
    (hg : Measurable g) (hfinite : (∫⁻x, g x ^ 2 ∂μ) ≠ ∞) :
    MemLp (fun x => (g x).toReal) 2 μ := by
  apply (memLp_two_iff_integrable_sq hg.ennreal_toReal.aestronglyMeasurable).2
  simpa only [ENNReal.toReal_pow] using
    integrable_toReal_of_lintegral_ne_top (hg.pow_const 2).aemeasurable hfinite
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem physical_density_memLp_rectangle
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) (a b c d : ℝ) :
    MemLp (fun p : ℝ × ℝ => (g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal) 2
      (volume.restrict (Icc a b ×ˢ Icc c d)) := by
  let K := closedComplexRectangle a b c d
  have hK : IsCompact K := isCompact_closedComplexRectangle a b c d
  have hgf : Measurable (fun z : ℂ => g (z : Sphere)) :=
    hg.comp OnePoint.continuous_coe.measurable
  have hfin : (∫⁻z in K, g (z : Sphere) ^ 2) < ∞ := by
    apply planar_energy_on_compact_finite hK
    rwa [← lintegral_sphericalArea _ (hg.pow_const 2)]
  have hL : MemLp (fun z : ℂ => (g (z : Sphere)).toReal) 2 (volume.restrict K) :=
    memLp_two_toReal_of_lintegral_sq_ne_top _ hgf hfin.ne
  have hI : MemLp (K.indicator (fun z : ℂ => (g (z : Sphere)).toReal)) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet).2 hL
  have hP := hI.comp_measurePreserving
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
  refine MemLp.ae_eq ?_ (hP.restrict (Icc a b ×ˢ Icc c d))
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  exact indicator_of_mem (mk_mem_closedComplexRectangle hp.1 hp.2) _
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m11 : Prop := OAI.CircleDomainRigidity.collarTime 0 = ⊤
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m11
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
