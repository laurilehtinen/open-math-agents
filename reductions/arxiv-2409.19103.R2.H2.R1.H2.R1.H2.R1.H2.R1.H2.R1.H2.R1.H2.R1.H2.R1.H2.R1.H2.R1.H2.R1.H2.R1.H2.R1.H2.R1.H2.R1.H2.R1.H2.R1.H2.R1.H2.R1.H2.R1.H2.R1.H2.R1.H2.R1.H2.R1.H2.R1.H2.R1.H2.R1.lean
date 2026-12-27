import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Geometry.Cannon.Conformal.CutoffBump ===
section
section
section
section
section
section
section
section
section
section
section
noncomputable section
noncomputable section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace CannonMetricQC
open Set Metric Filter
open scoped Topology ContDiff NNReal
public def cutoffBump (R : ℝ) : ContDiffBump (0:ℂ) :=
    {rIn := max R 0+1
     rOut := max R 0+2
     rIn_pos := by linarith [le_max_right R 0]
     rIn_lt_rOut := by linarith}
public def smoothCutoff (R : ℝ) (x : ℂ) : ℂ := (cutoffBump R x:ℂ)
lemma smoothCutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (smoothCutoff R) :=
  Complex.ofRealCLM.contDiff.comp (cutoffBump R).contDiff
lemma smoothCutoff_support (R : ℝ) : HasCompactSupport (smoothCutoff R) :=
  (cutoffBump R).hasCompactSupport.comp_left (show ((0:ℝ):ℂ)=0 from Complex.ofReal_zero)
lemma smoothCutoff_lipschitz (R : ℝ) : ∃ L, LipschitzWith L (smoothCutoff R) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (smoothCutoff_support R)
    (smoothCutoff_smooth R) (by simp)
lemma smoothCutoff_bound (R : ℝ) (x : ℂ) : ‖smoothCutoff R x‖ ≤ 1 := by
  simpa only [smoothCutoff,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cutoffBump R).nonneg] using (cutoffBump R).le_one (x:=x)
lemma smoothCutoff_zero (R : ℝ) (x : ℂ) (hx : max R 0+2 < ‖x‖) : smoothCutoff R x=0 := by
  have hz := (cutoffBump R).zero_of_le_dist (x:=x) (by simpa [cutoffBump,dist_zero_right] using hx.le)
  simp only [smoothCutoff,hz,Complex.ofReal_zero]
lemma smoothCutoff_one (R : ℝ) (x : ℂ) (hx : x ∈ closedBall (0:ℂ) R) :
    smoothCutoff R =ᶠ[𝓝 x] fun _ => (1:ℂ) := by
  have hx' : x ∈ ball (0:ℂ) (cutoffBump R).rIn := by
    have hh : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hx
    simp only [mem_ball,dist_zero_right,cutoffBump]
    linarith [le_max_left R 0]
  filter_upwards [(cutoffBump R).eventuallyEq_one_of_mem_ball hx'] with y hy
  simpa only [smoothCutoff,Pi.one_apply,Complex.ofReal_one] using congrArg (fun t : ℝ => (t:ℂ)) hy
lemma exists_smooth_cutoff (R : ℝ) :
    ∃ (χ : ℂ → ℂ) (L : ℝ≥0) (B : ℝ), 0 ≤ B ∧
      ContDiff ℝ ∞ χ ∧ LipschitzWith L χ ∧ (∀ x, ‖χ x‖ ≤ 1) ∧
      (∀ x, B < ‖x‖ → χ x=0) ∧
      (∀ x ∈ closedBall (0:ℂ) R, χ =ᶠ[𝓝 x] fun _ => (1:ℂ)) := by
  obtain ⟨L,hL⟩ := smoothCutoff_lipschitz R
  exact ⟨smoothCutoff R,L,max R 0+2,by linarith [le_max_right R 0],
    smoothCutoff_smooth R,hL,smoothCutoff_bound R,smoothCutoff_zero R,smoothCutoff_one R⟩
lemma cutoff_fderiv_eq {f χ : ℂ → ℂ} {x : ℂ} (hχ : χ =ᶠ[𝓝 x] fun _ => (1:ℂ)) :
    fderiv ℝ (fun y => χ y*f y) x=fderiv ℝ f x := by
  apply EventuallyEq.fderiv_eq
  exact hχ.mono (fun y hy => by simp only [hy,one_mul])
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal ContDiff
theorem weakQS_local_weakW12 (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) (R : ℝ) (v : ℂ) :
    MemLp (fun x => fderiv ℝ (f : ℂ → ℂ) x v) 2
      (volume.restrict (closedBall (0:ℂ) R)) ∧
    ∀ φ : SchwartzMap ℂ ℂ, tsupport (φ : ℂ → ℂ) ⊆ closedBall (0:ℂ) R →
      (∫ z, φ z*fderiv ℝ (f : ℂ → ℂ) z v)=
        -(∫ z, (fderiv ℝ (φ : ℂ → ℂ) z v)*f z) := by
  obtain ⟨χ,L,B,hB,hχd,hχL,hχb,hχs,hχone⟩ := exists_smooth_cutoff R
  obtain ⟨hF,C,hC,hinc⟩ := weakQS_cutoff_increment_bound f hH hf χ hχL hχb hB hχs
  have hFd : ∀ᵐ x ∂volume, DifferentiableAt ℝ (fun y => χ y*f y) x := by
    filter_upwards [weakQS_ae_differentiable f hH hf] with x hx
    exact ((hχd.differentiable (by simp)).differentiableAt).mul hx
  obtain ⟨hm,hw⟩ := CannonBeltrami.weak_fderiv_of_increment_bound hF hFd hC hinc v
  have he (x : ℂ) (hx : x ∈ closedBall (0:ℂ) R) :
      fderiv ℝ (fun y => χ y*f y) x=fderiv ℝ (f : ℂ → ℂ) x :=
    cutoff_fderiv_eq (hχone x hx)
  refine ⟨(hm.restrict (closedBall (0:ℂ) R)).ae_eq ?_,fun φ hφ => ?_⟩
  · filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
    exact congrArg (fun D : ℂ →L[ℝ] ℂ => D v) (he x hx)
  · have hleft : (fun z => φ z*fderiv ℝ (fun y => χ y*f y) z v)=
        (fun z => φ z*fderiv ℝ (f : ℂ → ℂ) z v) := by
      funext z
      by_cases hz : z ∈ closedBall (0:ℂ) R
      · rw [he z hz]
      · have hzero : φ z=0 := Function.notMem_support.mp (fun h => hz (hφ (subset_closure h)))
        simp only [hzero,zero_mul]
    have hright : (fun z => (fderiv ℝ (φ : ℂ → ℂ) z v)*(χ z*f z))=
        (fun z => (fderiv ℝ (φ : ℂ → ℂ) z v)*f z) := by
      funext z
      by_cases hz : z ∈ closedBall (0:ℂ) R
      · rw [(hχone z hz).eq_of_nhds,one_mul]
      · have hzero : fderiv ℝ (φ : ℂ → ℂ) z=0 :=
          Function.notMem_support.mp (fun h => hz (hφ (support_fderiv_subset ℝ h)))
        simp only [hzero,zero_apply,zero_mul]
    simpa only [show (fun z => φ z*fderiv ℝ (fun y => χ y*f y) z v)=
      (fun z => φ z*fderiv ℝ (f : ℂ → ℂ) z v) from hleft,hright] using hw φ
end CannonMetricQC
noncomputable section
namespace CannonMetricQC
open MeasureTheory Set Metric Filter Function ContinuousLinearMap
open scoped Topology Convolution ENNReal NNReal
lemma norm_integral_sq_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {g : X → ℂ} (hg : Integrable g ν)
    (hgs : Integrable (fun x => ‖g x‖^2) ν) :
    ‖∫ x, g x ∂ν‖^2 ≤ ∫ x, ‖g x‖^2 ∂ν := by
  exact ((convexOn_norm (E:=ℂ) convex_univ).pow (fun _ _ => norm_nonneg _) 2).map_integral_le
    (continuous_norm.pow 2).continuousOn isClosed_univ (.of_forall fun _ => mem_univ _) hg hgs
theorem kernel_energy_pointwise {κ : ℂ → ℝ} (hκ : Continuous κ)
    (hc : HasCompactSupport κ) (hp : ∀ x, 0 ≤ κ x) (hi : ∫ x, κ x=1)
    {V : ℂ → ℂ} (hV : LocallyIntegrable V volume)
    (hVs : LocallyIntegrable (fun x => ‖V x‖^2) volume) (x : ℂ) :
    ENNReal.ofReal (‖(κ ⋆[lsmul ℝ ℝ,volume] V) x‖^2) ≤
      ∫⁻ y, ENNReal.ofReal (κ y)*ENNReal.ofReal (‖V (x-y)‖^2) := by
  let ν := volume.withDensity (fun y => ENNReal.ofReal (κ y))
  have hm : Measurable (fun y => ENNReal.ofReal (κ y)) := hκ.measurable.ennreal_ofReal
  have ht : ∀ᵐ y ∂volume, ENNReal.ofReal (κ y) < ∞ := .of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hv : ν univ=1 := by
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hκ.integrable_of_hasCompactSupport hc) (.of_forall hp),hi]
    norm_num
  let : IsProbabilityMeasure ν := ⟨hv⟩
  have hVi : Integrable (fun y => V (x-y)) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hm ht).mpr
    simpa only [ENNReal.toReal_ofReal (hp _),ConvolutionExistsAt,lsmul_apply] using
      hc.convolutionExists_left (lsmul ℝ ℝ) hκ hV x
  have hVsi : Integrable (fun y => ‖V (x-y)‖^2) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hm ht).mpr
    simpa only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,ConvolutionExistsAt,mul_apply'] using
      hc.convolutionExists_left (mul ℝ ℝ) hκ hVs x
  have he : (∫ y, V (x-y) ∂ν)=(κ ⋆[lsmul ℝ ℝ,volume] V) x := by
    rw [integral_withDensity_eq_integral_toReal_smul hm ht]
    simp only [ENNReal.toReal_ofReal (hp _),convolution,lsmul_apply]
  have h := norm_integral_sq_le ν hVi hVsi
  rw [he] at h
  calc
    _ ≤ ENNReal.ofReal (∫ y, ‖V (x-y)‖^2 ∂ν) := ENNReal.ofReal_le_ofReal h
    _ = ∫⁻ y, ENNReal.ofReal (‖V (x-y)‖^2) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal hVsi (.of_forall fun _ => sq_nonneg _)
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul₀' (μ:=volume) hm.aemeasurable hVsi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
      rfl
lemma translated_ball_energy_le (e : ℂ → ℝ≥0∞) (c y : ℂ) {R r : ℝ}
    (hy : ‖y‖ ≤ r) :
    (∫⁻ x in closedBall c R, e (x-y)) ≤ ∫⁻ z in closedBall c (R+r), e z := by
  rw [← lintegral_indicator isClosed_closedBall.measurableSet,
    ← lintegral_indicator isClosed_closedBall.measurableSet]
  calc
    _ ≤ ∫⁻ x, (closedBall c (R+r)).indicator e (x-y) := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ closedBall c R
      · have hx' : x-y ∈ closedBall c (R+r) := by
          have he : x-y-c=(x-c)-y := by abel
          have hh : ‖x-c‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using hx
          simp only [mem_closedBall,dist_eq_norm,he]
          exact (norm_sub_le _ _).trans (add_le_add hh hy)
        simp only [indicator_of_mem hx,indicator_of_mem hx',le_refl]
      · simp only [indicator_of_notMem hx,zero_le]
    _ = _ := lintegral_sub_right_eq_self _ y
theorem kernel_energy_local {κ : ℂ → ℝ} (hκ : Continuous κ)
    (hc : HasCompactSupport κ) (hp : ∀ x, 0 ≤ κ x) (hi : ∫ x, κ x=1)
    {V : ℂ → ℂ} (hVm : Measurable V) (hV : LocallyIntegrable V volume)
    (hVs : LocallyIntegrable (fun x => ‖V x‖^2) volume)
    {r : ℝ} (hs : ∀ y, κ y ≠ 0 → ‖y‖ ≤ r) (c : ℂ) (R : ℝ) :
    (∫⁻ x in closedBall c R, ENNReal.ofReal (‖(κ ⋆[lsmul ℝ ℝ,volume] V) x‖^2)) ≤
      ∫⁻ z in closedBall c (R+r), ENNReal.ofReal (‖V z‖^2) := by
  let e : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖V z‖^2)
  have he : Measurable e := (hVm.norm.pow_const 2).ennreal_ofReal
  have hκm : Measurable (fun y => ENNReal.ofReal (κ y)) := hκ.measurable.ennreal_ofReal
  have hm : Measurable (fun p : ℂ × ℂ => ENNReal.ofReal (κ p.2)*e (p.1-p.2)) :=
    (hκm.comp measurable_snd).mul (he.comp (measurable_fst.sub measurable_snd))
  have hi' : (∫⁻ y, ENNReal.ofReal (κ y))=1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hκ.integrable_of_hasCompactSupport hc) (.of_forall hp),hi]
    norm_num
  calc
    _ ≤ ∫⁻ x in closedBall c R, ∫⁻ y, ENNReal.ofReal (κ y)*e (x-y) :=
      lintegral_mono (kernel_energy_pointwise hκ hc hp hi hV hVs)
    _ = ∫⁻ y, ∫⁻ x in closedBall c R, ENNReal.ofReal (κ y)*e (x-y) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (κ y)*(∫⁻ x in closedBall c R, e (x-y)) := by
      apply lintegral_congr
      intro y
      exact lintegral_const_mul _ (he.comp (measurable_id.sub_const y))
    _ ≤ ∫⁻ y, ENNReal.ofReal (κ y)*(∫⁻ z in closedBall c (R+r), e z) := by
      apply lintegral_mono
      intro y
      by_cases hy : κ y=0
      · simp only [hy,ENNReal.ofReal_zero,zero_mul,le_refl]
      · exact mul_le_mul_right (translated_ball_energy_le e c y (hs y hy)) _
    _ = _ := by rw [lintegral_mul_const _ hκm,hi',one_mul]
end CannonMetricQC
noncomputable section
namespace CannonMetricQC
open MeasureTheory Set Metric Filter Function ContinuousLinearMap
open scoped Topology Convolution ContDiff
lemma convolution_directional {F κ : ℂ → ℂ} (hF : LocallyIntegrable F volume)
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x v : ℂ) :
    fderiv ℝ (F ⋆[mul ℝ ℂ,volume] κ) x v=
      ∫ z, F z*fderiv ℝ κ (x-z) v := by
  let L := mul ℝ ℂ
  let D : ℂ → (ℂ →L[ℝ] ℂ) := fun z => L.precompR ℂ (F z) (fderiv ℝ κ (x-z))
  have hD : Integrable D volume :=
    (hc.fderiv ℝ).convolutionExists_right (L.precompR ℂ) hF
      ((hκ.of_le (by simp) : ContDiff ℝ 1 κ).continuous_fderiv (by simp)) x
  have hd := hc.hasFDerivAt_convolution_right L hF (hκ.of_le (by simp)) x
  rw [hd.fderiv]
  change (∫ z, D z) v=_
  rw [ContinuousLinearMap.integral_apply hD]
  rfl
lemma fderiv_reflect {κ : ℂ → ℂ} (hκ : Differentiable ℝ κ) (x z v : ℂ) :
    fderiv ℝ (fun w => κ (x-w)) z v = - fderiv ℝ κ (x-z) v := by
  have hd := (hκ (x-z)).hasFDerivAt.comp z ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
  change fderiv ℝ (κ ∘ fun w => x-w) z v=_
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,zero_sub,neg_apply,map_neg]
theorem weak_derivative_convolution {F V κ : ℂ → ℂ} (hF : LocallyIntegrable F volume)
    (v : ℂ) (hw : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*V z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z v*F z))
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x : ℂ) :
    fderiv ℝ (F ⋆[mul ℝ ℂ,volume] κ) x v=
      (V ⋆[mul ℝ ℂ,volume] κ) x := by
  rw [convolution_directional hF hκ hc]
  let ψ : ℂ → ℂ := fun z => κ (x-z)
  have hψ : ContDiff ℝ ∞ ψ := hκ.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ :=
    hc.comp_homeomorph ((Homeomorph.neg ℂ).trans (Homeomorph.addLeft x))
  let φ := hcψ.toSchwartzMap hψ
  have hh := hw φ hcψ
  have he (z : ℂ) : fderiv ℝ (φ : ℂ → ℂ) z v= -fderiv ℝ κ (x-z) v :=
    fderiv_reflect (hκ.differentiable (by simp)) x z v
  simp only [he,neg_mul,integral_neg,neg_neg] at hh
  change (∫ z, F z*fderiv ℝ κ (x-z) v)=∫ z, V z*κ (x-z)
  have hh' : (∫ z, κ (x-z)*V z)=∫ z, fderiv ℝ κ (x-z) v*F z := hh
  simpa only [mul_comm] using hh'.symm
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Set Metric Filter Function ContinuousLinearMap
open scoped Topology Convolution ENNReal NNReal
public def mollifier (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := 1 / ((n : ℝ)+1)
  rOut := 2 / ((n : ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by apply (div_lt_div_iff_of_pos_right (by positivity)).mpr; norm_num
public def mollify (μ : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  (mollifier n).normed volume ⋆[lsmul ℝ ℝ, volume] μ
lemma mollify_smooth {μ : ℂ → ℂ} (hm : LocallyIntegrable μ volume) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify μ n) :=
  (mollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (mollifier n).contDiff_normed hm
lemma mollify_eq_complex_convolution (F : ℂ → ℂ) (n : ℕ) :
    mollify F n = F ⋆[mul ℝ ℂ,volume] (fun z => ((mollifier n).normed volume z:ℂ)) := by
  rw [← convolution_flip]
  funext x
  unfold mollify convolution
  apply integral_congr_ae
  exact .of_forall (fun z => by simp [mul_comm,lsmul_apply])
lemma mollifier_radius_tendsto : Tendsto (fun n => (mollifier n).rOut) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
  simpa [mollifier,div_eq_mul_inv] using h
lemma mollify_locally_uniform {F : ℂ → ℂ} (hF : Continuous F) :
    TendstoLocallyUniformly (mollify F) F atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have ht : Tendsto (fun p : ℕ × ℂ => mollify F p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (F x)) := by
    apply ContDiffBump.convolution_tendsto_right
    · exact mollifier_radius_tendsto.comp tendsto_fst
    · exact .of_forall (fun _ => hF.aestronglyMeasurable)
    · exact (hF.tendsto x).comp tendsto_snd
    · exact tendsto_snd
  exact ((hF.tendsto x).comp tendsto_snd).prodMk_nhds ht |>.mono_right (nhds_le_uniformity (F x))
lemma plane_opNorm_le (D : ℂ →L[ℝ] ℂ) : ‖D‖ ≤ ‖D 1‖+‖D Complex.I‖ := by
  apply D.opNorm_le_bound (by positivity)
  intro z
  have he : z=z.re • (1:ℂ)+z.im • Complex.I := by
    simpa only [Complex.real_smul,Complex.ofReal_mul,mul_one] using (Complex.re_add_im z).symm
  calc
    ‖D z‖ = ‖z.re • D 1+z.im • D Complex.I‖ := by conv_lhs => rw [he,map_add,map_smul,map_smul]
    _ ≤ ‖z.re • D 1‖+‖z.im • D Complex.I‖ := norm_add_le _ _
    _ = |z.re| * ‖D 1‖+|z.im| * ‖D Complex.I‖ := by simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ ‖z‖*‖D 1‖+‖z‖*‖D Complex.I‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg _))
    _ = _ := by ring
lemma plane_opNorm_sq (D : ℂ →L[ℝ] ℂ) :
    ‖D‖^2 ≤ 2*(‖D 1‖^2+‖D Complex.I‖^2) := by
  have h := (sq_le_sq₀ (norm_nonneg D) (by positivity)).mpr (plane_opNorm_le D)
  nlinarith [sq_nonneg (‖D 1‖-‖D Complex.I‖)]
lemma mollify_directional {F V : ℂ → ℂ} (hF : LocallyIntegrable F volume)
    (v : ℂ) (hw : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*V z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z v*F z)) (n : ℕ) (x : ℂ) :
    fderiv ℝ (mollify F n) x v=mollify V n x := by
  rw [mollify_eq_complex_convolution,mollify_eq_complex_convolution]
  exact weak_derivative_convolution hF v hw
    (Complex.ofRealCLM.contDiff.comp (mollifier n).contDiff_normed)
    ((mollifier n).hasCompactSupport_normed.comp_left Complex.ofReal_zero) x
lemma mollify_energy_local {V : ℂ → ℂ} (hVm : Measurable V)
    (hV : LocallyIntegrable V volume) (hVs : LocallyIntegrable (fun x => ‖V x‖^2) volume)
    (n : ℕ) (c : ℂ) (R : ℝ) :
    (∫⁻ x in closedBall c R, ENNReal.ofReal (‖mollify V n x‖^2)) ≤
      ∫⁻ z in closedBall c (R+(mollifier n).rOut), ENNReal.ofReal (‖V z‖^2) := by
  apply kernel_energy_local (mollifier n).continuous_normed
    (mollifier n).hasCompactSupport_normed (mollifier n).nonneg_normed
    (mollifier n).integral_normed hVm hV hVs
  intro y hy
  have h : y ∈ Function.support ((mollifier n).normed volume) := hy
  rw [(mollifier n).support_normed_eq] at h
  exact (show ‖y‖ < (mollifier n).rOut by simpa only [mem_ball,dist_zero_right] using h).le
theorem mollify_opNorm_energy {F V W : ℂ → ℂ} (hF : Continuous F)
    (hVm : Measurable V) (hWm : Measurable W)
    (hV : LocallyIntegrable V volume) (hW : LocallyIntegrable W volume)
    (hVs : LocallyIntegrable (fun x => ‖V x‖^2) volume)
    (hWs : LocallyIntegrable (fun x => ‖W x‖^2) volume)
    (hv : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*V z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z 1*F z))
    (hw : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*W z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z Complex.I*F z))
    (n : ℕ) (c : ℂ) (R : ℝ) :
    ENNReal.ofReal (∫ x in closedBall c R, ‖fderiv ℝ (mollify F n) x‖^2) ≤
      2*(∫⁻ z in closedBall c (R+(mollifier n).rOut),
        ENNReal.ofReal (‖V z‖^2+‖W z‖^2)) := by
  have hd := (mollify_smooth hF.locallyIntegrable n).continuous_fderiv (by simp)
  have hi : IntegrableOn (fun x => ‖fderiv ℝ (mollify F n) x‖^2) (closedBall c R) volume :=
    (hd.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c R)
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)]
  have hMv := (mollify_smooth hV n).continuous
  have hMw := (mollify_smooth hW n).continuous
  calc
    _ ≤ ∫⁻ x in closedBall c R, 2*(ENNReal.ofReal (‖mollify V n x‖^2)+
        ENNReal.ofReal (‖mollify W n x‖^2)) := by
      apply lintegral_mono
      intro x
      have hh := plane_opNorm_sq (fderiv ℝ (mollify F n) x)
      rw [mollify_directional hF.locallyIntegrable 1 hv,
        mollify_directional hF.locallyIntegrable Complex.I hw] at hh
      simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using ENNReal.ofReal_le_ofReal hh
    _ = 2*((∫⁻ x in closedBall c R, ENNReal.ofReal (‖mollify V n x‖^2))+
        ∫⁻ x in closedBall c R, ENNReal.ofReal (‖mollify W n x‖^2)) := by
      have hme : Measurable (fun x => ENNReal.ofReal (‖mollify V n x‖^2)+
          ENNReal.ofReal (‖mollify W n x‖^2)) :=
        (hMv.norm.pow 2).measurable.ennreal_ofReal.add (hMw.norm.pow 2).measurable.ennreal_ofReal
      have hmeV : Measurable (fun x => ENNReal.ofReal (‖mollify V n x‖^2)) :=
        (hMv.norm.pow 2).measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hme,lintegral_add_left hmeV]
    _ ≤ 2*((∫⁻ z in closedBall c (R+(mollifier n).rOut), ENNReal.ofReal (‖V z‖^2))+
        ∫⁻ z in closedBall c (R+(mollifier n).rOut), ENNReal.ofReal (‖W z‖^2)) :=
      mul_le_mul_right (add_le_add (mollify_energy_local hVm hV hVs n c R)
        (mollify_energy_local hWm hW hWs n c R)) 2
    _ = _ := by
      simp only [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rw [lintegral_add_left (hVm.norm.pow_const 2).ennreal_ofReal]
end CannonMetricQC
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.OpenMapMaxSphere ===
section
section
section
section
section
section
section
section
section
section
section
noncomputable section
noncomputable section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Set Metric MeasureTheory Filter Complex
open scoped Topology
namespace CannonPlane
lemma openMap_exists_max_on_sphere {u : ℂ → ℝ} (hu : Continuous u)
    (ho : IsOpenMap u) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ sphere c r, ∀ x ∈ closedBall c r, u x ≤ u z := by
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall c r).exists_isMaxOn
    ⟨c,mem_closedBall_self hr.le⟩ hu.continuousOn
  refine ⟨z,?_,hmax⟩
  have hzle : dist z c ≤ r := hz
  apply mem_sphere.mpr
  by_contra he
  have hzlt : dist z c < r := lt_of_le_of_ne hzle he
  have hop : IsOpen (u '' ball c r) := ho _ isOpen_ball
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hop (u z) ⟨z,hzlt,rfl⟩
  have hmem : u z+ε/2 ∈ ball (u z) ε := by
    rw [mem_ball,Real.dist_eq]
    have ha : |u z+ε/2-u z|=ε/2 := by rw [add_sub_cancel_left,abs_of_pos (by linarith)]
    rw [ha]; linarith
  obtain ⟨w,hw,hew⟩ := hsub hmem
  have hh : u w ≤ u z := hmax (ball_subset_closedBall hw)
  rw [hew] at hh
  linarith
lemma openMap_exists_min_on_sphere {u : ℂ → ℝ} (hu : Continuous u)
    (ho : IsOpenMap u) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ sphere c r, ∀ x ∈ closedBall c r, u z ≤ u x := by
  obtain ⟨z,hz,hh⟩ := openMap_exists_max_on_sphere hu.neg
    ((Homeomorph.neg ℝ).isOpenMap.comp ho) c hr
  exact ⟨z,hz,fun x hx => neg_le_neg_iff.mp (hh x hx)⟩
lemma homeomorph_disk_oscillation (F : ℂ ≃ₜ ℂ) (c : ℂ) {r L : ℝ}
    (hr : 0 < r) (hb : ∀ x ∈ sphere c r, ∀ y ∈ sphere c r, dist (F x) (F y) ≤ L) :
    ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, dist (F x) (F y) ≤ 2*L := by
  obtain ⟨a,ha,hamax⟩ := openMap_exists_max_on_sphere (continuous_re.comp F.continuous)
    (isOpenMap_re.comp F.isOpenMap) c hr
  obtain ⟨b,hb',hbmin⟩ := openMap_exists_min_on_sphere (continuous_re.comp F.continuous)
    (isOpenMap_re.comp F.isOpenMap) c hr
  obtain ⟨d,hd,hdmax⟩ := openMap_exists_max_on_sphere (continuous_im.comp F.continuous)
    (isOpenMap_im.comp F.isOpenMap) c hr
  obtain ⟨e,he,hemin⟩ := openMap_exists_min_on_sphere (continuous_im.comp F.continuous)
    (isOpenMap_im.comp F.isOpenMap) c hr
  intro x hx y hy
  have hre : |(F x-F y).re| ≤ L := by
    have hv := (abs_re_le_norm (F a-F b)).trans (show ‖F a-F b‖ ≤ L by simpa only [dist_eq_norm] using hb a ha b hb')
    rw [abs_le] at hv ⊢
    simp only [sub_re] at hv ⊢
    have h1 := hamax x hx
    have h2 := hamax y hy
    have h3 := hbmin x hx
    have h4 := hbmin y hy
    dsimp only [Function.comp_def] at h1 h2 h3 h4
    constructor <;> linarith [hv.2]
  have him : |(F x-F y).im| ≤ L := by
    have hv := (abs_im_le_norm (F d-F e)).trans (show ‖F d-F e‖ ≤ L by simpa only [dist_eq_norm] using hb d hd e he)
    rw [abs_le] at hv ⊢
    simp only [sub_im] at hv ⊢
    have h1 := hdmax x hx
    have h2 := hdmax y hy
    have h3 := hemin x hx
    have h4 := hemin y hy
    dsimp only [Function.comp_def] at h1 h2 h3 h4
    constructor <;> linarith [hv.2]
  rw [dist_eq_norm]
  linarith [norm_le_abs_re_add_abs_im (F x-F y)]
lemma integral_sq_cauchy {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, f t)^2 ≤ (b-a)*(∫ t in a..b, (f t)^2) := by
  let aa := ∫ t in a..b, f t
  let bb := ∫ t in a..b, (f t)^2
  let m := aa/(b-a)
  have hfi := hf.intervalIntegrable (μ := volume) a b
  have hf2 : IntervalIntegrable (fun t => (f t)^2) volume a b :=
    (hf.pow 2).intervalIntegrable a b
  have he : (∫ t in a..b, (f t-m)^2)=bb-2*m*aa+m^2*(b-a) := by
    calc
      _ = ∫ t in a..b, ((f t)^2-2*m*f t+m^2) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      _ = bb-2*m*aa+m^2*(b-a) := by
        rw [intervalIntegral.integral_add (hf2.sub (hfi.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hf2 (hfi.const_mul _),intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [smul_eq_mul,aa,bb]
        ring
  have hp : 0 ≤ ∫ t in a..b, (f t-m)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  rw [he] at hp
  have ht : 0 < b-a := sub_pos.mpr hab
  have hid : (b-a)*(bb-2*m*aa+m^2*(b-a))=(b-a)*bb-aa^2 := by
    dsimp only [m]
    field_simp
    ring
  have h := mul_nonneg ht.le hp
  rw [hid] at h
  dsimp only [aa,bb] at h
  linarith
lemma circle_derivative_bound {F : ℂ → ℂ} (hf : ContDiff ℝ 1 F) (c : ℂ)
    {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖deriv (fun t => F (circleMap c r t)) θ‖ ≤ r*‖fderiv ℝ F (circleMap c r θ)‖ := by
  have hd := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_circleMap c r θ)
  change ‖deriv (F ∘ circleMap c r) θ‖ ≤ _
  rw [hd.deriv]
  apply le_trans (ContinuousLinearMap.le_opNorm _ _)
  rw [norm_mul,norm_circleMap_zero,Complex.norm_I,abs_of_nonneg hr,mul_one,mul_comm]
lemma circle_oscillation_bound {F : ℂ → ℂ} (hf : ContDiff ℝ 1 F) (c : ℂ)
    {r : ℝ} (hr : 0 < r) :
    ∀ x ∈ sphere c r, ∀ y ∈ sphere c r,
      dist (F x) (F y) ≤ r*(∫ t in (-Real.pi)..Real.pi, ‖fderiv ℝ F (circleMap c r t)‖) := by
  let g : ℝ → ℝ := fun t => r*‖fderiv ℝ F (circleMap c r t)‖
  have hg : Continuous g := continuous_const.mul
    ((hf.continuous_fderiv (by simp)).comp (continuous_circleMap c r)).norm
  have hcircle : circleMap c r '' Ioc (-Real.pi) Real.pi=sphere c r := by
    have h := (periodic_circleMap c r).image_Ioc Real.two_pi_pos (-Real.pi)
    rw [range_circleMap,abs_of_pos hr] at h
    convert h using 2; ring_nf
  intro x hx y hy
  rw [← hcircle] at hx hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  have hbound (a b : ℝ) (ha : a ∈ Ioc (-Real.pi) Real.pi)
      (hb : b ∈ Ioc (-Real.pi) Real.pi) (hab : a ≤ b) :
      ‖F (circleMap c r b)-F (circleMap c r a)‖ ≤ ∫ t in (-Real.pi)..Real.pi, g t := by
    apply (norm_sub_le_integral_of_norm_deriv_le_of_le hab
      (hf.continuous.comp (continuous_circleMap c r)).continuousOn
      ((hf.differentiable (by simp)).comp (differentiable_circleMap c r)).differentiableOn
      (.of_forall fun t _ => circle_derivative_bound hf c hr.le t) (hg.intervalIntegrable a b)).trans
    exact intervalIntegral.integral_mono_interval ha.1.le hab hb.2
      (.of_forall fun t => mul_nonneg hr.le (norm_nonneg _))
      (hg.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_const_mul]
  change dist (F (circleMap c r a)) (F (circleMap c r b)) ≤ ∫ t in (-Real.pi)..Real.pi, g t
  rcases le_total a b with hab | hba
  · rw [dist_eq_norm, norm_sub_rev]; exact hbound a b ha hb hab
  · rw [dist_eq_norm]; exact hbound b a hb ha hba
lemma homeomorph_circle_energy (F : ℂ ≃ₜ ℂ) (hf : ContDiff ℝ 1 (F : ℂ → ℂ))
    (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      dist (F x) (F y)^2 ≤ 8*Real.pi*r^2*
        (∫ t in (-Real.pi)..Real.pi, ‖fderiv ℝ F (circleMap c r t)‖^2) := by
  intro x hx y hy
  have hosc := homeomorph_disk_oscillation F c hr (circle_oscillation_bound hf c hr) x hx y hy
  have hc : Continuous (fun t => ‖fderiv ℝ F (circleMap c r t)‖) :=
    ((hf.continuous_fderiv (by simp)).comp (continuous_circleMap c r)).norm
  have hcs := integral_sq_cauchy hc (neg_lt_self Real.pi_pos)
  have hn : 0 ≤ ∫ t in (-Real.pi)..Real.pi, ‖fderiv ℝ F (circleMap c r t)‖ :=
    intervalIntegral.integral_nonneg (neg_le_self Real.pi_pos.le) (fun _ _ => norm_nonneg _)
  have hs : dist (F x) (F y)^2 ≤ (2*(r*(∫ t in (-Real.pi)..Real.pi,
      ‖fderiv ℝ F (circleMap c r t)‖)))^2 := sq_le_sq₀ dist_nonneg (by positivity) |>.mpr hosc
  have hm := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 4*r^2 by positivity)
  nlinarith
lemma polar_circle (p : ℝ × ℝ) : Complex.polarCoord.symm p=circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
lemma continuous_polar_circle : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
  simp only [circleMap]
  fun_prop
lemma disk_polar_integral_zero {g : ℂ → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in closedBall (0 : ℂ) R, g z) =
      ∫ r in (0 : ℝ)..R, r*(∫ t in (-Real.pi)..Real.pi, g (circleMap 0 r t)) := by
  let A : Set (ℝ × ℝ) := Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi
  let T : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi
  let q : ℝ × ℝ → ℝ := fun p => p.1*g (circleMap 0 p.1 p.2)
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioo
  have hT : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioo
  have hq : Continuous q := continuous_fst.mul (hg.comp continuous_polar_circle)
  have hi : IntegrableOn q A :=
    (hq.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hid (p : ℝ × ℝ) : T.indicator
      (fun p => p.1*(closedBall (0 : ℂ) R).indicator g (Complex.polarCoord.symm p)) p =
      A.indicator q p := by
    by_cases ht : p ∈ T
    · rw [Set.indicator_of_mem ht]
      have hr : 0 < p.1 := ht.1
      have hc : Complex.polarCoord.symm p ∈ closedBall (0 : ℂ) R ↔ p.1 ≤ R := by
        simp only [mem_closedBall,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hr]
      by_cases hle : p.1 ≤ R
      · rw [Set.indicator_of_mem (hc.mpr hle),Set.indicator_of_mem (show p ∈ A from ⟨⟨hr,hle⟩,ht.2⟩)]
        simp only [q,polar_circle]
      · rw [Set.indicator_of_notMem (not_iff_not.mpr hc |>.mpr hle),
          Set.indicator_of_notMem (show p ∉ A from fun hp => hle hp.1.2),mul_zero]
    · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem
        (show p ∉ A from fun hp => ht ⟨hp.1.1,hp.2⟩)]
  calc
    _ = ∫ z, (closedBall (0 : ℂ) R).indicator g z := (integral_indicator measurableSet_closedBall).symm
    _ = ∫ p in T, p.1*(closedBall (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) := by
      simpa only [T,smul_eq_mul,_root_.polarCoord] using
        (Complex.integral_comp_polarCoord_symm ((closedBall (0 : ℂ) R).indicator g)).symm
    _ = ∫ p, A.indicator q p := by rw [← integral_indicator hT]; exact integral_congr_ae (.of_forall hid)
    _ = ∫ p in A, q p := integral_indicator hA
    _ = ∫ r in Ioc (0 : ℝ) R, ∫ t in Ioo (-Real.pi) Real.pi, r*g (circleMap 0 r t) := by
      rw [Measure.volume_eq_prod] at hi ⊢
      exact setIntegral_prod q hi
    _ = ∫ r in (0 : ℝ)..R, r*(∫ t in (-Real.pi)..Real.pi, g (circleMap 0 r t)) := by
      rw [intervalIntegral.integral_of_le hR]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
lemma translated_disk_integral (g : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    (∫ z in closedBall (0 : ℂ) R, g (c+z)) = ∫ z in closedBall c R, g z := by
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall]
  calc
    _ = ∫ z, (closedBall c R).indicator g (c+z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      have he : c+z ∈ closedBall c R ↔ z ∈ closedBall (0 : ℂ) R := by
        simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero]
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (he.mpr hz)]
      · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (not_iff_not.mpr he |>.mpr hz)]
    _ = _ := integral_add_left_eq_self _ c
lemma disk_polar_integral {g : ℂ → ℝ} (hg : Continuous g) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in closedBall c R, g z) =
      ∫ r in (0 : ℝ)..R, r*(∫ t in (-Real.pi)..Real.pi, g (circleMap c r t)) := by
  rw [← translated_disk_integral g c R]
  have hc : Continuous (fun z : ℂ => g (c+z)) := hg.comp (continuous_const.add continuous_id)
  simpa only [circleMap,zero_add] using disk_polar_integral_zero hc hR
lemma continuous_circle_integral {g : ℂ → ℝ} (hg : Continuous g) (c : ℂ) :
    Continuous (fun r : ℝ => ∫ t in (-Real.pi)..Real.pi, g (circleMap c r t)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  exact hg.comp (by simp only [circleMap]; fun_prop)
lemma approximate_circle_energy (F : ℂ ≃ₜ ℂ) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (x y : ℂ) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r)
    (happ : ∀ z ∈ sphere c r, dist (F z) (g z) ≤ dist (F x) (F y)/8) :
    dist (F x) (F y)^2 ≤ 32*Real.pi*r^2*
      (∫ t in (-Real.pi)..Real.pi, ‖fderiv ℝ g (circleMap c r t)‖^2) := by
  let I := ∫ t in (-Real.pi)..Real.pi, ‖fderiv ℝ g (circleMap c r t)‖
  have hb : ∀ a ∈ sphere c r, ∀ b ∈ sphere c r,
      dist (F a) (F b) ≤ r*I+dist (F x) (F y)/4 := by
    intro a ha b hb
    have ho := circle_oscillation_bound hg c hr a ha b hb
    have ht := dist_triangle4 (F a) (g a) (g b) (F b)
    have ha' := happ a ha
    have hb' := happ b hb
    rw [dist_comm (g b) (F b)] at ht
    dsimp only [I] at *
    linarith
  have hosc := homeomorph_disk_oscillation F c hr hb x hx y hy
  have hc : Continuous (fun t => ‖fderiv ℝ g (circleMap c r t)‖) :=
    ((hg.continuous_fderiv (by simp)).comp (continuous_circleMap c r)).norm
  have hcs := integral_sq_cauchy hc (neg_lt_self Real.pi_pos)
  have hn : 0 ≤ I := intervalIntegral.integral_nonneg
    (neg_le_self Real.pi_pos.le) (fun _ _ => norm_nonneg _)
  have hd : dist (F x) (F y) ≤ 4*(r*I) := by linarith
  have hs : dist (F x) (F y)^2 ≤ (4*(r*I))^2 :=
    (sq_le_sq₀ dist_nonneg (by positivity)).mpr hd
  have hm := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 16*r^2 by positivity)
  dsimp only [I] at hs
  nlinarith
lemma approximate_log_energy (F : ℂ ≃ₜ ℂ) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (c : ℂ) {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (x y : ℂ) (hx : x ∈ closedBall c s) (hy : y ∈ closedBall c s)
    (happ : ∀ z ∈ closedBall c R, dist (F z) (g z) ≤ dist (F x) (F y)/8) :
      dist (F x) (F y)^2*Real.log (R/s) ≤
        32*Real.pi*(∫ z in closedBall c R, ‖fderiv ℝ g z‖^2) := by
  let e : ℝ → ℝ := fun r => r*(∫ t in (-Real.pi)..Real.pi, ‖fderiv ℝ g (circleMap c r t)‖^2)
  have hg' : Continuous (fun z => ‖fderiv ℝ g z‖^2) := (hg.continuous_fderiv (by simp)).norm.pow 2
  have he : Continuous e := continuous_id.mul (continuous_circle_integral hg' c)
  have hi : IntervalIntegrable (fun r => dist (F x) (F y)^2/r) volume s R := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div continuousOn_id
    intro r hr
    rw [uIcc_of_le hsR] at hr
    exact ne_of_gt (hs.trans_le hr.1)
  have hb : (∫ r in s..R, dist (F x) (F y)^2/r) ≤ ∫ r in s..R, 32*Real.pi*e r := by
    apply intervalIntegral.integral_mono_on hsR hi (he.const_mul _ |>.intervalIntegrable s R)
    intro r hr
    have hrp := hs.trans_le hr.1
    have h := approximate_circle_energy F hg c hrp x y
      (closedBall_subset_closedBall hr.1 hx) (closedBall_subset_closedBall hr.1 hy)
      (fun z hz => happ z (closedBall_subset_closedBall hr.2 (sphere_subset_closedBall hz)))
    apply (div_le_iff₀ hrp).mpr
    dsimp only [e]
    nlinarith
  have hm : (∫ r in s..R, e r) ≤ ∫ r in (0 : ℝ)..R, e r := by
    apply intervalIntegral.integral_mono_interval hs.le hsR le_rfl _ (he.intervalIntegrable _ _)
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro r hr
    exact mul_nonneg hr.1.le (intervalIntegral.integral_nonneg (neg_le_self Real.pi_pos.le)
      (fun _ _ => sq_nonneg _))
  rw [show (∫ r in s..R, dist (F x) (F y)^2/r)=dist (F x) (F y)^2*Real.log (R/s) by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hs (hs.trans_le hsR)]
    simp only [div_eq_mul_inv]] at hb
  rw [intervalIntegral.integral_const_mul] at hb
  apply hb.trans
  rw [disk_polar_integral hg' c (hs.le.trans hsR)]
  exact mul_le_mul_of_nonneg_left hm (by positivity)
end CannonPlane
namespace CannonMetricQC
open MeasureTheory Set Metric Filter Function ContinuousLinearMap
open scoped Topology Convolution ENNReal NNReal
theorem weak_homeomorph_log_energy (F : ℂ ≃ₜ ℂ) {V W : ℂ → ℂ}
    (hVm : Measurable V) (hWm : Measurable W)
    (hV : LocallyIntegrable V volume) (hW : LocallyIntegrable W volume)
    (hVs : LocallyIntegrable (fun x => ‖V x‖^2) volume)
    (hWs : LocallyIntegrable (fun x => ‖W x‖^2) volume)
    (hv : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*V z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z 1*F z))
    (hw : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*W z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z Complex.I*F z))
    (c : ℂ) {s R T : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hRT : R < T)
    (x y : ℂ) (hx : x ∈ closedBall c s) (hy : y ∈ closedBall c s) :
    ENNReal.ofReal (dist (F x) (F y)^2*Real.log (R/s)) ≤
      ENNReal.ofReal (64*Real.pi)*(∫⁻ z in closedBall c T,
        ENNReal.ofReal (‖V z‖^2+‖W z‖^2)) := by
  by_cases he : F x=F y
  · simp [he]
  have hd : 0 < dist (F x) (F y)/8 := div_pos (dist_pos.mpr he) (by norm_num)
  have htu := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (mollify_locally_uniform F.continuous) _ (isCompact_closedBall c R)
  have hu := Metric.tendstoUniformlyOn_iff.mp htu _ hd
  have hr := mollifier_radius_tendsto.eventually (gt_mem_nhds (sub_pos.mpr hRT))
  obtain ⟨n,hn,hnr⟩ := (hu.and hr).exists
  have hl := CannonPlane.approximate_log_energy F
    ((mollify_smooth F.continuous.locallyIntegrable n).of_le (by simp)) c hs hsR x y hx hy
    (fun z hz => (hn z hz).le)
  have hE := mollify_opNorm_energy F.continuous hVm hWm hV hW hVs hWs hv hw n c R
  have hm : (∫⁻ z in closedBall c (R+(mollifier n).rOut),
      ENNReal.ofReal (‖V z‖^2+‖W z‖^2)) ≤
      ∫⁻ z in closedBall c T, ENNReal.ofReal (‖V z‖^2+‖W z‖^2) :=
    lintegral_mono_set (closedBall_subset_closedBall (by linarith))
  calc
    _ ≤ ENNReal.ofReal (32*Real.pi)*
        ENNReal.ofReal (∫ z in closedBall c R, ‖fderiv ℝ (mollify F n) z‖^2) := by
      simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 32*Real.pi)] using
        ENNReal.ofReal_le_ofReal hl
    _ ≤ ENNReal.ofReal (32*Real.pi)*(2*(∫⁻ z in closedBall c T,
        ENNReal.ofReal (‖V z‖^2+‖W z‖^2))) :=
      mul_le_mul_right (hE.trans (mul_le_mul_right hm 2)) _
    _ = _ := by
      rw [← mul_assoc,← show ENNReal.ofReal (32*Real.pi*2)=ENNReal.ofReal (32*Real.pi)*2 by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]]
      congr 2; ring
end CannonMetricQC
noncomputable section
namespace CannonMetricQC
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal NNReal
lemma WeakQS.two {f : ℂ → ℂ} {H : ℝ} (hH : 0 ≤ H) (hf : WeakQS f H)
    (x y z : ℂ) (h : dist x y ≤ 2*dist x z) :
    dist (f x) (f y) ≤ H*(H+1)*dist (f x) (f z) := by
  let u := midpoint ℝ x y
  have hxu : dist x u=dist x y/2 := by simp [u,dist_left_midpoint,div_eq_mul_inv,mul_comm]
  have hux : dist u x=dist x y/2 := by rw [dist_comm,hxu]
  have huy : dist u y=dist x y/2 := by simp [u,dist_midpoint_right,div_eq_mul_inv,mul_comm]
  have h1 := hf x u z (show dist x u ≤ dist x z by rw [hxu]; linarith)
  have h2 := hf u y x (by rw [huy,hux])
  rw [dist_comm (f u) (f x)] at h2
  have h3 := dist_triangle (f x) (f u) (f y)
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ H+1 by positivity)
  nlinarith
lemma WeakQS.four {f : ℂ → ℂ} {H : ℝ} (hH : 0 ≤ H) (hf : WeakQS f H)
    (x y z : ℂ) (h : dist x y ≤ 4*dist x z) :
    dist (f x) (f y) ≤ (H*(H+1))^2*dist (f x) (f z) := by
  let u := midpoint ℝ x y
  have hxu : dist x u=dist x y/2 := by simp [u,dist_left_midpoint,div_eq_mul_inv,mul_comm]
  have h1 := hf.two hH x y u (by rw [hxu]; linarith)
  have h2 := hf.two hH x u z (by rw [hxu]; linarith)
  exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ H*(H+1) by positivity)])
theorem imageArea_upper_four (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hf : WeakQS f H) (x y : ℂ) {R : ℝ} (hR : R ≤ 4*dist x y) :
    imageArea f (closedBall x R) ≤ ENNReal.ofReal (Real.pi*(H*(H+1))^4)*
      ENNReal.ofReal (dist (f x) (f y)^2) := by
  have hsub : f '' closedBall x R ⊆ closedBall (f x) ((H*(H+1))^2*dist (f x) (f y)) := by
    rintro w ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_comm]
    apply hf.four hH.le
    exact (show dist x z ≤ R by simpa only [mem_closedBall,dist_comm] using hz).trans hR
  rw [imageArea_apply f isClosed_closedBall.measurableSet]
  apply (measure_mono (μ:=volume) hsub).trans
  rw [Complex.volume_closedBall]
  have hpi : (NNReal.pi : ℝ≥0∞)=ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
  rw [hpi,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith
end CannonMetricQC
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace CannonMetricQC
theorem measure_le_of_closedBall_le (μ ν : Measure ℂ) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν]
    (h : ∀ x r, 0 < r → μ (closedBall x r) ≤ ν (closedBall x r)) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s _
  apply (Besicovitch.vitaliFamily μ).measure_le_of_frequently_le ν
    Measure.AbsolutelyContinuous.rfl s
  intro x _
  apply (Besicovitch.tendsto_filterAt μ x).frequently
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h x r hr
lemma locallyIntegrable_density_locallyFinite {e : ℂ → ℝ}
    (he : LocallyIntegrable e volume) (hp : ∀ x, 0 ≤ e x) :
    IsLocallyFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (e x))) where
  finiteAtNhds x := by
    refine ⟨closedBall x 1,closedBall_mem_nhds x (by norm_num),?_⟩
    rw [withDensity_apply _ isClosed_closedBall.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal (he.integrableOn_isCompact (isCompact_closedBall x 1))
        (.of_forall hp)]
    exact ENNReal.ofReal_lt_top
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Set Metric Filter Function ContinuousLinearMap
open scoped Topology Convolution ENNReal NNReal
theorem weakQS_imageArea_le_energy (F : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hF : WeakQS F H) {V W : ℂ → ℂ}
    (hVm : Measurable V) (hWm : Measurable W)
    (hV : LocallyIntegrable V volume) (hW : LocallyIntegrable W volume)
    (hVs : LocallyIntegrable (fun x => ‖V x‖^2) volume)
    (hWs : LocallyIntegrable (fun x => ‖W x‖^2) volume)
    (hv : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*V z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z 1*F z))
    (hw : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*W z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z Complex.I*F z)) :
    imageArea F ≤ (Real.toNNReal (Real.pi*(H*(H+1))^4*(64*Real.pi/Real.log 2))) •
      volume.withDensity (fun z => ENNReal.ofReal (‖V z‖^2+‖W z‖^2)) := by
  let ν := volume.withDensity (fun z => ENNReal.ofReal (‖V z‖^2+‖W z‖^2))
  let : IsLocallyFiniteMeasure ν := locallyIntegrable_density_locallyFinite
    (hVs.add hWs) (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply measure_le_of_closedBall_le
  intro c R hR
  let y : ℂ := c+(R/4:ℝ)
  have hcy : dist c y=R/4 := by
    dsimp [y]
    rw [dist_eq_norm]
    have he : c-(c+(R/4:ℝ))=(-(R/4:ℝ):ℂ) := by push_cast; ring
    rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hy : y ∈ closedBall c (R/4) := by rw [mem_closedBall,dist_comm,hcy]
  have hl := weak_homeomorph_log_energy F hVm hWm hV hW hVs hWs hv hw c
    (by positivity : 0 < R/4) (by linarith : R/4 ≤ R/2) (by linarith : R/2 < R)
    c y (mem_closedBall_self (by positivity)) hy
  have heq : R/2/(R/4)=(2:ℝ) := by field_simp; ring
  rw [heq,ENNReal.ofReal_mul (sq_nonneg _)] at hl
  have hp : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hp0 : ENNReal.ofReal (Real.log (2:ℝ)) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hle := (ENNReal.le_div_iff_mul_le (Or.inl hp0) (Or.inl ENNReal.ofReal_ne_top)).mpr hl
  have hbound : ENNReal.ofReal (dist (F c) (F y)^2) ≤
      ENNReal.ofReal (64*Real.pi/Real.log 2)*ν (closedBall c R) := by
    dsimp [ν]
    rw [withDensity_apply _ isClosed_closedBall.measurableSet,ENNReal.ofReal_div_of_pos hp]
    simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hle
  have ha := imageArea_upper_four F hH hF c y (show R ≤ 4*dist c y by rw [hcy]; linarith)
  change imageArea F (closedBall c R) ≤
    ENNReal.ofReal (Real.pi*(H*(H+1))^4*(64*Real.pi/Real.log 2))*ν (closedBall c R)
  calc
    _ ≤ ENNReal.ofReal (Real.pi*(H*(H+1))^4)*ENNReal.ofReal (dist (F c) (F y)^2) := ha
    _ ≤ ENNReal.ofReal (Real.pi*(H*(H+1))^4)*
        (ENNReal.ofReal (64*Real.pi/Real.log 2)*ν (closedBall c R)) :=
      mul_le_mul_right hbound _
    _ = _ := by rw [ENNReal.ofReal_mul (show 0 ≤ Real.pi*(H*(H+1))^4 by positivity),mul_assoc]
theorem weakQS_weakW12_imageArea_ac (F : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H)
    (hF : WeakQS F H) {V W : ℂ → ℂ}
    (hVm : Measurable V) (hWm : Measurable W)
    (hV : LocallyIntegrable V volume) (hW : LocallyIntegrable W volume)
    (hVs : LocallyIntegrable (fun x => ‖V x‖^2) volume)
    (hWs : LocallyIntegrable (fun x => ‖W x‖^2) volume)
    (hv : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*V z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z 1*F z))
    (hw : ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*W z)= -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z Complex.I*F z)) :
    imageArea F ≪ volume := by
  exact (Measure.absolutelyContinuous_of_le
    (weakQS_imageArea_le_energy F hH hF hVm hWm hV hW hVs hWs hv hw)).trans
      (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _))
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal
lemma weakQS_full_weakW12 (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H) (hf : WeakQS f H) (v : ℂ) :
    LocallyIntegrable (fun x => fderiv ℝ (f : ℂ → ℂ) x v) volume ∧
    LocallyIntegrable (fun x => ‖fderiv ℝ (f : ℂ → ℂ) x v‖^2) volume ∧
    ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, φ z*fderiv ℝ (f : ℂ → ℂ) z v)=
        -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z v*f z) := by
  have hp (K : Set ℂ) (hK : IsCompact K) :
      IntegrableOn (fun x => fderiv ℝ (f : ℂ → ℂ) x v) K volume ∧
      IntegrableOn (fun x => ‖fderiv ℝ (f : ℂ → ℂ) x v‖^2) K volume := by
    obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mp hK.isBounded
    have hm := (weakQS_local_weakW12 f hH hf R v).1
    let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
      ⟨by simpa using (isCompact_closedBall (0 : ℂ) R).measure_lt_top (μ := volume)⟩
    have hv : IntegrableOn (fun x => fderiv ℝ (f : ℂ → ℂ) x v)
        (closedBall (0 : ℂ) R) volume := MemLp.integrable (by norm_num) hm
    have hs : IntegrableOn (fun x => ‖fderiv ℝ (f : ℂ → ℂ) x v‖^2)
        (closedBall (0 : ℂ) R) volume :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    exact ⟨hv.mono_set hR, hs.mono_set hR⟩
  refine ⟨locallyIntegrable_iff.mpr (fun K hK => (hp K hK).1),
    locallyIntegrable_iff.mpr (fun K hK => (hp K hK).2),?_⟩
  intro φ hφ
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mp hφ.isBounded
  exact (weakQS_local_weakW12 f hH hf R v).2 φ hR
theorem weakQS_imageArea_ac (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H) (hf : WeakQS f H) :
    imageArea f ≪ volume := by
  obtain ⟨hV,hVs,hv⟩ := weakQS_full_weakW12 f hH hf 1
  obtain ⟨hW,hWs,hw⟩ := weakQS_full_weakW12 f hH hf Complex.I
  exact weakQS_weakW12_imageArea_ac f hH hf
    (measurable_fderiv_apply_const ℝ (f : ℂ → ℂ) 1)
    (measurable_fderiv_apply_const ℝ (f : ℂ → ℂ) Complex.I) hV hW hVs hWs hv hw
theorem weakQS_image_null (f : ℂ ≃ₜ ℂ) {H : ℝ} (hH : 0 < H) (hf : WeakQS f H)
    {S : Set ℂ} (hS : volume S=0) : volume (f '' S)=0 := by
  have ht := weakQS_imageArea_ac f hH hf
  have hz : imageArea f (toMeasurable volume S)=0 := ht (by simpa only [measure_toMeasurable] using hS)
  rw [imageArea_apply f (measurableSet_toMeasurable _ _)] at hz
  exact measure_mono_null (image_mono (subset_toMeasurable volume S)) hz
end CannonMetricQC
namespace CannonMetricQC
open MeasureTheory Filter
open scoped Topology
theorem weakQS_quasiMeasurePreserving (f : ℂ ≃ₜ ℂ) {H : ℝ}
    (hH : 0 < H) (hf : WeakQS f.symm H) :
    Measure.QuasiMeasurePreserving (f : ℂ → ℂ) volume volume := by
  refine ⟨f.continuous.measurable,?_⟩
  simpa only [imageArea,Homeomorph.symm_symm] using weakQS_imageArea_ac f.symm hH hf
theorem weakQS_ae_bijective_fderiv (f : ℂ ≃ₜ ℂ) {H J : ℝ}
    (hH : 0 < H) (hJ : 0 < J) (hf : WeakQS f H) (hi : WeakQS f.symm J) :
    ∀ᵐ x : ℂ, Function.Bijective (fderiv ℝ (f : ℂ → ℂ) x) := by
  have hm := weakQS_quasiMeasurePreserving f hJ hi
  filter_upwards [weakQS_ae_differentiable f hH hf,
    hm.ae (weakQS_ae_differentiable f.symm hJ hi)] with x hx hy
  have hc := hy.hasFDerivAt.comp x hx.hasFDerivAt
  have hid : (f.symm : ℂ → ℂ) ∘ (f : ℂ → ℂ)=id := by funext z; simp
  rw [hid] at hc
  have hh := hc.unique (hasFDerivAt_id x)
  have hl : Function.LeftInverse (fderiv ℝ (f.symm : ℂ → ℂ) (f x))
      (fderiv ℝ (f : ℂ → ℂ) x) := by
    intro z
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A z) hh
  exact ⟨hl.injective,LinearMap.injective_iff_surjective.mp hl.injective⟩
theorem weakQS_ae_fderiv_comp (f g : ℂ ≃ₜ ℂ) {H J K : ℝ}
    (hH : 0 < H) (hJ : 0 < J) (hK : 0 < K)
    (hf : WeakQS f H) (hg : WeakQS g J) (hgi : WeakQS g.symm K) :
    ∀ᵐ x : ℂ, fderiv ℝ (fun z => f (g z)) x =
      (fderiv ℝ (f : ℂ → ℂ) (g x)).comp (fderiv ℝ (g : ℂ → ℂ) x) := by
  filter_upwards [weakQS_ae_differentiable g hJ hg,
    (weakQS_quasiMeasurePreserving g hK hgi).ae (weakQS_ae_differentiable f hH hf)]
      with x hx hy
  exact (hy.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
end CannonMetricQC
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
-- === MOD: OAI.Geometry.Cannon.Beltrami.RectCrossing ===
section
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonRealPlane
lemma integral_sq_cauchy {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, f t)^2 ≤ (b-a)*(∫ t in a..b, (f t)^2) := by
  let aa := ∫ t in a..b, f t
  let bb := ∫ t in a..b, (f t)^2
  let m := aa/(b-a)
  have hfi := hf.intervalIntegrable (μ := volume) a b
  have hf2 : IntervalIntegrable (fun t => (f t)^2) volume a b :=
    (hf.pow 2).intervalIntegrable a b
  have he : (∫ t in a..b, (f t-m)^2)=bb-2*m*aa+m^2*(b-a) := by
    calc
      _ = ∫ t in a..b, ((f t)^2-2*m*f t+m^2) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      _ = bb-2*m*aa+m^2*(b-a) := by
        rw [intervalIntegral.integral_add (hf2.sub (hfi.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hf2 (hfi.const_mul _),intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [smul_eq_mul,aa,bb]
        ring
  have hp : 0 ≤ ∫ t in a..b, (f t-m)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  rw [he] at hp
  have ht : 0 < b-a := sub_pos.mpr hab
  have hid : (b-a)*(bb-2*m*aa+m^2*(b-a))=(b-a)*bb-aa^2 := by
    dsimp only [m]
    field_simp
    ring
  have h := mul_nonneg ht.le hp
  rw [hid] at h
  dsimp only [aa,bb] at h
  linarith
lemma line_energy_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q : ℝ → ℝ}
    (hq : Continuous q) (hp : ∀ x, 0 ≤ q x) (hb : ∀ x, ‖deriv f x‖ ≤ q x)
    {a b x y : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x-f y‖^2 ≤ (b-a)*(∫ t in a..b, (q t)^2) := by
  have hbound (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      ‖f y-f x‖ ≤ ∫ t in a..b, q t := by
    apply (norm_sub_le_integral_of_norm_deriv_le_of_le hxy hf.continuous.continuousOn
      (hf.differentiable (by simp)).differentiableOn (.of_forall (fun t _ => hb t))
      (hq.intervalIntegrable x y)).trans
    exact intervalIntegral.integral_mono_interval hx.1 hxy hy.2 (.of_forall hp)
      (hq.intervalIntegrable a b)
  have h : ‖f x-f y‖ ≤ ∫ t in a..b, q t := by
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev]; exact hbound x y hx hy hxy
    · exact hbound y x hy hx hyx
  have hn : 0 ≤ ∫ t in a..b, q t := intervalIntegral.integral_nonneg hab.le (fun t _ => hp t)
  exact ((sq_le_sq₀ (norm_nonneg _) hn).mpr h).trans (integral_sq_cauchy hq hab)
lemma continuous_line_integral {q : ℝ × ℝ → ℝ} (hq : Continuous q) (a b : ℝ) :
    Continuous (fun x => ∫ y in Icc a b, q (x,y)) :=
  continuous_parametric_integral_of_continuous (f:=fun x y => q (x,y)) hq isCompact_Icc
lemma exists_line_below_average {f : ℝ → ℝ} (hf : Continuous f) {a b E : ℝ}
    (hab : a < b) (hE : (∫ x in Icc a b, f x) ≤ E) :
    ∃ x ∈ Icc a b, f x ≤ E/(b-a) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,left_mem_Icc.mpr hab.le⟩ hf.continuousOn
  refine ⟨x,hx,(le_div_iff₀ (sub_pos.mpr hab)).mpr ?_⟩
  have hm : (b-a)*f x ≤ ∫ t in Icc a b, f t := by
    calc
      _ = ∫ _t in Icc a b, f x := by simp [Real.volume_real_Icc,hab.le,smul_eq_mul]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
        (hf.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc (fun t ht => hmin ht)
  linarith
lemma rectangle_fubini {q : ℝ × ℝ → ℝ} (hq : Continuous q) (a b : ℝ) :
    (∫ p in Icc a b ×ˢ Icc a b, q p) = ∫ x in Icc a b, ∫ y in Icc a b, q (x,y) := by
  have hi : IntegrableOn q (Icc a b ×ˢ Icc a b) volume :=
    hq.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hi ⊢
  exact setIntegral_prod q hi
lemma rectangle_fubini_swap {q : ℝ × ℝ → ℝ} (hq : Continuous q) (a b : ℝ) :
    (∫ p in Icc a b ×ˢ Icc a b, q p) = ∫ y in Icc a b, ∫ x in Icc a b, q (x,y) := by
  rw [rectangle_fubini hq]
  have hi : IntegrableOn q (Icc a b ×ˢ Icc a b) volume :=
    hq.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hi
  change Integrable q ((volume.prod volume).restrict (Icc a b ×ˢ Icc a b)) at hi
  rw [← Measure.prod_restrict (Icc a b) (Icc a b)] at hi
  exact integral_integral_swap hi
lemma vertical_slice_energy {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {a b x y y' : ℝ} (hab : a < b) (hy : y ∈ Icc a b) (hy' : y' ∈ Icc a b) :
    ‖u (x,y)-u (x,y')‖^2 ≤ (b-a)*(∫ t in Icc a b, ‖fderiv ℝ u (x,t)‖^2) := by
  have hf : ContDiff ℝ 1 (fun t : ℝ => u (x,t)) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hq : Continuous (fun t : ℝ => ‖fderiv ℝ u (x,t)‖) :=
    ((hu.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).norm
  have hd (t : ℝ) : ‖deriv (fun s : ℝ => u (x,s)) t‖ ≤ ‖fderiv ℝ u (x,t)‖ := by
    have hs : HasDerivAt (fun s : ℝ => (x,s)) (0,1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have H := (hu.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t hs
    simp only [Function.comp_def] at H
    rw [H.deriv]
    simpa using ContinuousLinearMap.le_opNorm (fderiv ℝ u (x,t)) (0,1)
  have H := line_energy_bound hf hq (fun t => norm_nonneg _) hd hab hy hy'
  rw [intervalIntegral.integral_of_le hab.le,← integral_Icc_eq_integral_Ioc] at H
  exact H
lemma horizontal_slice_energy {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {a b x x' y : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a b) :
    ‖u (x,y)-u (x',y)‖^2 ≤ (b-a)*(∫ t in Icc a b, ‖fderiv ℝ u (t,y)‖^2) := by
  have hf : ContDiff ℝ 1 (fun t : ℝ => u (t,y)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hq : Continuous (fun t : ℝ => ‖fderiv ℝ u (t,y)‖) :=
    ((hu.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).norm
  have hd (t : ℝ) : ‖deriv (fun s : ℝ => u (s,y)) t‖ ≤ ‖fderiv ℝ u (t,y)‖ := by
    have hs : HasDerivAt (fun s : ℝ => (s,y)) (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have H := (hu.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt t hs
    simp only [Function.comp_def] at H
    rw [H.deriv]
    simpa using ContinuousLinearMap.le_opNorm (fderiv ℝ u (t,y)) (1,0)
  have H := line_energy_bound hf hq (fun t => norm_nonneg _) hd hab hx hx'
  rw [intervalIntegral.integral_of_le hab.le,← integral_Icc_eq_integral_Ioc] at H
  exact H
public def RectCrossing (u : ℝ × ℝ → ℝ) (c : ℝ) (A B δ : ℝ) : Prop :=
  ∃ a b : ℝ, a ∈ Icc A B ∧ b ∈ Icc A B ∧ δ ≤ b-a ∧
    ((∀ t ∈ Icc a b, ∃ y ∈ Icc A B, u (t,y)=c) ∨
     (∀ t ∈ Icc a b, ∃ x ∈ Icc A B, u (x,t)=c))
lemma norm_sq_triangle (a b c : ℝ) : ‖a-c‖^2 ≤ 2*‖a-b‖^2+2*‖b-c‖^2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub a b c
  have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  nlinarith [sq_nonneg (‖a-b‖-‖b-c‖)]
theorem rectangle_capacity_bound {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {A B δ : ℝ} (hAB : A < B) (hδ : 0 < δ)
    (h0 : RectCrossing u 0 A B δ) (h1 : RectCrossing u 1 A B δ) :
    1 ≤ 8*((B-A)/δ+1)*(∫ p in Icc A B ×ˢ Icc A B, ‖fderiv ℝ u p‖^2) := by
  let q (p : ℝ × ℝ) := ‖fderiv ℝ u p‖^2
  let E := ∫ p in Icc A B ×ˢ Icc A B, q p
  let V (x : ℝ) := ∫ y in Icc A B, q (x,y)
  let H (y : ℝ) := ∫ x in Icc A B, q (x,y)
  have hq : Continuous q := (hu.continuous_fderiv (by simp)).norm.pow 2
  have hV : Continuous V := continuous_line_integral hq A B
  have hH : Continuous H := continuous_line_integral (hq.comp continuous_swap) A B
  have hqp (p : ℝ × ℝ) : 0 ≤ q p := sq_nonneg _
  have hVp (x : ℝ) : 0 ≤ V x := integral_nonneg (fun y => hqp _)
  have hHp (y : ℝ) : 0 ≤ H y := integral_nonneg (fun x => hqp _)
  have hEp : 0 ≤ E := integral_nonneg hqp
  have hEV : (∫ x in Icc A B, V x)=E := (rectangle_fubini hq A B).symm
  have hEH : (∫ y in Icc A B, H y)=E := (rectangle_fubini_swap hq A B).symm
  obtain ⟨x,hx,hxE⟩ := exists_line_below_average hV hAB hEV.le
  obtain ⟨y,hy,hyE⟩ := exists_line_below_average hH hAB hEH.le
  have hcross (c : ℝ) (hc : RectCrossing u c A B δ) :
      ‖u (x,y)-c‖^2 ≤ 2*((B-A)/δ+1)*E := by
    obtain ⟨a,b,ha,hb,hspan,hcross⟩ := hc
    have hab : a < b := by linarith
    have hsub : Icc a b ⊆ Icc A B := Icc_subset_Icc ha.1 hb.2
    rcases hcross with hvertical | hhorizontal
    · have hint : (∫ t in Icc a b, V t) ≤ E := by
        rw [← hEV]
        exact setIntegral_mono_set (hV.continuousOn.integrableOn_compact isCompact_Icc)
          (.of_forall hVp) (.of_forall hsub)
      obtain ⟨t,ht,htE⟩ := exists_line_below_average hV hab hint
      have htE' : V t ≤ E/δ := htE.trans (div_le_div_of_nonneg_left hEp hδ hspan)
      obtain ⟨s,hs,heq⟩ := hvertical t ht
      have hv := vertical_slice_energy hu hAB hy hs (x:=t)
      have hh := horizontal_slice_energy hu hAB hx (hsub ht) (y:=y)
      have htri := norm_sq_triangle (u (x,y)) (u (t,y)) (u (t,s))
      rw [heq] at htri hv
      change ‖u (t,y)-c‖^2 ≤ (B-A)*V t at hv
      change ‖u (x,y)-u (t,y)‖^2 ≤ (B-A)*H y at hh
      have hv' := hv.trans (mul_le_mul_of_nonneg_left htE' (sub_pos.mpr hAB).le)
      have hh' := hh.trans (mul_le_mul_of_nonneg_left hyE (sub_pos.mpr hAB).le)
      rw [mul_div_cancel₀ _ (sub_pos.mpr hAB).ne'] at hh'
      have hid : (B-A)*(E/δ)=((B-A)/δ)*E := by ring
      rw [hid] at hv'
      nlinarith
    · have hint : (∫ t in Icc a b, H t) ≤ E := by
        rw [← hEH]
        exact setIntegral_mono_set (hH.continuousOn.integrableOn_compact isCompact_Icc)
          (.of_forall hHp) (.of_forall hsub)
      obtain ⟨t,ht,htE⟩ := exists_line_below_average hH hab hint
      have htE' : H t ≤ E/δ := htE.trans (div_le_div_of_nonneg_left hEp hδ hspan)
      obtain ⟨s,hs,heq⟩ := hhorizontal t ht
      have hv := vertical_slice_energy hu hAB hy (hsub ht) (x:=x)
      have hh := horizontal_slice_energy hu hAB hx hs (y:=t)
      have htri := norm_sq_triangle (u (x,y)) (u (x,t)) (u (s,t))
      rw [heq] at htri hh
      change ‖u (x,y)-u (x,t)‖^2 ≤ (B-A)*V x at hv
      change ‖u (x,t)-c‖^2 ≤ (B-A)*H t at hh
      have hv' := hv.trans (mul_le_mul_of_nonneg_left hxE (sub_pos.mpr hAB).le)
      have hh' := hh.trans (mul_le_mul_of_nonneg_left htE' (sub_pos.mpr hAB).le)
      rw [mul_div_cancel₀ _ (sub_pos.mpr hAB).ne'] at hv'
      have hid : (B-A)*(E/δ)=((B-A)/δ)*E := by ring
      rw [hid] at hh'
      nlinarith
  have H0 := hcross 0 h0
  have H1 := hcross 1 h1
  have ht := norm_sq_triangle (0:ℝ) (u (x,y)) 1
  simp only [zero_sub,norm_neg,norm_one,one_pow] at ht
  simp only [sub_zero] at H0
  change 1 ≤ 8*((B-A)/δ+1)*E
  nlinarith
lemma preconnected_rectCrossing {u : ℝ × ℝ → ℝ} {c : ℝ}
    {E : Set (ℝ × ℝ)} (hEc : IsPreconnected E) {A B δ : ℝ}
    (hbox : E ⊆ Icc A B ×ˢ Icc A B) (hu : ∀ p ∈ E, u p=c)
    {p q : ℝ × ℝ} (hp : p ∈ E) (hq : q ∈ E) (hd : δ ≤ dist p q) :
    RectCrossing u c A B δ := by
  have hpB := hbox hp
  have hqB := hbox hq
  have hd' : δ ≤ dist p.1 q.1 ∨ δ ≤ dist p.2 q.2 := by
    simpa only [Prod.dist_eq,le_max_iff] using hd
  have hcases (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hfB : ∀ r ∈ E, f r ∈ Icc A B)
      (hh : δ ≤ dist (f p) (f q)) :
      ∃ a b : ℝ, a ∈ Icc A B ∧ b ∈ Icc A B ∧ δ ≤ b-a ∧
        (∀ t ∈ Icc a b, ∃ r ∈ E, f r=t) := by
    rw [Real.dist_eq] at hh
    rcases le_total (f p) (f q) with hle | hle
    · refine ⟨f p,f q,hfB p hp,hfB q hq,?_,?_⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hh
        linarith
      · intro t ht
        exact hEc.intermediate_value hp hq hf.continuousOn ht
    · refine ⟨f q,f p,hfB q hq,hfB p hp,?_,?_⟩
      · simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using hh
      · intro t ht
        exact hEc.intermediate_value hq hp hf.continuousOn ht
  rcases hd' with hdx | hdy
  · obtain ⟨a,b,ha,hb,hab,hfill⟩ := hcases Prod.fst continuous_fst (fun r hr => (hbox hr).1) hdx
    refine ⟨a,b,ha,hb,hab,Or.inl ?_⟩
    intro t ht
    obtain ⟨r,hr,heq⟩ := hfill t ht
    refine ⟨r.2,(hbox hr).2,?_⟩
    rw [← heq]
    exact hu r hr
  · obtain ⟨a,b,ha,hb,hab,hfill⟩ := hcases Prod.snd continuous_snd (fun r hr => (hbox hr).2) hdy
    refine ⟨a,b,ha,hb,hab,Or.inr ?_⟩
    intro t ht
    obtain ⟨r,hr,heq⟩ := hfill t ht
    refine ⟨r.1,(hbox hr).1,?_⟩
    rw [← heq]
    exact hu r hr
theorem continuum_capacity_bound {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {E F : Set (ℝ × ℝ)} (hEc : IsPreconnected E) (hFc : IsPreconnected F)
    {A B δ : ℝ} (hAB : A < B) (hδ : 0 < δ)
    (hEB : E ⊆ Icc A B ×ˢ Icc A B) (hFB : F ⊆ Icc A B ×ˢ Icc A B)
    (hE : ∀ p ∈ E, u p=0) (hF : ∀ p ∈ F, u p=1)
    (hdE : ∃ p ∈ E, ∃ q ∈ E, δ ≤ dist p q)
    (hdF : ∃ p ∈ F, ∃ q ∈ F, δ ≤ dist p q) :
    1 ≤ 8*((B-A)/δ+1)*(∫ p in Icc A B ×ˢ Icc A B, ‖fderiv ℝ u p‖^2) := by
  obtain ⟨p,hp,q,hq,hd⟩ := hdE
  obtain ⟨r,hr,s,hs,hd'⟩ := hdF
  exact rectangle_capacity_bound hu hAB hδ
    (preconnected_rectCrossing hEc hEB hE hp hq hd)
    (preconnected_rectCrossing hFc hFB hF hr hs hd')
end CannonRealPlane
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.PlaneBox ===
section
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonPlane
open Set Metric MeasureTheory
lemma realProd_to_complex_norm (p : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm p‖ ≤ 2*‖p‖ := by
  rw [Complex.equivRealProdCLM_symm_apply]
  calc
    _ ≤ ‖(p.1:ℂ)‖+‖(p.2:ℂ)*Complex.I‖ := norm_add_le _ _
    _ = ‖p.1‖+‖p.2‖ := by simp
    _ ≤ 2*‖p‖ := by have h1 := norm_fst_le p; have h2 := norm_snd_le p; linarith
lemma realProd_to_complex_opNorm : ‖(Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)‖ ≤ 2 := by
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) realProd_to_complex_norm
public def planeBox (R : ℝ) : Set ℂ := Complex.equivRealProdCLM ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R)
lemma planeBox_compact (R : ℝ) : IsCompact (planeBox R) :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
lemma closedBall_subset_planeBox (R : ℝ) : closedBall (0:ℂ) R ⊆ planeBox R := by
  intro z hz
  have hz' : ‖z‖ ≤ R := by simpa using hz
  have hr := Complex.abs_re_le_norm z |>.trans hz'
  have hi := Complex.abs_im_le_norm z |>.trans hz'
  exact ⟨abs_le.mp hr,abs_le.mp hi⟩
lemma coordinate_energy_bound (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (R : ℝ) :
    (∫ p in Icc (-R) R ×ˢ Icc (-R) R, ‖fderiv ℝ (u ∘ Complex.equivRealProdCLM.symm) p‖^2) ≤
      4*(∫ z in planeBox R, ‖fderiv ℝ u z‖^2) := by
  let e := Complex.equivRealProdCLM.symm
  let S := Icc (-R) R ×ˢ Icc (-R) R
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcomp : ContDiff ℝ 1 (u ∘ e) := hu.comp e.contDiff
  have hq : Continuous (fun p => ‖fderiv ℝ u (e p)‖^2) :=
    ((hu.continuous_fderiv (by simp)).comp e.continuous).norm.pow 2
  have hchange : (∫ z in planeBox R, ‖fderiv ℝ u z‖^2) =
      ∫ p in S, ‖fderiv ℝ u (e p)‖^2 := by
    have H := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun p => ‖fderiv ℝ u (e p)‖^2) S
    simpa only [Complex.measurableEquivRealProd,Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph,ContinuousLinearEquiv.symm_apply_apply,e,planeBox] using H
  rw [hchange,← integral_const_mul]
  apply setIntegral_mono_on
    ((hcomp.continuous_fderiv (by simp)).norm.pow 2 |>.continuousOn.integrableOn_compact hS)
    ((hq.const_mul 4).continuousOn.integrableOn_compact hS) hS.measurableSet
  intro p hp
  change ‖fderiv ℝ (u ∘ e) p‖^2 ≤ 4*‖fderiv ℝ u (e p)‖^2
  rw [fderiv_comp p (hu.differentiable (by simp) (e p)) e.differentiableAt,e.fderiv]
  have hc := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ u (e p)) e.toContinuousLinearMap
  have hn := hc.trans (mul_le_mul_of_nonneg_left realProd_to_complex_opNorm (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖fderiv ℝ u (e p)‖*2)).mpr hn
  nlinarith
theorem plane_continuum_capacity (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u)
    {E F : Set ℂ} (hEc : IsPreconnected E) (hFc : IsPreconnected F)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hEB : E ⊆ closedBall 0 R) (hFB : F ⊆ closedBall 0 R)
    (hE : ∀ z ∈ E, u z=0) (hF : ∀ z ∈ F, u z=1)
    (hdE : ∃ p ∈ E, ∃ q ∈ E, δ ≤ dist p q)
    (hdF : ∃ p ∈ F, ∃ q ∈ F, δ ≤ dist p q) :
    1 ≤ 32*(4*R/δ+1)*(∫ z in planeBox R, ‖fderiv ℝ u z‖^2) := by
  let e := Complex.equivRealProdCLM
  have hwide (T : Set ℂ) (hT : ∃ p ∈ T, ∃ q ∈ T, δ ≤ dist p q) :
      ∃ p ∈ e '' T, ∃ q ∈ e '' T, δ/2 ≤ dist p q := by
    obtain ⟨p,hp,q,hq,hd⟩ := hT
    refine ⟨e p,⟨p,hp,rfl⟩,e q,⟨q,hq,rfl⟩,?_⟩
    have hh := realProd_to_complex_norm (e p-e q)
    rw [map_sub,e.symm_apply_apply,e.symm_apply_apply] at hh
    rw [dist_eq_norm] at hd ⊢
    linarith
  have hbox (T : Set ℂ) (hT : T ⊆ closedBall 0 R) :
      e '' T ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    rintro p ⟨z,hz,rfl⟩
    exact closedBall_subset_planeBox R (hT hz)
  have H := CannonRealPlane.continuum_capacity_bound (hu.comp e.symm.contDiff)
    (hEc.image e e.continuous.continuousOn) (hFc.image e e.continuous.continuousOn)
    (by linarith : -R < R) (by positivity : 0 < δ/2) (hbox E hEB) (hbox F hFB)
    (by rintro p ⟨z,hz,rfl⟩; simpa only [Function.comp_apply,e.symm_apply_apply] using hE z hz)
    (by rintro p ⟨z,hz,rfl⟩; simpa only [Function.comp_apply,e.symm_apply_apply] using hF z hz)
    (hwide E hdE) (hwide F hdF)
  have henergy := coordinate_energy_bound u hu R
  have hC : 0 ≤ 8*((R- -R)/(δ/2)+1) := by
    have : 0 ≤ R- -R := by linarith
    positivity
  have hh := mul_le_mul_of_nonneg_left henergy hC
  have hid : 8*((R- -R)/(δ/2)+1)*4=32*(4*R/δ+1) := by ring
  rw [← mul_assoc,hid] at hh
  exact H.trans hh
end CannonPlane
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonPlane
lemma smoothTransition_deriv_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t=0 := by
  rcases ht with ht | ht
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    simpa only [deriv_const] using he.deriv_eq
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact Real.smoothTransition.one_of_one_le hx.le
    simpa only [deriv_const] using he.deriv_eq
lemma smoothTransition_deriv_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (fun t => |deriv Real.smoothTransition t|) :=
    (Real.smoothTransition.contDiff (n:=1) |>.continuous_deriv (by simp)).abs
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (hC ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  · have ht' : t < 0 ∨ 1 < t := by simpa only [mem_Icc,not_and_or,not_le] using ht
    rw [smoothTransition_deriv_zero ht',abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
public def annularCutoff (r R : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (Real.log (‖z‖/r)/Real.log (R/r))
lemma annularCutoff_inner {r R : ℝ} (hr : 0 < r) (hrR : r < R) {z : ℂ} (hz : ‖z‖ ≤ r) :
    annularCutoff r R z=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hL : 0 < Real.log (R/r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  apply div_nonpos_of_nonpos_of_nonneg _ hL.le
  exact Real.log_nonpos (div_nonneg (norm_nonneg _) hr.le) ((div_le_one hr).mpr hz)
lemma annularCutoff_outer {r R : ℝ} (hr : 0 < r) (hrR : r < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    annularCutoff r R z=1 := by
  apply Real.smoothTransition.one_of_one_le
  have hL : 0 < Real.log (R/r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  apply (one_le_div hL).mpr
  exact Real.log_le_log (div_pos (hr.trans hrR) hr) (div_le_div_of_nonneg_right hz hr.le)
lemma annularCutoff_contDiff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ ∞ (annularCutoff r R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    have he : annularCutoff r R =ᶠ[𝓝 (0:ℂ)] fun _ => (0:ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
      apply annularCutoff_inner hr hrR
      exact (show ‖z‖ < r by simpa only [mem_ball,dist_zero_right] using hz).le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact Real.smoothTransition.contDiffAt.comp z
      (((contDiffAt_id.norm ℝ hz).div_const r).log (div_ne_zero (norm_ne_zero_iff.mpr hz) hr.ne') |>.div_const _)
lemma annularCutoff_fderiv_zero_inner {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {z : ℂ} (hz : ‖z‖ < r) : fderiv ℝ (annularCutoff r R) z=0 := by
  have he : annularCutoff r R =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    exact annularCutoff_inner hr hrR hw.le
  simpa only [fderiv_const_apply] using he.fderiv_eq (𝕜:=ℝ)
lemma annularCutoff_fderiv_zero_outer {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {z : ℂ} (hz : R < ‖z‖) : fderiv ℝ (annularCutoff r R) z=0 := by
  have he : annularCutoff r R =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact annularCutoff_outer hr hrR hw.le
  simpa only [fderiv_const_apply] using he.fderiv_eq (𝕜:=ℝ)
lemma annularCutoff_fderiv_bound {r R C : ℝ} (hr : 0 < r) (hrR : r < R)
    (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ (annularCutoff r R) z‖ ≤ C/(Real.log (R/r)*‖z‖) := by
  let L := Real.log (R/r)
  have hL : 0 < L := Real.log_pos ((one_lt_div hr).mpr hrR)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z :=
    (contDiffAt_id.norm ℝ hz : ContDiffAt ℝ 1 (fun w : ℂ => ‖w‖) z).differentiableAt (by simp)
  have hdiv : HasFDerivAt (fun w : ℂ => ‖w‖/r) (r⁻¹ • fderiv ℝ (fun w : ℂ => ‖w‖) z) z := by
    simpa only [Pi.smul_def,smul_eq_mul,div_eq_mul_inv,mul_comm] using hn.hasFDerivAt.const_smul r⁻¹
  have hlog := (Real.hasDerivAt_log (div_ne_zero hzn.ne' hr.ne')).comp_hasFDerivAt z hdiv
  have hscale : HasFDerivAt (fun w : ℂ => Real.log (‖w‖/r)/L)
      (L⁻¹ • ((‖z‖/r)⁻¹ • (r⁻¹ • fderiv ℝ (fun w : ℂ => ‖w‖) z))) z := by
    simpa only [Function.comp_def,Pi.smul_def,smul_eq_mul,div_eq_mul_inv,mul_comm] using hlog.const_smul L⁻¹
  have ht := (Real.smoothTransition.contDiff (n:=1) |>.differentiable (by simp) (Real.log (‖z‖/r)/L)).hasDerivAt
  have hd := ht.comp_hasFDerivAt z hscale
  change HasFDerivAt (annularCutoff r R) _ z at hd
  rw [hd.fderiv]
  simp only [norm_smul,Real.norm_eq_abs]
  rw [norm_fderiv_norm hn]
  simp only [abs_inv,abs_of_pos hr,abs_of_pos hL,abs_of_pos (div_pos hzn hr)]
  calc
    _ = |deriv Real.smoothTransition (Real.log (‖z‖/r)/L)|/(L*‖z‖) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (hC _) (mul_pos hL hzn).le
end CannonPlane
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.AnnularCutoffEnergy ===
section
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonPlane
open Complex
theorem annularCutoff_energy {r R C : ℝ} (hr : 0 < r) (hrR : 2*r ≤ R)
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) :
    (∫ z in closedBall (0:ℂ) R, ‖fderiv ℝ (annularCutoff r R) z‖^2) ≤
      4*Real.pi*C^2/Real.log (R/r) := by
  have hrR' : r < R := by linarith
  let L := Real.log (R/r)
  have hL : 0 < L := Real.log_pos ((one_lt_div hr).mpr hrR')
  let q (z : ℂ) := ‖fderiv ℝ (annularCutoff r R) z‖^2
  have hq : Continuous q := ((annularCutoff_contDiff hr hrR').continuous_fderiv (by simp)).norm.pow 2
  let e (ρ : ℝ) := ρ*(∫ t in (-Real.pi)..Real.pi, q (circleMap 0 ρ t))
  have he : Continuous e := continuous_id.mul (continuous_circle_integral hq 0)
  have hzero (ρ : ℝ) (hρ : ρ ∈ Icc 0 (r/2)) : e ρ=0 := by
    dsimp only [e]
    have heq : (∫ t in (-Real.pi)..Real.pi, q (circleMap 0 ρ t))=0 := by
      apply (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
      intro _ _
      dsimp only [q]
      rw [annularCutoff_fderiv_zero_inner hr hrR']
      · simp
      · rw [norm_circleMap_zero,abs_of_nonneg hρ.1]
        linarith [hρ.2]
    rw [heq,mul_zero]
  have hsmall : (∫ ρ in (0:ℝ)..(r/2), e ρ)=0 := by
    apply (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
    intro ρ hρ
    rw [uIcc_of_le (by positivity)] at hρ
    exact hzero ρ hρ
  have hbound (ρ : ℝ) (hρ : 0 < ρ) :
      e ρ ≤ (2*Real.pi*C^2/L^2)*ρ⁻¹ := by
    have hang : (∫ t in (-Real.pi)..Real.pi, q (circleMap 0 ρ t)) ≤
        (2*Real.pi)*(C/(L*ρ))^2 := by
      calc
        _ ≤ ∫ _t in (-Real.pi)..Real.pi, (C/(L*ρ))^2 := by
          apply intervalIntegral.integral_mono_on (neg_le_self Real.pi_pos.le)
            ((hq.comp (continuous_circleMap 0 ρ)).intervalIntegrable _ _) intervalIntegrable_const
          intro angle _
          have hn : ‖circleMap 0 ρ angle‖=ρ := by rw [norm_circleMap_zero,abs_of_pos hρ]
          have hz : circleMap 0 ρ angle ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hρ)
          have hh := annularCutoff_fderiv_bound hr hrR' hC hz
          rw [hn] at hh
          exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg hC0 (mul_pos hL hρ).le)).mpr hh
        _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
    have hh := mul_le_mul_of_nonneg_left hang hρ.le
    have hid : ρ*((2*Real.pi)*(C/(L*ρ))^2)=(2*Real.pi*C^2/L^2)*ρ⁻¹ := by field_simp
    exact hh.trans_eq hid
  have hInv : IntervalIntegrable (fun ρ : ℝ => ρ⁻¹) volume (r/2) R :=
    ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ (by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      change x ≠ 0
      intro hx0
      linarith [hx.1]))
  have hi := intervalIntegral.integral_mono_on (show r/2 ≤ R by linarith)
    (he.intervalIntegrable _ _) (hInv.const_mul (2*Real.pi*C^2/L^2))
    (fun ρ hρ => hbound ρ (by linarith [hρ.1]))
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos (by positivity) (by linarith)] at hi
  have hlog : Real.log (R/(r/2)) ≤ 2*L := by
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) ((le_div_iff₀ hr).mpr hrR)
    have hid : R/(r/2)=(R/r)*2 := by ring
    rw [hid,Real.log_mul (div_ne_zero (by linarith) hr.ne') (by norm_num)]
    dsimp only [L] at h2 ⊢
    linarith
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*Real.pi*C^2/L^2))
  have hid : (2*Real.pi*C^2/L^2)*(2*L)=4*Real.pi*C^2/L := by field_simp; ring
  rw [hid] at hi'
  rw [disk_polar_integral hq 0 (by linarith)]
  change (∫ ρ in (0:ℝ)..R, e ρ) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (he.intervalIntegrable 0 (r/2))
    (he.intervalIntegrable (r/2) R),hsmall,zero_add]
  exact hi'
end CannonPlane
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Modulus.AnnularCutoffEnergy2 ===
section
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonPlane
lemma annularCutoff_energy_on {r R C : ℝ} (hr : 0 < r) (hrR : 2*r ≤ R)
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C) (S : Set ℂ) :
    (∫ z in S, ‖fderiv ℝ (annularCutoff r R) z‖^2) ≤
      4*Real.pi*C^2/Real.log (R/r) := by
  let q (z : ℂ) := ‖fderiv ℝ (annularCutoff r R) z‖^2
  have hrR' : r < R := by linarith
  have hq : Continuous q := ((annularCutoff_contDiff hr hrR').continuous_fderiv (by simp)).norm.pow 2
  have hz (z : ℂ) (hz : z ∉ closedBall (0:ℂ) R) : q z=0 := by
    have hzn : R < ‖z‖ := by simpa using hz
    dsimp only [q]
    rw [annularCutoff_fderiv_zero_outer hr hrR' hzn]
    simp
  have hc : HasCompactSupport q := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:ℂ) R) (Function.support_subset_iff'.mpr hz)
  have hi := hq.integrable_of_hasCompactSupport hc (μ:=volume)
  have hg : (∫ z in closedBall (0:ℂ) R, q z) = ∫ z, q z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hz
  have hp : 0 ≤ᵐ[volume] q := .of_forall (fun z => sq_nonneg _)
  calc
    _ ≤ ∫ z, q z := setIntegral_le_integral hi hp
    _ = ∫ z in closedBall (0:ℂ) R, q z := hg.symm
    _ ≤ _ := annularCutoff_energy hr hrR hC0 hC
theorem annular_condenser_bound (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det|)
    {r R C S δ : ℝ} (hr : 0 < r) (hrR : 2*r ≤ R)
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (hS : 0 < S) (hδ : 0 < δ)
    {E G : Set ℂ} (hEc : IsPreconnected E) (hGc : IsPreconnected G)
    (hEB : E ⊆ closedBall 0 S) (hGB : G ⊆ closedBall 0 S)
    (hE : ∀ z ∈ E, ‖F.symm z‖ ≤ r) (hG : ∀ z ∈ G, R ≤ ‖F.symm z‖)
    (hdE : ∃ p ∈ E, ∃ q ∈ E, δ ≤ dist p q)
    (hdG : ∃ p ∈ G, ∃ q ∈ G, δ ≤ dist p q) :
    Real.log (R/r) ≤ 128*(4*S/δ+1)*K*Real.pi*C^2 := by
  have hrR' : r < R := by linarith
  have hL : 0 < Real.log (R/r) := Real.log_pos ((one_lt_div hr).mpr hrR')
  let u := annularCutoff r R
  have hu : ContDiff ℝ 1 u := (annularCutoff_contDiff hr hrR').of_le (by simp)
  have hcap := plane_continuum_capacity (u ∘ F.symm) (hu.comp hF) hEc hGc hS hδ hEB hGB
    (fun z hz => annularCutoff_inner hr hrR' (hE z hz))
    (fun z hz => annularCutoff_outer hr hrR' (hG z hz)) hdE hdG
  have htrans := CannonBeltrami.dirichlet_pullback_le F.symm hF u hu
    (planeBox_compact S) hK hD
  have hupper := annularCutoff_energy_on hr hrR hC0 hC (F.symm '' planeBox S)
  have hc : 0 ≤ 32*(4*S/δ+1) := by positivity
  have hh := hcap.trans (mul_le_mul_of_nonneg_left (htrans.trans
    (mul_le_mul_of_nonneg_left hupper hK)) hc)
  have hid : 32*(4*S/δ+1)*(K*(4*Real.pi*C^2/Real.log (R/r))) =
      (128*(4*S/δ+1)*K*Real.pi*C^2)/Real.log (R/r) := by ring
  rw [hid] at hh
  simpa only [one_mul] using (le_div_iff₀ hL).mp hh
end CannonPlane
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.CenteredHomeomorph ===
section
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Topology
namespace CannonPlane
lemma segment_isCompact (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)
lemma segment_isConnected (a b : ℂ) : IsConnected (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isConnected_Icc (by norm_num : (0:ℝ) ≤ 1)).image _ (by fun_prop)
lemma ray_image_escapes (F : ℂ ≃ₜ ℂ) {b : ℂ} (hb : b ≠ 0) (S : ℝ) :
    ∃ t : ℝ, 1 ≤ t ∧ S < ‖F (t • b)‖ := by
  obtain ⟨M,hM,hbound⟩ := ((isCompact_closedBall (0:ℂ) S).image F.symm.continuous).isBounded.exists_pos_norm_lt
  let t : ℝ := 1+M/‖b‖
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have ht : 1 ≤ t := by dsimp [t]; linarith [div_nonneg hM.le hb0.le]
  refine ⟨t,ht,?_⟩
  by_contra hn
  have hin : t • b ∈ F.symm '' closedBall (0:ℂ) S := by
    refine ⟨F (t • b),?_,F.symm_apply_apply _⟩
    simpa using le_of_not_gt hn
  have hm := hbound _ hin
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t)] at hm
  dsimp only [t] at hm
  have hh : (1+M/‖b‖)*‖b‖=‖b‖+M := by field_simp
  rw [hh] at hm
  linarith
lemma norm_ge_of_mem_radial_segment {b z : ℂ} {t : ℝ} (ht : 1 ≤ t)
    (hz : z ∈ segment ℝ b (t • b)) : ‖b‖ ≤ ‖z‖ := by
  obtain ⟨a₁,a₂,ha₁,ha₂,ha,rfl⟩ := hz
  rw [smul_smul,← add_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg ha₁ (mul_nonneg ha₂ (by linarith)))]
  have hc : 1 ≤ a₁+a₂*t := by nlinarith
  nlinarith [norm_nonneg b]
theorem annular_ratio (F : ℂ ≃ₜ ℂ) (hF0 : F 0=0)
    (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det|)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 2*‖a‖ ≤ ‖b‖) :
    Real.log (‖b‖/‖a‖) ≤
      128*(16*‖F b‖/min ‖F a‖ ‖F b‖+1)*K*Real.pi*C^2 := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hAf : F a ≠ 0 := by rw [← hF0]; exact fun h => ha (F.injective h)
  have hBf : F b ≠ 0 := by rw [← hF0]; exact fun h => hb (F.injective h)
  have hA : 0 < ‖F a‖ := norm_pos_iff.mpr hAf
  have hB : 0 < ‖F b‖ := norm_pos_iff.mpr hBf
  let d := min ‖F a‖ ‖F b‖/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdA : d < ‖F a‖ := by have := min_le_left ‖F a‖ ‖F b‖; dsimp [d]; linarith
  have hdB : d ≤ ‖F b‖ := by have := min_le_right ‖F a‖ ‖F b‖; dsimp [d]; linarith
  let D := F '' segment ℝ (0:ℂ) a
  have hDc : IsCompact D := (segment_isCompact 0 a).image F.continuous
  have hDconn : IsConnected D := (segment_isConnected 0 a).image F F.continuous.continuousOn
  have h0D : (0:ℂ) ∈ D := ⟨0,left_mem_segment ℝ 0 a,hF0⟩
  have hfar : ∃ y ∈ D, d < dist y 0 := ⟨F a,⟨a,right_mem_segment ℝ 0 a,rfl⟩,by simpa using hdA⟩
  obtain ⟨E,hEc,hEconn,hED,h0E,⟨e,heE,he⟩,heB⟩ :=
    CannonContinuum.stop_inside hDc hDconn h0D (by simpa using hd) hfar
  obtain ⟨t,ht,htF⟩ := ray_image_escapes F hb (2*‖F b‖)
  let D' := F '' segment ℝ b (t • b)
  have hD'c : IsCompact D' := (segment_isCompact b (t • b)).image F.continuous
  have hD'conn : IsConnected D' := (segment_isConnected b (t • b)).image F F.continuous.continuousOn
  have hbD' : F b ∈ D' := ⟨b,left_mem_segment ℝ b (t • b),rfl⟩
  have hfar' : ∃ y ∈ D', 2*‖F b‖ < dist y 0 :=
    ⟨F (t • b),⟨t • b,right_mem_segment ℝ b (t • b),rfl⟩,by simpa using htF⟩
  obtain ⟨G,hGc,hGconn,hGD,hbG,⟨g,hgG,hg⟩,hgB⟩ :=
    CannonContinuum.stop_inside hD'c hD'conn hbD' (by simpa using (show ‖F b‖ < 2*‖F b‖ by linarith)) hfar'
  have hEin : ∀ z ∈ E, ‖F.symm z‖ ≤ ‖a‖ := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hED hz
    rw [F.symm_apply_apply]
    have hh := (convex_closedBall (0:ℂ) ‖a‖).segment_subset
      (mem_closedBall.mpr (by simp)) (mem_closedBall.mpr (by simp)) hw
    simpa using hh
  have hGout : ∀ z ∈ G, ‖b‖ ≤ ‖F.symm z‖ := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hGD hz
    rw [F.symm_apply_apply]
    exact norm_ge_of_mem_radial_segment ht hw
  have hGwide : d ≤ dist (F b) g := by
    have hh := dist_triangle g (F b) 0
    rw [hg,dist_comm g (F b),dist_zero_right] at hh
    linarith
  have hh := annular_condenser_bound F hF hK hD ha0 hab hC0 hC
    (by positivity : 0 < 2*‖F b‖) hd hEconn.isPreconnected hGconn.isPreconnected
    (fun z hz => mem_closedBall.mpr ((heB z hz).trans (by linarith)))
    (fun z hz => mem_closedBall.mpr (hgB z hz)) hEin hGout
    ⟨0,h0E,e,heE,by rw [dist_comm,he]⟩ ⟨F b,hbG,g,hgG,hGwide⟩
  convert hh using 1
  dsimp [d]
  ring
end CannonPlane
namespace CannonPlane
public def centeredHomeomorph (F : ℂ ≃ₜ ℂ) (x : ℂ) : ℂ ≃ₜ ℂ where
  toFun z := F (z+x)-F x
  invFun w := F.symm (w+F x)-x
  left_inv z := by simp
  right_inv w := by simp
  continuous_toFun := (F.continuous.comp (continuous_id.add continuous_const)).sub continuous_const
  continuous_invFun := (F.symm.continuous.comp (continuous_id.add continuous_const)).sub continuous_const
@[simp] lemma centeredHomeomorph_apply (F : ℂ ≃ₜ ℂ) (x z : ℂ) :
    centeredHomeomorph F x z = F (z+x)-F x := rfl
@[simp] lemma centeredHomeomorph_symm_apply (F : ℂ ≃ₜ ℂ) (x z : ℂ) :
    (centeredHomeomorph F x).symm z = F.symm (z+F x)-x := rfl
lemma centered_symm_contDiff (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) (x : ℂ) :
    ContDiff ℝ 1 ((centeredHomeomorph F x).symm : ℂ → ℂ) :=
  (hF.comp (contDiff_id.add contDiff_const)).sub contDiff_const
lemma centered_symm_fderiv (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) (x z : ℂ) :
    fderiv ℝ ((centeredHomeomorph F x).symm : ℂ → ℂ) z = fderiv ℝ (F.symm : ℂ → ℂ) (z+F x) := by
  have h := ((hF.differentiable (by simp) (z+F x)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const (F x))).sub_const x
  change fderiv ℝ (fun w => F.symm (w+F x)-x) z = _
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h.fderiv
theorem annular_ratio_at (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ 1 (F.symm : ℂ → ℂ)) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det|)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    {x a b : ℂ} (ha : a ≠ x) (hb : b ≠ x) (hab : 2*dist a x ≤ dist b x) :
    Real.log (dist b x/dist a x) ≤
      128*(16*dist (F b) (F x)/min (dist (F a) (F x)) (dist (F b) (F x))+1)*K*Real.pi*C^2 := by
  have h := annular_ratio (centeredHomeomorph F x) (by simp [centeredHomeomorph])
    (centered_symm_contDiff F hF x) hK
    (by intro z; rw [centered_symm_fderiv F hF]; exact hD _)
    hC0 hC (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
    (by simpa only [dist_eq_norm] using hab)
  simpa only [centeredHomeomorph_apply,sub_add_cancel,dist_eq_norm] using h
theorem smooth_qc_uniform_shrink {K : ℝ} (hK : 0 ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ F : ℂ ≃ₜ ℂ,
      ContDiff ℝ 1 (F.symm : ℂ → ℂ) →
      (∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det|) →
      ∀ x a b : ℂ, b ≠ x → dist a x < η*dist b x →
        dist (F a) (F x) < ε*dist (F b) (F x) := by
  intro ε hε
  obtain ⟨C,hC1,hC⟩ := smoothTransition_deriv_bound
  have hC0 : 0 ≤ C := by linarith
  let e := min ε 1
  have he : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he1 : e ≤ 1 := min_le_right _ _
  let L := 128*(16/e+1)*K*Real.pi*C^2
  let η := min (1/2:ℝ) (Real.exp (-(L+1)))
  have hη : 0 < η := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨η,hη,?_⟩
  intro F hF hD x a b hb hab
  have hB : 0 < dist (F b) (F x) := dist_pos.mpr (fun hh => hb (F.injective hh))
  by_cases ha : a=x
  · subst a
    simpa only [dist_self] using mul_pos hε hB
  have hr : 0 < dist a x := dist_pos.mpr ha
  have hR : 0 < dist b x := dist_pos.mpr hb
  have h2 : 2*dist a x ≤ dist b x := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) (Real.exp (-(L+1)))) hR.le
    dsimp only [η] at hab
    nlinarith
  have hlog := annular_ratio_at F hF hK hD hC0 hC ha hb h2
  by_contra hn
  have hn' : ε*dist (F b) (F x) ≤ dist (F a) (F x) := le_of_not_gt hn
  have hmin : e*dist (F b) (F x) ≤ min (dist (F a) (F x)) (dist (F b) (F x)) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right heε hB.le).trans hn'
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 hB.le
  have hminpos : 0 < min (dist (F a) (F x)) (dist (F b) (F x)) := (mul_pos he hB).trans_le hmin
  have hdiv : dist (F b) (F x)/min (dist (F a) (F x)) (dist (F b) (F x)) ≤ 1/e := by
    apply (div_le_div_iff₀ hminpos he).mpr
    simpa only [one_mul,mul_comm] using hmin
  have hupper : 128*(16*dist (F b) (F x)/min (dist (F a) (F x)) (dist (F b) (F x))+1)*K*Real.pi*C^2 ≤ L := by
    dsimp only [L]
    have hh : 16*dist (F b) (F x)/min (dist (F a) (F x)) (dist (F b) (F x)) ≤ 16/e := by
      simpa only [div_eq_mul_inv,mul_assoc,one_mul] using mul_le_mul_of_nonneg_left hdiv (by norm_num : (0:ℝ) ≤ 16)
    gcongr
  have hsource : dist a x/dist b x < Real.exp (-(L+1)) := by
    apply (div_lt_iff₀ hR).mpr
    exact hab.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  have hlogsmall := Real.log_lt_log (div_pos hr hR) hsource
  rw [Real.log_exp] at hlogsmall
  have hlogeq : Real.log (dist b x/dist a x) = -Real.log (dist a x/dist b x) := by
    simpa only [inv_div] using Real.log_inv (dist a x/dist b x)
  rw [hlogeq] at hlog
  linarith [hlog.trans hupper]
end CannonPlane
noncomputable section
open Set Metric Filter Topology
namespace CannonPlane
public def UniformRelativeControl {ι : Type*} (F : ι → ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ i x a b, b ≠ x →
    dist a x < η*dist b x → dist (F i a) (F i x) < ε*dist (F i b) (F i x)
theorem normalized_family_pointwise_bound {ι : Type*} (F : ι → ℂ → ℂ)
    (hF0 : ∀ i, F i 0=0) (hF1 : ∀ i, F i 1=1) (hF : UniformRelativeControl F) :
    ∀ z, ∃ B : ℝ, ∀ i, ‖F i z‖ ≤ B := by
  obtain ⟨η,hη,hηF⟩ := hF 1 (by norm_num)
  let P : Set ℂ := {z | ∃ B : ℝ, ∀ i, ‖F i z‖ ≤ B}
  have h0 : (0:ℂ) ∈ P := ⟨0,fun i => by simp [hF0]⟩
  have hnear {z w : ℂ} (hz : z ≠ 0) (hw : dist w z < η*‖z‖) (hzP : z ∈ P) : w ∈ P := by
    obtain ⟨B,hB⟩ := hzP
    refine ⟨2*B,fun i => ?_⟩
    have hs := hηF i z w 0 hz.symm (by simpa only [dist_zero_left] using hw)
    rw [one_mul,hF0,dist_zero_left] at hs
    have ht := dist_triangle (F i w) (F i z) 0
    simp only [dist_zero_right] at ht
    linarith [hB i]
  have ho : IsOpen P := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    by_cases hz0 : z=0
    · subst z
      refine ⟨η,hη,?_⟩
      intro w hw
      refine ⟨1,fun i => ?_⟩
      have hs := hηF i 0 w 1 (by norm_num) (by simpa using hw)
      simpa only [hF0,hF1,dist_zero_right,norm_one,one_mul] using hs.le
    · exact ⟨η*‖z‖,mul_pos hη (norm_pos_iff.mpr hz0),fun w hw => hnear hz0 hw hz⟩
  have hc : IsClosed P := by
    apply closure_subset_iff_isClosed.mp
    intro z hz
    by_cases hz0 : z=0
    · simpa only [hz0] using h0
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    obtain ⟨w,hwP,hw⟩ := Metric.mem_closure_iff.mp hz
      (min (‖z‖/2) (η*‖z‖/2)) (by positivity)
    have hw1 := hw.trans_le (min_le_left _ _)
    have hw2 := hw.trans_le (min_le_right _ _)
    have ht := dist_triangle z w 0
    simp only [dist_zero_right] at ht
    have hwpos : 0 < ‖w‖ := by linarith
    have hsmall : dist z w < η*‖w‖ := by nlinarith
    exact hnear (norm_pos_iff.mp hwpos) hsmall hwP
  have hall : P=univ := (show IsClopen P from ⟨hc,ho⟩).eq_univ ⟨0,h0⟩
  intro z
  exact (show z ∈ P by rw [hall]; trivial)
theorem relative_control_equicontinuous {ι : Type*} (F : ι → ℂ → ℂ)
    (hF : UniformRelativeControl F) (hb : ∀ z, ∃ B : ℝ, ∀ i, ‖F i z‖ ≤ B) :
    Equicontinuous F := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let b := x+1
  have hbx : b ≠ x := by simp [b]
  have hdist : 0 < dist b x := dist_pos.mpr hbx
  obtain ⟨A,hA⟩ := hb x
  obtain ⟨B,hB⟩ := hb b
  let L := max (A+B) 0+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hble : A+B ≤ L := by dsimp [L]; linarith [le_max_left (A+B) 0]
  obtain ⟨η,hη,hcontrol⟩ := hF (ε/L) (div_pos hε hL)
  refine ⟨η*dist b x,mul_pos hη hdist,fun y hy i => ?_⟩
  have hh := hcontrol i x y b hbx hy
  have hdf : dist (F i b) (F i x) ≤ L := by
    have ht := dist_triangle (F i b) 0 (F i x)
    simp only [dist_zero_left,dist_zero_right] at ht
    linarith [hA i,hB i]
  have hbound := mul_le_mul_of_nonneg_left hdf (div_pos hε hL).le
  rw [div_mul_cancel₀ ε hL.ne'] at hbound
  rw [dist_comm]
  exact hh.trans_le hbound
end CannonPlane
noncomputable section
open Set Filter Topology Metric
namespace CannonPlane
public def homeomorphMap (F : ℂ ≃ₜ ℂ) : C(ℂ,ℂ) := ⟨F,F.continuous⟩
lemma complex_map_subsequence (f : ℕ → C(ℂ,ℂ))
    (heq : Equicontinuous (fun n z => f n z))
    (hb : ∀ z, ∃ B, ∀ n, ‖f n z‖ ≤ B) :
    ∃ F : C(ℂ,ℂ), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 F) := by
  classical
  have : T2Space (UniformOnFun ℂ ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_of_forall
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hcompact : IsCompact (closure (range f)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(ℂ,ℂ) => (g : ℂ → ℂ)) (𝔖 := {K | IsCompact K}) (fun _ h => h)
    · exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K hK
      have hindex : ∀ g : range f, ∃ n, f n=g.val := fun g => g.property
      choose index hindex using hindex
      have heq' := heq.comp index
      have heq'' : Equicontinuous (fun g : range f => (g.val : ℂ → ℂ)) := by
        convert heq' using 1
        funext g x
        exact congrArg (fun h : C(ℂ,ℂ) => h x) (hindex g).symm
      exact heq''.equicontinuousOn K
    · intro K _hK z _hz
      obtain ⟨B,hB⟩ := hb z
      refine ⟨closedBall (0 : ℂ) B,isCompact_closedBall _ _,?_⟩
      rintro g ⟨n,rfl⟩
      simpa only [mem_closedBall,dist_zero_right] using hB n
  obtain ⟨F,_hF,φ,hφ,ht⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨F,φ,hφ,ht⟩
theorem pointwise_bounded_homeomorph_subsequence (F : ℕ → ℂ ≃ₜ ℂ)
    (heq : Equicontinuous (fun n z => F n z))
    (heq' : Equicontinuous (fun n z => (F n).symm z))
    (hb : ∀ z, ∃ B, ∀ n, ‖F n z‖ ≤ B)
    (hb' : ∀ z, ∃ B, ∀ n, ‖(F n).symm z‖ ≤ B) :
    ∃ H : ℂ ≃ₜ ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => homeomorphMap (F (φ n))) atTop (𝓝 (homeomorphMap H)) ∧
      Tendsto (fun n => homeomorphMap (F (φ n)).symm) atTop (𝓝 (homeomorphMap H.symm)) := by
  obtain ⟨f,φ,hφ,ht⟩ := complex_map_subsequence (fun n => homeomorphMap (F n)) heq hb
  obtain ⟨g,ψ,hψ,ht'⟩ := complex_map_subsequence (fun n => homeomorphMap (F (φ n)).symm)
    (heq'.comp φ) (by
      intro z
      obtain ⟨B,hB⟩ := hb' z
      exact ⟨B,fun n => hB (φ n)⟩)
  have htF : Tendsto (fun n => homeomorphMap (F (φ (ψ n)))) atTop (𝓝 f) := ht.comp hψ.tendsto_atTop
  have htG : Tendsto (fun n => homeomorphMap (F (φ (ψ n))).symm) atTop (𝓝 g) := ht'
  have hfg (z : ℂ) : f (g z)=z := by
    have hz : Tendsto (fun n => (F (φ (ψ n))).symm z) atTop (𝓝 (g z)) :=
      (continuous_eval_const z).tendsto g |>.comp htG
    have h := continuous_eval.tendsto (f,g z) |>.comp (htF.prodMk_nhds hz)
    have h' : Tendsto (fun _ : ℕ => z) atTop (𝓝 (f (g z))) := by simpa [Function.comp_def,homeomorphMap] using h
    exact tendsto_nhds_unique h' tendsto_const_nhds
  have hgf (z : ℂ) : g (f z)=z := by
    have hz : Tendsto (fun n => F (φ (ψ n)) z) atTop (𝓝 (f z)) :=
      (continuous_eval_const z).tendsto f |>.comp htF
    have h := continuous_eval.tendsto (g,f z) |>.comp (htG.prodMk_nhds hz)
    have h' : Tendsto (fun _ : ℕ => z) atTop (𝓝 (g (f z))) := by simpa [Function.comp_def,homeomorphMap] using h
    exact tendsto_nhds_unique h' tendsto_const_nhds
  let H : ℂ ≃ₜ ℂ := {
    toFun := f
    invFun := g
    left_inv := hgf
    right_inv := hfg
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous }
  exact ⟨H,φ ∘ ψ,hφ.comp hψ,htF,htG⟩
end CannonPlane
namespace CannonPlane
theorem normalized_smooth_qc_subsequence (F : ℕ → ℂ ≃ₜ ℂ)
    (hF0 : ∀ n, F n 0=0) (hF1 : ∀ n, F n 1=1)
    (hF : ∀ n, ContDiff ℝ 1 (F n : ℂ → ℂ))
    (hF' : ∀ n, ContDiff ℝ 1 ((F n).symm : ℂ → ℂ))
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ n z, ‖fderiv ℝ (F n : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F n : ℂ → ℂ) z).det|)
    (hD' : ∀ n z, ‖fderiv ℝ ((F n).symm : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ ((F n).symm : ℂ → ℂ) z).det|) :
    ∃ H : ℂ ≃ₜ ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      H 0=0 ∧ H 1=1 ∧
      Tendsto (fun n => homeomorphMap (F (φ n))) atTop (𝓝 (homeomorphMap H)) ∧
      Tendsto (fun n => homeomorphMap (F (φ n)).symm) atTop (𝓝 (homeomorphMap H.symm)) := by
  have hr : UniformRelativeControl (fun n z => F n z) := by
    intro ε hε
    obtain ⟨η,hη,h⟩ := smooth_qc_uniform_shrink hK ε hε
    exact ⟨η,hη,fun n => h (F n) (hF' n) (hD' n)⟩
  have hr' : UniformRelativeControl (fun n z => (F n).symm z) := by
    intro ε hε
    obtain ⟨η,hη,h⟩ := smooth_qc_uniform_shrink hK ε hε
    exact ⟨η,hη,fun n => h (F n).symm (hF n) (hD n)⟩
  have h0' (n) : (F n).symm 0=0 := by apply (F n).injective; simpa using (hF0 n).symm
  have h1' (n) : (F n).symm 1=1 := by apply (F n).injective; simpa using (hF1 n).symm
  have hb := normalized_family_pointwise_bound _ hF0 hF1 hr
  have hb' := normalized_family_pointwise_bound _ h0' h1' hr'
  obtain ⟨H,φ,hφ,ht,ht'⟩ := pointwise_bounded_homeomorph_subsequence F
    (relative_control_equicontinuous _ hr hb) (relative_control_equicontinuous _ hr' hb') hb hb'
  refine ⟨H,φ,hφ,?_,?_,ht,ht'⟩
  · have h := (continuous_eval_const (0:ℂ)).tendsto (homeomorphMap H) |>.comp ht
    have hh : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 (H 0)) := by
      simpa only [Function.comp_def,homeomorphMap,ContinuousMap.coe_mk,hF0] using h
    exact tendsto_nhds_unique hh tendsto_const_nhds
  · have h := (continuous_eval_const (1:ℂ)).tendsto (homeomorphMap H) |>.comp ht
    have hh : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 (H 1)) := by
      simpa only [Function.comp_def,homeomorphMap,ContinuousMap.coe_mk,hF1] using h
    exact tendsto_nhds_unique hh tendsto_const_nhds
end CannonPlane
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.EquicontinuousCompactBound ===
section
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Topology
noncomputable section
open Set Metric Filter Topology
noncomputable section
open Set Filter Topology Metric
noncomputable section
open Set Filter Topology
open MeasureTheory
open scoped ENNReal
noncomputable section
open Set Metric Filter Topology
namespace CannonPlane
lemma equicontinuous_compact_bound {ι : Type*} (F : ι → ℂ → ℂ)
    (he : Equicontinuous F) (hb : ∀ z, ∃ B : ℝ, ∀ i, ‖F i z‖ ≤ B)
    {S : Set ℂ} (hS : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i z, z ∈ S → ‖F i z‖ ≤ B := by
  classical
  have hlocal (z : ℂ) : ∃ r : ℝ, 0 < r ∧ ∀ w, dist w z < r → ∀ i, dist (F i w) (F i z) < 1 := by
    obtain ⟨r,hr,h⟩ := Metric.equicontinuousAt_iff.mp (he z) 1 (by norm_num)
    exact ⟨r,hr,fun w hw i => by simpa only [dist_comm] using h w hw i⟩
  choose r hr hh using hlocal
  choose B hB using hb
  obtain ⟨t,hts,hcover⟩ := hS.elim_nhds_subcover (fun z => ball z (r z))
    (fun z _ => ball_mem_nhds z (hr z))
  refine ⟨∑ z ∈ t, (max (B z) 0+1),Finset.sum_nonneg (fun z _ => by positivity),?_⟩
  intro i w hw
  obtain ⟨z,hzt,hwz⟩ := mem_iUnion₂.mp (hcover hw)
  have hdist := hh z w hwz i
  have htri : ‖F i w‖ ≤ dist (F i w) (F i z)+‖F i z‖ := by
    simpa only [dist_zero_right] using dist_triangle (F i w) (F i z) 0
  have hle : ‖F i w‖ ≤ max (B z) 0+1 := by linarith [hB z i,le_max_left (B z) 0]
  exact hle.trans (Finset.single_le_sum (f:=fun x => max (B x) 0+1) (fun x _ => by positivity) hzt)
end CannonPlane
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Beltrami.Mollifier ===
section
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap Real Topology ContDiff
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
open Set Topology
noncomputable section
open Set Metric Filter Topology
noncomputable section
open Set Filter Topology Metric
noncomputable section
open Set Filter Topology
open MeasureTheory
open scoped ENNReal
noncomputable section
open Set Metric Filter Topology
noncomputable section
open MeasureTheory Filter Set Metric Function ContinuousLinearMap
open scoped Topology Convolution ContDiff Pointwise
namespace CannonBeltrami
public def mollifier (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := 1 / ((n : ℝ)+1)
  rOut := 2 / ((n : ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by apply (div_lt_div_iff_of_pos_right (by positivity)).mpr; norm_num
public def mollify (μ : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  (mollifier n).normed volume ⋆[lsmul ℝ ℝ, volume] μ
lemma locallyIntegrable_bounded {μ : ℂ → ℂ} (hm : AEStronglyMeasurable μ volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k) : LocallyIntegrable μ volume := by
  apply (show LocallyIntegrable (fun _ : ℂ => k) volume from
    continuous_const.locallyIntegrable).mono hm
  exact .of_forall (fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg hk] using hb z)
lemma mollify_smooth {μ : ℂ → ℂ} (hm : LocallyIntegrable μ volume) (n : ℕ) :
    ContDiff ℝ ∞ (mollify μ n) :=
  (mollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (mollifier n).contDiff_normed hm
lemma mollify_bound {μ : ℂ → ℂ} (hm : AEStronglyMeasurable μ volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k) (n : ℕ) (z : ℂ) :
    ‖mollify μ n z‖ ≤ k := by
  have h := dist_convolution_le (x₀:=z) (z₀:=0) hk
    (mollifier n).support_normed_eq.subset (mollifier n).nonneg_normed
    (mollifier n).integral_normed hm (fun x _ => by simpa using hb x)
  simpa only [dist_zero_right, mollify] using h
lemma mollify_zero {μ : ℂ → ℂ} {R : ℝ} (hs : ∀ z, R ≤ ‖z‖ → μ z=0)
    (n : ℕ) {z : ℂ} (hz : R+2 ≤ ‖z‖) : mollify μ n z=0 := by
  by_contra hh
  have hm : z ∈ support (mollify μ n) := hh
  obtain ⟨x,hx,y,hy,hxy⟩ := support_convolution_subset (lsmul ℝ ℝ) hm
  have hxr : ‖x‖ < 2 := by
    rw [(mollifier n).support_normed_eq] at hx
    have hx' : ‖x‖ < 2 / ((n : ℝ)+1) := by simpa only [mem_ball,dist_zero_right,mollifier] using hx
    exact hx'.trans_le ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hyr : ‖y‖ < R := by
    by_contra hy'
    exact hy (hs y (le_of_not_gt hy'))
  have htri := norm_add_le x y
  change x+y=z at hxy
  rw [hxy] at htri
  linarith
lemma mollify_compact {μ : ℂ → ℂ} {R : ℝ} (hs : ∀ z, R ≤ ‖z‖ → μ z=0) (n : ℕ) :
    HasCompactSupport (mollify μ n) := by
  apply (isCompact_closedBall (0 : ℂ) (R+2)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hn : ‖z‖ < R+2 := by
    by_contra hh
    exact hz (mollify_zero hs n (le_of_not_gt hh))
  simpa only [mem_closedBall,dist_zero_right] using hn.le
lemma mollify_ae_tendsto {μ : ℂ → ℂ} (hm : LocallyIntegrable μ volume) :
    ∀ᵐ z ∂volume, Tendsto (fun n => mollify μ n z) atTop (𝓝 (μ z)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K:=2) _ _ hm
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
    simpa [mollifier,div_eq_mul_inv] using h
  · exact .of_forall (fun n => by dsimp [mollifier]; ring_nf; exact le_refl _)
theorem exists_smooth_coefficient_approximation {μ : ℂ → ℂ}
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ} (hk : 0 ≤ k)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hs : ∀ z, R ≤ ‖z‖ → μ z=0) :
    ∃ ν : ℕ → SchwartzMap ℂ ℂ,
      (∀ n, HasCompactSupport (ν n : ℂ → ℂ)) ∧
      (∀ n z, ‖ν n z‖ ≤ k) ∧
      (∀ n z, R+2 ≤ ‖z‖ → ν n z=0) ∧
      (∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z))) := by
  let ν (n : ℕ) := (mollify_compact hs n).toSchwartzMap
    (mollify_smooth (locallyIntegrable_bounded hm hk hb) n)
  exact ⟨ν,fun n => mollify_compact hs n,mollify_bound hm hk hb,
    fun n z hz => mollify_zero hs n hz,mollify_ae_tendsto (locallyIntegrable_bounded hm hk hb)⟩
end CannonBeltrami
namespace CannonBeltrami
public def globalCutoff (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := (n:ℝ)+1
  rOut := (n:ℝ)+2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith
theorem global_smooth_coefficient_approximation {μ : ℂ → ℂ}
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ ν : ℕ → SchwartzMap ℂ ℂ,
      (∀ n, HasCompactSupport (ν n : ℂ → ℂ)) ∧
      (∀ n z, ‖ν n z‖ ≤ k) ∧
      (∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z))) := by
  let f : ℕ → ℂ → ℂ := fun n z => (globalCutoff n z:ℂ)*mollify μ n z
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    (Complex.ofRealCLM.contDiff.comp (globalCutoff n).contDiff).mul
      (mollify_smooth (locallyIntegrable_bounded hm hk hb) n)
  have hc (n : ℕ) : HasCompactSupport (f n) :=
    ((globalCutoff n).hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  let ν (n : ℕ) := (hc n).toSchwartzMap (hf n)
  refine ⟨ν,hc,?_,?_⟩
  · intro n z
    change ‖(globalCutoff n z:ℂ)*mollify μ n z‖ ≤ k
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (globalCutoff n).nonneg]
    calc
      globalCutoff n z*‖mollify μ n z‖ ≤ 1*k :=
        mul_le_mul (globalCutoff n).le_one (mollify_bound hm hk hb n z)
          (norm_nonneg _) (by norm_num)
      _ = k := one_mul _
  · filter_upwards [mollify_ae_tendsto (locallyIntegrable_bounded hm hk hb)] with z hz
    apply hz.congr'
    have hev : ∀ᶠ n : ℕ in atTop, ‖z‖ ≤ (n:ℝ)+1 :=
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖)).mono
        (fun n hn => by linarith)
    filter_upwards [hev] with n hn
    change mollify μ n z=(globalCutoff n z:ℂ)*mollify μ n z
    rw [(globalCutoff n).one_of_mem_closedBall (by simpa [globalCutoff] using hn)]
    simp
end CannonBeltrami
namespace CannonBeltrami
open CannonPlane
theorem global_weak_mrmt (μ : ℂ → ℂ) (hm : AEStronglyMeasurable μ volume)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ H : ℂ ≃ₜ ℂ, H 0=0 ∧ H 1=1 ∧
      ∀ S : Set ℂ, IsCompact S → ∃ a : Lp ℂ 2 (volume.restrict S),
        ∀ φ : SchwartzMap ℂ ℂ, tsupport (φ : ℂ → ℂ) ⊆ S →
          (∫ z, H z*partialZ φ z)=-(∫ z in S, a z*φ z) ∧
          (∫ z, H z*partialBar φ z)=-(∫ z in S, a z*(μ z*φ z)) := by
  obtain ⟨ν,hνc,hνb,hνlim⟩ := global_smooth_coefficient_approximation hm hk hb
  choose F hF0 hF1 hF hF' hFe hFD hFD' using
    (fun n => normalized_smooth_beltrami_solution (ν n) (hνc n) hk hk1 (hνb n))
  let K := (1+k)/(1-k)
  have hK : 0 ≤ K := div_nonneg (by linarith) (sub_pos.mpr hk1).le
  obtain ⟨H,σ,hσ,hH0,hH1,hlim,_⟩ := normalized_smooth_qc_subsequence F hF0 hF1
    (fun n => (hF n).of_le (by simp)) (fun n => (hF' n).of_le (by simp)) hK hFD hFD'
  have hr : UniformRelativeControl (fun n z => F n z) := by
    intro ε hε
    obtain ⟨η,hη,h⟩ := smooth_qc_uniform_shrink hK ε hε
    exact ⟨η,hη,fun n => h (F n) ((hF' n).of_le (by simp)) (hFD' n)⟩
  have hp := normalized_family_pointwise_bound (fun n z => F n z) hF0 hF1 hr
  have he := relative_control_equicontinuous (fun n z => F n z) hr hp
  have hlocal (S : Set ℂ) (hS : IsCompact S) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n z, z ∈ S → ‖F (σ n) z‖ ≤ B := by
    obtain ⟨B,hB,hbB⟩ := equicontinuous_compact_bound (fun n z => F n z) he hp hS
    exact ⟨B,hB,fun n => hbB (σ n)⟩
  have hpt (z : ℂ) : Tendsto (fun n => F (σ n) z) atTop (𝓝 (H z)) :=
    (continuous_eval_const z).tendsto (homeomorphMap H) |>.comp hlim
  have hνt : ∀ᵐ z ∂volume, Tendsto (fun n => ν (σ n) z) atTop (𝓝 (μ z)) := by
    filter_upwards [hνlim] with z hz
    exact hz.comp hσ.tendsto_atTop
  refine ⟨H,hH0,hH1,fun S hS => ?_⟩
  exact local_weak_beltrami_limit (fun n => F (σ n)) H (fun n => hF (σ n)) hlocal hpt hK
    (fun n => hFD (σ n)) (fun n => ν (σ n)) μ
    (fun n => (ν (σ n)).continuous.aestronglyMeasurable) hm hk (fun n => hνb (σ n)) hb hνt
    (fun n => hFe (σ n)) hS
end CannonBeltrami
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalSmoothApproximation ===
section
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma density_operator_equation {μ : ℂ → ℂ} (hm : MemLp μ 2 volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (g : PlaneL2) (he : ∀ᵐ z ∂volume, g z=μ z*(1+beurling g z)) :
    g-multiplier μ hm.aestronglyMeasurable hk hb (beurling g)=hm.toLp μ := by
  apply Lp.ext
  filter_upwards [he, Lp.coeFn_sub g (multiplier μ hm.aestronglyMeasurable hk hb (beurling g)),
    multiplier_ae μ hm.aestronglyMeasurable hk hb (beurling g),
    MemLp.coeFn_toLp hm] with z hz hsub hmul hμ
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hmul, hμ, hz]
  ring
public structure PrincipalSmoothApproximation (g : PlaneL2) (k R : ℝ) where
  coefficient : ℕ → SchwartzMap ℂ ℂ
  density : ℕ → SchwartzMap ℂ ℂ
  map : ℕ → ℂ ≃ₜ ℂ
  coefficient_compact : ∀ n, HasCompactSupport (coefficient n : ℂ → ℂ)
  coefficient_bound : ∀ n z, ‖coefficient n z‖ ≤ k
  coefficient_zero : ∀ n z, R+2 ≤ ‖z‖ → coefficient n z=0
  density_compact : ∀ n, HasCompactSupport (density n : ℂ → ℂ)
  values : ∀ n z, map n z=z+cauchyTransform (density n) z
  smooth : ∀ n, ContDiff ℝ ∞ (map n : ℂ → ℂ)
  inverse_smooth : ∀ n, ContDiff ℝ ∞ ((map n).symm : ℂ → ℂ)
  equation : ∀ n z, partialBar (map n) z=coefficient n z*partialZ (map n) z
  partials : ∀ n z, partialBar (map n) z=density n z ∧
    partialZ (map n) z=1+smoothBeurling (density n) z
  strong_density : Tendsto (fun n => (density n).toLp 2 (μ:=volume)) atTop (𝓝 g)
lemma exists_principal_smooth_approximation_with_coefficient (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hs : ∀ z, R ≤ ‖z‖ → μ z=0) (g : PlaneL2)
    (he : ∀ᵐ z ∂volume, g z=μ z*(1+beurling g z)) :
    ∃ S : PrincipalSmoothApproximation g k R,
      ∀ᵐz ∂volume,Tendsto (fun n => S.coefficient n z) atTop (𝓝 (μ z)) := by
  classical
  obtain ⟨ν, hνc, hνb, hνs, hνlim⟩ := exists_smooth_coefficient_approximation hm hk hb hs
  have hsol (n : ℕ) := smooth_principal_solution (ν n) (hνc n) hk hk1 (hνb n)
  choose h F hhc hF hsm hsmi heq hpart hnorm using hsol
  let K := Metric.closedBall (0 : ℂ) (R+2)
  have hzμ : ∀ z ∉ K, μ z=0 := by
    intro z hz
    apply hs
    have hh : R+2 < ‖z‖ := by simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hz
    linarith
  have hzν : ∀ n z, z ∉ K → ν n z=0 := by
    intro n z hz
    apply hνs n z
    have hh : R+2 < ‖z‖ := by simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hz
    exact hh.le
  let hμ := compact_coefficient_memLp hm (isCompact_closedBall _ _) hk hb hzμ
  have hcoeff : Tendsto (fun n => (ν n).toLp 2 (μ:=volume)) atTop (𝓝 (hμ.toLp μ)) := by
    simpa only [SchwartzMap.toLp] using compact_coefficient_L2_convergence hm
      (fun n => (ν n).continuous.aestronglyMeasurable) (isCompact_closedBall _ _)
      hk hb hνb hzμ hzν hνlim
  have hdens : Tendsto (fun n => (h n).toLp 2 (μ:=volume)) atTop (𝓝 g) := by
    apply principal_density_strong_convergence μ (fun n => (ν n : ℂ → ℂ)) hm
      (fun n => (ν n).continuous.aestronglyMeasurable) hk hk1
      (.of_forall hb) (fun n => .of_forall (hνb n)) hνlim g (hμ.toLp μ)
      (fun n => (h n).toLp 2 (μ:=volume)) (fun n => (ν n).toLp 2 (μ:=volume))
      (density_operator_equation hμ hk (.of_forall hb) g he) _ hcoeff
    intro n
    apply schwartz_principal_density_equation (ν n) (h n) hk (hνb n)
    intro z
    have h1 := heq n z
    rw [(hpart n z).1, (hpart n z).2] at h1
    linear_combination h1
  exact ⟨⟨ν, h, F, hνc, hνb, hνs, hhc, hF, hsm, hsmi, heq, hpart, hdens⟩,hνlim⟩
lemma exists_principal_smooth_approximation (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hs : ∀ z, R ≤ ‖z‖ → μ z=0) (g : PlaneL2)
    (he : ∀ᵐ z ∂volume, g z=μ z*(1+beurling g z)) :
    Nonempty (PrincipalSmoothApproximation g k R) := by
  obtain ⟨S,_⟩ := exists_principal_smooth_approximation_with_coefficient μ hm hk hk1 hb hs g he
  exact ⟨S⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PrincipalHomeomorphBounds ===
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma homeomorph_disk_bound (F : ℂ ≃ₜ ℂ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hb : ∀ z, ‖z‖ = r → ‖F z‖ ≤ M) :
    ∀ z, ‖z‖ ≤ r → ‖F z‖ ≤ M := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) F.continuous.norm.continuousOn
  have hxn : ‖x‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hxbound : ‖F x‖ ≤ M := by
    by_contra hn
    have hnorm : 0 < ‖F x‖ := lt_of_le_of_lt hM (lt_of_not_ge hn)
    have hxlt : ‖x‖ < r := lt_of_le_of_ne hxn (fun he => hn (hb x he))
    have hnhds : closedBall (0 : ℂ) r ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (by
        simpa only [mem_ball, dist_zero_right] using hxlt)) ball_subset_closedBall
    have hl : IsLocalMax (fun z => ‖F z‖) x := hmax.isLocalMax hnhds
    have hsq : IsLocalMax (fun z => ‖F z‖^2) x := by
      filter_upwards [hl] with z hz
      nlinarith [norm_nonneg (F z), norm_nonneg (F x)]
    have hsq' : IsLocalMax (fun z : ℂ => ‖z‖^2) (F x) := by
      have hsq'' : IsLocalMax (fun z => ‖F z‖^2) (F.symm (F x)) := by
        simpa only [F.symm_apply_apply] using hsq
      simpa only [Function.comp_def, F.apply_symm_apply] using
        hsq''.comp_continuous F.symm.continuous.continuousAt
    have he := hsq'.hasFDerivAt_eq_zero (hasStrictFDerivAt_norm_sq (F x)).hasFDerivAt
    have hz := congrArg (fun L : ℂ →L[ℝ] ℝ => L (F x)) he
    simp only [two_smul, add_apply, innerSL_apply_apply,
      zero_apply, real_inner_self_eq_norm_sq] at hz
    nlinarith
  intro z hz
  exact (hmax (by simpa only [mem_closedBall, dist_zero_right] using hz)).trans hxbound
lemma principal_homeomorph_pointwise_bounds (F : ℂ ≃ₜ ℂ) {R : ℝ} (hR : 0 < R)
    (hb : ∀ z, 2*R ≤ ‖z‖ → ‖F z-z‖ ≤ R) :
    (∀ z, ‖F z‖ ≤ max (3*R) (‖z‖+R)) ∧
      ∀ w, ‖F.symm w‖ ≤ max (2*R) (‖w‖+R) := by
  have hinner : ∀ z, ‖z‖ ≤ 2*R → ‖F z‖ ≤ 3*R := by
    apply homeomorph_disk_bound F (by positivity) (by positivity)
    intro z hz
    have := hb z hz.ge
    have := norm_le_norm_sub_add (F z) z
    linarith
  constructor
  · intro z
    by_cases hz : 2*R ≤ ‖z‖
    · apply le_trans _ (le_max_right _ _)
      linarith [norm_le_norm_sub_add (F z) z, hb z hz]
    · exact (hinner z (le_of_not_ge hz)).trans (le_max_left _ _)
  · intro w
    by_cases hw : 2*R ≤ ‖F.symm w‖
    · have hh := hb (F.symm w) hw
      rw [F.apply_symm_apply] at hh
      have hn := norm_le_norm_sub_add (F.symm w) w
      rw [norm_sub_rev] at hn
      apply le_trans _ (le_max_right _ _)
      linarith
    · exact (le_of_not_ge hw).trans (le_max_left _ _)
lemma principal_homeomorph_displacement_bound (F : ℂ ≃ₜ ℂ) {R : ℝ} (hR : 0 < R)
    (hb : ∀ z, 2*R ≤ ‖z‖ → ‖F z-z‖ ≤ R) :
    ∀ z, ‖F z-z‖ ≤ 5*R := by
  intro z
  by_cases hz : 2*R ≤ ‖z‖
  · exact (hb z hz).trans (by linarith)
  · have hzn : ‖z‖ < 2*R := lt_of_not_ge hz
    have hF := (principal_homeomorph_pointwise_bounds F hR hb).1 z
    have hm : max (3*R) (‖z‖+R) = 3*R := max_eq_left (by linarith)
    rw [hm] at hF
    exact (norm_sub_le (F z) z).trans (by linarith)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalWeakDirections ===
section
open MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
 public def principalDirectionalCorrection (g : PlaneL2) (v : ℂ) : PlaneL2 :=
  v • beurling g + star v • g
lemma principalDirectionalCorrection_ae (g : PlaneL2) (v : ℂ) :
    principalDirectionalCorrection g v =ᵐ[volume]
      fun z => v*beurling g z + star v*g z := by
  filter_upwards [Lp.coeFn_add (v • beurling g) (star v • g),
    Lp.coeFn_smul v (beurling g), Lp.coeFn_smul (star v) g] with z h1 h2 h3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  exact h1.trans (congrArg₂ (· + ·) h2 h3)
lemma principalDirectionalCorrection_tendsto {gₙ : ℕ → PlaneL2} {g : PlaneL2}
    (hg : Tendsto gₙ atTop (𝓝 g)) (v : ℂ) :
    Tendsto (fun n => principalDirectionalCorrection (gₙ n) v) atTop
      (𝓝 (principalDirectionalCorrection g v)) :=
  (((beurling.continuous.tendsto g).comp hg).const_smul v).add (hg.const_smul (star v))
namespace PrincipalSmoothApproximation
variable {g : PlaneL2} {k R : ℝ} (S : PrincipalSmoothApproximation g k R)
lemma directional_derivative_ae (n : ℕ) (v : ℂ) :
    (fun z => fderiv ℝ (S.map n : ℂ → ℂ) z v) =ᵐ[volume]
      fun z => v+principalDirectionalCorrection ((S.density n).toLp 2 (μ:=volume)) v z := by
  filter_upwards [principalDirectionalCorrection_ae ((S.density n).toLp 2 (μ:=volume)) v,
    (S.density n).coeFn_toLp 2 volume,
    (schwartz_smoothL2 (S.density n)).beurling.representative_ae] with z hc hd hB
  change (beurling ((S.density n).toLp 2 (μ:=volume))) z =
    smoothBeurling (S.density n) z at hB
  rw [hc, hd, hB, fderiv_wirtinger, (S.partials n z).1, (S.partials n z).2]
  ring
lemma limit_weak_direction {H : ℂ → ℂ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (ht : ∀ z, Tendsto (fun n => S.map (σ n) z) atTop (𝓝 (H z)))
    {T : ℝ} (hT : 0 < T)
    (hb : ∀ n z, 2*T ≤ ‖z‖ → ‖S.map n z-z‖ ≤ T) (v : ℂ) :
    ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, H z*fderiv ℝ (φ : ℂ → ℂ) z v) =
        -(∫ z, (v+principalDirectionalCorrection g v z)*φ z) := by
  apply smooth_limit_weak_derivative (fun n z => S.map (σ n) z) H
    (fun n => (S.smooth (σ n)).of_le (by simp)) (by positivity : 0 ≤ 5*T)
    (fun n => principal_homeomorph_displacement_bound (S.map (σ n)) hT (hb (σ n))) ht v
    (fun n => principalDirectionalCorrection ((S.density (σ n)).toLp 2 (μ:=volume)) v)
    (principalDirectionalCorrection g v) (fun n => S.directional_derivative_ae (σ n) v)
  exact (principalDirectionalCorrection_tendsto S.strong_density v).comp hσ.tendsto_atTop
end PrincipalSmoothApproximation
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalPhysicalWitness ===
section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
 public def principalWeakDirections (g : PlaneL2) (i : Fin 2) (z : ℂ) : ℂ :=
  complexPlaneCoordinates (EuclideanSpace.single i 1) +
    principalDirectionalCorrection g (complexPlaneCoordinates (EuclideanSpace.single i 1)) z
lemma principalWeakDirections_locallyIntegrable (g : PlaneL2) (i : Fin 2) :
    LocallyIntegrable (principalWeakDirections g i) volume :=
  (locallyIntegrable_const _).add ((Lp.memLp (principalDirectionalCorrection g
    (complexPlaneCoordinates (EuclideanSpace.single i 1)))).locallyIntegrable (by norm_num))
lemma principalWeakDirections_memLp (g : PlaneL2) (R : ℝ) (i : Fin 2) :
    MemLp (principalWeakDirections g i) 2 (volume.restrict (Metric.ball 0 R)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  exact (memLp_const (complexPlaneCoordinates (EuclideanSpace.single i 1))).add
    ((Lp.memLp (principalDirectionalCorrection g
      (complexPlaneCoordinates (EuclideanSpace.single i 1)))).restrict _)
 public def principalPhysicalWitness (H : ℂ ≃ₜ ℂ) (g : PlaneL2)
    (hw : ∀ (v : ℂ) (φ : SchwartzMap ℂ ℂ), HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, H z*fderiv ℝ (φ : ℂ → ℂ) z v) =
        -(∫ z, (v+principalDirectionalCorrection g v z)*φ z)) :
    PlaneLocalWeakComplex (fun x => H (complexPlaneCoordinates x)) :=
  localWeakComplexOfDirectionalFields H (principalWeakDirections g)
    H.continuous.locallyIntegrable (principalWeakDirections_locallyIntegrable g)
    (fun i φ hφ => by
      have h := hw (complexPlaneCoordinates (EuclideanSpace.single i 1)) φ hφ
      simp only [principalWeakDirections, mul_comm] at h ⊢
      linear_combination h)
    (principalWeakDirections_memLp g)
lemma principalPhysicalWitness_equation (H : ℂ ≃ₜ ℂ) (g : PlaneL2)
    (hw : ∀ (v : ℂ) (φ : SchwartzMap ℂ ℂ), HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, H z*fderiv ℝ (φ : ℂ → ℂ) z v) =
        -(∫ z, (v+principalDirectionalCorrection g v z)*φ z))
    (q : EuclideanPlane → ℝ)
    (hq : ∀ᵐ z ∂volume, g z=(q (complexPlaneCoordinates.symm z) : ℂ)*
      star (1+beurling g z)) :
    let D := principalPhysicalWitness H g hw
    ∀ᵐ x ∂volume,
      planarDbar (D.realGradient x 0) (D.realGradient x 1)
        (D.imagGradient x 0) (D.imagGradient x 1) =
      q x • star (planarDz (D.realGradient x 0) (D.realGradient x 1)
        (D.imagGradient x 0) (D.imagGradient x 1)) := by
  have hmp := complexPlaneCoordinates_measurePreserving.quasiMeasurePreserving
  filter_upwards [hmp.ae hq, hmp.ae (principalDirectionalCorrection_ae g 1),
    hmp.ae (principalDirectionalCorrection_ae g Complex.I)] with x hqx h0 h1
  change planarDbar (principalWeakDirections g 0 (complexPlaneCoordinates x)).re
    (principalWeakDirections g 1 (complexPlaneCoordinates x)).re
    (principalWeakDirections g 0 (complexPlaneCoordinates x)).im
    (principalWeakDirections g 1 (complexPlaneCoordinates x)).im =
      q x • star (planarDz (principalWeakDirections g 0 (complexPlaneCoordinates x)).re
        (principalWeakDirections g 1 (complexPlaneCoordinates x)).re
        (principalWeakDirections g 0 (complexPlaneCoordinates x)).im
        (principalWeakDirections g 1 (complexPlaneCoordinates x)).im)
  rw [planarDbar_of_complex_directions, planarDz_of_complex_directions]
  simp only [principalWeakDirections, complexPlaneCoordinates_zero,
    complexPlaneCoordinates_one, h0, h1, star_one, Complex.star_def, Complex.conj_I,
    one_mul, neg_mul] at hqx ⊢
  have hb : (1+(beurling g (complexPlaneCoordinates x)+g (complexPlaneCoordinates x))+
      Complex.I*(Complex.I+(Complex.I*beurling g (complexPlaneCoordinates x)-
        Complex.I*g (complexPlaneCoordinates x))))/2 = g (complexPlaneCoordinates x) := by
    ring_nf
    simp [Complex.I_sq]
    ring
  have hz : (1+(beurling g (complexPlaneCoordinates x)+g (complexPlaneCoordinates x))-
      Complex.I*(Complex.I+(Complex.I*beurling g (complexPlaneCoordinates x)-
        Complex.I*g (complexPlaneCoordinates x))))/2 = 1+beurling g (complexPlaneCoordinates x) := by
    ring_nf
    simp [Complex.I_sq]
    ring
  simp only [sub_eq_add_neg] at hb hz ⊢
  rw [hb, hz]
  simpa only [ContinuousLinearEquiv.symm_apply_apply, Complex.real_smul] using hqx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConjugateBeltramiL2 ===
section
open MeasureTheory Filter
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
 public def complexLpToPhysical : PlaneL2 →ₗᵢ[ℂ] ComplexPlaneL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ complexPlaneCoordinates complexPlaneCoordinates_measurePreserving
 public def physicalLpToComplex : ComplexPlaneL2 →ₗᵢ[ℂ] PlaneL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ complexPlaneCoordinates.symm
    (complexPlaneCoordinates_measurePreserving.symm
      complexPlaneCoordinates.toHomeomorph.toMeasurableEquiv)
 public def physicalBeurling : ComplexPlaneL2 →L[ℝ] ComplexPlaneL2 :=
  (complexLpToPhysical.toContinuousLinearMap.comp
    (beurling.comp physicalLpToComplex.toContinuousLinearMap)).restrictScalars ℝ
lemma physicalBeurling_norm (f : ComplexPlaneL2) : ‖physicalBeurling f‖ = ‖f‖ := by
  change ‖complexLpToPhysical (beurling (physicalLpToComplex f))‖ = ‖f‖
  rw [complexLpToPhysical.norm_map, norm_beurling, physicalLpToComplex.norm_map]
lemma complexLpToPhysical_coe (f : PlaneL2) :
    complexLpToPhysical f =ᵐ[volume] fun x => f (complexPlaneCoordinates x) :=
  Lp.coeFn_compMeasurePreserving f complexPlaneCoordinates_measurePreserving
lemma physicalLpToComplex_coe (f : ComplexPlaneL2) :
    physicalLpToComplex f =ᵐ[volume] fun z => f (complexPlaneCoordinates.symm z) :=
  Lp.coeFn_compMeasurePreserving f
    (complexPlaneCoordinates_measurePreserving.symm
      complexPlaneCoordinates.toHomeomorph.toMeasurableEquiv)
lemma physicalLpToComplex_complexLpToPhysical (f : PlaneL2) :
    physicalLpToComplex (complexLpToPhysical f) = f := by
  apply Lp.ext
  filter_upwards [physicalLpToComplex_coe (complexLpToPhysical f),
    (complexPlaneCoordinates_measurePreserving.symm
      complexPlaneCoordinates.toHomeomorph.toMeasurableEquiv).quasiMeasurePreserving.ae (complexLpToPhysical_coe f)]
    with z hz hw
  simpa only [hz, hw, ContinuousLinearEquiv.apply_symm_apply]
lemma physicalLpToComplex_beurling (f : ComplexPlaneL2) :
    physicalLpToComplex (physicalBeurling f) = beurling (physicalLpToComplex f) :=
  physicalLpToComplex_complexLpToPhysical _
lemma physicalBeurling_complex_coe (f : ComplexPlaneL2) :
    beurling (physicalLpToComplex f) =ᵐ[volume]
      fun z => physicalBeurling f (complexPlaneCoordinates.symm z) := by
  rw [← physicalLpToComplex_beurling]
  exact physicalLpToComplex_coe _
lemma exists_actual_conductivity_density (q : EuclideanPlane → ℝ)
    (hq : MemLp q 2 volume) (k : ℝ≥0) (hk : k < 1)
    (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k) :
    ∃ g : ComplexPlaneL2,
      (∀ᵐ x ∂volume, g x = (q x : ℂ) * star (1 + physicalBeurling g x)) ∧
      ‖g‖ ≤ ‖conductivitySource q hq‖ / (1 - (k : ℝ)) :=
  exists_conductivity_density q hq k hk hb physicalBeurling
    (fun f => (physicalBeurling_norm f).le)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RealBeltramiCoefficientReduction ===
section
open MeasureTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
 public def realBeltramiStandardCoefficient (q : ℝ) (a : ℂ) : ℂ := (q : ℂ) * star a / a
lemma realBeltramiStandardCoefficient_norm_le (q : ℝ) (a : ℂ) :
    ‖realBeltramiStandardCoefficient q a‖ ≤ ‖q‖ := by
  by_cases ha : a = 0
  · simp [realBeltramiStandardCoefficient, ha]
  · simp [realBeltramiStandardCoefficient, norm_ne_zero_iff.mpr ha]
lemma realBeltramiStandardCoefficient_mul (q : ℝ) (a : ℂ) :
    realBeltramiStandardCoefficient q a * a = (q : ℂ) * star a := by
  by_cases ha : a = 0
  · simp [realBeltramiStandardCoefficient, ha]
  · exact div_mul_cancel₀ _ ha
lemma realBeltramiStandardCoefficient_aeStronglyMeasurable
    (q : EuclideanPlane → ℝ) (a : EuclideanPlane → ℂ)
    (hq : AEStronglyMeasurable q volume) (ha : AEStronglyMeasurable a volume) :
    AEStronglyMeasurable (fun z => realBeltramiStandardCoefficient (q z) (a z)) volume := by
  exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hq).mul ha.star).div₀ ha
lemma realBeltramiStandardCoefficient_zero (a : ℂ) :
    realBeltramiStandardCoefficient 0 a = 0 := by
  simp [realBeltramiStandardCoefficient]
lemma exists_compact_coefficient_representative (μ : EuclideanPlane → ℂ)
    (hm : AEStronglyMeasurable μ volume) {K : Set EuclideanPlane}
    (hK : IsCompact K) (hzero : ∀ x ∉ K, μ x = 0)
    (k : ℝ≥0) (hb : ∀ᵐ x ∂volume, ‖μ x‖ ≤ k) :
    ∃ ν : EuclideanPlane → ℂ, Measurable ν ∧ (∀ x, ‖ν x‖ ≤ k) ∧
      (∀ x ∉ K, ν x = 0) ∧ μ =ᵐ[volume] ν := by
  classical
  let ν : EuclideanPlane → ℂ := fun x =>
    if x ∈ K ∧ ‖hm.mk μ x‖ ≤ k then hm.mk μ x else 0
  have hm' : Measurable (hm.mk μ) := hm.measurable_mk
  refine ⟨ν, Measurable.ite (hK.measurableSet.inter (measurableSet_le hm'.norm measurable_const))
    hm' measurable_const, ?_, ?_, ?_⟩
  · intro x
    dsimp only [ν]
    split_ifs with hx
    · exact hx.2
    · exact_mod_cast k.2
  · intro x hx
    exact if_neg (fun h => hx h.1)
  · filter_upwards [hm.ae_eq_mk, hb] with x hx hb'
    by_cases hxK : x ∈ K
    · dsimp only [ν]
      rw [← hx, if_pos ⟨hxK, hb'⟩]
    · dsimp only [ν]
      rw [if_neg (fun h => hxK h.1)]
      exact hzero x hxK
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RealBeltramiL2Reduction ===
section
open MeasureTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_real_beltrami_l2_reduction (q : EuclideanPlane → ℝ)
    (hq : MemLp q 2 volume) (k : ℝ≥0) (hk : k < 1)
    (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k) :
    ∃ (h : ComplexPlaneL2) (μ : EuclideanPlane → ℂ),
      AEStronglyMeasurable μ volume ∧
      (∀ᵐ x ∂volume, ‖μ x‖ ≤ k) ∧
      (∀ x, q x = 0 → μ x = 0) ∧
      (∀ᵐ x ∂volume, h x = (q x : ℂ) * star (1 + physicalBeurling h x)) ∧
      (∀ᵐ x ∂volume, h x = μ x * (1 + physicalBeurling h x)) ∧
      ‖h‖ ≤ ‖conductivitySource q hq‖ / (1 - (k : ℝ)) := by
  obtain ⟨h, heq, hn⟩ := exists_actual_conductivity_density q hq k hk hb
  let μ : EuclideanPlane → ℂ := fun x =>
    realBeltramiStandardCoefficient (q x) (1 + physicalBeurling h x)
  refine ⟨h, μ, realBeltramiStandardCoefficient_aeStronglyMeasurable q _
    hq.aestronglyMeasurable
    (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable _)), ?_, ?_, heq, ?_, hn⟩
  · filter_upwards [hb] with x hx
    exact (realBeltramiStandardCoefficient_norm_le _ _).trans hx
  · intro x hx
    simp only [μ, hx, realBeltramiStandardCoefficient_zero]
  · filter_upwards [heq] with x hx
    exact hx.trans (realBeltramiStandardCoefficient_mul _ _).symm
lemma real_beltrami_memLp_of_compact_support (q : EuclideanPlane → ℝ)
    (hq : AEStronglyMeasurable q volume) {K : Set EuclideanPlane}
    (hK : IsCompact K) (hzero : ∀ x ∉ K, q x = 0)
    (k : ℝ≥0) (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k) : MemLp q 2 volume := by
  have hm : MemLp (K.indicator (fun _ : EuclideanPlane => (k : ℝ))) 2 volume :=
    memLp_indicator_const 2 hK.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  apply hm.of_le hq
  filter_upwards [hb] with x hx
  by_cases hxK : x ∈ K
  · simpa only [indicator_of_mem hxK, Real.norm_eq_abs] using
      hx.trans (le_abs_self (k : ℝ))
  · simp only [hzero x hxK, norm_zero, indicator_of_notMem hxK, le_refl]
lemma exists_compact_real_beltrami_l2_reduction (q : EuclideanPlane → ℝ)
    (hq : AEStronglyMeasurable q volume) {K : Set EuclideanPlane}
    (hK : IsCompact K) (hzero : ∀ x ∉ K, q x = 0)
    (k : ℝ≥0) (hk : k < 1) (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k) :
    ∃ (h : ComplexPlaneL2) (μ : EuclideanPlane → ℂ),
      AEStronglyMeasurable μ volume ∧ (∀ᵐ x ∂volume, ‖μ x‖ ≤ k) ∧
      (∀ x ∉ K, μ x = 0) ∧
      (∀ᵐ x ∂volume, h x = (q x : ℂ) * star (1 + physicalBeurling h x)) ∧
      (∀ᵐ x ∂volume, h x = μ x * (1 + physicalBeurling h x)) := by
  obtain ⟨h, μ, hm, hbμ, hzμ, hqeq, hμeq, _⟩ := exists_real_beltrami_l2_reduction q
    (real_beltrami_memLp_of_compact_support q hq hK hzero k hb) k hk hb
  exact ⟨h, μ, hm, hbμ, fun x hx => hzμ x (hzero x hx), hqeq, hμeq⟩
lemma exists_bounded_compact_real_beltrami_l2_reduction (q : EuclideanPlane → ℝ)
    (hq : AEStronglyMeasurable q volume) {K : Set EuclideanPlane}
    (hK : IsCompact K) (hzero : ∀ x ∉ K, q x = 0)
    (k : ℝ≥0) (hk : k < 1) (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k) :
    ∃ (h : ComplexPlaneL2) (μ : EuclideanPlane → ℂ), Measurable μ ∧
      (∀ x, ‖μ x‖ ≤ k) ∧ (∀ x ∉ K, μ x = 0) ∧
      (∀ᵐ x ∂volume, h x = (q x : ℂ) * star (1 + physicalBeurling h x)) ∧
      (∀ᵐ x ∂volume, h x = μ x * (1 + physicalBeurling h x)) := by
  obtain ⟨h, μ, hm, hbm, hzm, hqeq, hmeq⟩ :=
    exists_compact_real_beltrami_l2_reduction q hq hK hzero k hk hb
  obtain ⟨ν, hνm, hνb, hνz, heq⟩ :=
    exists_compact_coefficient_representative μ hm hK hzm k hbm
  refine ⟨h, ν, hνm, hνb, hνz, hqeq, ?_⟩
  filter_upwards [hmeq, heq] with x hx he
  rwa [he] at hx
lemma exists_complex_real_beltrami_l2_reduction (q : EuclideanPlane → ℝ)
    (hq : AEStronglyMeasurable q volume) {K : Set EuclideanPlane}
    (hK : IsCompact K) (hzero : ∀ x ∉ K, q x = 0)
    (k : ℝ≥0) (hk : k < 1) (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k) :
    ∃ (g : CannonBeltrami.PlaneL2) (μ : ℂ → ℂ), Measurable μ ∧
      (∀ z, ‖μ z‖ ≤ k) ∧
      (∀ z ∉ complexPlaneCoordinates '' K, μ z = 0) ∧
      (∀ᵐ z ∂volume,
        g z = (q (complexPlaneCoordinates.symm z) : ℂ) *
          star (1+CannonBeltrami.beurling g z)) ∧
      (∀ᵐ z ∂volume, g z = μ z*(1+CannonBeltrami.beurling g z)) := by
  obtain ⟨h, ν, hνm, hνb, hνz, hqe, hνe⟩ :=
    exists_bounded_compact_real_beltrami_l2_reduction q hq hK hzero k hk hb
  let g := physicalLpToComplex h
  let μ : ℂ → ℂ := ν ∘ complexPlaneCoordinates.symm
  have hmp := complexPlaneCoordinates_measurePreserving.symm
    complexPlaneCoordinates.toHomeomorph.toMeasurableEquiv
  refine ⟨g, μ, hνm.comp complexPlaneCoordinates.symm.continuous.measurable,
    fun z => hνb _, ?_, ?_, ?_⟩
  · intro z hz
    exact hνz _ (fun h => hz ⟨_, h, complexPlaneCoordinates.apply_symm_apply z⟩)
  · filter_upwards [hmp.quasiMeasurePreserving.ae hqe, physicalLpToComplex_coe h,
      physicalBeurling_complex_coe h] with z hqz hgz hBz
    change physicalLpToComplex h z = _
    rw [hgz, hBz]
    exact hqz
  · filter_upwards [hmp.quasiMeasurePreserving.ae hνe, physicalLpToComplex_coe h,
      physicalBeurling_complex_coe h] with z hνz hgz hBz
    change physicalLpToComplex h z = _
    rw [hgz, hBz]
    exact hνz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorDerivativeMean ===
section
open Set Filter Function Metric Asymptotics Bornology Real
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma circleAverage_comp_inv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (r : ℝ) :
    circleAverage (fun z => f z⁻¹) 0 r = circleAverage f 0 r⁻¹ := by
  rw [circleAverage_eq_circleAverage_zero_one,
    circleAverage_eq_circleAverage_zero_one (f := f)]
  simp only [add_zero, mul_inv_rev, Complex.ofReal_inv]
  have he : (fun z : ℂ => f (z⁻¹ * (r : ℂ)⁻¹)) =
      (fun z : ℂ => f ((r : ℂ)⁻¹ * z)) ∘ (fun z => z⁻¹) := by
    funext z
    simp only [comp_apply, mul_comm]
  rw [he]
  simpa only [Function.comp_def] using
    (circleAverage_zero_one_congr_inv (f := fun z : ℂ => f ((r : ℂ)⁻¹ * z)))
lemma invertedPrincipalRemainder_analyticOnNhd {F : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) :
    AnalyticOnNhd ℂ (invertedPrincipalRemainder F) (ball 0 R⁻¹) := by
  have hfar : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with z hz
    exact (hF z hz).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  intro w hw
  by_cases hw0 : w = 0
  · subst w
    exact invertedPrincipalRemainder_analytic hfar ht
  · have hwR : R < ‖w⁻¹‖ := by
      rw [norm_inv]
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hwlt : ‖w‖ < R⁻¹ := by simpa only [mem_ball, dist_zero_right] using hw
      exact (lt_inv_comm₀ hR hwpos).mpr hwlt
    have ha := hF.analyticAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hwR)
    have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) w := analyticAt_inv hw0
    apply ((ha.comp hi).sub hi).congr
    filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
    exact (Function.update_of_ne hz _ _).symm
public def invertedPrincipalDerivative (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  1 - w^2 * deriv (invertedPrincipalRemainder F) w
lemma invertedPrincipalDerivative_zero (F : ℂ → ℂ) :
    invertedPrincipalDerivative F 0 = 1 := by simp [invertedPrincipalDerivative]
lemma invertedPrincipalDerivative_eq {F : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hF : DifferentiableAt ℂ F w⁻¹) :
    invertedPrincipalDerivative F w = deriv F w⁻¹ := by
  have hi : HasDerivAt (fun z : ℂ => z⁻¹) (-w⁻¹^2) w := by
    simpa only [inv_pow] using (hasDerivAt_inv hw)
  have hu := (hF.hasDerivAt.comp w hi).sub hi
  have hue : HasDerivAt (invertedPrincipalRemainder F)
      (deriv F w⁻¹ * (-w⁻¹^2) - (-w⁻¹^2)) w := by
    apply hu.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact Function.update_of_ne hz _ _
  rw [invertedPrincipalDerivative, hue.deriv]
  field_simp
  ring
lemma exterior_derivative_circleAverage {F : ℂ → ℂ} {R r : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) (hr : R < r) :
    circleAverage (deriv F) 0 r = 1 := by
  have hrp : 0 < r := hR.trans hr
  have hu := invertedPrincipalRemainder_analyticOnNhd hR hF ht
  have hv : AnalyticOnNhd ℂ (invertedPrincipalDerivative F) (ball 0 R⁻¹) := by
    intro w hw
    exact analyticAt_const.sub ((analyticAt_id.pow 2).mul
      ((hu w hw).deriv))
  have hsub : closedBall (0 : ℂ) r⁻¹ ⊆ ball 0 R⁻¹ := by
    intro w hw
    have hh : r⁻¹ < R⁻¹ := inv_lt_inv₀ hrp hR |>.mpr hr
    exact (show dist w 0 ≤ r⁻¹ from hw).trans_lt hh
  have hav : circleAverage (invertedPrincipalDerivative F) 0 r⁻¹ = 1 := by
    rw [← invertedPrincipalDerivative_zero F]
    apply circleAverage_of_differentiable_on_off_countable (s := ∅)
      countable_empty
    · simpa only [abs_of_pos (inv_pos.mpr hrp)] using
        (hv.continuousOn.mono hsub)
    · intro w hw
      exact (hv w (hsub (ball_subset_closedBall (by
        simpa only [sdiff_empty, abs_of_pos (inv_pos.mpr hrp)] using hw)))).differentiableAt
  rw [← circleAverage_comp_inv] at hav
  refine (circleAverage_congr_sphere (fun z hz => ?_)).trans hav
  have hzn : ‖z‖ = r := by simpa only [mem_sphere, dist_zero_right, abs_of_pos hrp] using hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzn]; exact hrp.ne')
  have hdz : DifferentiableAt ℂ F z⁻¹⁻¹ := by
    simpa only [inv_inv] using ((hF z (by simpa only [mem_ofPred_eq, hzn] using hr)).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa only [mem_ofPred_eq, hzn] using hr)))
  simpa only [inv_inv] using (invertedPrincipalDerivative_eq (inv_ne_zero hz0) hdz).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorCircleEnergy ===
section
open Set Filter Function Metric Asymptotics Bornology Real MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exterior_derivative_continuousOn_circle {F : ℂ → ℂ} {R r : ℝ}
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hr : R < r) :
    ContinuousOn (deriv F) (sphere 0 r) := by
  apply (hF.deriv (isOpen_lt continuous_const continuous_norm)).continuousOn.mono
  intro z hz
  simpa only [mem_ofPred_eq, (mem_sphere_zero_iff_norm.mp hz)] using hr
lemma exterior_derivative_circle_energy {F : ℂ → ℂ} {R r : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) (hr : R < r) :
    1 ≤ circleAverage (fun z => ‖deriv F z‖^2) 0 r := by
  have hrp : 0 < r := hR.trans hr
  have hc := exterior_derivative_continuousOn_circle hF hr
  have hci := hc.circleIntegrable hrp.le
  have hcre := Complex.continuous_re.comp_continuousOn hc
  have hm : circleAverage (fun z => (deriv F z).re) 0 r = 1 := by
    have he := Complex.reCLM.circleAverage_comp_comm hci
    change circleAverage (fun z => (deriv F z).re) 0 r =
      (circleAverage (deriv F) 0 r).re at he
    simpa only [exterior_derivative_circleAverage hR hF ht hr, Complex.one_re] using he
  have hc2 : CircleIntegrable (fun z => 2*(deriv F z).re-1) 0 r := ((continuousOn_const.mul hcre).sub continuousOn_const).circleIntegrable hrp.le
  have hcn : CircleIntegrable (fun z => ‖deriv F z‖^2) 0 r := (hc.norm.pow 2).circleIntegrable hrp.le
  have hcm : CircleIntegrable (fun z => 2*(deriv F z).re) 0 r :=
    (continuousOn_const.mul hcre).circleIntegrable hrp.le
  have hav : circleAverage (fun z => 2*(deriv F z).re-1) 0 r = 1 := by
    rw [circleAverage_fun_sub hcm
      (circleIntegrable_const 1 0 r)]
    have he : circleAverage (fun z => 2*(deriv F z).re) 0 r =
        2*circleAverage (fun z => (deriv F z).re) 0 r :=
      circleAverage_fun_smul (a := (2 : ℝ))
    rw [he, hm, circleAverage_const]
    norm_num
  rw [← hav]
  apply circleAverage_mono hc2 hcn
  intro z _
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg ((deriv F z).re-1), sq_nonneg (deriv F z).im]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorAngularEnergy ===
section
open Set Filter Function Metric Asymptotics Bornology Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exterior_derivative_angular_energy {F : ℂ → ℂ} {R r : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) (hr : R < r) :
    ENNReal.ofReal (2*Real.pi) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖deriv F (circleMap 0 r θ)‖^2) := by
  have hrp : 0 < r := hR.trans hr
  let g : ℝ → ℝ := fun θ => ‖deriv F (circleMap 0 r θ)‖^2
  have hc : Continuous g := by
    apply (exterior_derivative_continuousOn_circle hF hr).norm.pow 2 |>.comp_continuous
      (continuous_circleMap 0 r)
    intro θ
    simpa only [abs_of_pos hrp] using circleMap_mem_sphere' (0 : ℂ) r θ
  have hi : IntegrableOn g (Ioo (-Real.pi) Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp
      (hc.intervalIntegrable _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun θ => sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have he : (∫ θ in Ioo (-Real.pi) Real.pi, g θ) = ∫ θ in (0 : ℝ)..2*Real.pi, g θ := by
    have hp : Periodic g (2*Real.pi) := by
      intro θ
      dsimp only [g]
      rw [periodic_circleMap 0 r θ]
    have hs := hp.intervalIntegral_add_eq (-Real.pi) 0
    have ha : -Real.pi+2*Real.pi = Real.pi := by ring
    rw [ha, zero_add, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo] at hs
    exact hs
  rw [he]
  have hav := exterior_derivative_circle_energy hR hF ht hr
  change 1 ≤ (2*Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2*Real.pi, g θ) at hav
  simpa only [mul_one] using (le_inv_mul_iff₀ (by positivity : 0 < 2*Real.pi)).mp hav
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PolarAnnulusIntegral ===
section
open Set MeasureTheory Metric Real
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma complex_polar_symm_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply]
  apply Complex.ext <;> simp [circleMap_zero_re, circleMap_zero_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
lemma lintegral_circleMap_annulus (q : ℂ → ℝ≥0∞) (hq : Measurable q)
    {a b : ℝ} (ha : 0 ≤ a) :
    (∫⁻ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, q z) =
      ∫⁻ r in Ioo a b, ENNReal.ofReal r *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, q (circleMap 0 r θ) := by
  rw [lintegral_polar_annulus q hq ha]
  apply lintegral_congr
  intro r
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr
  intro θ
  rw [complex_polar_symm_circleMap]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorAnnulusEnergy ===
section
open Set Filter Function Metric Asymptotics Bornology Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma polar_constant_annulus_energy {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫⁻ r in Ioo a b, ENNReal.ofReal r * ENNReal.ofReal (2*Real.pi)) =
      ENNReal.ofReal (Real.pi*(b^2-a^2)) := by
  have hi : IntegrableOn (fun r : ℝ => r*(2*Real.pi)) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  have he : (∫ r in Ioo a b, r*(2*Real.pi)) = Real.pi*(b^2-a^2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_mul_const, integral_id]
    ring
  calc
    _ = ∫⁻ r in Ioo a b, ENNReal.ofReal (r*(2*Real.pi)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change ENNReal.ofReal r * ENNReal.ofReal (2*Real.pi) = ENNReal.ofReal (r*(2*Real.pi))
      rw [ENNReal.ofReal_mul (ha.trans hr.1.le)]
    _ = ENNReal.ofReal (∫ r in Ioo a b, r*(2*Real.pi)) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal hi
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg (ha.trans hr.1.le) (by positivity)
    _ = _ := by rw [he]
lemma exterior_annulus_energy {F : ℂ → ℂ} {R a b : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0))
    (ha : R < a) (hab : a ≤ b) :
    ENNReal.ofReal (Real.pi*(b^2-a^2)) ≤
      ∫⁻ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, ENNReal.ofReal (‖deriv F z‖^2) := by
  have hap : 0 ≤ a := (hR.trans ha).le
  rw [lintegral_circleMap_annulus _ ((measurable_deriv F).norm.pow_const 2).ennreal_ofReal hap,
    ← polar_constant_annulus_energy hap hab]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  gcongr
  exact exterior_derivative_angular_energy hR hF ht (ha.trans hr.1)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalComplexJacobianForm ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma smooth_complex_partial_commute_at {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ (⊤ : ℕ∞) v z) (p q : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ v w q) z p =
      fderiv ℝ (fun w => fderiv ℝ v w p) z q := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    ((hv.fderiv_right (m := 1) (by change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num))
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  exact hv.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) _ _
lemma smooth_complex_partial_on {v : ℂ → ℝ} {O : Set ℂ}
    (hO : IsOpen O) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v O) (p : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ v z p) O := by
  intro z hz
  exact (((hv.contDiffAt (hO.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt
lemma smooth_complex_jacobian_curl {a b : ℂ → ℝ} {O : Set ℂ}
    (hO : IsOpen O) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a O)
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b O) {z : ℂ} (hz : z ∈ O) :
    fderiv ℝ (fun z => a z * fderiv ℝ b z Complex.I) z 1 -
        fderiv ℝ (fun z => a z * fderiv ℝ b z 1) z Complex.I =
      fderiv ℝ a z 1 * fderiv ℝ b z Complex.I -
        fderiv ℝ a z Complex.I * fderiv ℝ b z 1 := by
  have had := (ha.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hbd (p : ℂ) := ((smooth_complex_partial_on hO hb p).contDiffAt
    (hO.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_fun_mul had (hbd Complex.I), fderiv_fun_mul had (hbd 1)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [smooth_complex_partial_commute_at (hb.contDiffAt (hO.mem_nhds hz)) 1 Complex.I]
  ring
lemma holomorphic_real_jacobian {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) :
    fderiv ℝ (fun w => (F w).re) z 1 * fderiv ℝ (fun w => (F w).im) z Complex.I -
        fderiv ℝ (fun w => (F w).re) z Complex.I * fderiv ℝ (fun w => (F w).im) z 1 =
      ‖deriv F z‖^2 := by
  have hd := hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hre := (Complex.reCLM.hasFDerivAt.comp z hd).fderiv
  have him := (Complex.imCLM.hasFDerivAt.comp z hd).fderiv
  change fderiv ℝ (Complex.reCLM ∘ F) z 1 * fderiv ℝ (Complex.imCLM ∘ F) z Complex.I -
    fderiv ℝ (Complex.reCLM ∘ F) z Complex.I * fderiv ℝ (Complex.imCLM ∘ F) z 1 = _
  rw [hre, him]
  change (1 * deriv F z).re * (Complex.I * deriv F z).im -
    (Complex.I * deriv F z).re * (1 * deriv F z).im = _
  simp only [one_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub, Complex.sq_norm, Complex.normSq_apply]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalImageAreaForm ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma signedCurveArea_local_image {F : ℂ → ℂ} {γ : ℝ → ℂ}
    (hF : ∀ t, DifferentiableAt ℝ F (γ t)) (hγ : Differentiable ℝ γ) :
    signedCurveArea (F ∘ γ) =
      planarFormIntegral (fun z => (F z).re * fderiv ℝ (fun w => (F w).im) z 1)
        (fun z => (F z).re * fderiv ℝ (fun w => (F w).im) z Complex.I) γ := by
  unfold signedCurveArea planarFormIntegral
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [Function.comp_def]
  have hd := (hF t).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp (γ t) (hF t).hasFDerivAt
  have hie (v : ℂ) : fderiv ℝ (fun w => (F w).im) (γ t) v =
      (fderiv ℝ F (γ t) v).im := by
    change fderiv ℝ (Complex.imCLM ∘ F) (γ t) v = _
    rw [hi.fderiv]
    rfl
  have hde : deriv (fun x => F (γ x)) t = fderiv ℝ F (γ t) (deriv γ t) := by
    simpa only [Function.comp_def] using hd.deriv
  rw [hde, ← hie, complex_real_linear_decomposition]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RoundAnnulusGreen ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma round_annulus_green (hgreen : UnorientedFiniteCircleGreenFormula)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (O : Set ℂ) (hO : IsOpen O)
    (hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ O)
    (P Q : ℂ → ℝ) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P O)
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q O) :
    planarFormIntegral P Q (unitCircleParam 0 b) -
      planarFormIntegral P Q (unitCircleParam 0 a) =
      ∫ z in ball (0 : ℂ) b \ closedBall 0 a,
        (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨e, _, hg⟩ := hgreen (roundDiskChart b hb) (unitCircleParam 0 b)
    (unitCircleParam_regular b hb)
  have hzero := hg 0 Fin.elim0 Fin.elim0 (by intro i; exact Fin.elim0 i)
    (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
    univ isOpen_univ (subset_univ _) (fun z => -z.im) (fun z => z.re)
    Complex.imCLM.contDiff.neg.contDiffOn Complex.reCLM.contDiff.contDiffOn
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    iUnion_of_empty, sdiff_empty, roundDiskChart_interior] at hzero
  rw [← round_disk_green hgreen b hb univ isOpen_univ (subset_univ _)
    (fun z : ℂ => -z.im) (fun z : ℂ => z.re)
      Complex.imCLM.contDiff.neg.contDiffOn Complex.reCLM.contDiff.contDiffOn,
    radial_form_unitCircleParam] at hzero
  have he : e = 1 := by
    have hp : 0 < 2*Real.pi*b^2 := by positivity
    nlinarith
  have h := hg 1 (fun _ => 0) (fun _ => a) (fun _ => ha)
    (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
    (by intro i; rw [roundDiskChart_interior]; exact closedBall_subset_ball hab)
    O hO (by simpa only [roundDiskChart_interior, iUnion_const,
      closure_ball _ hb.ne'] using hsub) P Q hP hQ
  simpa only [he, one_mul, Fin.sum_univ_one, roundDiskChart_interior, iUnion_const] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorAnnulusArea ===
section
open Set Filter Function MeasureTheory Metric Asymptotics Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exterior_annulus_area (hgreen : UnorientedFiniteCircleGreenFormula)
    {F : ℂ → ℂ} {R a b : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (ha : R < a) (hab : a < b) :
    signedCurveArea (fun t => F (unitCircleParam 0 b t)) -
      signedCurveArea (fun t => F (unitCircleParam 0 a t)) =
        ∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, ‖deriv F z‖^2 := by
  let O : Set ℂ := {z | R < ‖z‖}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_norm
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) F O := (hF.contDiffOn hO).restrict_scalars ℝ
  have hRe : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (F z).re) O :=
    Complex.reCLM.contDiff.contDiffOn.comp hsm (mapsTo_univ _ _)
  have hIm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (F z).im) O :=
    Complex.imCLM.contDiff.contDiffOn.comp hsm (mapsTo_univ _ _)
  have hdiff (r : ℝ) (hr : R < r) (t : ℝ) : DifferentiableAt ℝ F (unitCircleParam 0 r t) := by
    have hz : unitCircleParam 0 r t ∈ O := by
      simpa only [O, mem_ofPred_eq, unitCircleParam, norm_circleMap_zero,
        abs_of_pos (hR.trans hr)] using hr
    exact ((hF _ hz).differentiableAt (hO.mem_nhds hz)).restrictScalars ℝ
  have hcurve (r : ℝ) : Differentiable ℝ (unitCircleParam 0 r) :=
    (contDiff_unitCircleParam 0 r).differentiable (by simp)
  rw [show (fun t => F (unitCircleParam 0 b t)) = F ∘ unitCircleParam 0 b from rfl,
    show (fun t => F (unitCircleParam 0 a t)) = F ∘ unitCircleParam 0 a from rfl,
    signedCurveArea_local_image (hdiff b (ha.trans hab)) (hcurve b),
    signedCurveArea_local_image (hdiff a ha) (hcurve a)]
  rw [round_annulus_green hgreen (hR.trans ha) hab O hO (by
    intro z hz
    have hza : a ≤ ‖z‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hz.2
    exact ha.trans_le hza) _ _ (hRe.mul (smooth_complex_partial_on hO hIm 1))
      (hRe.mul (smooth_complex_partial_on hO hIm Complex.I))]
  have he : ball (0 : ℂ) b \ closedBall 0 a = {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
    ext z
    simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le, mem_ofPred_eq, and_comm]
  rw [he]
  apply setIntegral_congr_fun ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet
  intro z hz
  have hzO : z ∈ O := ha.trans hz.1
  dsimp only
  rw [smooth_complex_jacobian_curl hO hRe hIm hzO]
  exact holomorphic_real_jacobian ((hF z hzO).differentiableAt (hO.mem_nhds hzO))
lemma exterior_annulus_energy_integrable {F : ℂ → ℂ} {R a b : ℝ}
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (ha : R < a) :
    IntegrableOn (fun z => ‖deriv F z‖^2) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  let C : Set ℂ := closedBall 0 b \ ball 0 a
  have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) b).diff isOpen_ball
  have hCO : C ⊆ {z : ℂ | R < ‖z‖} := by
    intro z hz
    exact ha.trans_le (by simpa only [mem_ball, dist_zero_right, not_lt] using hz.2)
  have hc : IntegrableOn (fun z => ‖deriv F z‖^2) C volume := (((hF.deriv (isOpen_lt continuous_const continuous_norm)).continuousOn.norm.pow 2).mono hCO).integrableOn_compact hC
  apply hc.mono_set
  intro z hz
  exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz.2.le,
    by simpa only [mem_ball, dist_zero_right, not_lt] using hz.1.le⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.HolomorphicInjOnDerivative ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma injOn_not_eventually_constant {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hi : InjOn F U) {z : ℂ} (hz : z ∈ U) :
    ¬ ∀ᶠ w in 𝓝 z, F w = F z := by
  intro hc
  have hUz : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
  have hf : ∀ᶠ w in 𝓝[≠] z, False := by
    filter_upwards [hUz.filter_mono nhdsWithin_le_nhds,
      hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw he hne
    exact hne (hi hw hz he)
  obtain ⟨w, hw⟩ := Filter.Eventually.exists hf
  exact hw
lemma holomorphicInjOn_map_nhds {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : map F (𝓝 z) = 𝓝 (F z) := by
  apply le_antisymm
  · exact ((hF z hz).differentiableAt (hU.mem_nhds hz)).continuousAt
  · exact (hF.analyticAt (hU.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds.resolve_left
      (injOn_not_eventually_constant hU hi hz)
lemma continuousAt_holomorphic_invFunOn {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : ContinuousAt (invFunOn F U) (F z) := by
  have he : (invFunOn F U ∘ F) =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hi.leftInvOn_invFunOn hw
  change map (invFunOn F U) (𝓝 (F z)) ≤ 𝓝 (invFunOn F U (F z))
  rw [hi.leftInvOn_invFunOn hz, ← holomorphicInjOn_map_nhds hU hF hi hz,
    map_map, map_congr he, map_id]
lemma holomorphicInjOn_deriv_not_eventually_zero {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : ¬ ∀ᶠ w in 𝓝 z, deriv F w = 0 := by
  intro hzero
  have hUz : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hUz.and hzero)
  have hsub : ball z r ⊆ U := fun w hw => (hb (by simpa only [mem_ball] using hw)).1
  obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z r).isPreconnected (hF.mono hsub)
    (fun w hw => (hb (by simpa only [mem_ball] using hw)).2)
  apply injOn_not_eventually_constant hU hi hz
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact (hc w hw).trans (hc z (mem_ball_self hr)).symm
lemma holomorphicInjOn_inverse_differentiableAt {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℂ (invFunOn F U) (F z) := by
  let g := invFunOn F U
  have hgc : ContinuousAt g (F z) := continuousAt_holomorphic_invFunOn hU hF hi hz
  have hgz : g (F z) = z := hi.leftInvOn_invFunOn hz
  have ha := hF.analyticAt (hU.mem_nhds hz)
  have hn : ∀ᶠ w in 𝓝[≠] z, deriv F w ≠ 0 :=
    ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (holomorphicInjOn_deriv_not_eventually_zero hU hF hi hz)
  have hgc' : Tendsto g (𝓝 (F z)) (𝓝 z) := by
    change Tendsto g (𝓝 (F z)) (𝓝 (g (F z))) at hgc
    simpa only [hgz] using hgc
  have himage : ∀ᶠ y in 𝓝 (F z), y ∈ F '' U := by
    rw [← holomorphicInjOn_map_nhds hU hF hi hz]
    exact image_mem_map (hU.mem_nhds hz)
  have hgun : ∀ᶠ y in 𝓝 (F z), g y ∈ U := by
    filter_upwards [himage] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    change invFunOn F U (F x) ∈ U
    rw [hi.leftInvOn_invFunOn hx]
    exact hx
  have ht : Tendsto g (𝓝[≠] (F z)) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hgc'.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [himage.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hne
    intro hgy
    have hright : F (g y) = y := invFunOn_eq hy
    rw [hgy] at hright
    exact hne hright.symm
  apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ?_ hgc).differentiableAt
  filter_upwards [ht.eventually hn, hgun.filter_mono nhdsWithin_le_nhds,
    himage.filter_mono nhdsWithin_le_nhds] with y hy hyU hyimage
  have hcont : ContDiffAt ℂ 1 F (g y) := (hF.analyticAt (hU.mem_nhds hyU)).contDiffAt
  have hs := hcont.hasStrictDerivAt'
    ((hF _ hyU).differentiableAt (hU.mem_nhds hyU)).hasDerivAt (by norm_num)
  have hleft : (g ∘ F) =ᶠ[𝓝 (g y)] id := by
    filter_upwards [hU.mem_nhds hyU] with w hw
    exact hi.leftInvOn_invFunOn hw
  have hd := (hs.to_local_left_inverse hy hleft).hasDerivAt.differentiableAt
  rw [show F (g y) = y from invFunOn_eq hyimage] at hd
  exact hd
lemma holomorphicInjOn_deriv_ne_zero {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : deriv F z ≠ 0 := by
  have hf := ((hF z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hg := (holomorphicInjOn_inverse_differentiableAt hU hF hi hz).hasDerivAt
  have hleft : (invFunOn F U ∘ F) =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hi.leftInvOn_invFunOn hw
  have hd := (hg.comp z hf).congr_of_eventuallyEq hleft.symm
  have he := hd.deriv
  rw [deriv_id] at he
  intro hzero
  rw [hzero, mul_zero] at he
  exact one_ne_zero he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ExteriorJordanCore ===
section
open Set Filter Function Metric Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exterior_closed_core_jordan (hsch : PlanarSchoenflies)
    {F : ℂ → ℂ} {R a : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hi : InjOn F {z | R < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹)) (ha : R < a) :
    ∃ H : ℂ ≃ₜ ℂ,
      frontier (jordanInterior H) = range (fun z : Circle => F ((a : ℂ)*(z : ℂ))) ∧
      (F '' {z : ℂ | a ≤ ‖z‖})ᶜ = jordanInterior H := by
  have hap : 0 < a := hR.trans ha
  let D : Set ℂ := {z | R < ‖z‖}
  let G : Set Sphere := ((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}
  let T : Fin 1 → ℂ ≃ₜ ℂ := fun _ => roundDiskChart a hap
  let K := closedJordanCore T
  have hD : IsOpen D := isOpen_lt continuous_const continuous_norm
  have hG : IsOpen G := isOpen_finite_domain_with_infty hD
    (R := R+1) (by
      intro z hz
      change R+1 ≤ ‖z‖ at hz
      change R < ‖z‖
      linarith)
  have hconf : IsConformalOn (extendAtInfinity F) G :=
    isConformalOn_extendAtInfinity hD hF
      (fun z hz => holomorphicInjOn_deriv_ne_zero hD hF hi hz) hn
  have hpair : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hKe : K = (((↑) : ℂ → Sphere) '' ball (0 : ℂ) a)ᶜ := by
    simp only [K, closedJordanCore, T, roundDiskChart_interior, iUnion_const]
  have hK : IsCompact K := by
    rw [hKe]
    exact (OnePoint.isOpen_image_coe.mpr isOpen_ball).isClosed_compl.isCompact
  have hKG : K ⊆ G := by
    intro p hp
    rw [hKe] at hp
    cases p using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      apply Or.inl
      refine ⟨z, ?_, rfl⟩
      have hz : a ≤ ‖z‖ := by
        by_contra hh
        exact hp ⟨z, by simpa only [mem_ball, dist_zero_right] using lt_of_not_ge hh, rfl⟩
      exact ha.trans_le hz
  have hreg : closure (interior K) = K := closure_interior_closedJordanCore T hpair
  have hconn : IsPreconnected (interior K) := by
    rw [show K = closedJordanCore T from rfl, interior_closedJordanCore]
    exact (isConnected_openCompletedRegion T hpair).isPreconnected
  have hinf : OnePoint.infty ∈ interior K := by
    rw [show K = closedJordanCore T from rfl, interior_closedJordanCore]
    simp only [openCompletedRegion, T, closedTerminalCap, mem_compl_iff, mem_iUnion]
    rintro ⟨i, z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  let γ : Fin 1 → Circle → ℂ := fun i z => T i (z : ℂ)
  have hγ (i : Fin 1) : Continuous (γ i) := (T i).continuous.comp continuous_subtype_val
  have hγi (i : Fin 1) : Injective (γ i) := (T i).injective.comp Subtype.val_injective
  have hγp : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hfront : frontier K = ⋃ i, ((↑) : ℂ → Sphere) '' range (γ i) := by
    rw [show K = closedJordanCore T from rfl, frontier_closedJordanCore T hpair]
    congr 1
    funext i
    rw [frontier_jordanInterior_eq_circle_range (T i) (γ i) (by intro z; rfl)]
  obtain ⟨H, hH, _, hfill⟩ := exists_jordan_image_core hsch hG hconf
    (injOn_extendAtInfinity hi) hK hKG hreg hconn hinf rfl γ hγ hγi hγp hfront
  refine ⟨H 0, ?_, ?_⟩
  · have hh := hH 0
    simp only [extendAtInfinity_coe, finiteCoord_coe] at hh
    change frontier (jordanInterior (H 0)) = range (fun z : Circle => F ((a : ℂ)*(z : ℂ))) at hh
    exact hh
  · have he := congrArg (fun S : Set Sphere => ((↑) : ℂ → Sphere) ⁻¹' S) hfill
    have hpre : ((↑) : ℂ → Sphere) ⁻¹' (extendAtInfinity F '' K) =
        F '' {z : ℂ | a ≤ ‖z‖} := by
      ext z
      constructor
      · rintro ⟨p, hp, heq⟩
        cases p using OnePoint.rec with
        | infty => exact (OnePoint.coe_ne_infty z heq.symm).elim
        | coe w =>
          refine ⟨w, ?_, OnePoint.coe_injective heq⟩
          rw [hKe] at hp
          by_contra hh
          exact hp ⟨w, by simpa only [mem_ball, dist_zero_right] using lt_of_not_ge hh, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(w : Sphere), ?_, rfl⟩
        rw [hKe]
        rintro ⟨v, hv, heq⟩
        have hvw := OnePoint.coe_injective heq
        subst v
        exact (not_lt_of_ge hw) (by simpa only [mem_ball, dist_zero_right] using hv)
    have hh : (F '' {z : ℂ | a ≤ ‖z‖})ᶜ = ⋃ i, jordanInterior (H i) := by
      simpa only [preimage_compl, hpre, preimage_iUnion,
        OnePoint.coe_injective.preimage_image] using he
    apply hh.trans
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      simpa only [Subsingleton.elim i (0 : Fin 1)] using hi
    · intro hz
      exact ⟨0, hz⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ExteriorImageCircuit ===
section
open Set Filter Function Metric Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exterior_image_circle_regular {F : ℂ → ℂ} {R a : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hi : InjOn F {z | R < ‖z‖})
    (ha : R < a) (H : ℂ ≃ₜ ℂ)
    (hH : frontier (jordanInterior H) = range (fun z : Circle => F ((a : ℂ)*(z : ℂ)))) :
    RegularJordanParametrization H (fun t => F (unitCircleParam 0 a t)) := by
  have hap : 0 < a := hR.trans ha
  have hO : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hs := unitCircleParam_regular a hap
  have hin (t : ℝ) : unitCircleParam 0 a t ∈ {z : ℂ | R < ‖z‖} := by
    simpa only [mem_ofPred_eq, unitCircleParam, norm_circleMap_zero, abs_of_pos hap] using ha
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => F (unitCircleParam 0 a t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((hF.analyticAt (hO.mem_nhds (hin t))).contDiffAt.restrict_scalars ℝ).comp t
      hs.smooth.contDiffAt
  refine ⟨hγ, fun t => congrArg F (hs.periodic t), ?_, ?_, ?_⟩
  · intro s hs' t ht' he
    exact hs.injective hs' ht' (hi (hin s) (hin t) he)
  · intro t
    have hf := ((hF _ (hin t)).differentiableAt (hO.mem_nhds (hin t))).hasDerivAt
    have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      ((hs.smooth.differentiable (by simp) t).hasDerivAt)
    have he : deriv (fun t => F (unitCircleParam 0 a t)) t =
        deriv F (unitCircleParam 0 a t) * deriv (unitCircleParam 0 a) t := by
      change deriv (F ∘ unitCircleParam 0 a) t = _
      rw [hd.deriv]
      change deriv (unitCircleParam 0 a) t * deriv F (unitCircleParam 0 a t) = _
      exact mul_comm _ _
    rw [he]
    exact mul_ne_zero (holomorphicInjOn_deriv_ne_zero hO hF hi (hin t)) (hs.regular t)
  · have hc : range (fun z : Circle => (a : ℂ)*(z : ℂ)) =
        frontier (jordanInterior (roundDiskChart a hap)) := by
      symm
      exact frontier_jordanInterior_eq_circle_range (roundDiskChart a hap)
        (fun z : Circle => (a : ℂ)*(z : ℂ)) (by intro z; rfl)
    calc
      (fun t => F (unitCircleParam 0 a t)) '' Icc 0 1 =
          F '' (unitCircleParam 0 a '' Icc 0 1) := (image_image _ _ _).symm
      _ = F '' frontier (jordanInterior (roundDiskChart a hap)) := by rw [hs.boundary]
      _ = F '' range (fun z : Circle => (a : ℂ)*(z : ℂ)) := by rw [hc]
      _ = range (fun z : Circle => F ((a : ℂ)*(z : ℂ))) := (range_comp' _ _).symm
      _ = frontier (jordanInterior H) := hH.symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.JordanSignedArea ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma regular_jordan_signed_area (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ) :
    |signedCurveArea γ| = (volume (jordanInterior H)).toReal := by
  obtain ⟨e, he, hg⟩ := hgreen H γ hγ
  have hh := hg 0 Fin.elim0 Fin.elim0 (by intro i; exact Fin.elim0 i)
    (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
    univ isOpen_univ (subset_univ _) (fun _ => 0) (fun z => z.re)
    contDiff_const.contDiffOn Complex.reCLM.contDiff.contDiffOn
  have hder (z : ℂ) : fderiv ℝ (fun w : ℂ => w.re) z 1 -
      fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z Complex.I = 1 := by
    change (fderiv ℝ Complex.reCLM z) 1 - _ = 1
    rw [Complex.reCLM.fderiv]
    simp only [fderiv_const_apply, Complex.reCLM_apply, Complex.one_re, zero_apply, sub_zero]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, iUnion_of_empty,
    sdiff_empty, hder, integral_const, Measure.real, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one] at hh
  have hform : planarFormIntegral (fun _ => 0) (fun z => z.re) γ = signedCurveArea γ := by
    simp only [planarFormIntegral, signedCurveArea, zero_mul, zero_add]
  rw [hform] at hh
  have habs := congrArg abs hh
  simpa only [abs_mul, he, one_mul, abs_of_nonneg ENNReal.toReal_nonneg] using habs
lemma regular_jordan_signed_area_ne_zero (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ) :
    signedCurveArea γ ≠ 0 := by
  have hpos : 0 < volume (jordanInterior H) :=
    (jordanInterior_isOpen H).measure_pos volume (isConnected_jordanInterior H).nonempty
  have hfin : volume (jordanInterior H) ≠ ∞ :=
    ((measure_mono subset_closure).trans_lt
      (isCompact_closure_jordanInterior H).measure_lt_top).ne
  have hr : 0 < (volume (jordanInterior H)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have he := regular_jordan_signed_area hgreen H γ hγ
  intro hz
  rw [hz, abs_zero] at he
  exact hr.ne' he.symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorCircleAreaContinuity ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exterior_image_circle_deriv {F : ℂ → ℂ} {R a : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (ha : R < a) (t : ℝ) :
    deriv (fun t => F (unitCircleParam 0 a t)) t =
      deriv F (unitCircleParam 0 a t) *
        (unitCircleParam 0 a t * Complex.I * (2*Real.pi)) := by
  have hap : 0 < a := hR.trans ha
  have hz : unitCircleParam 0 a t ∈ {z : ℂ | R < ‖z‖} := by
    simpa only [mem_ofPred_eq, unitCircleParam, norm_circleMap_zero, abs_of_pos hap] using ha
  have hf := ((hF _ hz).differentiableAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)).hasDerivAt
  have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (unitCircleParam_hasDerivAt a t)
  change deriv (F ∘ unitCircleParam 0 a) t = _
  rw [hd.deriv]
  change (unitCircleParam 0 a t * Complex.I * (2*Real.pi)) *
      deriv F (unitCircleParam 0 a t) = _
  exact mul_comm _ _
lemma exterior_circle_area_continuousOn {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) :
    ContinuousOn (fun a => signedCurveArea (fun t => F (unitCircleParam 0 a t))) (Ioi R) := by
  let : LocallyCompactSpace (Ioi R) := isOpen_Ioi.locallyCompactSpace
  let p : (Ioi R) × ℝ → ℂ := fun x => unitCircleParam 0 x.1.val x.2
  have hp : Continuous p := by
    dsimp only [p, unitCircleParam]
    exact (Real.circleMap.continuous (c := 0)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.mul continuous_snd))
  have hloc (x : (Ioi R) × ℝ) : p x ∈ {z : ℂ | R < ‖z‖} := by
    simpa only [p, unitCircleParam, mem_ofPred_eq, norm_circleMap_zero,
      abs_of_pos (hR.trans x.1.property), mem_Ioi] using x.1.property
  have hf : Continuous (fun x => F (p x)) := hF.continuousOn.comp_continuous hp hloc
  have hd : Continuous (fun x => deriv F (p x)) :=
    (hF.deriv (isOpen_lt continuous_const continuous_norm)).continuousOn.comp_continuous hp hloc
  let v : (Ioi R) → ℝ → ℝ := fun a t => (F (p (a,t))).re *
    (deriv F (p (a,t)) * (p (a,t) * Complex.I * (2*Real.pi))).im
  have hv : Continuous v.uncurry := by
    exact (Complex.continuous_re.comp hf).mul
      (Complex.continuous_im.comp (hd.mul ((hp.mul_const Complex.I).mul_const (2*Real.pi))))
  have hc := continuous_parametric_integral_of_continuous (μ := volume) hv (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hc using 1
  funext a
  change signedCurveArea (fun t => F (unitCircleParam 0 a.val t)) = _
  rw [signedCurveArea, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  change (F (unitCircleParam 0 a.val t)).re *
    (deriv (fun s => F (unitCircleParam 0 a.val s)) t).im = _
  rw [exterior_image_circle_deriv hR hF a.property]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorCircleAreaPositive ===
section
open Set Filter Function MeasureTheory Metric Bornology Asymptotics
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exterior_circle_area_eventually_pos {F : ℂ → ℂ} {R : ℝ}
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ᶠ a : ℝ in atTop, 0 < signedCurveArea (fun t => F (unitCircleParam 0 a t)) := by
  have hd : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with z hz
    exact (hF z hz).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  obtain ⟨c, T, hT, he⟩ := principal_exterior_expansion hd (principal_remainder_tendsto_zero hn)
  have hl := principal_circle_area_limit hT he
  have hsmall := hl.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with a ha ha1
  have hs : (1 : ℝ) ≤ a^2 := one_le_pow₀ ha1
  have hp := Real.pi_gt_three
  nlinarith
lemma exterior_circle_area_pos (hsch : PlanarSchoenflies)
    (hgreen : UnorientedFiniteCircleGreenFormula) {F : ℂ → ℂ} {R a : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (hi : InjOn F {z | R < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹)) (ha : R < a) :
    0 < signedCurveArea (fun t => F (unitCircleParam 0 a t)) := by
  let A : ℝ → ℝ := fun r => signedCurveArea (fun t => F (unitCircleParam 0 r t))
  have hnz {r : ℝ} (hr : R < r) : A r ≠ 0 := by
    obtain ⟨H, hH, _⟩ := exterior_closed_core_jordan hsch hR hF hi hn hr
    exact regular_jordan_signed_area_ne_zero hgreen H _
      (exterior_image_circle_regular hR hF hi hr H hH)
  have hcont : ContinuousOn A (Ioi R) := exterior_circle_area_continuousOn hR hF
  obtain ⟨b, hb, hab⟩ := Filter.Eventually.exists
    ((exterior_circle_area_eventually_pos hF hn).and (eventually_ge_atTop a))
  change 0 < A b at hb
  change 0 < A a
  by_contra h
  have ha0 : A a ≤ 0 := le_of_not_gt h
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hab
    (hcont.mono (fun r hr => ha.trans_le hr.1)) (show (0 : ℝ) ∈ Icc (A a) (A b) from ⟨ha0, hb.le⟩)
  exact hnz (ha.trans_le hr.1) he
lemma exterior_jordan_area (hsch : PlanarSchoenflies)
    (hgreen : UnorientedFiniteCircleGreenFormula) {F : ℂ → ℂ} {R a : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (hi : InjOn F {z | R < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹)) (ha : R < a)
    (H : ℂ ≃ₜ ℂ)
    (hH : frontier (jordanInterior H) = range (fun z : Circle => F ((a : ℂ)*(z : ℂ)))) :
    (volume (jordanInterior H)).toReal = signedCurveArea (fun t => F (unitCircleParam 0 a t)) := by
  rw [← regular_jordan_signed_area hgreen H _ (exterior_image_circle_regular hR hF hi ha H hH),
    abs_of_pos (exterior_circle_area_pos hsch hgreen hR hF hi hn ha)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorAreaBoundProof ===
section
open Set Filter Function MeasureTheory Metric Bornology Asymptotics
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exterior_circle_area_le (hgreen : UnorientedFiniteCircleGreenFormula)
    {F : ℂ → ℂ} {R a : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹)) (ha : R < a) :
    signedCurveArea (fun t => F (unitCircleParam 0 a t)) ≤ Real.pi*a^2 := by
  have hd : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with z hz
    exact (hF z hz).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  obtain ⟨c, T, hT, he⟩ := principal_exterior_expansion hd (principal_remainder_tendsto_zero hn)
  have hlim := principal_circle_area_limit hT he
  have hle : ∀ᶠ b : ℝ in atTop,
      signedCurveArea (fun t => F (unitCircleParam 0 a t)) - Real.pi*a^2 ≤
        signedCurveArea (fun t => F (unitCircleParam 0 b t)) - Real.pi*b^2 := by
    filter_upwards [eventually_gt_atTop a] with b hab
    have henergy := exterior_annulus_energy hR hF (principal_remainder_tendsto_zero hn) ha hab.le
    have hint := exterior_annulus_energy_integrable hF ha (b := b)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun z => sq_nonneg ‖deriv F z‖))] at henergy
    have hr := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun z => sq_nonneg ‖deriv F z‖))).mp henergy
    rw [← exterior_annulus_area hgreen hR hF ha hab] at hr
    nlinarith
  have hzero := ge_of_tendsto hlim hle
  linarith
lemma exteriorOmittedAreaTheorem (hsch : PlanarSchoenflies)
    (hgreen : UnorientedFiniteCircleGreenFormula) : ExteriorOmittedAreaTheorem := by
  intro F R hR hF hi hn
  have hext : (closedBall (0 : ℂ) R)ᶜ = {z : ℂ | R < ‖z‖} := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_ofPred_eq]
  rw [hext] at hF hi
  unfold ExteriorOmittedAreaBound
  have hbound (a : ℝ) (ha : R < a) :
      volume ((F '' (closedBall (0 : ℂ) R)ᶜ)ᶜ) ≤ ENNReal.ofReal (Real.pi*a^2) := by
    obtain ⟨H, hH, hfill⟩ := exterior_closed_core_jordan hsch hR hF hi hn ha
    have hsub : ((F '' (closedBall (0 : ℂ) R)ᶜ)ᶜ) ⊆ jordanInterior H := by
      rw [← hfill]
      apply compl_subset_compl.mpr
      apply image_mono
      intro z hz
      rw [hext]
      exact ha.trans_le hz
    have hfin : volume (jordanInterior H) ≠ ∞ :=
      ((measure_mono subset_closure).trans_lt (isCompact_closure_jordanInterior H).measure_lt_top).ne
    calc
      _ ≤ volume (jordanInterior H) := measure_mono hsub
      _ = ENNReal.ofReal (signedCurveArea (fun t => F (unitCircleParam 0 a t))) := by
        rw [← exterior_jordan_area hsch hgreen hR hF hi hn ha H hH,
          ENNReal.ofReal_toReal hfin]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (exterior_circle_area_le hgreen hR hF hn ha)
  have ht : Tendsto (fun a : ℝ => ENNReal.ofReal (Real.pi*a^2)) (𝓝[>] R)
      (𝓝 (ENNReal.ofReal (Real.pi*R^2))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 2))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact hbound a ha
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleAverageAngularIntegral ===
section
open Set Filter Function Metric Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma circleAverage_angular_lintegral {q : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq : ContinuousOn q (sphere 0 r)) (hn : ∀ z ∈ sphere 0 r, 0 ≤ q z) :
    ENNReal.ofReal (2*Real.pi*circleAverage q 0 r) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (q (circleMap 0 r θ)) := by
  let g : ℝ → ℝ := fun θ => q (circleMap 0 r θ)
  have hmem (θ : ℝ) : circleMap 0 r θ ∈ sphere (0 : ℂ) r := by
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have hc : Continuous g := hq.comp_continuous (continuous_circleMap 0 r) hmem
  have hi : IntegrableOn g (Ioo (-Real.pi) Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp
      (hc.intervalIntegrable _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun θ => hn _ (hmem θ)))]
  congr 1
  have hp : Periodic g (2*Real.pi) := by
    intro θ
    dsimp only [g]
    rw [periodic_circleMap 0 r θ]
  have he := hp.intervalIntegral_add_eq (-Real.pi) 0
  have ha : -Real.pi+2*Real.pi = Real.pi := by ring
  rw [ha, zero_add, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at he
  rw [he]
  change 2*Real.pi*((2*Real.pi)⁻¹*(∫ θ in (0 : ℝ)..2*Real.pi, g θ)) = _
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2*Real.pi ≠ 0), one_mul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.HolomorphicCircleCoefficients ===
section
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def diskTaylorCoefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
lemma circleAverage_inv_pow_mul {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (n : ℕ) :
    circleAverage (fun z => (z^n)⁻¹ * f z) 0 r = diskTaylorCoefficient f n := by
  rw [circleAverage_eq_circleIntegral hr.ne']
  have he : (fun z : ℂ => (z-0)⁻¹ • ((z^n)⁻¹ * f z)) =
      (fun z : ℂ => (1/(z-0)^(n+1)) • f z) := by
    funext z
    simp only [sub_zero, smul_eq_mul, one_div, pow_succ, mul_inv_rev]
    ring
  rw [he, hf.circleIntegral_one_div_sub_center_pow_smul hr n]
  dsimp only [diskTaylorCoefficient]
  rw [smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
lemma fourier_negative_eq_circle_inv_pow {r T : ℝ} (hT : T = 2*Real.pi)
    (hr : 0 < r) (n : ℕ) (θ : ℝ) :
    fourier (-(n : ℤ)) (θ : AddCircle T) =
      (r : ℂ)^n * (circleMap 0 r θ ^ n)⁻¹ := by
  rw [fourier_coe_apply, hT]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (-(n : ℤ) : ℤ) * θ / (2*Real.pi : ℝ)) =
      -((n : ℂ) * ((θ : ℂ)*Complex.I)) := by
    push_cast
    field_simp
  rw [harg, Complex.exp_neg, Complex.exp_nat_mul]
  rw [circleMap_zero, mul_pow, mul_inv_rev]
  have hn : (r : ℂ)^n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')
  field_simp
lemma holomorphic_circle_fourierCoefficient {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (n : ℕ) :
    fourierCoeffOn (show (0 : ℝ) < 2*Real.pi by positivity)
      (fun θ => f (circleMap 0 r θ)) (n : ℤ) =
      (r : ℂ)^n * diskTaylorCoefficient f n := by
  rw [fourierCoeffOn_eq_integral]
  simp_rw [fourier_negative_eq_circle_inv_pow (sub_zero (2*Real.pi)) hr n]
  simp only [smul_eq_mul, mul_assoc]
  rw [intervalIntegral.integral_const_mul, ← circleAverage_inv_pow_mul hr hf n]
  simp only [sub_zero, one_div, circleAverage, Complex.real_smul]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.HolomorphicCircleBessel ===
section
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma holomorphic_circle_memLp {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere 0 r)) :
    MemLp (fun θ => f (circleMap 0 r θ)) 2 (volume.restrict (Ioc 0 (2*Real.pi))) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) := by
    apply hf.comp_continuous (continuous_circleMap 0 r)
    intro θ
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hc).isBounded.exists_norm_le
  apply MemLp.of_bound hc.aestronglyMeasurable.restrict C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact hC _ (mem_image_of_mem _ ⟨hθ.1.le, hθ.2⟩)
lemma holomorphic_circle_bessel {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (S : Finset ℕ) :
    ∑ n ∈ S, ‖diskTaylorCoefficient f n‖^2 * r^(2*n) ≤
      circleAverage (fun z => ‖f z‖^2) 0 r := by
  have hc : ContinuousOn f (sphere 0 r) := hf.continuousOn.mono sphere_subset_closedBall
  have hs := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 2*Real.pi by positivity)
    (holomorphic_circle_memLp hr hc)
  have hle := hs.summable.sum_le_tsum (s := S.image (fun n : ℕ => (n : ℤ)))
    (fun n _ => sq_nonneg ‖fourierCoeffOn (show (0 : ℝ) < 2*Real.pi by positivity)
      (fun θ => f (circleMap 0 r θ)) n‖)
  rw [hs.tsum_eq, Finset.sum_image (by intro a _ b _ hab; exact Int.ofNat_inj.mp hab)] at hle
  have he (n : ℕ) :
      ‖fourierCoeffOn (show (0 : ℝ) < 2*Real.pi by positivity)
        (fun θ => f (circleMap 0 r θ)) (n : ℤ)‖^2 =
        ‖diskTaylorCoefficient f n‖^2*r^(2*n) := by
    rw [holomorphic_circle_fourierCoefficient hr hf n, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    ring
  simp_rw [he] at hle
  simpa only [sub_zero, smul_eq_mul, circleAverage] using hle
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.PrincipalTaylorCoefficients ===
section
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma diskTaylorCoefficient_mul_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (n k : ℕ) : diskTaylorCoefficient (fun z => z^k*f z) (n+k) =
      diskTaylorCoefficient f n := by
  have hp : ContDiffAt ℂ (n+k) (fun z : ℂ => z^k) 0 :=
    (contDiff_id.pow k).contDiffAt
  have hd : ContDiffAt ℂ (n+k) f 0 := hf.contDiffAt
  unfold diskTaylorCoefficient
  rw [iteratedDeriv_fun_mul hp hd]
  simp only [iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, Nat.add_sub_cancel_right]
    rw [Nat.cast_choose ℂ (by omega : k ≤ n+k), Nat.add_sub_cancel_right]
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk : ((n+k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · intro i _ hik
    simp [hik]
  · intro hk
    exact (hk (Finset.mem_range.mpr (by omega))).elim
lemma diskTaylorCoefficient_deriv {f : ℂ → ℂ} (n : ℕ) :
    diskTaylorCoefficient (deriv f) n = (n+1 : ℂ)*diskTaylorCoefficient f (n+1) := by
  unfold diskTaylorCoefficient
  rw [← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hs : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
lemma invertedPrincipalDerivative_coefficient {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ (invertedPrincipalRemainder F) 0) (n : ℕ) :
    diskTaylorCoefficient (invertedPrincipalDerivative F) (n+2) =
      -(n+1 : ℂ) * diskTaylorCoefficient (invertedPrincipalRemainder F) (n+1) := by
  have he : diskTaylorCoefficient (invertedPrincipalDerivative F) (n+2) =
      -diskTaylorCoefficient (fun z => z^2*deriv (invertedPrincipalRemainder F) z) (n+2) := by
    unfold diskTaylorCoefficient invertedPrincipalDerivative
    rw [iteratedDeriv_const_sub (by omega) 1, iteratedDeriv_neg]
    ring
  rw [he, diskTaylorCoefficient_mul_pow hF.deriv n 2, diskTaylorCoefficient_deriv]
  ring
lemma principal_laurent_hasSum {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ (invertedPrincipalRemainder F) (ball 0 1))
    {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun n => diskTaylorCoefficient (invertedPrincipalRemainder F) (n+1) *
      (z⁻¹)^(n+1)) (F z-z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [norm_nonneg z])
  have hw : z⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_inv]
    exact (inv_lt_one₀ (by linarith : 0 < ‖z‖)).mpr hz
  have hs := Complex.hasSum_taylorSeries_on_ball hF.differentiableOn hw
  have hsum : HasSum (fun n => diskTaylorCoefficient (invertedPrincipalRemainder F) n *
      (z⁻¹)^n) (invertedPrincipalRemainder F z⁻¹) := by
    have heq : (fun n => diskTaylorCoefficient (invertedPrincipalRemainder F) n * (z⁻¹)^n) =
        (fun n => (↑n.factorial : ℂ)⁻¹ • (z⁻¹ - 0) ^ n • iteratedDeriv n (invertedPrincipalRemainder F) 0) := by
      funext n; simp only [diskTaylorCoefficient, sub_zero, smul_eq_mul]; ring
    rw [heq]; exact hs
  have he := (hasSum_nat_add_iff' 1).mpr hsum
  simpa [diskTaylorCoefficient, invertedPrincipalRemainder, hz0] using he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ExteriorCoefficientCircle ===
section
open Set Filter Function Metric Real MeasureTheory Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def principalLaurentCoefficient (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  diskTaylorCoefficient (invertedPrincipalRemainder F) (n+1)
lemma invertedPrincipalDerivative_analyticOnNhd {F : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) :
    AnalyticOnNhd ℂ (invertedPrincipalDerivative F) (ball 0 R⁻¹) := by
  have hu := invertedPrincipalRemainder_analyticOnNhd hR hF ht
  intro w hw
  exact analyticAt_const.sub ((analyticAt_id.pow 2).mul (hu w hw).deriv)
lemma exterior_derivative_inverse_circle_average {F : ℂ → ℂ} {R r : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hr : R < r) :
    circleAverage (fun z => ‖deriv F z‖^2) 0 r =
      circleAverage (fun w => ‖invertedPrincipalDerivative F w‖^2) 0 r⁻¹ := by
  rw [← circleAverage_comp_inv]
  apply circleAverage_congr_sphere
  intro z hz
  have hzn : ‖z‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_pos (hR.trans hr)] using hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzn]; exact (hR.trans hr).ne')
  have hdz : DifferentiableAt ℂ F z⁻¹⁻¹ := by
    simpa only [inv_inv] using (hF z (by simpa only [mem_ofPred_eq, hzn] using hr)).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa only [mem_ofPred_eq, hzn] using hr))
  dsimp only
  rw [invertedPrincipalDerivative_eq (inv_ne_zero hz0) hdz, inv_inv]
lemma exterior_derivative_finite_coefficients {F : ℂ → ℂ} {R r : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) (hr : R < r) (N : ℕ) :
    1 + ∑ n ∈ Finset.range N, ((n : ℝ)+1)^2 * ‖principalLaurentCoefficient F n‖^2 *
      (r⁻¹)^(2*(n+2)) ≤ circleAverage (fun z => ‖deriv F z‖^2) 0 r := by
  have hrp : 0 < r := hR.trans hr
  have hu := invertedPrincipalRemainder_analyticOnNhd hR hF ht
  have hg := invertedPrincipalDerivative_analyticOnNhd hR hF ht
  have hsub : closedBall (0 : ℂ) r⁻¹ ⊆ ball 0 R⁻¹ := by
    apply closedBall_subset_ball
    exact (inv_lt_inv₀ hrp hR).mpr hr
  have hb := holomorphic_circle_bessel (inv_pos.mpr hrp) (hg.differentiableOn.mono hsub)
    (insert 0 ((Finset.range N).image (fun n => n+2)))
  rw [exterior_derivative_inverse_circle_average hR hF hr]
  have hz : 0 ∉ (Finset.range N).image (fun n => n+2) := by simp
  rw [Finset.sum_insert hz, Finset.sum_image (by intro a _ b _ hab; change a+2 = b+2 at hab; omega)] at hb
  have hc0 : diskTaylorCoefficient (invertedPrincipalDerivative F) 0 = 1 := by
    simp [diskTaylorCoefficient, invertedPrincipalDerivative]
  simp only [hc0, norm_one, one_pow, mul_one, Nat.mul_zero, pow_zero] at hb
  convert hb using 1
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [invertedPrincipalDerivative_coefficient (hu 0 (by simpa using inv_pos.mpr hR)),
    norm_mul, norm_neg]
  have hn : ‖(n+1 : ℂ)‖ = (n : ℝ)+1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n+1)
  rw [hn]
  dsimp only [principalLaurentCoefficient]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.InversePowerAnnulusIntegral ===
section
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma integral_radial_inverse_power {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    (∫ r in Ioo a b, r*(r⁻¹)^(2*(n+2))) =
      ((a⁻¹)^(2*(n+1))-(b⁻¹)^(2*(n+1))) / (2*((n : ℝ)+1)) := by
  have hn : (2*(n+2)) = (2*(n+1)+1)+1 := by omega
  have he (r : ℝ) (hr : r ≠ 0) : r*(r⁻¹)^(2*(n+2)) =
      r^(-((2*(n+1)+1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow, hn, pow_succ]
    field_simp
  have hzero : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [uIcc_of_le hab.le]
    intro h
    exact ha.not_ge h.1
  have h := integral_zpow (a := a) (b := b)
    (n := -((2*(n+1)+1 : ℕ) : ℤ)) (Or.inr ⟨by omega, hzero⟩)
  have hexp : -((2*(n+1)+1 : ℕ) : ℤ)+1 = -((2*(n+1) : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at h
  push_cast at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  calc
    _ = ∫ r in a..b, r^(-((2*(n+1)+1 : ℕ) : ℤ)) := by
      apply intervalIntegral.integral_congr
      intro r hr
      exact he r (ne_of_gt (ha.trans_le ((uIcc_of_le hab.le ▸ hr).1)))
    _ = _ := by
      push_cast
      rw [h, inv_pow, inv_pow]
      have hn0 : (n : ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FiniteCoefficientRadial ===
section
open Set Filter Function Metric Real MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def finiteCoefficientRadialDensity (d : ℕ → ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  2*Real.pi*r*(1+∑ n ∈ Finset.range N,
    ((n : ℝ)+1)^2*d n*(r⁻¹)^(2*(n+2)))
lemma finiteCoefficientRadialDensity_nonneg {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (N : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ finiteCoefficientRadialDensity d N r := by
  unfold finiteCoefficientRadialDensity
  apply mul_nonneg (by positivity)
  apply add_nonneg zero_le_one
  exact Finset.sum_nonneg (fun n _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hd n)) (by positivity))
lemma finiteCoefficientRadialDensity_integrable {a b : ℝ} (ha : 0 < a)
    (d : ℕ → ℝ) (N : ℕ) : IntegrableOn (finiteCoefficientRadialDensity d N) (Ioo a b) := by
  have hi : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun r hr => ne_of_gt (ha.trans_le hr.1))
  have hc : ContinuousOn (finiteCoefficientRadialDensity d N) (Icc a b) := by
    unfold finiteCoefficientRadialDensity
    exact (continuousOn_const.mul continuousOn_id).mul (continuousOn_const.add
      (continuousOn_finsetSum _ (fun n _ => continuousOn_const.mul (hi.pow _))))
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
lemma finiteCoefficientRadialDensity_integral {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (d : ℕ → ℝ) (N : ℕ) :
    (∫ r in Ioo a b, finiteCoefficientRadialDensity d N r) =
      Real.pi*(b^2-a^2)+Real.pi*∑ n ∈ Finset.range N, ((n : ℝ)+1)*d n*
        ((a⁻¹)^(2*(n+1))-(b⁻¹)^(2*(n+1))) := by
  have hi : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun r hr => ne_of_gt (ha.trans_le hr.1))
  have ht (n : ℕ) : IntegrableOn
      (fun r : ℝ => (2*Real.pi*((n : ℝ)+1)^2*d n)*(r*(r⁻¹)^(2*(n+2)))) (Ioo a b) :=
    ((continuousOn_const.mul (continuousOn_id.mul (hi.pow _))).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hl : IntegrableOn (fun r : ℝ => 2*Real.pi*r) (Ioo a b) :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he : finiteCoefficientRadialDensity d N = fun r => 2*Real.pi*r+
      ∑ n ∈ Finset.range N, (2*Real.pi*((n : ℝ)+1)^2*d n)*(r*(r⁻¹)^(2*(n+2))) := by
    funext r
    unfold finiteCoefficientRadialDensity
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [he, integral_add hl (integrable_finsetSum _ (fun n _ => ht n)),
    integral_finsetSum _ (fun n _ => ht n)]
  have hlin : (∫ r in Ioo a b, 2*Real.pi*r) = Real.pi*(b^2-a^2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hlin, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul, integral_radial_inverse_power ha hab n]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ExteriorAnnulusCoefficients ===
section
open Set Filter Function Metric Real MeasureTheory Asymptotics Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exterior_derivative_coefficient_angular {F : ℂ → ℂ} {R r : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) (hr : R < r) (N : ℕ) :
    ENNReal.ofReal (2*Real.pi*(1+∑ n ∈ Finset.range N,
      ((n : ℝ)+1)^2*‖principalLaurentCoefficient F n‖^2*(r⁻¹)^(2*(n+2)))) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖deriv F (circleMap 0 r θ)‖^2) := by
  rw [← circleAverage_angular_lintegral (q := fun z => ‖deriv F z‖^2) (hR.trans hr)
    ((exterior_derivative_continuousOn_circle hF hr).norm.pow 2)
    (fun _ _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (exterior_derivative_finite_coefficients hR hF ht hr N)
    (by positivity)
lemma exterior_annulus_finite_coefficients {F : ℂ → ℂ} {R a b : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F {z | R < ‖z‖})
    (ht : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0))
    (ha : R < a) (hab : a < b) (N : ℕ) :
    Real.pi*(b^2-a^2)+Real.pi*∑ n ∈ Finset.range N,
      ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*
        ((a⁻¹)^(2*(n+1))-(b⁻¹)^(2*(n+1))) ≤
      ∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, ‖deriv F z‖^2 := by
  let d : ℕ → ℝ := fun n => ‖principalLaurentCoefficient F n‖^2
  have hn : ∀ n, 0 ≤ d n := fun n => sq_nonneg _
  have hle : (∫⁻ r in Ioo a b, ENNReal.ofReal (finiteCoefficientRadialDensity d N r)) ≤
      ∫⁻ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, ENNReal.ofReal (‖deriv F z‖^2) := by
    rw [lintegral_circleMap_annulus _ ((measurable_deriv F).norm.pow_const 2).ennreal_ofReal
      (hR.trans ha).le]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hrp : 0 ≤ r := (hR.trans (ha.trans hr.1)).le
    have he : finiteCoefficientRadialDensity d N r =
        r*(2*Real.pi*(1+∑ n ∈ Finset.range N,
          ((n : ℝ)+1)^2*‖principalLaurentCoefficient F n‖^2*(r⁻¹)^(2*(n+2)))) := by
      dsimp only [finiteCoefficientRadialDensity, d]
      ring
    rw [he, ENNReal.ofReal_mul hrp]
    gcongr
    exact exterior_derivative_coefficient_angular hR hF ht (ha.trans hr.1) N
  rw [← ofReal_integral_eq_lintegral_ofReal (finiteCoefficientRadialDensity_integrable
    (hR.trans ha) d N) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact finiteCoefficientRadialDensity_nonneg hn N (hR.trans (ha.trans hr.1)).le),
    ← ofReal_integral_eq_lintegral_ofReal (exterior_annulus_energy_integrable hF ha)
      (Eventually.of_forall (fun z => sq_nonneg ‖deriv F z‖))] at hle
  have hh := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg
    (fun z => sq_nonneg ‖deriv F z‖))).mp hle
  rw [finiteCoefficientRadialDensity_integral (hR.trans ha) hab d N] at hh
  exact hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorCoefficientAreaProof ===
section
open Set Filter Function Metric Real MeasureTheory Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma finite_principal_coefficient_sum_le (hsch : PlanarSchoenflies)
    (hgreen : UnorientedFiniteCircleGreenFormula) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hi : InjOn F {z | 1 < ‖z‖})
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹))
    {a : ℝ} (ha : 1 < a) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*
      (a⁻¹)^(2*(n+1))) ≤ a^2 := by
  have hd : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)] with z hz
    exact (hF z hz).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
  obtain ⟨c, T, hT, he⟩ := principal_exterior_expansion hd (principal_remainder_tendsto_zero hn)
  have hlim := principal_circle_area_limit hT he
  have hs : Tendsto (fun b : ℝ => ∑ n ∈ Finset.range N,
      ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*(b⁻¹)^(2*(n+1)))
      atTop (𝓝 0) := by
    have hterm (n : ℕ) : Tendsto (fun b : ℝ =>
        ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*(b⁻¹)^(2*(n+1)))
        atTop (𝓝 0) := by
      have hp : Tendsto (fun b : ℝ => (b⁻¹)^(2*(n+1))) atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 (0 : ℝ))).pow (2*(n+1)))
      simpa only [mul_zero] using hp.const_mul (((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2)
    simpa using tendsto_finsetSum (Finset.range N) (fun n _ => hterm n)
  have hle : ∀ᶠ b : ℝ in atTop,
      Real.pi*(∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*
        (a⁻¹)^(2*(n+1))) ≤
      (signedCurveArea (fun t => F (unitCircleParam 0 b t))-Real.pi*b^2) +
        Real.pi*(∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖principalLaurentCoefficient F n‖^2*
          (b⁻¹)^(2*(n+1))) + Real.pi*a^2 -
            signedCurveArea (fun t => F (unitCircleParam 0 a t)) := by
    filter_upwards [eventually_gt_atTop a] with b hab
    have hb := exterior_annulus_finite_coefficients (by norm_num) hF
      (principal_remainder_tendsto_zero hn) ha hab N
    rw [← exterior_annulus_area hgreen (by norm_num) hF ha hab] at hb
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hb
    nlinarith
  have ht := ((hlim.add (hs.const_mul Real.pi)).add_const (Real.pi*a^2)).sub_const
    (signedCurveArea (fun t => F (unitCircleParam 0 a t)))
  have h := ge_of_tendsto ht hle
  have hpos := exterior_circle_area_pos hsch hgreen (by norm_num) hF hi hn ha
  simp only [mul_zero, add_zero, zero_add] at h
  nlinarith [Real.pi_pos]
lemma exteriorCoefficientAreaTheorem (hsch : PlanarSchoenflies)
    (hgreen : UnorientedFiniteCircleGreenFormula) : ExteriorCoefficientAreaTheorem := by
  intro F hF hi hn
  let c := principalLaurentCoefficient F
  have hb (N : ℕ) : (∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖c n‖^2) ≤ 1 := by
    have hs : ContinuousAt (fun a : ℝ => ∑ n ∈ Finset.range N,
        ((n : ℝ)+1)*‖c n‖^2*(a⁻¹)^(2*(n+1))) 1 := by
      apply tendsto_finsetSum
      intro n _
      exact continuousAt_const.mul (((continuousAt_id : ContinuousAt (fun a : ℝ => a) 1).inv₀
        (by norm_num)).pow (2*(n+1)))
    have ht : Tendsto (fun a : ℝ => ∑ n ∈ Finset.range N,
        ((n : ℝ)+1)*‖c n‖^2*(a⁻¹)^(2*(n+1))) (𝓝[>] 1)
        (𝓝 (∑ n ∈ Finset.range N, ((n : ℝ)+1)*‖c n‖^2)) := by
      simpa using hs.tendsto.mono_left nhdsWithin_le_nhds
    have ha : Tendsto (fun a : ℝ => a^2) (𝓝[>] 1) (𝓝 1) := by
      have h : Tendsto (fun a : ℝ => a^2) (𝓝[>] 1) (𝓝 ((1 : ℝ)^2)) :=
        ((continuousAt_id : ContinuousAt (fun a : ℝ => a) 1).pow 2).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa only [one_pow] using h
    apply le_of_tendsto_of_tendsto ht ha
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact finite_principal_coefficient_sum_le hsch hgreen hF hi hn ha N
  have hnonneg (n : ℕ) : 0 ≤ ((n : ℝ)+1)*‖c n‖^2 := by positivity
  refine ⟨c, summable_of_sum_range_le hnonneg hb, Real.tsum_le_of_sum_range_le hnonneg hb, ?_⟩
  intro z hz
  have hu : AnalyticOnNhd ℂ (invertedPrincipalRemainder F) (ball 0 1) := by
    simpa using invertedPrincipalRemainder_analyticOnNhd (by norm_num : (0 : ℝ) < 1)
      hF (principal_remainder_tendsto_zero hn)
  exact principal_laurent_hasSum hu hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SmoothBeltramiDistortion ===
section
open MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma smooth_homeomorph_partialZ_ne_zero (F : ℂ ≃ₜ ℂ)
    (hF : Differentiable ℝ (F : ℂ → ℂ))
    (hFi : Differentiable ℝ (F.symm : ℂ → ℂ)) (μ : ℂ → ℂ)
    (he : ∀ z, partialBar F z=μ z*partialZ F z) (z : ℂ) : partialZ F z ≠ 0 := by
  intro hz
  have hz' : partialBar F z=0 := by rw [he z, hz, mul_zero]
  have hzero : fderiv ℝ (F : ℂ → ℂ) z 1=0 := by
    rw [fderiv_wirtinger F z, hz, hz']
    simp
  have hc := ((hFi (F z)).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv
  have hid : (F.symm : ℂ → ℂ) ∘ F=id := funext F.symm_apply_apply
  rw [hid, fderiv_id] at hc
  have hh := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hc
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    hzero, map_zero] at hh
  exact one_ne_zero hh
lemma smooth_beltrami_two_sided_distortion (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ ∞ (F : ℂ → ℂ))
    (hFi : ContDiff ℝ ∞ (F.symm : ℂ → ℂ)) (μ : ℂ → ℂ)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k)
    (he : ∀ z, partialBar F z=μ z*partialZ F z) :
    (∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤
      ((1+k)/(1-k))*|(fderiv ℝ (F : ℂ → ℂ) z).det|) ∧
    ∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤
      ((1+k)/(1-k))*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det| := by
  have hd := hF.differentiable (by simp)
  have hdi := hFi.differentiable (by simp)
  have hn := smooth_homeomorph_partialZ_ne_zero F hd hdi μ he
  constructor
  · intro z
    exact (wirtinger_energy_distortion _ _ _ (fderiv_wirtinger F z) hk hk1 (by
      rw [he, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))).2
  · intro z
    have hi := inverse_partialBar F hd hdi μ he hn z
    exact (wirtinger_energy_distortion _ _ _ (fderiv_wirtinger F.symm z) hk hk1 (by
      rw [hi, norm_mul, norm_neg, norm_star]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))).2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalSmoothExterior ===
section
open Set Filter Asymptotics Bornology
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
namespace PrincipalSmoothApproximation
variable {g : PlaneL2} {k R : ℝ} (S : PrincipalSmoothApproximation g k R)
lemma holomorphic_exterior (n : ℕ) {z : ℂ} (hz : R+2 ≤ ‖z‖) :
    DifferentiableAt ℂ (S.map n : ℂ → ℂ) z := by
  apply differentiableAt_of_partialBar_zero ((S.smooth n).differentiable (by simp) z)
  rw [S.equation n z, S.coefficient_zero n z hz, zero_mul]
lemma principal (n : ℕ) :
    Tendsto (fun z => S.map n z-z) (cobounded ℂ) (𝓝 0) := by
  have h := cauchyTransform_zero_at_infty (S.density n)
  rw [Metric.cobounded_eq_cocompact]
  simpa only [S.values, add_sub_cancel_left] using h
lemma principal_bigO (n : ℕ) :
    (fun z => S.map n z-z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  apply principal_bigO_of_exterior_holomorphic _ (S.principal n)
  exact (eventually_cobounded_le_norm (R+2)).mono fun z hz => S.holomorphic_exterior n hz
lemma exterior_bounds (harea : ExteriorCoefficientAreaTheorem) {T : ℝ}
    (hT : 0 < T) (hRT : R+2 ≤ T) :
    (∀ n z, 2*T ≤ ‖z‖ → ‖S.map n z-z‖ ≤ T) ∧
    ∀ n z, 2*T ≤ ‖z‖ → ‖S.map n z-z‖ ≤ 2*T^2/‖z‖ := by
  have hd (n : ℕ) : DifferentiableOn ℂ (S.map n : ℂ → ℂ) {z | T < ‖z‖} :=
    fun z hz => (S.holomorphic_exterior n (hRT.trans hz.le)).differentiableWithinAt
  exact ⟨fun n => harea.scaled_exterior_bound hT (hd n)
      (S.map n).injective.injOn (S.principal_bigO n),
    fun n => harea.scaled_exterior_decay hT (hd n)
      (S.map n).injective.injOn (S.principal_bigO n)⟩
end PrincipalSmoothApproximation
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PrincipalHomeomorphCompactness ===
section
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open CannonPlane
lemma principal_smooth_homeomorph_subsequence (F : ℕ → ℂ ≃ₜ ℂ)
    (hF : ∀ n, ContDiff ℝ 1 (F n : ℂ → ℂ))
    (hFi : ∀ n, ContDiff ℝ 1 ((F n).symm : ℂ → ℂ))
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R)
    (hD : ∀ n z, ‖fderiv ℝ (F n : ℂ → ℂ) z‖^2 ≤
      K*|(fderiv ℝ (F n : ℂ → ℂ) z).det|)
    (hDi : ∀ n z, ‖fderiv ℝ ((F n).symm : ℂ → ℂ) z‖^2 ≤
      K*|(fderiv ℝ ((F n).symm : ℂ → ℂ) z).det|)
    (hb : ∀ n z, 2*R ≤ ‖z‖ → ‖F n z-z‖ ≤ R) :
    ∃ H : ℂ ≃ₜ ℂ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => homeomorphMap (F (σ n))) atTop (𝓝 (homeomorphMap H)) ∧
      Tendsto (fun n => homeomorphMap (F (σ n)).symm) atTop
        (𝓝 (homeomorphMap H.symm)) := by
  have hr : UniformRelativeControl (fun n z => F n z) := by
    intro ε hε
    obtain ⟨η, hη, h⟩ := smooth_qc_uniform_shrink hK ε hε
    exact ⟨η, hη, fun n => h (F n) (hFi n) (hDi n)⟩
  have hri : UniformRelativeControl (fun n z => (F n).symm z) := by
    intro ε hε
    obtain ⟨η, hη, h⟩ := smooth_qc_uniform_shrink hK ε hε
    exact ⟨η, hη, fun n => h (F n).symm (hF n) (hD n)⟩
  have hbounds := fun n => principal_homeomorph_pointwise_bounds (F n) hR (hb n)
  have hbf : ∀ z, ∃ B, ∀ n, ‖F n z‖ ≤ B :=
    fun z => ⟨max (3*R) (‖z‖+R), fun n => (hbounds n).1 z⟩
  have hbi : ∀ z, ∃ B, ∀ n, ‖(F n).symm z‖ ≤ B :=
    fun z => ⟨max (2*R) (‖z‖+R), fun n => (hbounds n).2 z⟩
  exact pointwise_bounded_homeomorph_subsequence F
    (relative_control_equicontinuous _ hr hbf)
    (relative_control_equicontinuous _ hri hbi) hbf hbi
lemma principal_limit_decay {F : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {R : ℝ}
    (hlim : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (H z)))
    (hb : ∀ n z, 2*R ≤ ‖z‖ → ‖F n z-z‖ ≤ 2*R^2/‖z‖) :
    Tendsto (fun z => H z-z) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hbound (z : ℂ) (hz : 2*R ≤ ‖z‖) : ‖H z-z‖ ≤ 2*R^2/‖z‖ :=
    le_of_tendsto ((hlim z).sub_const z |>.norm) (.of_forall (fun n => hb n z hz))
  apply squeeze_zero_norm' (a := fun z : ℂ => 2*R^2/‖z‖) ?_ ?_
  · filter_upwards [eventually_cobounded_le_norm (2*R)] with z hz
    exact hbound z hz
  · simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop) :
        Tendsto (fun z : ℂ => (2*R^2)*‖z‖⁻¹) (Bornology.cobounded ℂ) (𝓝 ((2*R^2)*0)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalSmoothLimit ===
section
open MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami CannonPlane
public structure PrincipalMapLimit {g : PlaneL2} {k R : ℝ}
    (S : PrincipalSmoothApproximation g k R) where
  map : ℂ ≃ₜ ℂ
  index : ℕ → ℕ
  index_strict : StrictMono index
  forward : Tendsto (fun n => homeomorphMap (S.map (index n))) atTop
    (𝓝 (homeomorphMap map))
  inverse : Tendsto (fun n => homeomorphMap (S.map (index n)).symm) atTop
    (𝓝 (homeomorphMap map.symm))
  principal : Tendsto (fun z => map z-z) (Bornology.cobounded ℂ) (𝓝 0)
  weak : ∀ (v : ℂ) (φ : SchwartzMap ℂ ℂ), HasCompactSupport (φ : ℂ → ℂ) →
    (∫ z, map z*fderiv ℝ (φ : ℂ → ℂ) z v) =
      -(∫ z, (v+principalDirectionalCorrection g v z)*φ z)
namespace PrincipalSmoothApproximation
variable {g : PlaneL2} {k R : ℝ} (S : PrincipalSmoothApproximation g k R)
lemma exists_principal_limit_data (harea : ExteriorCoefficientAreaTheorem)
    (hk : 0 ≤ k) (hk1 : k < 1) {T : ℝ} (hT : 0 < T) (hRT : R+2 ≤ T) :
    Nonempty (PrincipalMapLimit S) := by
  have hK : 0 ≤ (1+k)/(1-k) := div_nonneg (by linarith) (by linarith)
  have hdist (n : ℕ) := smooth_beltrami_two_sided_distortion (S.map n)
    (S.smooth n) (S.inverse_smooth n) (S.coefficient n) hk hk1
    (S.coefficient_bound n) (S.equation n)
  obtain ⟨hb, hdecay⟩ := S.exterior_bounds harea hT hRT
  obtain ⟨H, σ, hσ, hlim, hinverse⟩ := principal_smooth_homeomorph_subsequence S.map
    (fun n => (S.smooth n).of_le (by simp))
    (fun n => (S.inverse_smooth n).of_le (by simp)) hK hT
    (fun n => (hdist n).1) (fun n => (hdist n).2) hb
  have hp (z : ℂ) : Tendsto (fun n => S.map (σ n) z) atTop (𝓝 (H z)) :=
    (continuous_eval_const z).tendsto (homeomorphMap H) |>.comp hlim
  exact ⟨⟨H, σ, hσ, hlim, hinverse,
    principal_limit_decay hp (fun n => hdecay (σ n)),
    fun v => S.limit_weak_direction hσ hp hT hb v⟩⟩
include S in
lemma exists_principal_homeomorph_limit (harea : ExteriorCoefficientAreaTheorem)
    (hk : 0 ≤ k) (hk1 : k < 1) {T : ℝ} (hT : 0 < T) (hRT : R+2 ≤ T) :
    ∃ H : ℂ ≃ₜ ℂ,
      Tendsto (fun z => H z-z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      ∀ (v : ℂ) (φ : SchwartzMap ℂ ℂ), HasCompactSupport (φ : ℂ → ℂ) →
        (∫ z, H z*fderiv ℝ (φ : ℂ → ℂ) z v) =
          -(∫ z, (v+principalDirectionalCorrection g v z)*φ z) := by
  obtain ⟨L⟩ := S.exists_principal_limit_data harea hk hk1 hT hRT
  exact ⟨L.map, L.principal, L.weak⟩
end PrincipalSmoothApproximation
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FiniteHoleIntegral ===
section
open Set Function MeasureTheory Metric
open scoped BigOperators
noncomputable section
namespace CircleDomainRigidity
lemma integral_finite_round_holes (H : ℂ ≃ₜ ℂ) {n : ℕ}
    (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H)
    {q : ℂ → ℝ} (hq : Continuous q) :
    (∫ z in jordanInterior H, q z) - ∑ i, ∫ z in ball (c i) (r i), q z =
      ∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i), q z := by
  have hj : IntegrableOn q (jordanInterior H) :=
    (hq.continuousOn.integrableOn_compact (isCompact_closure_jordanInterior H)).mono_set subset_closure
  have hcb (i : Fin n) : IntegrableOn q (closedBall (c i) (r i)) := hj.mono_set (hin i)
  have hsame (i : Fin n) : (∫ z in closedBall (c i) (r i), q z) =
      ∫ z in ball (c i) (r i), q z := by
    simpa only [univ_inter] using integral_inter_closedBall_eq_ball univ (c i) (r i) q
  rw [setIntegral_sdiff (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet)
    hj (iUnion_subset hin),integral_iUnion_fintype
      (fun _ => isClosed_closedBall.measurableSet) hd hcb]
  simp_rw [hsame]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarFormPullback ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def pulledPlanarForm (P Q : ℂ → ℝ) (F : (ℝ × ℝ) → ℂ)
    (v : ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  P (F x) * ((fderiv ℝ F x) v).re + Q (F x) * ((fderiv ℝ F x) v).im
lemma pulledPlanarForm_contDiff {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hF : ContDiff ℝ ∞ F)
    (v : ℝ × ℝ) : ContDiff ℝ ∞ (pulledPlanarForm P Q F v) := by
  have hd := (hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := v))
  exact ((hP.comp hF).mul (Complex.reCLM.contDiff.comp hd)).add
    ((hQ.comp hF).mul (Complex.imCLM.contDiff.comp hd))
lemma pulledPlanarForm_fderiv {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hF : ContDiff ℝ ∞ F)
    (x v w : ℝ × ℝ) :
    (fderiv ℝ (pulledPlanarForm P Q F v) x) w =
      (fderiv ℝ P (F x)) ((fderiv ℝ F x) w) * ((fderiv ℝ F x) v).re +
      P (F x) * (((fderiv ℝ (fderiv ℝ F) x) w) v).re +
      ((fderiv ℝ Q (F x)) ((fderiv ℝ F x) w) * ((fderiv ℝ F x) v).im +
      Q (F x) * (((fderiv ℝ (fderiv ℝ F) x) w) v).im) := by
  have hFd : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.contDiffAt.fderiv_right (m := 1) (by change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)
  have hv := hDF.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hpr := (hP.differentiable (by simp) (F x)).hasFDerivAt.comp x hFd.hasFDerivAt
  have hqr := (hQ.differentiable (by simp) (F x)).hasFDerivAt.comp x hFd.hasFDerivAt
  have hre := Complex.reCLM.hasFDerivAt.comp x hv
  have him := Complex.imCLM.hasFDerivAt.comp x hv
  have hh := (hpr.mul hre).add (hqr.mul him)
  change HasFDerivAt (fun y => P (F y) * ((fderiv ℝ F y) v).re +
    Q (F y) * ((fderiv ℝ F y) v).im) _ x at hh
  change (fderiv ℝ (fun y => P (F y) * ((fderiv ℝ F y) v).re +
    Q (F y) * ((fderiv ℝ F y) v).im) x) w = _
  rw [hh.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,_root_.zero_apply,Function.comp_apply,
    ContinuousLinearMap.flip_apply,map_zero,zero_add,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
  ring
lemma pulledPlanarForm_curl {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hF : ContDiff ℝ ∞ F)
    (x : ℝ × ℝ) :
    (fderiv ℝ (pulledPlanarForm P Q F (0,1)) x) (1,0) -
      (fderiv ℝ (pulledPlanarForm P Q F (1,0)) x) (0,1) =
      ((((fderiv ℝ F x) (1,0)).re * ((fderiv ℝ F x) (0,1)).im -
        ((fderiv ℝ F x) (1,0)).im * ((fderiv ℝ F x) (0,1)).re) *
        ((fderiv ℝ Q (F x)) 1 - (fderiv ℝ P (F x)) Complex.I)) := by
  rw [pulledPlanarForm_fderiv hP hQ hF,pulledPlanarForm_fderiv hP hQ hF]
  have hsym := (hF.contDiffAt (x := x)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact (by decide : (2 : WithTop ℕ∞) ≤ ∞)) (1,0) (0,1)
  rw [hsym]
  rw [complexCovector_apply (fderiv ℝ P (F x)) ((fderiv ℝ F x) (1,0)),
    complexCovector_apply (fderiv ℝ P (F x)) ((fderiv ℝ F x) (0,1)),
    complexCovector_apply (fderiv ℝ Q (F x)) ((fderiv ℝ F x) (1,0)),
    complexCovector_apply (fderiv ℝ Q (F x)) ((fderiv ℝ F x) (0,1))]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RegularCurveNormalStrip ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def curveNormalStrip (γ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  γ p.1 + p.2 • (Complex.I * deriv γ p.1)
lemma curveNormalStrip_contDiff {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (curveNormalStrip γ) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  exact (hγ.comp contDiff_fst).add
    (contDiff_snd.smul (contDiff_const.mul (hd.comp contDiff_fst)))
lemma curveNormalStrip_fderiv {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (t : ℝ) (v : ℝ × ℝ) :
    (fderiv ℝ (curveNormalStrip γ) (t,0)) v =
      v.1 • deriv γ t + v.2 • (Complex.I * deriv γ t) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t,0) :=
    hasFDerivAt_fst
  have hγd : HasFDerivAt γ
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv γ t)) t :=
    (hγ.differentiable (by simp) t).hasDerivAt
  have h1 := hγd.comp (t,(0 : ℝ)) hfst
  have hN : DifferentiableAt ℝ (fun p : ℝ × ℝ => Complex.I * deriv γ p.1) (t,0) :=
    (contDiff_const.mul (hd.comp contDiff_fst)).differentiable (by simp) (t,0)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,0))).smul hN.hasFDerivAt
  have h := h1.add h2
  change HasFDerivAt (curveNormalStrip γ) _ (t,0) at h
  rw [h.fderiv]
  simp
lemma curveNormalStrip_jacobian {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    ((fderiv ℝ (curveNormalStrip γ) (t,0)) (1,0)).re *
        ((fderiv ℝ (curveNormalStrip γ) (t,0)) (0,1)).im -
      ((fderiv ℝ (curveNormalStrip γ) (t,0)) (1,0)).im *
        ((fderiv ℝ (curveNormalStrip γ) (t,0)) (0,1)).re = ‖deriv γ t‖ ^ 2 := by
  simp only [curveNormalStrip_fderiv hγ,one_smul,zero_smul,add_zero,zero_add,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_sub]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexTangentFrame ===
section
open Function
noncomputable section
namespace CircleDomainRigidity
public def complexTangentFrame (k : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight k +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * k)
lemma complexTangentFrame_apply (k : ℂ) (v : ℝ × ℝ) :
    complexTangentFrame k v = v.1 • k + v.2 • (Complex.I * k) := rfl
lemma complexTangentFrame_eq_mul (k : ℂ) (v : ℝ × ℝ) :
    complexTangentFrame k v = Complex.equivRealProdCLM.symm v * k := by
  rw [complexTangentFrame_apply,Complex.equivRealProdCLM_symm_apply]
  simp only [Complex.real_smul]
  ring
lemma complexTangentFrame_bijective {k : ℂ} (hk : k ≠ 0) :
    Bijective (complexTangentFrame k) := by
  constructor
  · intro v w he
    rw [complexTangentFrame_eq_mul,complexTangentFrame_eq_mul] at he
    exact Complex.equivRealProdCLM.symm.injective (mul_right_cancel₀ hk he)
  · intro w
    refine ⟨Complex.equivRealProdCLM (w/k),?_⟩
    rw [complexTangentFrame_eq_mul,ContinuousLinearEquiv.symm_apply_apply,div_mul_cancel₀ _ hk]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RegularCurveNormalChart ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma exists_regular_curve_normal_chart {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (t : ℝ) (ht : deriv γ t ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      (t,0) ∈ e.source ∧ (∀ p, e p = curveNormalStrip γ p) ∧
      ContDiff ℝ ∞ e ∧ ContDiffAt ℝ ∞ e.symm (γ t) := by
  let L : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofBijective (complexTangentFrame (deriv γ t))
      (LinearMap.ker_eq_bot.mpr (complexTangentFrame_bijective ht).1)
      (LinearMap.range_eq_top.mpr (complexTangentFrame_bijective ht).2)
  have hc := curveNormalStrip_contDiff hγ
  have hdf : fderiv ℝ (curveNormalStrip γ) (t,0) = (L : (ℝ × ℝ) →L[ℝ] ℂ) := by
    apply ContinuousLinearMap.ext
    intro v
    exact curveNormalStrip_fderiv hγ t v
  have hd : HasFDerivAt (curveNormalStrip γ) (L : (ℝ × ℝ) →L[ℝ] ℂ) (t,0) := by
    rw [← hdf]
    exact (hc.differentiable (by simp) (t,0)).hasFDerivAt
  let e := hc.contDiffAt.toOpenPartialHomeomorph (curveNormalStrip γ) hd (by simp)
  have he : ∀ p, e p = curveNormalStrip γ p := fun _ => rfl
  have hp : (t,0) ∈ e.source := hc.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  refine ⟨e,hp,he,hc,?_⟩
  have hval : e (t,0) = γ t := by simp [he,curveNormalStrip]
  rw [← hval]
  apply e.contDiffAt_symm (e.map_source hp) (f₀' := L)
  · change HasFDerivAt (curveNormalStrip γ) _ (e.symm (e (t,0)))
    rw [e.left_inv hp]
    exact hd
  · change ContDiffAt ℝ ∞ (curveNormalStrip γ) (e.symm (e (t,0)))
    rw [e.left_inv hp]
    exact hc.contDiffAt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularCurveParameterIsolation ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma RegularJordanParametrization.fract_value
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (s : ℝ) :
    γ (Int.fract s) = γ s := by
  simpa only [Int.fract,mul_one] using hγ.periodic.sub_int_mul_eq (x := s) ⌊s⌋
lemma RegularJordanParametrization.eq_iff_fract
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (s t : ℝ) :
    γ s = γ t ↔ Int.fract s = Int.fract t := by
  constructor
  · intro h
    exact hγ.injective ⟨Int.fract_nonneg s,Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩
      ((hγ.fract_value s).trans (h.trans (hγ.fract_value t).symm))
  · intro h
    rw [← hγ.fract_value s,← hγ.fract_value t,h]
lemma RegularJordanParametrization.eq_of_eq_short
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ)
    {s t : ℝ} (h : γ s = γ t) (hlo : -1 < s-t) (hhi : s-t < 1) : s = t := by
  obtain ⟨n,hn⟩ := Int.fract_eq_fract.mp ((hγ.eq_iff_fract s t).mp h)
  have hnlo : (-1 : ℤ) < n := by exact_mod_cast (hn ▸ hlo)
  have hnhi : n < (1 : ℤ) := by exact_mod_cast (hn ▸ hhi)
  have hn0 : n = 0 := by omega
  rw [hn0,Int.cast_zero] at hn
  exact sub_eq_zero.mp hn
lemma RegularJordanParametrization.centered_representative
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (s t : ℝ) :
    ∃ u ∈ Icc (t-1/2) (t+1/2), γ u = γ s := by
  let u := s - (⌊s-t+1/2⌋ : ℤ)
  have he : u = t + Int.fract (s-t+1/2) - 1/2 := by dsimp only [u,Int.fract]; ring
  refine ⟨u,?_,?_⟩
  · rw [he]
    exact ⟨by linarith [Int.fract_nonneg (s-t+1/2)],by linarith [Int.fract_lt_one (s-t+1/2)]⟩
  · simpa only [u,mul_one] using hγ.periodic.sub_int_mul_eq (x := s) ⌊s-t+1/2⌋
lemma RegularJordanParametrization.local_parameter_isolation
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ s : ℝ, dist (γ s) (γ t) < ε →
      ∃ u ∈ Ioo (t-δ) (t+δ), γ u = γ s := by
  let K := Icc (t-1/2) (t+1/2) \ Ioo (t-δ) (t+δ)
  have hK : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have him : IsClosed (γ '' K) := (hK.image hγ.smooth.continuous).isClosed
  have hnot : γ t ∉ γ '' K := by
    rintro ⟨s,hs,he⟩
    have hst : s = t := hγ.eq_of_eq_short he
      (by linarith [hs.1.1]) (by linarith [hs.1.2])
    exact hs.2 (hst ▸ ⟨by linarith,by linarith⟩)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp him.isOpen_compl (γ t) hnot
  refine ⟨ε,hε,?_⟩
  intro s hs
  obtain ⟨u,hu,he⟩ := hγ.centered_representative s t
  refine ⟨u,?_,he⟩
  by_contra hout
  exact hball hs ⟨u,⟨hu,hout⟩,he⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.RegularJordanBoundaryChart ===
section
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma exists_regular_jordan_boundary_chart
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (t : ℝ) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (U : Set ℂ),
      (t,0) ∈ e.source ∧ (∀ p, e p = curveNormalStrip γ p) ∧
      ContDiff ℝ ∞ e ∧ ContDiffAt ℝ ∞ e.symm (γ t) ∧
      IsOpen U ∧ γ t ∈ U ∧ U ⊆ e.target ∧
      (∀ z ∈ U, z ∈ frontier (jordanInterior H) ↔ (e.symm z).2 = 0) := by
  obtain ⟨e,ht,he,hs,his⟩ := exists_regular_curve_normal_chart hγ.smooth t (hγ.regular t)
  have hopen : IsOpen {s : ℝ | (s,0) ∈ e.source} :=
    e.open_source.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ,hδ,hδs⟩ := Metric.isOpen_iff.mp hopen t ht
  obtain ⟨ε,hε,hiso⟩ := hγ.local_parameter_isolation t hδ
  let U := ball (γ t) ε ∩ e.target
  have hval : e (t,0) = γ t := by simp [he,curveNormalStrip]
  refine ⟨e,U,ht,he,hs,his,isOpen_ball.inter e.open_target,
    ⟨mem_ball_self hε,hval ▸ e.map_source ht⟩,inter_subset_right,?_⟩
  intro z hz
  constructor
  · intro hzf
    obtain ⟨s,_,hes⟩ := hγ.boundary.symm ▸ hzf
    have hdist : dist (γ s) (γ t) < ε := hes.symm ▸ hz.1
    obtain ⟨u,hu,hue⟩ := hiso s hdist
    have huS : (u,0) ∈ e.source := hδs (by
      rw [mem_ball,Real.dist_eq]
      exact abs_sub_lt_iff.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩)
    have hue' : e (u,0) = z := by simpa [he,curveNormalStrip] using hue.trans hes
    have hinv := e.left_inv huS
    rw [hue'] at hinv
    exact congrArg Prod.snd hinv
  · intro hz0
    have hinv := e.right_inv hz.2
    have hpair : e.symm z = ((e.symm z).1,0) := Prod.ext rfl hz0
    rw [hpair,he] at hinv
    have hzγ : γ (e.symm z).1 = z := by
      simpa only [curveNormalStrip,zero_smul,add_zero] using hinv
    rw [← hzγ]
    exact hγ.mem_frontier _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanLocalSides ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma connected_disjoint_jordan_boundary {S : Set ℂ} (hS : IsPreconnected S)
    (H : ℂ ≃ₜ ℂ) (hd : Disjoint S (frontier (jordanInterior H))) :
    S ⊆ jordanInterior H ∨ S ⊆ (closure (jordanInterior H))ᶜ := by
  apply hS.subset_or_subset (jordanInterior_isOpen H) isClosed_closure.isOpen_compl
  · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
  · intro z hz
    by_cases hzin : z ∈ jordanInterior H
    · exact Or.inl hzin
    · right
      intro hzc
      apply Set.disjoint_left.mp hd hz
      rw [frontier, (jordanInterior_isOpen H).interior_eq]
      exact ⟨hzc, hzin⟩
lemma jordan_local_sides (H : ℂ ≃ₜ ℂ) {N S T : Set ℂ} {x : ℂ}
    (hN : IsOpen N) (hxN : x ∈ N) (hx : x ∈ frontier (jordanInterior H))
    (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSf : Disjoint S (frontier (jordanInterior H)))
    (hTf : Disjoint T (frontier (jordanInterior H)))
    (hcover : N ⊆ closure (S ∪ T)) :
    (S ⊆ jordanInterior H ∧ T ⊆ (closure (jordanInterior H))ᶜ) ∨
      (T ⊆ jordanInterior H ∧ S ⊆ (closure (jordanInterior H))ᶜ) := by
  have hxin : x ∉ jordanInterior H := by
    intro hi
    exact hx.2 ((jordanInterior_isOpen H).interior_eq.symm ▸ hi)
  rcases connected_disjoint_jordan_boundary hS H hSf with hSi | hSo <;>
    rcases connected_disjoint_jordan_boundary hT H hTf with hTi | hTo
  · have hc : N ⊆ closure (jordanInterior H) :=
      hcover.trans (closure_mono (union_subset hSi hTi))
    have hi : x ∈ interior (closure (jordanInterior H)) :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hN.mem_nhds hxN) hc)
    rw [interior_closure_jordanInterior] at hi
    exact (hxin hi).elim
  · exact Or.inl ⟨hSi, hTo⟩
  · exact Or.inr ⟨hTi, hSo⟩
  · have hc : N ⊆ (jordanInterior H)ᶜ := by
      have hh := hcover.trans (closure_mono (union_subset hSo hTo))
      simpa only [closure_compl, interior_closure_jordanInterior] using hh
    obtain ⟨y, hyN, hyJ⟩ := mem_closure_iff.1 hx.1 N hN hxN
    exact (hc hyN hyJ).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalChartJordanSides ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma normal_chart_jordan_sides (H : ℂ ≃ₜ ℂ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (U : Set ℂ)
    (hstraight : ∀ z ∈ U, z ∈ frontier (jordanInterior H) ↔ (e.symm z).2 = 0)
    (t r : ℝ) (hr : 0 < r)
    (hbox : Ioo (t-r) (t+r) ×ˢ Ioo (-r) r ⊆ e.source)
    (hBU : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) ⊆ U)
    (ht : e (t,0) ∈ frontier (jordanInterior H)) :
    (e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H ∧
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ) ∨
    (e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H ∧
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ) := by
  let B := Ioo (t-r) (t+r) ×ˢ Ioo (-r) r
  let P := Ioo (t-r) (t+r) ×ˢ Ioo 0 r
  let M := Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0
  have hPB : P ⊆ B := fun q hq => ⟨hq.1,⟨by linarith [hq.2.1],hq.2.2⟩⟩
  have hMB : M ⊆ B := fun q hq => ⟨hq.1,⟨hq.2.1,by linarith [hq.2.2]⟩⟩
  have hN : IsOpen (e '' B) :=
    e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hbox
  have hP : IsPreconnected (e '' P) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image e
      (e.continuousOn.mono (hPB.trans hbox))
  have hM : IsPreconnected (e '' M) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image e
      (e.continuousOn.mono (hMB.trans hbox))
  have hPf : Disjoint (e '' P) (frontier (jordanInterior H)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ hf
    have he := (hstraight (e q) (hBU ⟨q,hPB hq,rfl⟩)).mp hf
    rw [e.left_inv (hbox (hPB hq))] at he
    linarith [hq.2.1]
  have hMf : Disjoint (e '' M) (frontier (jordanInterior H)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ hf
    have he := (hstraight (e q) (hBU ⟨q,hMB hq,rfl⟩)).mp hf
    rw [e.left_inv (hbox (hMB hq))] at he
    linarith [hq.2.2]
  have hcover : e '' B ⊆ closure ((e '' P) ∪ (e '' M)) := by
    rintro _ ⟨q,hq,rfl⟩
    have hc := e.continuousOn.continuousAt (e.open_source.mem_nhds (hbox hq))
    rcases le_total 0 q.2 with hpos | hneg
    · apply closure_mono subset_union_left
      apply mem_closure_image hc
      change q ∈ closure (Ioo (t-r) (t+r) ×ˢ Ioo 0 r)
      rw [closure_prod_eq,closure_Ioo (by linarith : t-r ≠ t+r),
        closure_Ioo (by linarith : (0 : ℝ) ≠ r)]
      exact ⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hpos,hq.2.2.le⟩⟩
    · apply closure_mono subset_union_right
      apply mem_closure_image hc
      change q ∈ closure (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0)
      rw [closure_prod_eq,closure_Ioo (by linarith : t-r ≠ t+r),
        closure_Ioo (by linarith : -r ≠ (0 : ℝ))]
      exact ⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hq.2.1.le,hneg⟩⟩
  apply jordan_local_sides H hN _ ht hP hM hPf hMf hcover
  exact ⟨(t,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,hr⟩⟩,rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexCoareaJacobian ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
lemma complex_real_det_columns (B : ℂ →L[ℝ] ℂ) :
    B.det = (B 1).re * (B Complex.I).im - (B Complex.I).re * (B 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
lemma coarea_covector_jacobian (A : ℂ →L[ℝ] ℝ) (B : ℂ →L[ℝ] ℂ)
    (h1 : A (B 1) = 1) (hI : A (B Complex.I) = 0) :
    ‖A‖ * |B.det| = ‖B Complex.I‖ := by
  rw [complexCovector_apply] at h1 hI
  let Δ := (B 1).re * (B Complex.I).im - (B Complex.I).re * (B 1).im
  have ha : A 1 * Δ = (B Complex.I).im := by
    dsimp only [Δ]
    linear_combination (B Complex.I).im * h1 - (B 1).im * hI
  have hb : A Complex.I * Δ = -(B Complex.I).re := by
    dsimp only [Δ]
    linear_combination -(B Complex.I).re * h1 + (B 1).re * hI
  have hs : (‖A‖ * |B.det|) ^ 2 = ‖B Complex.I‖ ^ 2 := by
    rw [mul_pow, sq_abs, complexCovector_norm_sq, complex_real_det_columns,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [← pow_two]
    change ((A 1)^2 + (A Complex.I)^2) * Δ^2 = (B Complex.I).re^2 + (B Complex.I).im^2
    calc
      _ = (A 1 * Δ)^2 + (A Complex.I * Δ)^2 := by ring
      _ = (B Complex.I).re^2 + (B Complex.I).im^2 := by rw [ha, hb]; ring
  exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _)).mp hs
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarMapChangeVariables ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def planarMapJacobian (A : (ℝ × ℝ) →L[ℝ] ℂ) : ℝ :=
  (A (1,0)).re * (A (0,1)).im - (A (1,0)).im * (A (0,1)).re
lemma planarMapJacobian_det (A : (ℝ × ℝ) →L[ℝ] ℂ) :
    (A.comp (Complex.equivRealProdCLM : ℂ →L[ℝ] (ℝ × ℝ))).det =
      planarMapJacobian A := by
  rw [complex_real_det_columns]
  change (A (1,0)).re * (A (0,1)).im - (A (0,1)).re * (A (1,0)).im = _
  unfold planarMapJacobian
  ring
lemma integral_image_planarMap {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {F : (ℝ × ℝ) → ℂ} {A : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℂ)}
    (hF : ∀ p ∈ S, HasFDerivAt F (A p) p) (hi : InjOn F S) (q : ℂ → ℝ) :
    (∫ z in F '' S, q z) =
      ∫ p in S, |planarMapJacobian (A p)| * q (F p) := by
  let e := Complex.equivRealProdCLM
  let T : Set ℂ := e ⁻¹' S
  let G : ℂ → ℂ := F ∘ e
  have hT : MeasurableSet T := hS.preimage e.continuous.measurable
  have hG : ∀ z ∈ T, HasFDerivWithinAt G ((A (e z)).comp (e : ℂ →L[ℝ] (ℝ × ℝ))) T z := by
    intro z hz
    exact ((hF (e z) hz).comp z e.hasFDerivAt).hasFDerivWithinAt
  have hiG : InjOn G T := by
    intro x hx y hy h
    exact e.injective (hi hx hy h)
  have himage : G '' T = F '' S := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e x,hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨e.symm p,by simpa [T] using hp,by simp [G]⟩
  have hc := integral_image_eq_integral_abs_det_fderiv_smul volume hT hG hiG q
  rw [himage] at hc
  dsimp only [e] at hc
  simp only [planarMapJacobian_det,smul_eq_mul] at hc
  have he := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p => |planarMapJacobian (A p)| * q (F p)) S
  exact hc.trans he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RegularJordanNormalBox ===
section
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma continuous_planarMapJacobian {F : (ℝ × ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) :
    Continuous (fun p => planarMapJacobian (fderiv ℝ F p)) := by
  have hd := hF.continuous_fderiv (by simp)
  have h1 := hd.clm_apply (continuous_const (y := (1,0)))
  have h2 := hd.clm_apply (continuous_const (y := (0,1)))
  exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_im.comp h2)).sub
    ((Complex.continuous_im.comp h1).mul (Complex.continuous_re.comp h2))
lemma exists_regular_jordan_normal_box
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (t : ℝ) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (r : ℝ), 0 < r ∧ r < 1/4 ∧
      (∀ p, e p = curveNormalStrip γ p) ∧ ContDiff ℝ ∞ e ∧
      Icc (t-r,-r) (t+r,r) ⊆ e.source ∧
      (∀ p ∈ Icc (t-r,-r) (t+r,r),
        e p ∈ frontier (jordanInterior H) ↔ p.2 = 0) ∧
      (∀ p ∈ Icc (t-r,-r) (t+r,r), 0 < planarMapJacobian (fderiv ℝ e p)) := by
  obtain ⟨e,U,ht,he,hs,_,hU,htU,_,hstraight⟩ :=
    exists_regular_jordan_boundary_chart hγ t
  have hval : e (t,0) = γ t := by simp [he,curveNormalStrip]
  have hj : 0 < planarMapJacobian (fderiv ℝ e (t,0)) := by
    have hfe : (e : (ℝ × ℝ) → ℂ) = curveNormalStrip γ := funext he
    rw [hfe]
    change 0 < _
    rw [show planarMapJacobian (fderiv ℝ (curveNormalStrip γ) (t,0)) =
      ‖deriv γ t‖^2 from curveNormalStrip_jacobian hγ.smooth t]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hγ.regular t))
  let V := (e.source ∩ e ⁻¹' U) ∩ {p | 0 < planarMapJacobian (fderiv ℝ e p)}
  have hV : IsOpen V := (e.open_source.inter (hU.preimage hs.continuous)).inter
    (isOpen_lt continuous_const (continuous_planarMapJacobian hs))
  have htV : (t,0) ∈ V := ⟨⟨ht,by simpa [hval] using htU⟩,hj⟩
  obtain ⟨δ,hδ,hδV⟩ := Metric.isOpen_iff.mp hV (t,0) htV
  let r : ℝ := min (δ/2) (1/8)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hsub : Icc (t-r,-r) (t+r,r) ⊆ V := by
    intro p hp
    apply hδV
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
    have h1 : |p.1-t| ≤ r := abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.2.1]⟩
    have h2 : |p.2| ≤ r := abs_le.mpr ⟨hp.1.2,hp.2.2⟩
    exact ⟨h1.trans_lt hrδ,h2.trans_lt hrδ⟩
  refine ⟨e,r,hr,(min_le_right _ _).trans_lt (by norm_num),he,hs,
    fun p hp => (hsub hp).1.1,?_,fun p hp => (hsub hp).2⟩
  intro p hp
  have h := hstraight (e p) (hsub hp).1.2
  rwa [e.left_inv (hsub hp).1.1] at h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalBoxImage ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma normal_box_boundary_not_image
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    {p : ℝ × ℝ} (hp : p ∈ Icc (t-r,-r) (t+r,r))
    (hedge : p.1 = t-r ∨ p.1 = t+r ∨ p.2 = -r ∨ p.2 = r) :
    e p ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) := by
  rintro ⟨q,hq,heq⟩
  have hqK : q ∈ Icc (t-r,-r) (t+r,r) :=
    ⟨⟨hq.1.1.le,hq.2.1.le⟩,⟨hq.1.2.le,hq.2.2.le⟩⟩
  have heqp : q = p := e.injOn (hK hqK) (hK hp) heq
  subst q
  rcases hedge with h | h | h | h
  · exact (ne_of_gt hq.1.1) h
  · exact (ne_of_lt hq.1.2) h
  · exact (ne_of_gt hq.2.1) h
  · exact (ne_of_lt hq.2.2) h
lemma normal_box_jordan_sides (H : ℂ ≃ₜ ℂ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0) :
    (e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H ∧
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ) ∨
    (e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H ∧
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ) := by
  have hB : Ioo (t-r) (t+r) ×ˢ Ioo (-r) r ⊆ Icc (t-r,-r) (t+r,r) := by
    rintro p ⟨hp,hq⟩
    exact ⟨⟨hp.1.le,hq.1.le⟩,⟨hp.2.le,hq.2.le⟩⟩
  apply normal_chart_jordan_sides H e (e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r))
    ?_ t r hr (hB.trans hK) (subset_refl _) ?_
  · rintro z ⟨p,hp,rfl⟩
    rw [e.left_inv (hK (hB hp))]
    exact hf p (hB hp)
  · exact (hf (t,0) ⟨⟨by linarith,by linarith⟩,⟨by linarith,hr.le⟩⟩).mpr rfl
lemma normal_box_upper_inter (H : ℂ ≃ₜ ℂ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (hp : e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H)
    (hn : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ) :
    jordanInterior H ∩ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) =
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) := by
  ext z
  constructor
  · rintro ⟨hz,⟨p,hpB,rfl⟩⟩
    have hpos : 0 < p.2 := by
      by_contra h
      rcases lt_or_eq_of_le (not_lt.mp h) with hneg | hzero
      · exact hn ⟨p,⟨hpB.1,⟨hpB.2.1,hneg⟩⟩,rfl⟩ (subset_closure hz)
      · have hfront := (hf p ⟨⟨hpB.1.1.le,hpB.2.1.le⟩,
            ⟨hpB.1.2.le,hpB.2.2.le⟩⟩).mpr hzero
        exact hfront.2 ((jordanInterior_isOpen H).interior_eq.symm ▸ hz)
    exact ⟨p,⟨hpB.1,⟨hpos,hpB.2.2⟩⟩,rfl⟩
  · rintro ⟨p,hpP,rfl⟩
    exact ⟨hp ⟨p,hpP,rfl⟩,p,⟨hpP.1,⟨by linarith [hpP.2.1,hpP.2.2],hpP.2.2⟩⟩,rfl⟩
lemma normal_box_lower_inter (H : ℂ ≃ₜ ℂ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (hp : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H)
    (hn : e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ) :
    jordanInterior H ∩ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) =
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) := by
  ext z
  constructor
  · rintro ⟨hz,⟨p,hpB,rfl⟩⟩
    have hpos : p.2 < 0 := by
      by_contra h
      rcases lt_or_eq_of_le (not_lt.mp h) with hneg | hzero
      · exact hn ⟨p,⟨hpB.1,⟨hneg,hpB.2.2⟩⟩,rfl⟩ (subset_closure hz)
      · have hfront := (hf p ⟨⟨hpB.1.1.le,hpB.2.1.le⟩,
            ⟨hpB.1.2.le,hpB.2.2.le⟩⟩).mpr hzero.symm
        exact hfront.2 ((jordanInterior_isOpen H).interior_eq.symm ▸ hz)
    exact ⟨p,⟨hpB.1,⟨hpB.2.1,hpos⟩⟩,rfl⟩
  · rintro ⟨p,hpP,rfl⟩
    exact ⟨hp ⟨p,hpP,rfl⟩,p,⟨hpP.1,⟨hpP.2.1,by linarith [hpP.2.1,hpP.2.2]⟩⟩,rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarRectangleGreen ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma integral_pulledPlanarForm_curl_rectangle
    {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hF : ContDiff ℝ ∞ F)
    (a b : ℝ × ℝ) (hab : a ≤ b) :
    (∫ x in Icc a b,
      ((((fderiv ℝ F x) (1,0)).re * ((fderiv ℝ F x) (0,1)).im -
        ((fderiv ℝ F x) (1,0)).im * ((fderiv ℝ F x) (0,1)).re) *
        ((fderiv ℝ Q (F x)) 1 - (fderiv ℝ P (F x)) Complex.I))) =
      ((∫ s in a.1..b.1, pulledPlanarForm P Q F (1,0) (s,a.2)) +
        ∫ t in a.2..b.2, pulledPlanarForm P Q F (0,1) (b.1,t)) -
      (∫ s in a.1..b.1, pulledPlanarForm P Q F (1,0) (s,b.2)) -
        ∫ t in a.2..b.2, pulledPlanarForm P Q F (0,1) (a.1,t) := by
  let A := pulledPlanarForm P Q F (1,0)
  let B := pulledPlanarForm P Q F (0,1)
  have hA : ContDiff ℝ ∞ A := pulledPlanarForm_contDiff hP hQ hF _
  have hB : ContDiff ℝ ∞ B := pulledPlanarForm_contDiff hP hQ hF _
  have hder : Continuous (fun x => (fderiv ℝ B x) (1,0) + (fderiv ℝ (-A) x) (0,1)) :=
    ((hB.continuous_fderiv (by simp)).clm_apply continuous_const).add
      (((hA.neg).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hi : IntegrableOn (fun x => (fderiv ℝ B x) (1,0) +
      (fderiv ℝ (-A) x) (0,1)) (Icc a b) volume :=
    hder.continuousOn.integrableOn_compact isCompact_Icc
  have he := integral_divergence_prod_Icc_of_hasFDerivAt_of_le B (-A)
    (fderiv ℝ B) (fderiv ℝ (-A)) a b hab hB.continuous.continuousOn
    hA.neg.continuous.continuousOn
    (fun x _ => (hB.differentiable (by simp) x).hasFDerivAt)
    (fun x _ => (hA.neg.differentiable (by simp) x).hasFDerivAt) hi
  have hcurl (x : ℝ × ℝ) :
      (fderiv ℝ B x) (1,0) + (fderiv ℝ (-A) x) (0,1) =
      ((((fderiv ℝ F x) (1,0)).re * ((fderiv ℝ F x) (0,1)).im -
        ((fderiv ℝ F x) (1,0)).im * ((fderiv ℝ F x) (0,1)).re) *
        ((fderiv ℝ Q (F x)) 1 - (fderiv ℝ P (F x)) Complex.I)) := by
    rw [fderiv_neg]
    change (fderiv ℝ B x) (1,0) - (fderiv ℝ A x) (0,1) = _
    exact pulledPlanarForm_curl hP hQ hF x
  simp_rw [hcurl] at he
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at he
  change _ = _ at he
  rw [he]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalStripRectangleGreen ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma normal_strip_base_form {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (P Q : ℂ → ℝ) (t : ℝ) :
    pulledPlanarForm P Q (curveNormalStrip γ) (1,0) (t,0) =
      P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im := by
  simp only [pulledPlanarForm,curveNormalStrip_fderiv hγ,
    one_smul,zero_smul,add_zero,curveNormalStrip]
lemma pulledPlanarForm_eq_zero {P Q : ℂ → ℝ} {F : (ℝ × ℝ) → ℂ}
    {p v : ℝ × ℝ} (hP : P (F p) = 0) (hQ : Q (F p) = 0) :
    pulledPlanarForm P Q F v p = 0 := by
  simp only [pulledPlanarForm,hP,hQ,zero_mul,zero_add]
lemma normal_strip_upper_green {P Q : ℂ → ℝ} {γ : ℝ → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hγ : ContDiff ℝ ∞ γ)
    (a b R : ℝ) (hab : a ≤ b) (hR : 0 ≤ R)
    (hl : ∀ y ∈ uIcc 0 R, P (curveNormalStrip γ (a,y)) = 0 ∧
      Q (curveNormalStrip γ (a,y)) = 0)
    (hr : ∀ y ∈ uIcc 0 R, P (curveNormalStrip γ (b,y)) = 0 ∧
      Q (curveNormalStrip γ (b,y)) = 0)
    (ht : ∀ x ∈ uIcc a b, P (curveNormalStrip γ (x,R)) = 0 ∧
      Q (curveNormalStrip γ (x,R)) = 0) :
    (∫ p in Icc (a,0) (b,R), planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) *
      ((fderiv ℝ Q (curveNormalStrip γ p)) 1 -
        (fderiv ℝ P (curveNormalStrip γ p)) Complex.I)) =
      ∫ t in a..b, P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im := by
  have hh := integral_pulledPlanarForm_curl_rectangle hP hQ
    (curveNormalStrip_contDiff hγ) (a,0) (b,R) ⟨hab,hR⟩
  have hzright : (∫ y in 0..R,
      pulledPlanarForm P Q (curveNormalStrip γ) (0,1) (b,y)) = 0 := by
    calc
      _ = ∫ _y in (0 : ℝ)..R, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact pulledPlanarForm_eq_zero (hr y hy).1 (hr y hy).2
      _ = 0 := by simp
  have hzleft : (∫ y in 0..R,
      pulledPlanarForm P Q (curveNormalStrip γ) (0,1) (a,y)) = 0 := by
    calc
      _ = ∫ _y in (0 : ℝ)..R, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact pulledPlanarForm_eq_zero (hl y hy).1 (hl y hy).2
      _ = 0 := by simp
  have hztop : (∫ x in a..b,
      pulledPlanarForm P Q (curveNormalStrip γ) (1,0) (x,R)) = 0 := by
    calc
      _ = ∫ _x in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact pulledPlanarForm_eq_zero (ht x hx).1 (ht x hx).2
      _ = 0 := by simp
  change (∫ p in Icc (a,0) (b,R), planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) *
    ((fderiv ℝ Q (curveNormalStrip γ p)) 1 -
      (fderiv ℝ P (curveNormalStrip γ p)) Complex.I)) = _ at hh
  rw [hzright,hzleft,hztop,add_zero,sub_zero,sub_zero] at hh
  rw [hh]
  apply intervalIntegral.integral_congr
  intro t _
  exact normal_strip_base_form hγ P Q t
lemma normal_strip_lower_green {P Q : ℂ → ℝ} {γ : ℝ → ℂ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hγ : ContDiff ℝ ∞ γ)
    (a b R : ℝ) (hab : a ≤ b) (hR : 0 ≤ R)
    (hl : ∀ y ∈ uIcc (-R) 0, P (curveNormalStrip γ (a,y)) = 0 ∧
      Q (curveNormalStrip γ (a,y)) = 0)
    (hr : ∀ y ∈ uIcc (-R) 0, P (curveNormalStrip γ (b,y)) = 0 ∧
      Q (curveNormalStrip γ (b,y)) = 0)
    (hb : ∀ x ∈ uIcc a b, P (curveNormalStrip γ (x,-R)) = 0 ∧
      Q (curveNormalStrip γ (x,-R)) = 0) :
    (∫ p in Icc (a,-R) (b,0), planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) *
      ((fderiv ℝ Q (curveNormalStrip γ p)) 1 -
        (fderiv ℝ P (curveNormalStrip γ p)) Complex.I)) =
      -(∫ t in a..b, P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im) := by
  have hh := integral_pulledPlanarForm_curl_rectangle hP hQ
    (curveNormalStrip_contDiff hγ) (a,-R) (b,0) ⟨hab,neg_nonpos.mpr hR⟩
  have hzright : (∫ y in (-R)..0,
      pulledPlanarForm P Q (curveNormalStrip γ) (0,1) (b,y)) = 0 := by
    calc
      _ = ∫ _y in (-R)..(0 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact pulledPlanarForm_eq_zero (hr y hy).1 (hr y hy).2
      _ = 0 := by simp
  have hzleft : (∫ y in (-R)..0,
      pulledPlanarForm P Q (curveNormalStrip γ) (0,1) (a,y)) = 0 := by
    calc
      _ = ∫ _y in (-R)..(0 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact pulledPlanarForm_eq_zero (hl y hy).1 (hl y hy).2
      _ = 0 := by simp
  have hzbottom : (∫ x in a..b,
      pulledPlanarForm P Q (curveNormalStrip γ) (1,0) (x,-R)) = 0 := by
    calc
      _ = ∫ _x in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact pulledPlanarForm_eq_zero (hb x hx).1 (hb x hx).2
      _ = 0 := by simp
  change (∫ p in Icc (a,-R) (b,0), planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) *
    ((fderiv ℝ Q (curveNormalStrip γ p)) 1 -
      (fderiv ℝ P (curveNormalStrip γ p)) Complex.I)) = _ at hh
  rw [hzright,hzleft,hzbottom,add_zero,zero_sub,sub_zero] at hh
  rw [hh]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact normal_strip_base_form hγ P Q t
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalStripImageGreen ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma integral_normal_strip_image_rectangle {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) (a b c d : ℝ)
    (hi : InjOn (curveNormalStrip γ) (Icc (a,c) (b,d)))
    (hj : ∀ p ∈ Icc (a,c) (b,d),
      0 ≤ planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p)) (q : ℂ → ℝ) :
    (∫ z in (curveNormalStrip γ) '' (Ioo a b ×ˢ Ioo c d), q z) =
      ∫ p in Icc (a,c) (b,d),
        planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) * q (curveNormalStrip γ p) := by
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc (a,c) (b,d) := by
    rintro p ⟨hp,hq⟩
    exact ⟨⟨hp.1.le,hq.1.le⟩,⟨hp.2.le,hq.2.le⟩⟩
  rw [integral_image_planarMap (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun p _ => ((curveNormalStrip_contDiff hγ).differentiable (by simp) p).hasFDerivAt)
    (hi.mono hsub)]
  calc
    _ = ∫ p in Ioo a b ×ˢ Ioo c d,
        planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) * q (curveNormalStrip γ p) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p hp
      dsimp only
      rw [abs_of_nonneg (hj p (hsub hp))]
    _ = _ := by
      rw [← Icc_prod_Icc,Measure.volume_eq_prod]
      exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalizedJordanIntegral ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma periodic_deriv_of_periodic {γ : ℝ → ℂ} {T : ℝ} (hγ : Periodic γ T) :
    Periodic (deriv γ) T := by
  intro t
  rw [← deriv_comp_add_const]
  have h : (fun s => γ (s+T)) = γ := funext hγ
  rw [h]
lemma planarFormIntegrand_continuous {γ : ℝ → ℂ} {P Q : ℂ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hP : Continuous P) (hQ : Continuous Q) :
    Continuous (fun t => P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im) := by
  have hd := (contDiff_infty_iff_deriv.mp hγ).2.continuous
  exact ((hP.comp hγ.continuous).mul (Complex.continuous_re.comp hd)).add
    ((hQ.comp hγ.continuous).mul (Complex.continuous_im.comp hd))
lemma planarFormIntegral_eq_shifted {γ : ℝ → ℂ} (hγ : Periodic γ 1)
    (P Q : ℂ → ℝ) (t : ℝ) :
    planarFormIntegral P Q γ =
      ∫ s in (t-1/2)..(t+1/2),
        P (γ s) * (deriv γ s).re + Q (γ s) * (deriv γ s).im := by
  have hd := periodic_deriv_of_periodic hγ
  have hp : Periodic (fun s => P (γ s) * (deriv γ s).re +
      Q (γ s) * (deriv γ s).im) 1 := by
    intro s
    dsimp only
    rw [hγ s,hd s]
  have h := hp.intervalIntegral_add_eq 0 (t-1/2)
  simpa only [planarFormIntegral,zero_add,show t-1/2+1 = t+1/2 by ring] using h
lemma normal_box_parameter_mem {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : r < 1/4)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    {s : ℝ} (hs : s ∈ Icc (t-1/2) (t+1/2))
    (hmem : γ s ∈ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r)) :
    s ∈ Ioo (t-r) (t+r) := by
  obtain ⟨p,hp,hep⟩ := hmem
  have hpK : p ∈ Icc (t-r,-r) (t+r,r) :=
    ⟨⟨hp.1.1.le,hp.2.1.le⟩,⟨hp.1.2.le,hp.2.2.le⟩⟩
  have hp0 : p.2 = 0 := (hf p hpK).mp (hep.symm ▸ hγ.mem_frontier s)
  have hps : γ p.1 = γ s := by simpa only [he,curveNormalStrip,hp0,zero_smul,add_zero] using hep
  have hst : p.1 = s := hγ.eq_of_eq_short hps
    (by linarith [hp.1.1,hs.2]) (by linarith [hp.1.2,hs.1])
  exact hst ▸ hp.1
lemma planarFormIntegral_localized {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r) (hrsmall : r < 1/4)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    {P Q : ℂ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (hzero : ∀ z ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r), P z = 0 ∧ Q z = 0) :
    planarFormIntegral P Q γ =
      ∫ s in (t-r)..(t+r), P (γ s) * (deriv γ s).re + Q (γ s) * (deriv γ s).im := by
  let f := fun s => P (γ s) * (deriv γ s).re + Q (γ s) * (deriv γ s).im
  have hc : Continuous f := planarFormIntegrand_continuous hγ.smooth hP hQ
  have hz (s : ℝ) (hs : s ∈ Icc (t-1/2) (t+1/2))
      (hout : s ∉ Ioo (t-r) (t+r)) : f s = 0 := by
    have hn : γ s ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) :=
      fun h => hout (normal_box_parameter_mem hγ e t r hrsmall he hf hs h)
    simp only [f,(hzero _ hn).1,(hzero _ hn).2,zero_mul,zero_add]
  have hl : (∫ s in (t-1/2)..(t-r), f s) = 0 := by
    calc
      _ = ∫ _s in (t-1/2)..(t-r), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by linarith : t-1/2 ≤ t-r)] at hs
        exact hz s ⟨hs.1,by linarith [hs.2]⟩ (fun h => (not_lt_of_ge hs.2) h.1)
      _ = 0 := by simp
  have hu : (∫ s in (t+r)..(t+1/2), f s) = 0 := by
    calc
      _ = ∫ _s in (t+r)..(t+1/2), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by linarith : t+r ≤ t+1/2)] at hs
        exact hz s ⟨by linarith [hs.1],hs.2⟩ (fun h => (not_lt_of_ge hs.1) h.2)
      _ = 0 := by simp
  rw [planarFormIntegral_eq_shifted hγ.periodic P Q t]
  change (∫ s in (t-1/2)..(t+1/2), f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (t-1/2) (t-r)) (hc.intervalIntegrable (t-r) (t+1/2)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (t-r) (t+r)) (hc.intervalIntegrable (t+r) (t+1/2)),hl,hu]
  simp only [zero_add,add_zero]
  rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalizedNormalGreen ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma planar_curl_zero_off_support {P Q : ℂ → ℝ} {N : Set ℂ}
    (hP : tsupport P ⊆ N) (hQ : tsupport Q ⊆ N) {z : ℂ} (hz : z ∉ N) :
    (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I = 0 := by
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hQ h)),
    fderiv_of_notMem_tsupport ℝ (fun h => hz (hP h))]
  simp
lemma localized_normal_green_upper {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r) (hrsmall : r < 1/4)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (hj : ∀ p ∈ Icc (t-r,-r) (t+r,r), 0 < planarMapJacobian (fderiv ℝ e p))
    (hp : e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H)
    (hn : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ)
    {P Q : ℂ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hPs : tsupport P ⊆ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r))
    (hQs : tsupport Q ⊆ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r)) :
    planarFormIntegral P Q γ =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have hfe : (e : (ℝ × ℝ) → ℂ) = curveNormalStrip γ := funext he
  have hz : ∀ z ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r), P z = 0 ∧ Q z = 0 := by
    intro z hz
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hz (hPs h)),
      image_eq_zero_of_notMem_tsupport (fun h => hz (hQs h))⟩
  have hedge (p : ℝ × ℝ) (hpK : p ∈ Icc (t-r,-r) (t+r,r))
      (hpe : p.1 = t-r ∨ p.1 = t+r ∨ p.2 = -r ∨ p.2 = r) :
      P (curveNormalStrip γ p) = 0 ∧ Q (curveNormalStrip γ p) = 0 := by
    rw [← he]
    exact hz _ (normal_box_boundary_not_image e t r hK hpK hpe)
  have hl (y : ℝ) (hy : y ∈ uIcc 0 r) :
      P (curveNormalStrip γ (t-r,y)) = 0 ∧ Q (curveNormalStrip γ (t-r,y)) = 0 := by
    rw [uIcc_of_le hr.le] at hy
    exact hedge _ ⟨⟨le_rfl,by linarith [hy.1]⟩,⟨by linarith,hy.2⟩⟩ (Or.inl rfl)
  have hright (y : ℝ) (hy : y ∈ uIcc 0 r) :
      P (curveNormalStrip γ (t+r,y)) = 0 ∧ Q (curveNormalStrip γ (t+r,y)) = 0 := by
    rw [uIcc_of_le hr.le] at hy
    exact hedge _ ⟨⟨by linarith,by linarith [hy.1]⟩,⟨le_rfl,hy.2⟩⟩ (Or.inr (Or.inl rfl))
  have ht (x : ℝ) (hx : x ∈ uIcc (t-r) (t+r)) :
      P (curveNormalStrip γ (x,r)) = 0 ∧ Q (curveNormalStrip γ (x,r)) = 0 := by
    rw [uIcc_of_le (by linarith : t-r ≤ t+r)] at hx
    exact hedge _ ⟨⟨hx.1,by linarith⟩,⟨hx.2,le_rfl⟩⟩ (Or.inr (Or.inr (Or.inr rfl)))
  have hsub : Icc (t-r,0) (t+r,r) ⊆ Icc (t-r,-r) (t+r,r) := by
    intro p hp
    exact ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hi : InjOn (curveNormalStrip γ) (Icc (t-r,0) (t+r,r)) := by
    rw [← hfe]
    exact e.injOn.mono (hsub.trans hK)
  have hj' : ∀ p ∈ Icc (t-r,0) (t+r,r),
      0 ≤ planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) := by
    rw [← hfe]
    exact fun p hp => (hj p (hsub hp)).le
  have him := integral_normal_strip_image_rectangle hγ.smooth (t-r) (t+r) 0 r hi hj'
    (fun z => (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I)
  have harea : (∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) =
      ∫ z in e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r),
        (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    rw [← normal_box_upper_inter H e t r hf hp hn]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (jordanInterior_isOpen H).measurableSet inter_subset_left
    intro z hz'
    exact planar_curl_zero_off_support hPs hQs (fun h => hz'.2 ⟨hz'.1,h⟩)
  rw [planarFormIntegral_localized hγ e t r hr hrsmall he hf hP.continuous hQ.continuous hz]
  rw [harea,hfe,him]
  exact (normal_strip_upper_green hP hQ hγ.smooth (t-r) (t+r) r
    (by linarith) hr.le hl hright ht).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalizedNormalGreenLower ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma localized_normal_green_lower {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r) (hrsmall : r < 1/4)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (hj : ∀ p ∈ Icc (t-r,-r) (t+r,r), 0 < planarMapJacobian (fderiv ℝ e p))
    (hp : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H)
    (hn : e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ)
    {P Q : ℂ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hPs : tsupport P ⊆ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r))
    (hQs : tsupport Q ⊆ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r)) :
    -planarFormIntegral P Q γ =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have hfe : (e : (ℝ × ℝ) → ℂ) = curveNormalStrip γ := funext he
  have hz : ∀ z ∉ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r), P z = 0 ∧ Q z = 0 := by
    intro z hz
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hz (hPs h)),
      image_eq_zero_of_notMem_tsupport (fun h => hz (hQs h))⟩
  have hedge (p : ℝ × ℝ) (hpK : p ∈ Icc (t-r,-r) (t+r,r))
      (hpe : p.1 = t-r ∨ p.1 = t+r ∨ p.2 = -r ∨ p.2 = r) :
      P (curveNormalStrip γ p) = 0 ∧ Q (curveNormalStrip γ p) = 0 := by
    rw [← he]
    exact hz _ (normal_box_boundary_not_image e t r hK hpK hpe)
  have hl (y : ℝ) (hy : y ∈ uIcc (-r) 0) :
      P (curveNormalStrip γ (t-r,y)) = 0 ∧ Q (curveNormalStrip γ (t-r,y)) = 0 := by
    rw [uIcc_of_le (neg_nonpos.mpr hr.le)] at hy
    exact hedge _ ⟨⟨le_rfl,hy.1⟩,⟨by linarith,by linarith [hy.2]⟩⟩ (Or.inl rfl)
  have hright (y : ℝ) (hy : y ∈ uIcc (-r) 0) :
      P (curveNormalStrip γ (t+r,y)) = 0 ∧ Q (curveNormalStrip γ (t+r,y)) = 0 := by
    rw [uIcc_of_le (neg_nonpos.mpr hr.le)] at hy
    exact hedge _ ⟨⟨by linarith,hy.1⟩,⟨le_rfl,by linarith [hy.2]⟩⟩ (Or.inr (Or.inl rfl))
  have ht (x : ℝ) (hx : x ∈ uIcc (t-r) (t+r)) :
      P (curveNormalStrip γ (x,-r)) = 0 ∧ Q (curveNormalStrip γ (x,-r)) = 0 := by
    rw [uIcc_of_le (by linarith : t-r ≤ t+r)] at hx
    exact hedge _ ⟨⟨hx.1,le_rfl⟩,⟨hx.2,by linarith⟩⟩ (Or.inr (Or.inr (Or.inl rfl)))
  have hsub : Icc (t-r,-r) (t+r,0) ⊆ Icc (t-r,-r) (t+r,r) := by
    intro p hp
    exact ⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hi : InjOn (curveNormalStrip γ) (Icc (t-r,-r) (t+r,0)) := by
    rw [← hfe]
    exact e.injOn.mono (hsub.trans hK)
  have hj' : ∀ p ∈ Icc (t-r,-r) (t+r,0),
      0 ≤ planarMapJacobian (fderiv ℝ (curveNormalStrip γ) p) := by
    rw [← hfe]
    exact fun p hp => (hj p (hsub hp)).le
  have him := integral_normal_strip_image_rectangle hγ.smooth (t-r) (t+r) (-r) 0 hi hj'
    (fun z => (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I)
  have harea : (∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) =
      ∫ z in e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0),
        (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    rw [← normal_box_lower_inter H e t r hf hp hn]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (jordanInterior_isOpen H).measurableSet inter_subset_left
    intro z hz'
    exact planar_curl_zero_off_support hPs hQs (fun h => hz'.2 ⟨hz'.1,h⟩)
  rw [planarFormIntegral_localized hγ e t r hr hrsmall he hf hP.continuous hQ.continuous hz]
  rw [harea,hfe,him]
  exact (normal_strip_lower_green hP hQ hγ.smooth (t-r) (t+r) r
    (by linarith) hr.le hl hright ht).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LevelChartJordanSides ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma level_chart_jordan_sides
    (H : ℂ ≃ₜ ℂ) (f : ℂ → ℝ) (t : ℝ)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (he : ∀ w, (e w).1 = f w)
    (hlevel : frontier (jordanInterior H) ⊆ {z | f z = t})
    {x : ℂ} (hx : x ∈ frontier (jordanInterior H)) (hxe : x ∈ e.source)
    {r : ℝ} (hr : 0 < r)
    (hbox : Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r) ⊆ e.target) :
    (e.symm '' (Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)) ⊆ jordanInterior H ∧
      e.symm '' (Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r)) ⊆
        (closure (jordanInterior H))ᶜ) ∨
    (e.symm '' (Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r)) ⊆ jordanInterior H ∧
      e.symm '' (Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)) ⊆
        (closure (jordanInterior H))ᶜ) := by
  let B := Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)
  let P := Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)
  let M := Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r)
  have hPB : P ⊆ B := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩
  have hMB : M ⊆ B := by
    intro q hq
    exact ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
  have hx1 : (e x).1 = t := (he x).trans (hlevel hx)
  have hxB : e x ∈ B := by
    exact ⟨⟨by rw [hx1]; linarith, by rw [hx1]; linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hN : IsOpen (e.symm '' B) :=
    e.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hbox
  have hSP : IsPreconnected (e.symm '' P) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image e.symm
      (e.continuousOn_symm.mono (hPB.trans hbox))
  have hSM : IsPreconnected (e.symm '' M) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image e.symm
      (e.continuousOn_symm.mono (hMB.trans hbox))
  have hPf : Disjoint (e.symm '' P) (frontier (jordanInterior H)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q, hq, rfl⟩ hqf
    have hcoord : q.1 = t := by
      rw [← e.right_inv (hbox (hPB hq)), he]
      exact hlevel hqf
    linarith [hq.1.1]
  have hMf : Disjoint (e.symm '' M) (frontier (jordanInterior H)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q, hq, rfl⟩ hqf
    have hcoord : q.1 = t := by
      rw [← e.right_inv (hbox (hMB hq)), he]
      exact hlevel hqf
    linarith [hq.1.2]
  have hcover : e.symm '' B ⊆ closure ((e.symm '' P) ∪ (e.symm '' M)) := by
    rintro _ ⟨q, hq, rfl⟩
    have hcont := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hbox hq))
    rcases le_total t q.1 with hqpos | hqneg
    · apply closure_mono subset_union_left
      apply mem_closure_image hcont
      change q ∈ closure (Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r))
      rw [closure_prod_eq, closure_Ioo (by linarith : t ≠ t+r),
        closure_Ioo (by linarith : (e x).2-r ≠ (e x).2+r)]
      exact ⟨⟨hqpos, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
    · apply closure_mono subset_union_right
      apply mem_closure_image hcont
      change q ∈ closure (Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r))
      rw [closure_prod_eq, closure_Ioo (by linarith : t-r ≠ t),
        closure_Ioo (by linarith : (e x).2-r ≠ (e x).2+r)]
      exact ⟨⟨hq.1.1.le, hqneg⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
  exact jordan_local_sides H hN ⟨e x, hxB, e.left_inv hxe⟩ hx hSP hSM hPf hMf hcover
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.LevelChartBox ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_openPartialHomeomorph_box
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) {x : ℂ} (hx : x ∈ e.source)
    {U : Set ℂ} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ r > 0, Ioo ((e x).1-r) ((e x).1+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r) ⊆
      e.target ∩ e.symm ⁻¹' U := by
  have hW := e.isOpen_inter_preimage_symm hU
  have hxW : e x ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv hx] using hxU⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW _ hxW
  refine ⟨r, hr, ?_⟩
  intro q hq
  apply hsub
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
lemma regular_jordan_local_side
    (H : ℂ ≃ₜ ℂ) {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ht : IsPlanarRegularValue f t)
    (hlevel : frontier (jordanInterior H) ⊆ {z | f z = t})
    {x : ℂ} (hx : x ∈ frontier (jordanInterior H)) :
    ∃ N : Set ℂ, IsOpen N ∧ x ∈ N ∧
      ((∀ y ∈ N, t < f y → y ∈ jordanInterior H) ∨
        (∀ y ∈ N, f y < t → y ∈ jordanInterior H)) := by
  obtain ⟨e, hxe, he, _, _⟩ := exists_smooth_planar_level_chart hf (ht x (hlevel hx))
  obtain ⟨r, hr, hbox⟩ := exists_openPartialHomeomorph_box e hxe isOpen_univ (mem_univ x)
  have hx1 : (e x).1 = t := (he x).trans (hlevel hx)
  rw [hx1] at hbox
  let B := Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r)
  let N := e.symm '' B
  have hBt : B ⊆ e.target := fun _ hy => (hbox hy).1
  refine ⟨N, e.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hBt,
    ⟨e x, ⟨⟨by rw [hx1]; linarith, by rw [hx1]; linarith⟩,
      ⟨by linarith, by linarith⟩⟩, e.left_inv hxe⟩, ?_⟩
  rcases level_chart_jordan_sides H f t e he hlevel hx hxe hr hBt with hp | hm
  · left
    rintro y ⟨q, hq, rfl⟩ hy
    apply hp.1
    refine ⟨q, ⟨⟨?_, hq.1.2⟩, hq.2⟩, rfl⟩
    have heq := congrArg Prod.fst (e.right_inv (hBt hq))
    rw [he] at heq
    linarith
  · right
    rintro y ⟨q, hq, rfl⟩ hy
    apply hm.1
    refine ⟨q, ⟨⟨hq.1.1, ?_⟩, hq.2⟩, rfl⟩
    have heq := congrArg Prod.fst (e.right_inv (hBt hq))
    rw [he] at heq
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RegularJordanNormalSides ===
section
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def NormalSidePattern (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (t r : ℝ) (positive : Bool) : Prop :=
  ∀ s ∈ Ioo (t-r) (t+r), ∀ ρ ∈ Ioo (0 : ℝ) r,
    if positive then
      curveNormalStrip γ (s,ρ) ∈ jordanInterior H ∧
        curveNormalStrip γ (s,-ρ) ∈ (closure (jordanInterior H))ᶜ
    else
      curveNormalStrip γ (s,-ρ) ∈ jordanInterior H ∧
        curveNormalStrip γ (s,ρ) ∈ (closure (jordanInterior H))ᶜ
lemma exists_local_normal_side_pattern
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) (t : ℝ) :
    ∃ r > 0, NormalSidePattern H γ t r true ∨ NormalSidePattern H γ t r false := by
  obtain ⟨e,U,ht,he,_,_,hU,htU,hUt,hstraight⟩ := exists_regular_jordan_boundary_chart hγ t
  have hval : e (t,0) = γ t := by simp [he,curveNormalStrip]
  have htE : γ t ∈ e.target := hval ▸ e.map_source ht
  obtain ⟨r,hr,hbox⟩ := exists_openPartialHomeomorph_box e.symm htE hU htU
  have heinv : e.symm (γ t) = (t,0) := by rw [← hval,e.left_inv ht]
  rw [heinv] at hbox
  simp only [zero_sub,zero_add,
    OpenPartialHomeomorph.symm_target,OpenPartialHomeomorph.symm_symm] at hbox
  have hB : Ioo (t-r) (t+r) ×ˢ Ioo (-r) r ⊆ e.source := hbox.trans inter_subset_left
  have hBU : e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) r) ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hbox hp).2
  have hside := normal_chart_jordan_sides H e U hstraight t r hr hB hBU
    (hval.symm ▸ hγ.mem_frontier t)
  refine ⟨r,hr,?_⟩
  rcases hside with h | h
  · left
    intro s hs ρ hρ
    exact ⟨he (s,ρ) ▸ h.1 ⟨(s,ρ),⟨hs,hρ⟩,rfl⟩,
      he (s,-ρ) ▸ h.2 ⟨(s,-ρ),⟨hs,by constructor <;> linarith [hρ.1,hρ.2]⟩,rfl⟩⟩
  · right
    intro s hs ρ hρ
    exact ⟨he (s,-ρ) ▸ h.1 ⟨(s,-ρ),⟨hs,by constructor <;> linarith [hρ.1,hρ.2]⟩,rfl⟩,
      he (s,ρ) ▸ h.2 ⟨(s,ρ),⟨hs,hρ⟩,rfl⟩⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RegularJordanNormalOrientation ===
section
open Set Function Metric Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma regular_jordan_global_normal_side
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) :
    ∃ positive : Bool, ∀ t : ℝ, ∃ r > 0, ∀ ρ ∈ Ioo (0 : ℝ) r,
      if positive then
        curveNormalStrip γ (t,ρ) ∈ jordanInterior H ∧
          curveNormalStrip γ (t,-ρ) ∈ (closure (jordanInterior H))ᶜ
      else
        curveNormalStrip γ (t,-ρ) ∈ jordanInterior H ∧
          curveNormalStrip γ (t,ρ) ∈ (closure (jordanInterior H))ᶜ := by
  let S : Bool → Set ℝ := fun b => {x | ∃ t r, 0 < r ∧
    NormalSidePattern H γ t r b ∧ x ∈ Ioo (t-r) (t+r)}
  have ho (b : Bool) : IsOpen (S b) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨t,r,hr,hp,hx⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx)
      (fun y hy => ⟨t,r,hr,hp,hy⟩)
  have hd : Disjoint (S true) (S false) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨t,r,hr,hp,hx⟩ ⟨u,s,hs,hn,hy⟩
    obtain ⟨ρ,hρ0,hρ⟩ := exists_between (lt_min hr hs)
    have hρr : ρ < r := hρ.trans_le (min_le_left _ _)
    have hρs : ρ < s := hρ.trans_le (min_le_right _ _)
    have hi : curveNormalStrip γ (x,ρ) ∈ jordanInterior H := (hp x hx ρ ⟨hρ0,hρr⟩).1
    have he : curveNormalStrip γ (x,ρ) ∈ (closure (jordanInterior H))ᶜ :=
      (hn x hy ρ ⟨hρ0,hρs⟩).2
    exact he (subset_closure hi)
  have hc : (univ : Set ℝ) ⊆ S true ∪ S false := by
    intro t _
    obtain ⟨r,hr,hp | hn⟩ := exists_local_normal_side_pattern hγ t
    · exact Or.inl ⟨t,r,hr,hp,by constructor <;> linarith⟩
    · exact Or.inr ⟨t,r,hr,hn,by constructor <;> linarith⟩
  have hall : (univ : Set ℝ) ⊆ S true ∨ (univ : Set ℝ) ⊆ S false :=
    isPreconnected_univ.subset_or_subset (ho true) (ho false) hd hc
  have hfinish (b : Bool) (hb : (univ : Set ℝ) ⊆ S b) :
      ∀ t : ℝ, ∃ r > 0, ∀ ρ ∈ Ioo (0 : ℝ) r,
        if b then
          curveNormalStrip γ (t,ρ) ∈ jordanInterior H ∧
            curveNormalStrip γ (t,-ρ) ∈ (closure (jordanInterior H))ᶜ
        else
          curveNormalStrip γ (t,-ρ) ∈ jordanInterior H ∧
            curveNormalStrip γ (t,ρ) ∈ (closure (jordanInterior H))ᶜ := by
    intro t
    obtain ⟨u,r,hr,hp,ht⟩ := hb (mem_univ t)
    exact ⟨r,hr,hp t ht⟩
  rcases hall with h | h
  · exact ⟨true,hfinish true h⟩
  · exact ⟨false,hfinish false h⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FixedNormalOrientation ===
section
open Set Function Metric Bornology
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma normal_box_sides_fixed {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (t r : ℝ) (hr : 0 < r)
    (he : ∀ p, e p = curveNormalStrip γ p)
    (hK : Icc (t-r,-r) (t+r,r) ⊆ e.source)
    (hf : ∀ p ∈ Icc (t-r,-r) (t+r,r),
      e p ∈ frontier (jordanInterior H) ↔ p.2 = 0)
    (positive : Bool)
    (hglobal : ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ,
      if positive then
        curveNormalStrip γ (t,ρ) ∈ jordanInterior H ∧
          curveNormalStrip γ (t,-ρ) ∈ (closure (jordanInterior H))ᶜ
      else
        curveNormalStrip γ (t,-ρ) ∈ jordanInterior H ∧
          curveNormalStrip γ (t,ρ) ∈ (closure (jordanInterior H))ᶜ) :
    if positive then
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ jordanInterior H ∧
        e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ (closure (jordanInterior H))ᶜ
    else
      e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) ⊆ jordanInterior H ∧
        e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) ⊆ (closure (jordanInterior H))ᶜ := by
  obtain ⟨δ,hδ,hg⟩ := hglobal
  obtain ⟨ρ,hρ0,hρ⟩ := exists_between (lt_min hr hδ)
  have hρr : ρ < r := hρ.trans_le (min_le_left _ _)
  have hρδ : ρ < δ := hρ.trans_le (min_le_right _ _)
  have hplus : e (t,ρ) ∈ e '' (Ioo (t-r) (t+r) ×ˢ Ioo 0 r) :=
    ⟨(t,ρ),⟨⟨by linarith,by linarith⟩,⟨hρ0,hρr⟩⟩,rfl⟩
  have hminus : e (t,-ρ) ∈ e '' (Ioo (t-r) (t+r) ×ˢ Ioo (-r) 0) :=
    ⟨(t,-ρ),⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
  rcases normal_box_jordan_sides H e t r hr hK hf with hleft | hright
  · cases positive
    · have hx := (hg ρ ⟨hρ0,hρδ⟩).2
      exact False.elim (hx (subset_closure (he (t,ρ) ▸ hleft.1 hplus)))
    · exact hleft
  · cases positive
    · exact hright
    · have hx := (hg ρ ⟨hρ0,hρδ⟩).1
      exact False.elim ((he (t,ρ) ▸ hright.2 hplus) (subset_closure hx))
lemma regular_jordan_local_green_sign {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ t : ℝ, ∃ N : Set ℂ, IsOpen N ∧ γ t ∈ N ∧ IsBounded N ∧
      ∀ P Q : ℂ → ℝ, ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
        tsupport P ⊆ N → tsupport Q ⊆ N →
        ε * planarFormIntegral P Q γ =
          ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  obtain ⟨positive,hglobal⟩ := regular_jordan_global_normal_side hγ
  refine ⟨if positive then 1 else -1,?_,?_⟩
  · cases positive <;> norm_num
  intro t
  obtain ⟨e,r,hr,hrs,he,hs,hK,hf,hj⟩ := exists_regular_jordan_normal_box hγ t
  let B := Ioo (t-r) (t+r) ×ˢ Ioo (-r) r
  have hBK : B ⊆ Icc (t-r,-r) (t+r,r) := by
    rintro p ⟨hp,hq⟩
    exact ⟨⟨hp.1.le,hq.1.le⟩,⟨hp.2.le,hq.2.le⟩⟩
  have hN : IsOpen (e '' B) :=
    e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hBK.trans hK)
  have ht : γ t ∈ e '' B := by
    refine ⟨(t,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,hr⟩⟩,?_⟩
    simp only [he,curveNormalStrip,zero_smul,add_zero]
  have hb : IsBounded (e '' B) :=
    ((isCompact_Icc.image hs.continuous).isBounded).subset (image_mono hBK)
  have hside := normal_box_sides_fixed e t r hr he hK hf positive (hglobal t)
  refine ⟨e '' B,hN,ht,hb,?_⟩
  intro P Q hP hQ hPs hQs
  cases positive
  · simpa using localized_normal_green_lower hγ e t r hr hrs he hK hf hj
      hside.1 hside.2 hP hQ hPs hQs
  · simpa using localized_normal_green_upper hγ e t r hr hrs he hK hf hj
      hside.1 hside.2 hP hQ hPs hQs
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FiniteGreenAssembly ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section
namespace CircleDomainRigidity
lemma planarFormIntegral_finite_sum {ι : Type*} [Fintype ι]
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (A B : ι → ℂ → ℝ)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i)) :
    planarFormIntegral (fun z => ∑ i, A i z) (fun z => ∑ i, B i z) γ =
      ∑ i, planarFormIntegral (A i) (B i) γ := by
  unfold planarFormIntegral
  rw [← intervalIntegral.integral_finsetSum (fun i _ =>
    (planarFormIntegrand_continuous hγ (hA i) (hB i)).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Finset.sum_add_distrib,Finset.sum_mul]
lemma integral_planar_curl_finite_sum {ι : Type*} [Fintype ι]
    (H : ℂ ≃ₜ ℂ) (A B : ι → ℂ → ℝ)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i)) :
    (∫ z in jordanInterior H,
      (fderiv ℝ (fun w => ∑ i, B i w) z) 1 -
        (fderiv ℝ (fun w => ∑ i, A i w) z) Complex.I) =
      ∑ i, ∫ z in jordanInterior H, (fderiv ℝ (B i) z) 1 - (fderiv ℝ (A i) z) Complex.I := by
  have hi (i : ι) : IntegrableOn
      (fun z => (fderiv ℝ (B i) z) 1 - (fderiv ℝ (A i) z) Complex.I) (jordanInterior H) := by
    have hc := ((hB i).continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1 : ℂ)))
    have hd := ((hA i).continuous_fderiv (by simp)).clm_apply (continuous_const (y := Complex.I))
    exact ((hc.sub hd).continuousOn.integrableOn_compact
      (isCompact_closure_jordanInterior H)).mono_set subset_closure
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply setIntegral_congr_fun (jordanInterior_isOpen H).measurableSet
  intro z _
  dsimp only
  rw [fderiv_fun_sum (fun i _ => (hB i).differentiable (by simp) z),
    fderiv_fun_sum (fun i _ => (hA i).differentiable (by simp) z)]
  simp only [_root_.sum_apply,Finset.sum_sub_distrib]
lemma finite_green_assembly {ι : Type*} [Fintype ι]
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ)
    (ρ : ι → ℂ → ℝ) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (hsum : ∀ z ∈ closure (jordanInterior H), ∑ i, ρ i z = 1)
    (ε : ℝ) {P Q : ℂ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hlocal : ∀ i, ε * planarFormIntegral (fun z => ρ i z * P z) (fun z => ρ i z * Q z) γ =
      ∫ z in jordanInterior H,
        (fderiv ℝ (fun w => ρ i w * Q w) z) 1 -
          (fderiv ℝ (fun w => ρ i w * P w) z) Complex.I) :
    ε * planarFormIntegral P Q γ =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  let A := fun i z => ρ i z * P z
  let B := fun i z => ρ i z * Q z
  have hA (i : ι) : ContDiff ℝ ∞ (A i) := (hρ i).mul hP
  have hB (i : ι) : ContDiff ℝ ∞ (B i) := (hρ i).mul hQ
  have hsumF (f : ℂ → ℝ) (z : ℂ) (hz : z ∈ closure (jordanInterior H)) :
      (∑ i, ρ i z * f z) = f z := by rw [← Finset.sum_mul,hsum z hz,one_mul]
  have hb : planarFormIntegral (fun z => ∑ i, A i z) (fun z => ∑ i, B i z) γ =
      planarFormIntegral P Q γ := by
    unfold planarFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hsumF P _ (hγ.mem_frontier t).1,hsumF Q _ (hγ.mem_frontier t).1]
  have heq (f : ℂ → ℝ) (z : ℂ) (hz : z ∈ jordanInterior H) :
      (fun w => ∑ i, ρ i w * f w) =ᶠ[𝓝 z] f := by
    filter_upwards [(jordanInterior_isOpen H).mem_nhds hz] with w hw
    exact hsumF f w (subset_closure hw)
  have ha : (∫ z in jordanInterior H,
      (fderiv ℝ (fun w => ∑ i, B i w) z) 1 -
        (fderiv ℝ (fun w => ∑ i, A i w) z) Complex.I) =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    apply setIntegral_congr_fun (jordanInterior_isOpen H).measurableSet
    intro z hz
    change (fderiv ℝ (fun w => ∑ i, ρ i w * Q w) z) 1 -
      (fderiv ℝ (fun w => ∑ i, ρ i w * P w) z) Complex.I = _
    rw [(heq Q z hz).fderiv_eq,(heq P z hz).fderiv_eq]
  rw [← hb,planarFormIntegral_finite_sum hγ.smooth A B
      (fun i => (hA i).continuous) (fun i => (hB i).continuous),Finset.mul_sum]
  change (∑ i, ε * planarFormIntegral (fun z => ρ i z * P z)
    (fun z => ρ i z * Q z) γ) = _
  simp_rw [hlocal]
  exact (integral_planar_curl_finite_sum H A B hA hB).symm.trans ha
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FiniteSmoothCover ===
section
open Set Function Metric Bornology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
namespace CircleDomainRigidity
lemma exists_finite_smooth_cover {K : Set ℂ} (hK : IsCompact K)
    (U : K → Set ℂ) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x : K, (x : ℂ) ∈ U x)
    (hb : ∀ x, IsBounded (U x)) :
    ∃ (I : Finset K) (ρ : I → ℂ → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i, HasCompactSupport (ρ i)) ∧
      (∀ i, tsupport (ρ i) ⊆ U i.val) ∧
      (∀ z ∈ K, ∑ i, ρ i z = 1) := by
  classical
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hxU ⟨z,hz⟩⟩
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover U hU hcover
  have hcover' : K ⊆ ⋃ i : I, U i.val := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp (hI hz)
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hzx⟩
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,ℂ)) hK.isClosed (fun i : I => U i.val) (fun i => hU i.val) hcover'
  refine ⟨I,fun i z => p i z,?_,?_,hp,?_⟩
  · intro i
    exact contMDiff_iff_contDiff.mp (p i).contMDiff
  · intro i
    exact isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,(hb i.val).subset (hp i)⟩
  · intro z hz
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactPlanarCurl ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma integral_compact_fderiv_eq_zero {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℂ) :
    (∫ z, (fderiv ℝ f z) v) = 0 := by
  have hd : Continuous (fun z => (fderiv ℝ f z) v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun z => (fderiv ℝ f z) v) volume := hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : ℂ => (1 : ℝ)) (g := f) (v := v)
    (by
      simp only [fderiv_const_apply,zero_apply,zero_mul]
      exact integrable_zero _ _ _)
    (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _)
    (fun z _ => hf.differentiable (by simp) z)
  simpa only [one_mul,fderiv_const_apply,zero_apply,zero_mul,integral_zero,neg_zero] using he
lemma integral_compact_planar_curl {P Q : ℂ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hcP : HasCompactSupport P) (hcQ : HasCompactSupport Q) :
    (∫ z, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) = 0 := by
  have hiP : Integrable (fun z => (fderiv ℝ P z) Complex.I) volume := ((hP.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := Complex.I))).integrable_of_hasCompactSupport (hcP.fderiv_apply ℝ _)
  have hiQ : Integrable (fun z => (fderiv ℝ Q z) 1) volume := ((hQ.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := (1 : ℂ)))).integrable_of_hasCompactSupport (hcQ.fderiv_apply ℝ _)
  rw [integral_sub hiQ hiP,integral_compact_fderiv_eq_zero hQ hcQ,
    integral_compact_fderiv_eq_zero hP hcP,sub_self]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.InteriorLocalGreen ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma interior_local_green {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ) (ε : ℝ)
    {P Q : ℂ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hcP : HasCompactSupport P) (hcQ : HasCompactSupport Q)
    (hPs : tsupport P ⊆ jordanInterior H) (hQs : tsupport Q ⊆ jordanInterior H) :
    ε * planarFormIntegral P Q γ =
      ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have hb : planarFormIntegral P Q γ = 0 := by
    unfold planarFormIntegral
    calc
      _ = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t _
        have hn : γ t ∉ jordanInterior H := by
          intro ht
          exact (hγ.mem_frontier t).2 ((jordanInterior_isOpen H).interior_eq.symm ▸ ht)
        have hp := image_eq_zero_of_notMem_tsupport (f := P) (fun h => hn (hPs h))
        have hq := image_eq_zero_of_notMem_tsupport (f := Q) (fun h => hn (hQs h))
        dsimp only
        rw [hp,hq,zero_mul,zero_mul,zero_add]
      _ = 0 := by simp
  have hi : (∫ z in jordanInterior H,
      (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) =
      ∫ z, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [] with z hz
    exact planar_curl_zero_off_support hPs hQs hz
  rw [hb,mul_zero,hi,integral_compact_planar_curl hP hQ hcP hcQ]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanGreenProof ===
section
open Set Function MeasureTheory Metric Bornology
open scoped Topology ContDiff BigOperators
noncomputable section
namespace CircleDomainRigidity
lemma regular_jordan_green {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ P Q : ℂ → ℝ, ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
      ε * planarFormIntegral P Q γ =
        ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  classical
  obtain ⟨ε,hε,hboundary⟩ := regular_jordan_local_green_sign hγ
  let K := closure (jordanInterior H)
  have hloc (x : K) : ∃ U : Set ℂ, IsOpen U ∧ (x : ℂ) ∈ U ∧ IsBounded U ∧
      ∀ P Q : ℂ → ℝ, ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
        HasCompactSupport P → HasCompactSupport Q → tsupport P ⊆ U → tsupport Q ⊆ U →
        ε * planarFormIntegral P Q γ =
          ∫ z in jordanInterior H, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
    by_cases hx : (x : ℂ) ∈ jordanInterior H
    · refine ⟨jordanInterior H ∩ ball (x : ℂ) 1,
        (jordanInterior_isOpen H).inter isOpen_ball,⟨hx,mem_ball_self zero_lt_one⟩,
        isBounded_ball.subset inter_subset_right,?_⟩
      intro P Q hP hQ hcP hcQ hPs hQs
      exact interior_local_green hγ ε hP hQ hcP hcQ
        (hPs.trans inter_subset_left) (hQs.trans inter_subset_left)
    · have hxf : (x : ℂ) ∈ frontier (jordanInterior H) := by
        rw [frontier,(jordanInterior_isOpen H).interior_eq]
        exact ⟨x.property,hx⟩
      obtain ⟨t,_,ht⟩ := hγ.boundary.symm ▸ hxf
      obtain ⟨U,hU,htU,hUb,hh⟩ := hboundary t
      refine ⟨U,hU,ht ▸ htU,hUb,?_⟩
      intro P Q hP hQ _ _ hPs hQs
      exact hh P Q hP hQ hPs hQs
  choose U hU hxU hb hgreen using hloc
  obtain ⟨I,ρ,hρ,hρc,hρU,hρsum⟩ := exists_finite_smooth_cover
    (isCompact_closure_jordanInterior H) U hU hxU hb
  refine ⟨ε,hε,?_⟩
  intro P Q hP hQ
  apply finite_green_assembly hγ ρ hρ hρsum ε hP hQ
  intro i
  exact hgreen i.val (fun z => ρ i z * P z) (fun z => ρ i z * Q z)
    ((hρ i).mul hP) ((hρ i).mul hQ) (hρc i).mul_right (hρc i).mul_right
    (tsupport_mul_subset_left.trans (hρU i)) (tsupport_mul_subset_left.trans (hρU i))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PolarDiskIntegral ===
section
open Set Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma integral_polar_disk (q : ℂ → ℝ) (R : ℝ) :
    (∫ z in ball (0 : ℂ) R, q z) =
      ∫ p in Icc (0, -Real.pi) (R, Real.pi), p.1 * q (Complex.polarCoord.symm p) := by
  let A := ball (0 : ℂ) R
  let S := Ioo (0 : ℝ) R
  let T := Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℝ := fun p => p.1 * q (Complex.polarCoord.symm p)
  have hP : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hp := Complex.integral_comp_polarCoord_symm (A.indicator q)
  rw [integral_indicator isOpen_ball.measurableSet] at hp
  calc
    _ = ∫ p in polarCoord.target, p.1 * (A.indicator q) (Complex.polarCoord.symm p) := hp.symm
    _ = ∫ p, (S ×ˢ T).indicator f p := by
      rw [← integral_indicator hP]
      apply integral_congr_ae
      filter_upwards [] with p
      by_cases hp : p ∈ polarCoord.target
      · have hp0 : 0 < p.1 := hp.1
        have hmem : Complex.polarCoord.symm p ∈ A ↔ p.1 ∈ S := by
          simp only [A,S,mem_ball_zero_iff,mem_Ioo,Complex.norm_polarCoord_symm,
            abs_of_pos hp0,and_iff_right hp0]
        by_cases hS : p.1 ∈ S
        · have hST : p ∈ S ×ˢ T := ⟨hS,hp.2⟩
          rw [indicator_of_mem hp,indicator_of_mem hST,indicator_of_mem (hmem.mpr hS)]
        · have hST : p ∉ S ×ˢ T := fun h => hS h.1
          rw [indicator_of_mem hp,indicator_of_notMem hST,
            indicator_of_notMem (fun h => hS (hmem.mp h)),mul_zero]
      · have hST : p ∉ S ×ˢ T := fun h => hp ⟨h.1.1,h.2⟩
        rw [indicator_of_notMem hp,indicator_of_notMem hST]
    _ = ∫ p in S ×ˢ T, f p := integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)
    _ = _ := by
      rw [← Icc_prod_Icc,Measure.volume_eq_prod]
      exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexPolarDifferential ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma contDiff_complexPolarSymm : ContDiff ℝ ∞ (fun p => Complex.polarCoord.symm p) := by
  simp_rw [Complex.polarCoord_symm_apply]
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_snd))).add
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)).mul (contDiff_const (c := Complex.I))))
lemma complexPolarSymm_fderiv (p v : ℝ × ℝ) :
    (fderiv ℝ (fun x => Complex.polarCoord.symm x) p) v =
      ((Real.cos p.2 * v.1 - p.1 * Real.sin p.2 * v.2 : ℝ) : ℂ) +
      ((Real.sin p.2 * v.1 + p.1 * Real.cos p.2 * v.2 : ℝ) : ℂ) * Complex.I := by
  have hd := Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (hasFDerivAt_polarCoord_symm p)
  change HasFDerivAt (fun x => Complex.polarCoord.symm x) _ p at hd
  rw [hd.fderiv]
  simp [fderivPolarCoordSymm,Matrix.toLin_finTwoProd_toContinuousLinearMap,
    Complex.equivRealProdCLM_symm_apply,sub_eq_add_neg,mul_assoc]
lemma complexPolarSymm_jacobian (p : ℝ × ℝ) :
    ((fderiv ℝ (fun x => Complex.polarCoord.symm x) p) (1,0)).re *
        ((fderiv ℝ (fun x => Complex.polarCoord.symm x) p) (0,1)).im -
      ((fderiv ℝ (fun x => Complex.polarCoord.symm x) p) (1,0)).im *
        ((fderiv ℝ (fun x => Complex.polarCoord.symm x) p) (0,1)).re = p.1 := by
  simp only [complexPolarSymm_fderiv,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,mul_neg,sub_zero,zero_add,add_zero,zero_sub]
  linear_combination p.1 * Real.sin_sq_add_cos_sq p.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PolarFormBoundary ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma pulledPolarForm_periodic (P Q : ℂ → ℝ) (R : ℝ) :
    Periodic (fun θ => pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (0,1) (R,θ))
      (2*Real.pi) := by
  intro θ
  simp only [pulledPlanarForm,complexPolarSymm_fderiv]
  simp only [Complex.polarCoord_symm_apply,Real.cos_add_two_pi,Real.sin_add_two_pi]
lemma pulledPolarForm_radius_zero (P Q : ℂ → ℝ) (θ : ℝ) :
    pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (0,1) (0,θ) = 0 := by
  simp only [pulledPlanarForm,complexPolarSymm_fderiv]
  simp
lemma planarFormIntegral_circle_eq_polar (P Q : ℂ → ℝ) (R : ℝ) :
    planarFormIntegral P Q (unitCircleParam 0 R) =
      ∫ θ in (-Real.pi)..Real.pi,
        pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (0,1) (R,θ) := by
  let B : ℝ → ℝ := fun θ =>
    pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (0,1) (R,θ)
  have he : planarFormIntegral P Q (unitCircleParam 0 R) =
      ∫ t in (0 : ℝ)..1, (2*Real.pi) * B (2*Real.pi*t) := by
    unfold planarFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [(unitCircleParam_hasDerivAt R t).deriv]
    dsimp only [B,pulledPlanarForm]
    rw [complexPolarSymm_fderiv,complex_polar_symm_circleMap]
    dsimp only [unitCircleParam]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      circleMap_zero_re,circleMap_zero_im]
    rw [show (2 : ℂ).re = 2 from rfl,show (2 : ℂ).im = 0 from rfl]
    ring
  rw [he]
  have hn : (∫ t in (0 : ℝ)..1, (2*Real.pi) * B (2*Real.pi*t)) =
      ∫ θ in (0 : ℝ)..2*Real.pi, B θ := by
    rw [intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul,mul_zero,mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left B (a := (0 : ℝ)) (b := 1) (2*Real.pi))
  rw [hn]
  have hp := (pulledPolarForm_periodic P Q R).intervalIntegral_add_eq (-Real.pi) 0
  have hbound : -Real.pi+2*Real.pi = Real.pi := by ring
  simpa only [hbound,zero_add] using hp.symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundDiskGreenProof ===
section
open Set Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma roundDiskGreen {P Q : ℂ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) {R : ℝ} (hR : 0 < R) :
    planarFormIntegral P Q (unitCircleParam 0 R) =
      ∫ z in Metric.ball (0 : ℂ) R, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  have he := integral_pulledPlanarForm_curl_rectangle hP hQ contDiff_complexPolarSymm
    (0,-Real.pi) (R,Real.pi) ⟨hR.le,by linarith [Real.pi_pos]⟩
  simp only [complexPolarSymm_jacobian] at he
  rw [← planarFormIntegral_circle_eq_polar P Q R] at he
  simp_rw [pulledPolarForm_radius_zero] at he
  simp only [intervalIntegral.integral_zero,sub_zero] at he
  have hseam :
      (∫ s in (0 : ℝ)..R,
        pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (1,0) (s,Real.pi)) =
      ∫ s in (0 : ℝ)..R,
        pulledPlanarForm P Q (fun p => Complex.polarCoord.symm p) (1,0) (s,-Real.pi) := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    simp only [pulledPlanarForm,complexPolarSymm_fderiv]
    simp [Complex.polarCoord_symm_apply]
  rw [hseam,← integral_polar_disk (fun z =>
    (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I) R] at he
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TranslatedDiskGreen ===
section
open Set Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma unitCircleParam_translate (c : ℂ) (R t : ℝ) :
    unitCircleParam c R t = c + unitCircleParam 0 R t := by
  simp only [unitCircleParam,circleMap,zero_add]
lemma planarFormIntegral_circle_translate (c : ℂ) (R : ℝ) (P Q : ℂ → ℝ) :
    planarFormIntegral P Q (unitCircleParam c R) =
      planarFormIntegral (fun z => P (c+z)) (fun z => Q (c+z)) (unitCircleParam 0 R) := by
  have heq : unitCircleParam c R = (fun t => c + unitCircleParam 0 R t) :=
    funext (unitCircleParam_translate c R)
  have hd (t : ℝ) : deriv (unitCircleParam c R) t = deriv (unitCircleParam 0 R) t := by
    rw [heq,deriv_const_add]
  unfold planarFormIntegral
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [unitCircleParam_translate,hd]
lemma integral_translated_ball (c : ℂ) (R : ℝ) (q : ℂ → ℝ) :
    (∫ z in ball c R, q z) = ∫ z in ball (0 : ℂ) R, q (c+z) := by
  have hm : MeasurePreserving (fun z : ℂ => c+z) volume volume :=
    measurePreserving_add_left volume c
  have he : MeasurableEmbedding (fun z : ℂ => c+z) :=
    (Homeomorph.addLeft c).measurableEmbedding
  have hb : (fun z : ℂ => c+z) ⁻¹' ball c R = ball 0 R := by
    ext z
    simp only [mem_preimage,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero]
  have h := hm.setIntegral_preimage_emb he q (ball c R)
  rw [hb] at h
  exact h.symm
lemma translated_disk_green {P Q : ℂ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    planarFormIntegral P Q (unitCircleParam c R) =
      ∫ z in ball c R, (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I := by
  rw [planarFormIntegral_circle_translate]
  have hPc : ContDiff ℝ ∞ (fun z => P (c+z)) := hP.comp (contDiff_const.add contDiff_id)
  have hQc : ContDiff ℝ ∞ (fun z => Q (c+z)) := hQ.comp (contDiff_const.add contDiff_id)
  rw [roundDiskGreen hPc hQc hR,integral_translated_ball c R
    (fun z => (fderiv ℝ Q z) 1 - (fderiv ℝ P z) Complex.I)]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro z _
  dsimp only
  rw [fderiv_comp_add_left,fderiv_comp_add_left]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.FiniteHoleCore ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma finite_hole_core_closed (H : ℂ ≃ₜ ℂ) {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) :
    IsClosed (closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)) :=
  isClosed_closure.sdiff (isOpen_iUnion fun _ => isOpen_ball)
lemma jordan_boundary_mem_finite_hole_core {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ) {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H) (t : ℝ) :
    γ t ∈ closure (jordanInterior H) \ ⋃ i, ball (c i) (r i) := by
  refine ⟨(hγ.mem_frontier t).1,?_⟩
  intro hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  have hiJ := hin i (ball_subset_closedBall hi)
  exact (hγ.mem_frontier t).2 ((jordanInterior_isOpen H).interior_eq.symm ▸ hiJ)
lemma circle_mem_finite_hole_core (H : ℂ ≃ₜ ℂ) {n : ℕ}
    (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hin : ∀ i, closedBall (c i) (r i) ⊆ jordanInterior H) (i : Fin n) (t : ℝ) :
    unitCircleParam (c i) (r i) t ∈ closure (jordanInterior H) \ ⋃ j, ball (c j) (r j) := by
  have hs : unitCircleParam (c i) (r i) t ∈ sphere (c i) (r i) := by
    simpa only [unitCircleParam,abs_of_pos (hr i)] using
      circleMap_mem_sphere' (c i) (r i) (2*Real.pi*t)
  have hc : unitCircleParam (c i) (r i) t ∈ closedBall (c i) (r i) :=
    sphere_subset_closedBall hs
  refine ⟨subset_closure (hin i hc),?_⟩
  intro hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  by_cases hij : i = j
  · subst j
    have hdist : dist (unitCircleParam (c i) (r i) t) (c i) = r i := hs
    exact (not_lt_of_ge hdist.ge) hj
  · exact Set.disjoint_left.mp (hd hij) hc (ball_subset_closedBall hj)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteCircleGreenProof ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma unorientedFiniteCircleGreenFormula : UnorientedFiniteCircleGreenFormula := by
  intro H γ hγ
  obtain ⟨ε,hε,hgreen⟩ := regular_jordan_green hγ
  refine ⟨ε,hε,?_⟩
  intro n c r hr hd hin O hO hsub P Q hP hQ
  let K := closure (jordanInterior H) \ ⋃ i, ball (c i) (r i)
  obtain ⟨p,hp,hep,_⟩ := exists_smooth_collar_extension hO
    (finite_hole_core_closed H c r) hsub hP 0
  obtain ⟨q,hq,heq,_⟩ := exists_smooth_collar_extension hO
    (finite_hole_core_closed H c r) hsub hQ 0
  have houter : planarFormIntegral p q γ = planarFormIntegral P Q γ := by
    unfold planarFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    have ht := jordan_boundary_mem_finite_hole_core hγ c r hin t
    dsimp only
    rw [hep.self_of_nhdsSet ht,heq.self_of_nhdsSet ht]
  have hcircle (i : Fin n) :
      planarFormIntegral p q (unitCircleParam (c i) (r i)) =
        planarFormIntegral P Q (unitCircleParam (c i) (r i)) := by
    unfold planarFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    have ht := circle_mem_finite_hole_core H c r hr hd hin i t
    dsimp only
    rw [hep.self_of_nhdsSet ht,heq.self_of_nhdsSet ht]
  have hsum : (∑ i, planarFormIntegral p q (unitCircleParam (c i) (r i))) =
      ∑ i, planarFormIntegral P Q (unitCircleParam (c i) (r i)) :=
    Finset.sum_congr rfl (fun i _ => hcircle i)
  have hcurl : Continuous (fun z => (fderiv ℝ q z) 1 - (fderiv ℝ p z) Complex.I) :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).sub
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)
  calc
    ε * planarFormIntegral P Q γ - ∑ i, planarFormIntegral P Q (unitCircleParam (c i) (r i)) =
        ε * planarFormIntegral p q γ - ∑ i, planarFormIntegral p q (unitCircleParam (c i) (r i)) := by
      rw [houter,hsum]
    _ = ∫ z in jordanInterior H \ ⋃ i, closedBall (c i) (r i),
        (fderiv ℝ q z) 1 - (fderiv ℝ p z) Complex.I := by
      rw [hgreen p q hp hq]
      simp_rw [translated_disk_green hp hq _ (hr _)]
      exact integral_finite_round_holes H c r hd hin hcurl
    _ = _ := by
      apply setIntegral_congr_fun ((jordanInterior_isOpen H).measurableSet.diff
        (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet))
      intro z hz
      have hzK : z ∈ K := by
        refine ⟨subset_closure hz.1,?_⟩
        intro hm
        obtain ⟨i,hi⟩ := mem_iUnion.mp hm
        exact hz.2 (mem_iUnion.mpr ⟨i,ball_subset_closedBall hi⟩)
      have hpz := hep.filter_mono (nhds_le_nhdsSet hzK)
      have hqz := heq.filter_mono (nhds_le_nhdsSet hzK)
      dsimp only
      rw [hpz.fderiv_eq,hqz.fderiv_eq]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleIntervalTraversal ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def standardCircleTraversal (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)
lemma continuous_standardCircleTraversal : Continuous standardCircleTraversal :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)
lemma standardCircleTraversal_closes : standardCircleTraversal 0 = standardCircleTraversal 1 := by
  simp [standardCircleTraversal]
lemma standardCircleTraversal_injOn : InjOn standardCircleTraversal (Ico 0 1) := by
  intro s hs t ht he
  have hp : 0 < 2 * Real.pi := Real.two_pi_pos
  have hs' : 2 * Real.pi * s ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hp.le hs.1, by nlinarith [ht.1, hs.2]⟩
  have ht' : 2 * Real.pi * t ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hp.le ht.1, by nlinarith [ht.2]⟩
  have heq := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp) hs' ht' he
  nlinarith
lemma standardCircleTraversal_image : standardCircleTraversal '' Icc 0 1 = univ := by
  have hp : 0 < 2 * Real.pi := Real.two_pi_pos
  have hcover : Circle.exp '' Icc 0 (2 * Real.pi) = univ := by
    simpa only [zero_add, Circle.exp_surjective.range_eq] using
      Circle.periodic_exp.image_Icc hp 0
  apply eq_univ_of_forall
  intro z
  have hz : z ∈ Circle.exp '' Icc 0 (2 * Real.pi) := by rw [hcover]; trivial
  obtain ⟨a, ha, he⟩ := hz
  refine ⟨a / (2 * Real.pi), ⟨div_nonneg ha.1 hp.le, (div_le_one hp).2 ha.2⟩, ?_⟩
  have heq : 2 * Real.pi * (a / (2 * Real.pi)) = a := by field_simp
  simpa only [standardCircleTraversal, heq] using he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarSchoenfliesProof ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma circle_embedding_range_isJordanCurve (γ : Circle → Schoenflies.Plane)
    (hγ : Continuous γ) (hinj : Injective γ) :
    Schoenflies.IsJordanCurve (range γ) := by
  refine ⟨γ ∘ standardCircleTraversal, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hγ.comp continuous_standardCircleTraversal).continuousOn
  · exact congrArg γ standardCircleTraversal_closes
  · exact hinj.injOn.comp standardCircleTraversal_injOn (mapsTo_univ _ _)
  · rw [image_comp, standardCircleTraversal_image, image_univ]
lemma planarSchoenflies : PlanarSchoenflies := by
  intro γ hγ hinj
  let e : ℂ ≃ₜ Schoenflies.Plane := complexPlaneCoordinates.toHomeomorph.symm
  let c0 : Circle → Schoenflies.Plane := fun z => e (z : ℂ)
  let c1 : Circle → Schoenflies.Plane := fun z => e (γ z)
  have hc0 : Continuous c0 := e.continuous.comp continuous_subtype_val
  have hi0 : Injective c0 := e.injective.comp Subtype.val_injective
  have hc1 : Continuous c1 := e.continuous.comp hγ
  have hi1 : Injective c1 := e.injective.comp hinj
  let e0 : Circle ≃ₜ range c0 := (hc0.isClosedEmbedding hi0).isEmbedding.toHomeomorph
  let e1 : Circle ≃ₜ range c1 := (hc1.isClosedEmbedding hi1).isEmbedding.toHomeomorph
  obtain ⟨F, hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    (circle_embedding_range_isJordanCurve c0 hc0 hi0)
    (circle_embedding_range_isJordanCurve c1 hc1 hi1) (e0.symm.trans e1)
  refine ⟨e.trans (F.trans e.symm), ?_⟩
  intro z
  have hh : F (e (z : ℂ)) = e (γ z) := by
    simpa only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      e0, e1, Topology.IsEmbedding.toHomeomorph_apply_coe, c0, c1] using hF (e0 z)
  change e.symm (F (e (z : ℂ))) = γ z
  rw [hh, e.symm_apply_apply]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalRealBeltramiProof ===
section
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma principalRealBeltrami : PrincipalRealBeltrami := by
  intro q hq hcompact k hk hb
  obtain ⟨K, hK, hKzero⟩ := hcompact
  obtain ⟨g, μ, hm, hbound, hzero, hreal, he⟩ :=
    exists_complex_real_beltrami_l2_reduction q hq hK hKzero k hk hb
  obtain ⟨R, hR⟩ := (hK.image complexPlaneCoordinates.continuous).isBounded.subset_ball 0
  have hs : ∀ z, R ≤ ‖z‖ → μ z=0 := by
    intro z hz
    apply hzero
    intro hmem
    have hh := hR hmem
    simp only [Metric.mem_ball, dist_zero_right] at hh
    linarith
  have hk0 : 0 ≤ (k : ℝ) := k.2
  have hk1 : (k : ℝ) < 1 := by exact_mod_cast hk
  obtain ⟨S⟩ := exists_principal_smooth_approximation μ hm.aestronglyMeasurable
    hk0 hk1 hbound hs g he
  let T := max (R+2) 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨H, hprincipal, hw⟩ := S.exists_principal_homeomorph_limit
    (exteriorCoefficientAreaTheorem planarSchoenflies unorientedFiniteCircleGreenFormula)
    hk0 hk1 hT (le_max_left _ _)
  exact ⟨H, principalPhysicalWitness H g hw, hprincipal,
    principalPhysicalWitness_equation H g hw q hreal⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MollificationMovingPoint ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma planarMollification_tendsto_moving
    {u : EuclideanPlane → ℝ} (hu : Continuous u)
    {x : ℕ → EuclideanPlane} {y : EuclideanPlane}
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => planarMollification u n (x n)) atTop (𝓝 (u y)) := by
  have herr : Tendsto (fun n => planarMollification u n (x n)-u (x n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hm := planarMollification_uniform_on_compact hu.aestronglyMeasurable
      (isCompact_closedBall y 1) isOpen_univ (subset_univ _) hu.continuousOn hε
    have hb : ∀ᶠ n in atTop, x n ∈ closedBall y 1 :=
      (hx.eventually (Metric.ball_mem_nhds y zero_lt_one)).mono fun _ h => ball_subset_closedBall h
    filter_upwards [hm, hb] with n hn hb
    simpa only [dist_zero_right, Real.norm_eq_abs] using hn (x n) hb
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using herr.add (hu.continuousAt.tendsto.comp hx)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothPhysicalPullback ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def physicalSmoothEnergy (u : EuclideanPlane → ℝ) (x : EuclideanPlane) : ℝ :=
  (fderiv ℝ u x (EuclideanSpace.single 0 1))^2 +
    (fderiv ℝ u x (EuclideanSpace.single 1 1))^2
lemma physicalSmoothEnergy_eq_complex {u : EuclideanPlane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : EuclideanPlane) :
    physicalSmoothEnergy u x =
      ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) (complexPlaneCoordinates x)‖^2 := by
  rw [complexCovector_norm_sq, ← complexPlaneCoordinates_zero,
    ← complexPlaneCoordinates_one]
  simp only [Function.comp_def]
  rw [physical_complex_partial hu, physical_complex_partial hu]
  rfl
lemma physicalSmoothEnergy_integral {u : EuclideanPlane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (S : Set EuclideanPlane) :
    (∫ x in S, physicalSmoothEnergy u x) =
      ∫ z in complexPlaneCoordinates '' S,
        ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) z‖^2 := by
  calc
    _ = ∫ x in S,
        ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) (complexPlaneCoordinates x)‖^2 := by
      apply integral_congr_ae
      exact Eventually.of_forall (physicalSmoothEnergy_eq_complex hu)
    _ = _ := by
      have h := complexPlaneCoordinates_measurePreserving.setIntegral_preimage_emb
        complexPlaneCoordinates.toHomeomorph.measurableEmbedding
        (fun z => ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) z‖^2)
        (complexPlaneCoordinates '' S)
      simpa only [preimage_image_eq _ complexPlaneCoordinates.injective] using h
lemma physicalHomeomorph_contDiff (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F : ℂ → ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalHomeomorph F : EuclideanPlane → EuclideanPlane) :=
  complexPlaneCoordinates.symm.contDiff.comp (hF.comp complexPlaneCoordinates.contDiff)
lemma physicalSmoothPullback_energy (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F : ℂ → ℂ))
    {u : EuclideanPlane → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤
      K*|(fderiv ℝ (F : ℂ → ℂ) z).det|)
    {S : Set EuclideanPlane} (hS : IsCompact S) :
    (∫ x in S, physicalSmoothEnergy (u ∘ physicalHomeomorph F) x) ≤
      K*(∫ x in physicalHomeomorph F '' S, physicalSmoothEnergy u x) := by
  have hv := hu.comp (physicalHomeomorph_contDiff F hF)
  have he : (u ∘ physicalHomeomorph F) ∘ complexPlaneCoordinates.symm =
      (u ∘ complexPlaneCoordinates.symm) ∘ F := by
    funext z
    simp only [Function.comp_apply, physicalHomeomorph_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hi : F '' (complexPlaneCoordinates '' S) =
      complexPlaneCoordinates '' (physicalHomeomorph F '' S) := by
    rw [image_image, image_image]
    congr 1
  rw [physicalSmoothEnergy_integral hv, he]
  have h := CannonBeltrami.dirichlet_pullback_le F (hF.of_le (by simp))
    (u ∘ complexPlaneCoordinates.symm)
    ((hu.comp complexPlaneCoordinates.symm.contDiff).of_le (by simp))
    (hS.image complexPlaneCoordinates.continuous) hK hD
  rw [hi, ← physicalSmoothEnergy_integral hu] at h
  exact h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothPhysicalPullbackBounds ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma physicalSmoothPartial_memLp {u : EuclideanPlane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hs : HasCompactSupport u) (i : Fin 2) :
    MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) 2 volume :=
  ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hs.fderiv_apply ℝ _)
lemma physicalSmoothEnergy_integrable {u : EuclideanPlane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hs : HasCompactSupport u) :
    Integrable (physicalSmoothEnergy u) volume :=
  (physicalSmoothPartial_memLp hu hs 0).integrable_sq.add
    (physicalSmoothPartial_memLp hu hs 1).integrable_sq
lemma physicalSmoothEnergy_nonneg (u : EuclideanPlane → ℝ) (x : EuclideanPlane) :
    0 ≤ physicalSmoothEnergy u x := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma physicalSmoothPullback_energy_global (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F : ℂ → ℂ))
    {u : EuclideanPlane → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hs : HasCompactSupport u)
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F : ℂ → ℂ) z).det|) :
    (∫ x, physicalSmoothEnergy (u ∘ physicalHomeomorph F) x) ≤
      K*(∫ x, physicalSmoothEnergy u x) := by
  have hvs := hs.comp_homeomorph (physicalHomeomorph F)
  have he := physicalSmoothPullback_energy F hF hu hK hD hvs.isCompact
  have hz : ∀ x ∉ tsupport (u ∘ physicalHomeomorph F),
      physicalSmoothEnergy (u ∘ physicalHomeomorph F) x=0 := by
    intro x hx
    simp [physicalSmoothEnergy, fderiv_of_notMem_tsupport ℝ hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (physicalSmoothEnergy_integrable hu hs)
      (.of_forall (physicalSmoothEnergy_nonneg u))) hK)
lemma physicalSmoothPullback_energy_subset (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F : ℂ → ℂ))
    {u : EuclideanPlane → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hs : HasCompactSupport u)
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F : ℂ → ℂ) z).det|)
    {A U : Set EuclideanPlane} (hA : IsCompact A) (hAU : MapsTo (physicalHomeomorph F) A U) :
    (∫ x in A, physicalSmoothEnergy (u ∘ physicalHomeomorph F) x) ≤
      K*(∫ x in U, physicalSmoothEnergy u x) := by
  apply (physicalSmoothPullback_energy F hF hu hK hD hA).trans
  apply mul_le_mul_of_nonneg_left _ hK
  exact setIntegral_mono_set (physicalSmoothEnergy_integrable hu hs).integrableOn
    (.of_forall (physicalSmoothEnergy_nonneg u)) (Eventually.of_forall (image_subset_iff.mpr hAU))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakPartialPairingLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma weakPartial_of_bounded_pointwise_weak_limit
    {u : ℕ → EuclideanPlane → ℝ} {v : EuclideanPlane → ℝ}
    (hu : ∀ n, Continuous (u n))
    {C : ℝ} (hb : ∀ n x, ‖u n x‖ ≤ C)
    (hp : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    {g : ℕ → EuclideanPlane → ℝ} {G : EuclideanPlane → ℝ} {i : Fin 2}
    (hw : ∀ n, DeGiorgi.HasWeakPartialDeriv i (g n) (u n) univ)
    (hl : ∀ w : Lp ℝ 2 (volume : Measure EuclideanPlane),
      Tendsto (fun n => ∫ x, g n x*w x) atTop (𝓝 (∫ x, G x*w x))) :
    DeGiorgi.HasWeakPartialDeriv i G v univ := by
  intro φ hφ hs _
  simp only [Measure.restrict_univ]
  let ψ (x : EuclideanPlane) := fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsψ : HasCompactSupport ψ := hs.fderiv_apply (𝕜 := ℝ) _
  have ht := height_test_integral_tendsto u hu hp
    (fun _ _ => ⟨C, fun n x _ => hb n x⟩) hψ hsψ
  have hg := tendsto_pairings_with_memLp_test hl
    (hφ.continuous.memLp_of_hasCompactSupport hs (p := 2) (μ := volume))
  have he (n : ℕ) : (∫ x, u n x*ψ x) = -(∫ x, g n x*φ x) := by
    simpa only [Measure.restrict_univ] using hw n φ hφ hs (subset_univ _)
  exact tendsto_nhds_unique (ht.congr' (.of_forall he)) hg.neg
lemma weak_pairings_restrict
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} {G : X → ℝ}
    (hl : ∀ w : Lp ℝ 2 μ, Tendsto (fun n => ∫ x, u n x*w x ∂μ)
      atTop (𝓝 (∫ x, G x*w x ∂μ)))
    {A : Set X} (hA : MeasurableSet A) {w : X → ℝ} (hw : MemLp w 2 μ) :
    Tendsto (fun n => ∫ x in A, u n x*w x ∂μ) atTop
      (𝓝 (∫ x in A, G x*w x ∂μ)) := by
  have ht := tendsto_pairings_with_memLp_test hl (hw.indicator hA)
  have he (f : X → ℝ) : (∫ x, f x*A.indicator w x ∂μ) = ∫ x in A, f x*w x ∂μ := by
    rw [← integral_indicator hA]
    congr 1
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  simpa only [he] using ht
lemma weak_pair_energy_restrict_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u₀ u₁ : ℕ → X → ℝ} (hu₀ : ∀ n, MemLp (u₀ n) 2 μ)
    (hu₁ : ∀ n, MemLp (u₁ n) 2 μ) (G₀ G₁ : X → ℝ)
    (hm₀ : MemLp G₀ 2 μ) (hm₁ : MemLp G₁ 2 μ)
    (hl₀ : ∀ w : Lp ℝ 2 μ, Tendsto (fun n => ∫ x, u₀ n x*w x ∂μ)
      atTop (𝓝 (∫ x, G₀ x*w x ∂μ)))
    (hl₁ : ∀ w : Lp ℝ 2 μ, Tendsto (fun n => ∫ x, u₁ n x*w x ∂μ)
      atTop (𝓝 (∫ x, G₁ x*w x ∂μ)))
    {A : Set X} (hA : MeasurableSet A) {B : ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, (∫ x in A, (u₀ n x)^2+(u₁ n x)^2 ∂μ) ≤ B+ε n) :
    (∫ x in A, (G₀ x)^2+(G₁ x)^2 ∂μ) ≤ B := by
  let hG₀ := hm₀.restrict A
  let hG₁ := hm₁.restrict A
  have he₀ := hG₀.coeFn_toLp
  have he₁ := hG₁.coeFn_toLp
  have hp₀ := weak_pairings_restrict hl₀ hA hm₀
  have hp₁ := weak_pairings_restrict hl₁ hA hm₁
  have ht₀ : Tendsto (fun n => ∫ x in A, u₀ n x*hG₀.toLp G₀ x ∂μ) atTop
      (𝓝 (∫ x in A, hG₀.toLp G₀ x*hG₀.toLp G₀ x ∂μ)) := by
    convert hp₀ using 1
    · funext n
      exact integral_congr_ae (he₀.mono fun x hx => by dsimp only; rw [hx])
    · exact congrArg (𝓝 : ℝ → Filter ℝ) (integral_congr_ae (he₀.mono fun x hx => by dsimp only; rw [hx]))
  have ht₁ : Tendsto (fun n => ∫ x in A, u₁ n x*hG₁.toLp G₁ x ∂μ) atTop
      (𝓝 (∫ x in A, hG₁.toLp G₁ x*hG₁.toLp G₁ x ∂μ)) := by
    convert hp₁ using 1
    · funext n
      exact integral_congr_ae (he₁.mono fun x hx => by dsimp only; rw [hx])
    · exact congrArg (𝓝 : ℝ → Filter ℝ) (integral_congr_ae (he₁.mono fun x hx => by dsimp only; rw [hx]))
  have h := paired_L2_energy_le (fun n => (hu₀ n).restrict A)
    (fun n => (hu₁ n).restrict A) (hG₀.toLp G₀) (hG₁.toLp G₁) hε hb ht₀ ht₁
  convert h using 1
  apply integral_congr_ae
  filter_upwards [he₀, he₁] with x hx hy
  rw [hx, hy]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothScalarWeakLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public structure ScalarSmoothWeakLimit (v : ℕ → EuclideanPlane → ℝ)
    (u : EuclideanPlane → ℝ) where
  witness : DeGiorgi.MemW1pWitness 2 u univ
  index : ℕ → ℕ
  index_strict : StrictMono index
  pairing : ∀ (i : Fin 2) (w : Lp ℝ 2 (volume : Measure EuclideanPlane)),
    Tendsto (fun n => ∫ x, fderiv ℝ (v (index n)) x (EuclideanSpace.single i 1)*w x)
      atTop (𝓝 (∫ x, witness.weakGrad x i*w x))
lemma exists_scalarSmoothWeakLimit
    {u : EuclideanPlane → ℝ} (hu : MemLp u 2 volume)
    (v : ℕ → EuclideanPlane → ℝ)
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hgrad : ∀ n i, MemLp (fun x => fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2 volume)
    {C M : ℝ} (hb : ∀ n x, ‖v n x‖ ≤ C)
    (hp : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    (henergy : ∀ n, (∫ x, physicalSmoothEnergy (v n) x) ≤ M) :
    Nonempty (ScalarSmoothWeakLimit v u) := by
  let g (i : Fin 2) (n : ℕ) (x : EuclideanPlane) :=
    fderiv ℝ (v n) x (EuclideanSpace.single i 1)
  have hnorm (n : ℕ) (i : Fin 2) : ‖(hgrad n i).toLp (g i n)‖ ≤ M+1 := by
    have he (j : Fin 2) : (∫ x, g j n x^2) = ‖(hgrad n j).toLp (g j n)‖^2 := by
      rw [Lp.norm_toLp, integral_sq_eq_eLpNorm_toReal_sq (hgrad n j)]
    have hm := henergy n
    change (∫ x, g 0 n x^2+g 1 n x^2) ≤ M at hm
    rw [integral_add (hgrad n 0).integrable_sq (hgrad n 1).integrable_sq, he, he] at hm
    fin_cases i
    · change ‖(hgrad n 0).toLp (g 0 n)‖ ≤ M+1
      nlinarith [sq_nonneg (‖(hgrad n 0).toLp (g 0 n)‖-1),
        sq_nonneg ‖(hgrad n 1).toLp (g 1 n)‖]
    · change ‖(hgrad n 1).toLp (g 1 n)‖ ≤ M+1
      nlinarith [sq_nonneg (‖(hgrad n 1).toLp (g 1 n)‖-1),
        sq_nonneg ‖(hgrad n 0).toLp (g 0 n)‖]
  obtain ⟨G₀, _, s₀, hs₀, hl₀⟩ := exists_L2_weak_subsequence volume (g 0)
    (fun n => hgrad n 0) (M+1) (fun n => hnorm n 0)
  obtain ⟨G₁, _, s₁, hs₁, hl₁⟩ := exists_L2_weak_subsequence volume (g 1 ∘ s₀)
    (fun n => hgrad (s₀ n) 1) (M+1) (fun n => hnorm (s₀ n) 1)
  let σ := s₀ ∘ s₁
  have hσ : StrictMono σ := hs₀.comp hs₁
  have hpair₀ (w : Lp ℝ 2 (volume : Measure EuclideanPlane)) :
      Tendsto (fun n => ∫ x, g 0 (σ n) x*w x) atTop (𝓝 (∫ x, G₀ x*w x)) :=
    (hl₀ w).comp hs₁.tendsto_atTop
  let W : DeGiorgi.MemW1pWitness 2 u univ := {
    memLp := by simpa only [Measure.restrict_univ] using hu
    weakGrad := fun x => WithLp.toLp 2 (fun i => if i=0 then G₀ x else G₁ x)
    weakGrad_component_memLp := by
      intro i
      fin_cases i
      · simpa using Lp.memLp G₀
      · simpa using Lp.memLp G₁
    isWeakGrad := by
      intro i
      fin_cases i
      · apply weakPartial_of_bounded_pointwise_weak_limit
          (fun n => (hv (σ n)).continuous) (fun n x => hb (σ n) x)
          (fun x => (hp x).comp hσ.tendsto_atTop)
          (fun n => weakPartial_of_smooth_on isOpen_univ ((hv (σ n)).of_le (by simp)).contDiffOn 0)
        exact hpair₀
      · apply weakPartial_of_bounded_pointwise_weak_limit
          (fun n => (hv (σ n)).continuous) (fun n x => hb (σ n) x)
          (fun x => (hp x).comp hσ.tendsto_atTop)
          (fun n => weakPartial_of_smooth_on isOpen_univ ((hv (σ n)).of_le (by simp)).contDiffOn 1)
        exact hl₁ }
  refine ⟨⟨W, σ, hσ, ?_⟩⟩
  intro i w
  fin_cases i
  · exact hpair₀ w
  · exact hl₁ w
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactMapContainment ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma eventually_mapsTo_of_compact_convergence
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℕ → C(X, Y)} {g : C(X, Y)}
    (hf : Tendsto f atTop (𝓝 g)) {K : Set X} (hK : IsCompact K)
    {U : Set Y} (hU : IsOpen U) (h : MapsTo g K U) :
    ∀ᶠ n in atTop, MapsTo (f n) K U :=
  hf.eventually (ContinuousMap.eventually_mapsTo hK hU h)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalScalarWeakLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami CannonPlane
variable {g : PlaneL2} {k R : ℝ} {S : PrincipalSmoothApproximation g k R}
public def principalScalarApproximation (L : PrincipalMapLimit S)
    (u : EuclideanPlane → ℝ) (n : ℕ) : EuclideanPlane → ℝ :=
  planarMollification u n ∘ physicalHomeomorph (S.map (L.index n)).symm
lemma PrincipalMapLimit.inverse_physical_tendsto (L : PrincipalMapLimit S)
    (x : EuclideanPlane) :
    Tendsto (fun n => physicalHomeomorph (S.map (L.index n)).symm x) atTop
      (𝓝 (physicalHomeomorph L.map.symm x)) := by
  have h := (continuous_eval_const (complexPlaneCoordinates x)).tendsto
    (homeomorphMap L.map.symm) |>.comp L.inverse
  exact complexPlaneCoordinates.symm.continuous.continuousAt.tendsto.comp h
lemma PrincipalMapLimit.scalar_approximation_smooth (L : PrincipalMapLimit S)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (principalScalarApproximation L u n) :=
  (planarMollification_smooth hu.locallyIntegrable n).comp
    (physicalHomeomorph_contDiff _ (S.inverse_smooth _))
lemma PrincipalMapLimit.scalar_approximation_compact (L : PrincipalMapLimit S)
    {u : EuclideanPlane → ℝ} (hs : HasCompactSupport u) (n : ℕ) :
    HasCompactSupport (principalScalarApproximation L u n) :=
  (planarMollification_hasCompactSupport hs n).comp_homeomorph _
lemma PrincipalMapLimit.scalar_approximation_tendsto (L : PrincipalMapLimit S)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (x : EuclideanPlane) :
    Tendsto (fun n => principalScalarApproximation L u n x) atTop
      (𝓝 ((u ∘ physicalHomeomorph L.map.symm) x)) :=
  planarMollification_tendsto_moving hu (L.inverse_physical_tendsto x)
lemma PrincipalMapLimit.scalar_weak_limit (L : PrincipalMapLimit S)
    (hk : 0 ≤ k) (hk1 : k < 1) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) :
    Nonempty (ScalarSmoothWeakLimit (principalScalarApproximation L u)
      (u ∘ physicalHomeomorph L.map.symm)) := by
  let K := (1+k)/(1-k)
  have hK : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  have hdist (n : ℕ) := (smooth_beltrami_two_sided_distortion (S.map (L.index n))
    (S.smooth _) (S.inverse_smooth _) (S.coefficient _) hk hk1
    (S.coefficient_bound _) (S.equation _)).2
  have he := planarMollification_energy_tendsto W hs univ
  simp only [Measure.restrict_univ] at he
  obtain ⟨B, hB⟩ := he.bddAbove_range
  obtain ⟨C, hC⟩ := hu.bounded_above_of_compact_support hs
  have hb (n : ℕ) (x : EuclideanPlane) : ‖principalScalarApproximation L u n x‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (planarMollification_mem_Icc hu.aestronglyMeasurable
      (fun y => abs_le.mp (by simpa only [Real.norm_eq_abs] using hC y)) n _)
  apply exists_scalarSmoothWeakLimit
    ((hu.comp (physicalHomeomorph L.map.symm).continuous).memLp_of_hasCompactSupport
      (hs.comp_homeomorph _)) _ (L.scalar_approximation_smooth hu)
    (fun n i => physicalSmoothPartial_memLp (L.scalar_approximation_smooth hu n)
      (L.scalar_approximation_compact hs n) i) hb (L.scalar_approximation_tendsto hu)
  intro n
  apply (physicalSmoothPullback_energy_global (S.map (L.index n)).symm
    (S.inverse_smooth _) (planarMollification_smooth hu.locallyIntegrable n)
    (planarMollification_hasCompactSupport hs n) hK (hdist n)).trans
  exact mul_le_mul_of_nonneg_left (hB (mem_range_self n)) hK
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarWeakLimitZeroSet ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma ScalarSmoothWeakLimit.gradient_zero_of_energy
    {v : ℕ → EuclideanPlane → ℝ} {u : EuclideanPlane → ℝ}
    (L : ScalarSmoothWeakLimit v u)
    (hm : ∀ n i, MemLp (fun x => fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2 volume)
    {A : Set EuclideanPlane} (hA : MeasurableSet A)
    (ht : Tendsto (fun n => ∫ x in A, physicalSmoothEnergy (v n) x) atTop (𝓝 0)) :
    ∀ i, ∀ᵐ x ∂volume, x ∈ A → L.witness.weakGrad x i=0 := by
  have hG (i : Fin 2) : MemLp (fun x => L.witness.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using L.witness.weakGrad_component_memLp i
  have he := weak_pair_energy_restrict_le
    (fun n => hm (L.index n) 0) (fun n => hm (L.index n) 1)
    (fun x => L.witness.weakGrad x 0) (fun x => L.witness.weakGrad x 1)
    (hG 0) (hG 1) (L.pairing 0) (L.pairing 1) hA
    (B := 0) (ht.comp L.index_strict.tendsto_atTop)
    (.of_forall fun n => le_of_eq (zero_add _).symm)
  have hz : (∫ x in A, (L.witness.weakGrad x 0)^2+(L.witness.weakGrad x 1)^2)=0 :=
    le_antisymm he (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => add_nonneg (sq_nonneg (L.witness.weakGrad x 0))
      (sq_nonneg (L.witness.weakGrad x 1)))
    (((hG 0).restrict A).integrable_sq.add ((hG 1).restrict A).integrable_sq)).mp hz
  intro i
  apply (ae_restrict_iff' hA).mp
  filter_upwards [hae] with x hx
  change (L.witness.weakGrad x 0)^2+(L.witness.weakGrad x 1)^2=(0 : ℝ) at hx
  fin_cases i
  · change L.witness.weakGrad x 0=0
    nlinarith [sq_nonneg (L.witness.weakGrad x 1)]
  · change L.witness.weakGrad x 1=0
    nlinarith [sq_nonneg (L.witness.weakGrad x 0)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmallGradientNeighborhood ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_open_integral_small_of_zero_on_closed
    {f : EuclideanPlane → ℝ} (hf : Integrable f volume)
    {F : Set EuclideanPlane} (hF : IsClosed F)
    (hz : ∀ᵐ x ∂volume, x ∈ F → f x=0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set EuclideanPlane, IsOpen U ∧ F ⊆ U ∧ (∫ x in U, f x) < ε := by
  let U (n : ℕ) := thickening (1/((n : ℝ)+1)) F
  have ho (n : ℕ) : IsOpen (U n) := isOpen_thickening
  have hsub (n : ℕ) : F ⊆ U n := by
    intro x hx
    exact mem_thickening_iff.mpr ⟨x, hx, by simp; positivity⟩
  have ha : Antitone U := by
    intro m n hmn
    apply thickening_mono
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hcap : (⋂ n, U n) = F := by
    apply Subset.antisymm
    · intro x hx
      rw [← hF.closure_eq, closure_eq_iInter_thickening]
      refine mem_iInter.mpr fun r => mem_iInter.mpr fun hr => ?_
      have ht := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)
      obtain ⟨n, hn⟩ := ht.exists
      exact thickening_mono hn.le F (mem_iInter.mp hx n)
    · exact subset_iInter hsub
  have ht := tendsto_setIntegral_of_antitone (fun n => (ho n).measurableSet) ha
    ⟨0, hf.integrableOn⟩
  have hzero : (∫ x in F, f x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem hF.measurableSet] with x hx hxF
    exact hx hxF
  rw [hcap, hzero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨U n, ho n, hsub n, hn⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrincipalScalarZeroSet ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami CannonPlane
variable {g : PlaneL2} {k R : ℝ} {S : PrincipalSmoothApproximation g k R}
lemma PrincipalMapLimit.inverse_mapsTo_neighborhood (L : PrincipalMapLimit S)
    {F U : Set EuclideanPlane} (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) :
    ∀ᶠ n in atTop, MapsTo (physicalHomeomorph (S.map (L.index n)).symm)
      (physicalHomeomorph L.map '' F) U := by
  let A := physicalHomeomorph L.map '' F
  have hA : IsCompact A := hF.image (physicalHomeomorph L.map).continuous
  have hlim : MapsTo (homeomorphMap L.map.symm) (complexPlaneCoordinates '' A)
      (complexPlaneCoordinates.symm ⁻¹' U) := by
    rintro z ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    change physicalHomeomorph L.map.symm (physicalHomeomorph L.map x) ∈ U
    rw [← physicalHomeomorph_symm, Homeomorph.symm_apply_apply]
    exact hFU hx
  have he := eventually_mapsTo_of_compact_convergence L.inverse
    (hA.image complexPlaneCoordinates.continuous) (hU.preimage complexPlaneCoordinates.symm.continuous) hlim
  filter_upwards [he] with n hn x hx
  exact hn (mem_image_of_mem complexPlaneCoordinates hx)
lemma PrincipalMapLimit.scalar_energy_zero_set (L : PrincipalMapLimit S)
    (hk : 0 ≤ k) (hk1 : k < 1) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u univ)
    {F : Set EuclideanPlane} (hF : IsCompact F)
    (hz : ∀ i, ∀ᵐ x ∂volume, x ∈ F → W.weakGrad x i=0) :
    Tendsto (fun n => ∫ x in physicalHomeomorph L.map '' F,
      physicalSmoothEnergy (principalScalarApproximation L u n) x) atTop (𝓝 0) := by
  let K := (1+k)/(1-k)
  have hK : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  let e (x : EuclideanPlane) := (W.weakGrad x 0)^2+(W.weakGrad x 1)^2
  have hg (i : Fin 2) : MemLp (fun x => W.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i
  have hi : Integrable e volume := (hg 0).integrable_sq.add (hg 1).integrable_sq
  have hez : ∀ᵐ x ∂volume, x ∈ F → e x=0 := by
    filter_upwards [hz 0, hz 1] with x h0 h1 hx
    simp only [e, h0 hx, h1 hx, zero_pow two_ne_zero, add_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε/(K+1)
  have ht : 0 < t := div_pos hε (by linarith)
  have hKt : K*t < ε := by
    dsimp only [t]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by linarith : 0 < K+1)).mpr
    nlinarith
  obtain ⟨U, hU, hFU, heU⟩ := exists_open_integral_small_of_zero_on_closed hi hF.isClosed hez ht
  have henergy := planarMollification_energy_tendsto W hs U
  have hen : ∀ᶠ n in atTop, (∫ x in U, physicalSmoothEnergy (planarMollification u n) x) < t :=
    henergy.eventually (gt_mem_nhds heU)
  filter_upwards [L.inverse_mapsTo_neighborhood hF hU hFU, hen] with n hn he
  have hd := (smooth_beltrami_two_sided_distortion (S.map (L.index n))
    (S.smooth _) (S.inverse_smooth _) (S.coefficient _) hk hk1
    (S.coefficient_bound _) (S.equation _)).2
  have hb := physicalSmoothPullback_energy_subset (S.map (L.index n)).symm
    (S.inverse_smooth _) (planarMollification_smooth hu.locallyIntegrable n)
    (planarMollification_hasCompactSupport hs n) hK hd
    (hF.image (physicalHomeomorph L.map).continuous) hn
  have hsmall := (hb.trans (mul_le_mul_of_nonneg_left he.le hK)).trans_lt hKt
  have hnn : 0 ≤ ∫ x in physicalHomeomorph L.map '' F,
      physicalSmoothEnergy (principalScalarApproximation L u n) x :=
    integral_nonneg fun x => physicalSmoothEnergy_nonneg _ x
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn]
  change (∫ x in physicalHomeomorph L.map '' F,
    physicalSmoothEnergy (planarMollification u n ∘ physicalHomeomorph (S.map (L.index n)).symm) x) < ε
  exact hsmall
lemma PrincipalMapLimit.scalar_transport_zero_set (L : PrincipalMapLimit S)
    (hk : 0 ≤ k) (hk1 : k < 1) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u univ)
    {F : Set EuclideanPlane} (hF : IsCompact F)
    (hz : ∀ i, ∀ᵐ x ∂volume, x ∈ F → W.weakGrad x i=0) :
    ∃ V : DeGiorgi.MemW1pWitness 2 (u ∘ physicalHomeomorph L.map.symm) univ,
      ∀ i, ∀ᵐ x ∂volume, x ∈ physicalHomeomorph L.map '' F → V.weakGrad x i=0 := by
  obtain ⟨T⟩ := L.scalar_weak_limit hk hk1 hu hs W
  exact ⟨T.witness, T.gradient_zero_of_energy
    (fun n i => physicalSmoothPartial_memLp (L.scalar_approximation_smooth hu n)
      (L.scalar_approximation_compact hs n) i)
    (hF.image (physicalHomeomorph L.map).continuous).measurableSet
    (L.scalar_energy_zero_set hk hk1 hu hs W hF hz)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalScalarSolverProof ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_principal_real_with_scalar_pullback
    (q : EuclideanPlane → ℝ) (hq : AEStronglyMeasurable q volume)
    {F : Set EuclideanPlane} (hF : IsCompact F) (hFzero : ∀ x ∉ F, q x=0)
    (k : ℝ≥0) (hk : k<1) (hb : ∀ᵐ x ∂volume, ‖q x‖ ≤ k) :
    ∃ (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x))),
      Tendsto (fun z => φ z-z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      (∀ᵐ x ∂volume,
        planarDbar (D.realGradient x 0) (D.realGradient x 1)
          (D.imagGradient x 0) (D.imagGradient x 1) =
        q x • star (planarDz (D.realGradient x 0) (D.realGradient x 1)
          (D.imagGradient x 0) (D.imagGradient x 1))) ∧
      CompactScalarPullback φ := by
  obtain ⟨g, μ, hm, hbound, hzero, hreal, he⟩ :=
    exists_complex_real_beltrami_l2_reduction q hq hF hFzero k hk hb
  obtain ⟨R, hR⟩ := (hF.image complexPlaneCoordinates.continuous).isBounded.subset_ball 0
  have hs : ∀ z, R ≤ ‖z‖ → μ z=0 := by
    intro z hz
    apply hzero
    intro hzF
    have hh := hR hzF
    simp only [Metric.mem_ball, dist_zero_right] at hh
    linarith
  have hk0 : 0 ≤ (k : ℝ) := k.2
  have hk1 : (k : ℝ) < 1 := by exact_mod_cast hk
  obtain ⟨S⟩ := exists_principal_smooth_approximation μ hm.aestronglyMeasurable
    hk0 hk1 hbound hs g he
  let T := max (R+2) 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L⟩ := S.exists_principal_limit_data
    (exteriorCoefficientAreaTheorem planarSchoenflies unorientedFiniteCircleGreenFormula)
    hk0 hk1 hT (le_max_left _ _)
  refine ⟨L.map, principalPhysicalWitness L.map g L.weak, L.principal,
    principalPhysicalWitness_equation L.map g L.weak q hreal, ?_⟩
  intro u hu hsupport W A hA hz
  exact L.scalar_transport_zero_set hk0 hk1 hu hsupport W hA hz
lemma principalConductivityScalarSolver : PrincipalConductivityScalarSolver := by
  intro F hF n hn
  obtain ⟨φ, D, ht, he, hscalar⟩ := exists_principal_real_with_scalar_pullback
    (conductivityCoefficient F n) (conductivityCoefficient_memLp hF n).aestronglyMeasurable
    hF (fun x hx => indicator_of_notMem hx _)
    (conductivityRatio n hn) (conductivityRatio_lt_one n hn)
    (.of_forall (conductivityCoefficient_bound F n hn))
  refine ⟨φ, D, ht, ?_, hscalar⟩
  filter_upwards [he] with x hx
  have hk : 0 ≤ conductivityValue F n x := by
    classical
    unfold conductivityValue
    split <;> positivity
  apply (conductivity_system_iff hk).mp
  rwa [conductivityCoefficient_ratio] at hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ConditionalKoebe ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem koebeCircleDomainConjecture_of_constructed_quotient
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    : KoebeCircleDomainConjecture := by
  intro U hU hconn
  obtain ⟨x, hx⟩ := hconn.nonempty
  let N := pointToInfinity x
  have hG : IsOpen (N '' U) := N.isOpenMap U hU
  have hGconn : IsConnected (N '' U) := hconn.image _ N.continuous.continuousOn
  have hinf : OnePoint.infty ∈ N '' U := ⟨x, hx, pointToInfinity_apply_self x⟩
  have hN := isConformalEquivalence_pointToInfinity x U
  by_cases hwhole : N '' U = univ
  · exact ⟨N '' U, N, hwhole ▸ isCircleDomain_univ, hN⟩
  · obtain ⟨V, f, hV, hf⟩ := circle_uniformization_of_infty_mem_of_shrinking hcross hplane
      hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite
      hmontel hhurwitz hzero harcs hstandard hpath hdual hlift hG hGconn hinf hwhole
    exact ⟨V, f ∘ N, hV, hN.trans hf⟩
theorem koebeCircleDomainConjecture_of_constructed_contours
    (_hmoore : MooreSphereDecomposition)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    : KoebeCircleDomainConjecture := by
  exact koebeCircleDomainConjecture_of_constructed_quotient hcross hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero harcs hstandard hpath hdual hlift
theorem koebeCircleDomainConjecture_of_published_inputs
    (hmoore : MooreSphereDecomposition)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hclass : CompactOneManifoldClassification)
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteCircleUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    : KoebeCircleDomainConjecture := by
  have _compatibilityInput : CompactOneManifoldClassification := hclass
  clear hclass _compatibilityInput
  exact koebeCircleDomainConjecture_of_constructed_contours hmoore hcross hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact (finiteCircleUniformization_jordanModels hfinite) hmontel hhurwitz hzero harcs hstandard hpath hdual hlift
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.HausdorffZeroCounting ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma hausdorff_zero_finset {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (F : Finset X) :
    (μH[0] : Measure X) (F : Set X) = F.card := by
  rw [← sum_measure_singleton]
  simp only [Measure.hausdorffMeasure_zero_singleton, Finset.sum_const, nsmul_eq_mul, mul_one]
lemma hausdorff_zero_eq_count {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : Set X) :
    (μH[0] : Measure X) A = Measure.count A := by
  classical
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset, hausdorff_zero_finset, Measure.count_apply_finset]
  · have hA : A.Infinite := hA
    rw [Measure.count_apply_infinite hA]
    apply top_unique
    apply le_of_tendsto' ENNReal.tendsto_nat_nhds_top
    intro n
    obtain ⟨F, hFA, hF⟩ := hA.exists_subset_card_eq n
    rw [← hF, ← hausdorff_zero_finset F]
    exact measure_mono hFA
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.BorelFiberCounts ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
public def pointCount {X : Type*} (S : Set X) : ℝ≥0∞ :=
  ∑' x, if x ∈ S then 1 else 0
public def finitePointWitness {X : Type*} (S : Set X) (n : ℕ) : Prop :=
  ∃ g : Fin n → X, Injective g ∧ ∀ i, g i ∈ S
lemma pointCount_eq_iSup {X : Type*} (S : Set X) :
    pointCount S = ⨆ n : ℕ, if finitePointWitness S n then (n : ℝ≥0∞) else 0 := by
  classical
  apply le_antisymm
  · rw [pointCount, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    let E := F.filter (· ∈ S)
    let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
    have hw : finitePointWitness S (Fintype.card E) :=
      ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
        fun i => (Finset.mem_filter.mp (e i).property).2⟩
    have hn : (Fintype.card E : ℝ≥0∞) ≤ ⨆ n : ℕ,
        if finitePointWitness S n then (n : ℝ≥0∞) else 0 :=
      (if_pos hw).symm.le.trans (le_iSup
        (fun n : ℕ => if finitePointWitness S n then (n : ℝ≥0∞) else 0) _)
    simpa only [Finset.sum_boole, Fintype.card_coe] using hn
  · apply iSup_le
    intro n
    split_ifs with hn
    · obtain ⟨g, hg, hS⟩ := hn
      calc
        (n : ℝ≥0∞) = ∑' i : Fin n, if g i ∈ S then (1 : ℝ≥0∞) else 0 := by
          simp only [hS, ite_true, tsum_fintype, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ ≤ pointCount S := ENNReal.tsum_comp_le_tsum_of_injective hg
          (fun x => if x ∈ S then (1 : ℝ≥0∞) else 0)
    · exact zero_le
lemma pointCount_eq_hausdorff_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : MeasurableSet S) :
    pointCount S = (μH[0] : Measure X) S := by
  rw [hausdorff_zero_eq_count, Measure.count_apply hS]
  exact (tsum_subtype S (fun _ => (1 : ℝ≥0∞))).symm.trans (ENNReal.tsum_set_one S)
lemma nullMeasurableSet_analytic_sfinite {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ]
    {A : Set X} (hA : AnalyticSet A) : NullMeasurableSet A μ := by
  have h := nullMeasurableSet_analytic_finite μ.toFinite hA
  change EventuallyMeasurableSet _ (ae μ) A
  change EventuallyMeasurableSet _ (ae μ.toFinite) A at h
  rcases h with ⟨B, hB, hBA⟩
  refine ⟨B, hB, ?_⟩
  simpa only [ae_toFinite] using hBA
lemma analytic_finite_fiber_witness
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set X} (hA : MeasurableSet A) {f : X → Y} (hf : Continuous f) (n : ℕ) :
    AnalyticSet {y | finitePointWitness (A ∩ f ⁻¹' {y}) n} := by
  let C : Set ((Fin n → X) × Y) := {p | Injective p.1 ∧
    (∀ i, p.1 i ∈ A) ∧ ∀ i, f (p.1 i) = p.2}
  have hci : MeasurableSet {p : (Fin n → X) × Y | Injective p.1} := by
    simp only [Injective, ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i = j
    · simp only [hij, implies_true, ofPred_true, MeasurableSet.univ]
    · simpa only [hij, imp_false, compl_ofPred] using
        (isClosed_eq (by fun_prop : Continuous (fun p : (Fin n → X) × Y => p.1 i))
          (by fun_prop : Continuous (fun p : (Fin n → X) × Y => p.1 j))).measurableSet.compl
  have hca : MeasurableSet {p : (Fin n → X) × Y | ∀ i, p.1 i ∈ A} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => hA.preimage (by fun_prop))
  have hcf : MeasurableSet {p : (Fin n → X) × Y | ∀ i, f (p.1 i) = p.2} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => (isClosed_eq
      (hf.comp (by fun_prop)) continuous_snd).measurableSet)
  have hc : MeasurableSet C := hci.inter (hca.inter hcf)
  have heq : Prod.snd '' C = {y | finitePointWitness (A ∩ f ⁻¹' {y}) n} := by
    ext y
    constructor
    · rintro ⟨⟨g, y⟩, hg, rfl⟩
      exact ⟨g, hg.1, fun i => ⟨hg.2.1 i, hg.2.2 i⟩⟩
    · rintro ⟨g, hg, hmem⟩
      exact ⟨(g, y), ⟨hg, (fun i => (hmem i).1), fun i => (hmem i).2⟩, rfl⟩
  rw [← heq]
  exact hc.analyticSet.image_of_continuous continuous_snd
lemma aemeasurable_hausdorff_zero_fiber
    {X Y : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set X} (hA : MeasurableSet A) {f : X → Y} (hf : Continuous f)
    (μ : Measure Y) [SFinite μ] :
    AEMeasurable (fun y => (μH[0] : Measure X) (A ∩ f ⁻¹' {y})) μ := by
  have heq : (fun y => (μH[0] : Measure X) (A ∩ f ⁻¹' {y})) =
      fun y => ⨆ n : ℕ, if finitePointWitness (A ∩ f ⁻¹' {y}) n then (n : ℝ≥0∞) else 0 := by
    funext y
    rw [← pointCount_eq_hausdorff_zero (hA.inter (hf.measurable (measurableSet_singleton y))),
      pointCount_eq_iSup]
  rw [heq]
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace Y μ) ℝ≥0∞ _ _ _
  apply Measurable.iSup
  intro n
  exact Measurable.ite (nullMeasurableSet_analytic_sfinite μ
    (analytic_finite_fiber_witness hA hf n)) measurable_const measurable_const
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ShrinkingFiberCovers ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma hausdorff_zero_fiber_le_liminf_cover
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    (A : Set X) (f : X → Y) (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (T : ℕ → ℕ → Set X) (hT : ∀ n k, ediam (T n k) ≤ r n)
    (hcover : ∀ n, A ⊆ ⋃ k, T n k) (y : Y) :
    (μH[0] : Measure X) (A ∩ f ⁻¹' {y}) ≤
      liminf (fun n => ∑' k, if y ∈ closure (f '' T n k) then (1 : ℝ≥0∞) else 0) atTop := by
  classical
  let I (n : ℕ) := {k : ℕ | (A ∩ f ⁻¹' {y} ∩ T n k).Nonempty}
  let S (n : ℕ) (k : I n) := A ∩ f ⁻¹' {y} ∩ T n k.val
  have hS : ∀ n k, ediam (S n k) ≤ r n := fun n k =>
    (ediam_mono inter_subset_right).trans (hT n k.val)
  have hcov : ∀ n, A ∩ f ⁻¹' {y} ⊆ ⋃ k : I n, S n k := by
    intro n x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover n hx.1)
    exact mem_iUnion.mpr ⟨⟨k, ⟨x, hx, hk⟩⟩, hx, hk⟩
  have h := Measure.hausdorffMeasure_le_liminf_tsum 0 (A ∩ f ⁻¹' {y}) r hr S
    (.of_forall hS) (.of_forall hcov)
  simp only [ENNReal.rpow_zero] at h
  apply h.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  apply Eventually.of_forall
  intro n
  rw [show (∑' _ : I n, (1 : ℝ≥0∞)) = ∑' k, (I n).indicator (fun _ => (1 : ℝ≥0∞)) k from
    tsum_subtype (I n) (fun _ => (1 : ℝ≥0∞))]
  apply ENNReal.tsum_le_tsum
  intro k
  simp only [indicator_apply]
  split_ifs with hk hy
  · exact le_rfl
  · obtain ⟨x, hx, hxT⟩ := hk
    have hfxy : f x = y := hx.2
    exact False.elim (hy (subset_closure ⟨x, hxT, hfxy⟩))
  · exact zero_le
  · exact zero_le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SmallHausdorffCovers ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma iSup_nonempty_ediam {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (S : Set X) :
    (⨆ _ : S.Nonempty, ediam S) = ediam S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · simp only [iSup_pos hS]
lemma exists_small_hausdorff_cover {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : (μH[1] : Measure X) A < ∞)
    (r ε : ℝ≥0∞) (hr : 0 < r) (hε : 0 < ε) :
    ∃ T : ℕ → Set X, A ⊆ ⋃ k, T k ∧ (∀ k, ediam (T k) ≤ r) ∧
      (∑' k, ediam (T k)) < (μH[1] : Measure X) A + ε := by
  have hle : (⨅ (T : ℕ → Set X) (_ : A ⊆ ⋃ k, T k) (_ : ∀ k, ediam (T k) ≤ r),
      ∑' k, ⨆ _ : (T k).Nonempty, ediam (T k) ^ (1 : ℝ)) ≤ (μH[1] : Measure X) A := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  have hlt := hle.trans_lt (ENNReal.lt_add_right hA.ne hε.ne')
  simp only [iInf_lt_iff] at hlt
  obtain ⟨T, hc, hd, hcost⟩ := hlt
  refine ⟨T, hc, hd, ?_⟩
  simpa only [ENNReal.rpow_one, iSup_nonempty_ediam] using hcost
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzFiberIntegralBound ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma lipschitz_fiber_integral_le
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : (μH[1] : Measure X) A < ∞)
    (L : ℝ≥0) (f : X → ℝ) (hf : LipschitzWith L f) :
    (∫⁻ y, (μH[0] : Measure X) (A ∩ f ⁻¹' {y})) ≤
      (L : ℝ≥0∞) * (μH[1] : Measure X) A := by
  let ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / (n + 1 : ℝ))
  have hε : ∀ n, 0 < ε n := fun n => ENNReal.ofReal_pos.mpr (by positivity)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose T hcover hdiam hcost using fun n =>
    exists_small_hausdorff_cover A hA (ε n) (ε n) (hε n) (hε n)
  let g : ℕ → ℝ → ℝ≥0∞ := fun n y =>
    ∑' k, if y ∈ closure (f '' T n k) then 1 else 0
  have hgm : ∀ n, Measurable (g n) := by
    intro n
    apply Measurable.tsum
    intro k
    exact Measurable.ite isClosed_closure.measurableSet measurable_const measurable_const
  have hgint : ∀ n, (∫⁻ y, g n y) ≤
      (L : ℝ≥0∞) * ((μH[1] : Measure X) A + ε n) := by
    intro n
    calc
      (∫⁻ y, g n y) = ∑' k, volume (closure (f '' T n k)) := by
        rw [show g n = fun y => ∑' k, (closure (f '' T n k)).indicator
          (fun _ => (1 : ℝ≥0∞)) y by rfl]
        rw [lintegral_tsum (fun k => measurable_const.indicator
          isClosed_closure.measurableSet |>.aemeasurable)]
        simp only [lintegral_indicator isClosed_closure.measurableSet, lintegral_one,
          Measure.restrict_apply_univ]
      _ ≤ ∑' k, (L : ℝ≥0∞) * ediam (T n k) := by
        apply ENNReal.tsum_le_tsum
        intro k
        exact (Real.volume_le_diam _).trans ((ediam_closure _).le.trans (hf.ediam_image_le _))
      _ = (L : ℝ≥0∞) * ∑' k, ediam (T n k) := ENNReal.tsum_mul_left
      _ ≤ (L : ℝ≥0∞) * ((μH[1] : Measure X) A + ε n) := by
        gcongr
        exact (hcost n).le
  have hb : (∫⁻ y, (μH[0] : Measure X) (A ∩ f ⁻¹' {y})) ≤
      liminf (fun n => ∫⁻ y, g n y) atTop :=
    (lintegral_mono (hausdorff_zero_fiber_le_liminf_cover A f ε hεlim T hdiam hcover)).trans
      (lintegral_liminf_le hgm)
  apply hb.trans
  have ht : Tendsto (fun n => (L : ℝ≥0∞) * ((μH[1] : Measure X) A + ε n)) atTop
      (𝓝 ((L : ℝ≥0∞) * (μH[1] : Measure X) A)) := by
    simpa only [add_zero] using
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hεlim) (Or.inr ENNReal.coe_ne_top)
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (.of_forall hgint)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzCoareaProof ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma planarLipschitzFiberCoarea : PlanarLipschitzFiberCoarea := by
  intro A hA hfin L f hf
  exact ⟨aemeasurable_hausdorff_zero_fiber hA hf.continuous volume,
    lipschitz_fiber_integral_le A hfin L f hf⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Geometry.StableBernstein.Model ===
section
noncomputable section
namespace StableBernstein.W02
open MeasureTheory Manifold Bundle
open scoped Bundle ContDiff
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
public def scalarDifferential (η : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (NormedSpace.fromTangentSpace (η x)).toContinuousLinearMap.comp
    (mfderiv I 𝓘(ℝ, ℝ) η x)
public def differentialEnergy (η : M → ℝ) (x : M) : ℝ :=
  ‖(scalarDifferential I η x)‖ ^ 2
public def IsSmoothCompactTest (η : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ η ∧ HasCompactSupport η
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [MeasurableSpace M]
public def IntrinsicStability (μ : Measure M) (V : M → ℝ) : Prop :=
  ∀ η : M → ℝ, IsSmoothCompactTest I η →
    (∫ x, V x * η x ^ 2 ∂μ) ≤ ∫ x, differentialEnergy I η x ∂μ
end StableBernstein.W02
namespace StableBernstein.W01
open scoped ContDiff
open Manifold
public abbrev E6 := EuclideanSpace ℝ (Fin 6)
public abbrev E7 := EuclideanSpace ℝ (Fin 7)
public abbrev I6 := 𝓘(ℝ, E6)
public abbrev I7 := 𝓘(ℝ, E7)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E6 M]
public abbrev coordinateTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I6 x) :=
  inferInstanceAs (NormedAddCommGroup E6)
local instance (x : M) : NormedAddCommGroup (TangentSpace I6 x) := coordinateTangentNorm x
public abbrev coordinateTangentNormedSpace (x : M) : NormedSpace ℝ (TangentSpace I6 x) :=
  inferInstanceAs (NormedSpace ℝ E6)
local instance (x : M) : NormedSpace ℝ (TangentSpace I6 x) := coordinateTangentNormedSpace x
public structure SmoothImmersion (F : M → E7) : Prop where
  smooth : ContMDiff I6 I7 ∞ F
  injective_differential (x : M) : Function.Injective (mfderiv I6 I7 F x)
public def differential (F : M → E7) (x : M) : TangentSpace I6 x →L[ℝ] E7 :=
  (NormedSpace.fromTangentSpace (F x)).toContinuousLinearMap.comp (mfderiv I6 I7 F x)
lemma SmoothImmersion.differential_injective {F : M → E7} (hF : SmoothImmersion F)
    (x : M) : Function.Injective (differential F x) :=
  (NormedSpace.fromTangentSpace (F x)).injective.comp (hF.injective_differential x)
public structure GlobalUnitNormal (F ν : M → E7) : Prop where
  smooth : ContMDiff I6 I7 ∞ ν
  unit (x : M) : ‖ν x‖ = 1
  orthogonal (x : M) (v : TangentSpace I6 x) :
    inner ℝ (ν x) (differential F x v) = 0
public def inducedMetric (F : M → E7) (x : M) (v w : TangentSpace I6 x) : ℝ :=
  inner ℝ (differential F x v) (differential F x w)
public def inducedMetricBilinear (F : M → E7) (x : M) :
    TangentSpace I6 x →L[ℝ] TangentSpace I6 x →L[ℝ] ℝ :=
  (innerSL ℝ (E := E7)).bilinearComp (differential F x) (differential F x)
lemma inducedMetricBilinear_apply (F : M → E7) (x : M) (v w : TangentSpace I6 x) :
    inducedMetricBilinear F x v w = inducedMetric F x v w := rfl
lemma inducedMetric_symm (F : M → E7) (x : M) (v w : TangentSpace I6 x) :
    inducedMetric F x v w = inducedMetric F x w v := real_inner_comm _ _
lemma inducedMetric_self_eq_norm_sq (F : M → E7) (x : M) (v : TangentSpace I6 x) :
    inducedMetric F x v v = ‖differential F x v‖ ^ 2 := real_inner_self_eq_norm_sq _
lemma SmoothImmersion.inducedMetric_pos {F : M → E7} (hF : SmoothImmersion F)
    (x : M) (v : TangentSpace I6 x) (hv : v ≠ 0) : 0 < inducedMetric F x v v := by
  apply real_inner_self_pos.mpr
  intro h
  apply hv
  apply hF.differential_injective x
  simpa using h
public def secondFundamentalForm (F ν : M → E7) (x : M) (v w : TangentSpace I6 x) : ℝ :=
  -inner ℝ (differential ν x v) (differential F x w)
public def secondFundamentalBilinear (F ν : M → E7) (x : M) :
    TangentSpace I6 x →L[ℝ] TangentSpace I6 x →L[ℝ] ℝ :=
  -(innerSL ℝ (E := E7)).bilinearComp (differential ν x) (differential F x)
public def SmoothImmersion.toRiemannianMetric [IsManifold I6 ∞ M]
    {F : M → E7} (hF : SmoothImmersion F) :
    Bundle.RiemannianMetric (fun x : M ↦ TangentSpace I6 x) where
  inner := inducedMetricBilinear F
  symm := inducedMetric_symm F
  pos := hF.inducedMetric_pos
  continuousAt x := by
    change ContinuousAt (fun v : TangentSpace I6 x ↦
      inner ℝ (differential F x v) (differential F x v)) 0
    exact ((differential F x).continuous.inner (differential F x).continuous).continuousAt
  isVonNBounded x := by
    let : FiniteDimensional ℝ (TangentSpace I6 x) := inferInstanceAs (FiniteDimensional ℝ E6)
    apply (NormedSpace.isVonNBounded_iff ℝ).mpr
    obtain ⟨K, _, hK⟩ := (differential F x).toLinearMap.injective_iff_antilipschitz.mp
      (hF.differential_injective x)
    apply (hK.isBounded_preimage (Metric.isBounded_ball (x := (0 : E7)) (r := 1))).subset
    intro v hv
    change inducedMetricBilinear F x v v < 1 at hv
    change differential F x v ∈ Metric.ball (0 : E7) 1
    rw [Metric.mem_ball, dist_zero_right]
    have hv' : ‖differential F x v‖ ^ 2 < 1 := by
      simpa only [inducedMetricBilinear_apply, inducedMetric_self_eq_norm_sq] using hv
    nlinarith [norm_nonneg (differential F x v)]
public def HasInducedRiemannianMetric (F : M → E7)
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I6 x)] : Prop :=
  ∀ (x : M) (v w : TangentSpace I6 x),
    (Bundle.RiemannianBundle.g (E := fun x : M ↦ TangentSpace I6 x)).inner x v w =
      inducedMetric F x v w
lemma SmoothImmersion.hasInducedRiemannianMetric [IsManifold I6 ∞ M]
    {F : M → E7} (hF : SmoothImmersion F) :
    letI : Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I6 x) :=
      ⟨hF.toRiemannianMetric⟩
    HasInducedRiemannianMetric F := by
  intro x v w
  rfl
end StableBernstein.W01
namespace StableBernstein.W18
open Set Metric
variable {X : Type*} [MetricSpace X]
public def ApproximateMidpoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ z : X,
    dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε
theorem approximate_dyadic_split (hm : ApproximateMidpoints X) (x y : X) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ z : X,
      dist x z ≤ (1 - (1 / 2 : ℝ) ^ n) * dist x y + ε ∧
      dist z y ≤ (1 / 2 : ℝ) ^ n * dist x y + ε := by
  induction n with
  | zero =>
      intro ε hε
      refine ⟨x, ?_, ?_⟩ <;> simp only [pow_zero, sub_self, zero_mul, one_mul, dist_self] <;>
        linarith
  | succ n ih =>
      intro ε hε
      obtain ⟨z, hxz, hzy⟩ := ih (ε / 4) (by linarith)
      obtain ⟨w, hzw, hwy⟩ := hm z y (ε / 4) (by linarith)
      refine ⟨w, ?_, ?_⟩
      · have ht := dist_triangle x z w
        rw [pow_succ]
        nlinarith
      · rw [pow_succ]
        nlinarith
theorem compact_closedBall_extend [LocallyCompactSpace X]
    (hm : ApproximateMidpoints X) {x : X} {r : ℝ} (hr : 0 < r)
    (hc : IsCompact (closedBall x r)) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (closedBall x (r + δ)) := by
  obtain ⟨τ, hτ, hcompact⟩ := hc.exists_isCompact_cthickening
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hτ (mul_pos (by norm_num : (0 : ℝ) < 4) hr))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let q : ℝ := (1 / 2 : ℝ) ^ n
  have hq : 0 < q := pow_pos (by norm_num) n
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hqr : q * r < τ / 4 := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hr)).1 hn
    dsimp [q]
    nlinarith
  let δ : ℝ := q * r / 4
  have hδ : 0 < δ := div_pos (mul_pos hq hr) (by norm_num)
  have hδeq : 4 * δ = q * r := by dsimp [δ]; ring
  refine ⟨δ, hδ, hcompact.of_isClosed_subset isClosed_closedBall ?_⟩
  intro y hy
  have hy' : dist x y ≤ r + δ := mem_closedBall'.1 hy
  obtain ⟨z, hxz, hzy⟩ := approximate_dyadic_split hm x y n δ hδ
  change dist x z ≤ (1 - q) * dist x y + δ at hxz
  change dist z y ≤ q * dist x y + δ at hzy
  have hxmul := mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hq1)
  have hymul := mul_le_mul_of_nonneg_left hy' hq.le
  have hqδ := mul_le_mul_of_nonneg_right hq1 hδ.le
  have hqδ0 := mul_nonneg hq.le hδ.le
  have hz : z ∈ closedBall x r := mem_closedBall'.2 (by nlinarith)
  have hdist : dist z y ≤ τ := by nlinarith
  exact mem_cthickening_of_dist_le y z τ (closedBall x r) hz
    (by simpa only [dist_comm] using hdist)
theorem totallyBounded_closedBall_of_compact_smaller
    (hm : ApproximateMidpoints X) {x : X} {r : ℝ} (hr : 0 < r)
    (hsmall : ∀ s : ℝ, s < r → IsCompact (closedBall x s)) :
    TotallyBounded (closedBall x r) := by
  apply Metric.totallyBounded_iff.2
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 8) hr))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let q : ℝ := (1 / 2 : ℝ) ^ n
  have hq : 0 < q := pow_pos (by norm_num) n
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hqr : q * r < ε / 8 := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hr)).1 hn
    dsimp [q]
    nlinarith
  let s : ℝ := r - q * r / 2
  have hs : s < r := by dsimp [s]; nlinarith [mul_pos hq hr]
  obtain ⟨t, _, ht, hcover⟩ := (hsmall s hs).finite_cover_balls (by linarith : 0 < ε / 2)
  refine ⟨t, ht, ?_⟩
  intro y hy
  have hy' : dist x y ≤ r := mem_closedBall'.1 hy
  have hδ : 0 < q * r / 4 := div_pos (mul_pos hq hr) (by norm_num)
  obtain ⟨z, hxz, hzy⟩ := approximate_dyadic_split hm x y n (q * r / 4) hδ
  change dist x z ≤ (1 - q) * dist x y + q * r / 4 at hxz
  change dist z y ≤ q * dist x y + q * r / 4 at hzy
  have hxmul := mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hq1)
  have hymul := mul_le_mul_of_nonneg_left hy' hq.le
  have hz : z ∈ closedBall x s := by
    apply mem_closedBall'.2
    dsimp [s]
    nlinarith [mul_pos hq hr]
  have hnear : dist y z < ε / 2 := by
    rw [dist_comm]
    nlinarith
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ t, z ∈ ball w (ε / 2) := by
    obtain ⟨w, hw⟩ := mem_iUnion.1 (hcover hz)
    obtain ⟨hwt, hwz⟩ := mem_iUnion.1 hw
    exact ⟨w, hwt, hwz⟩
  refine mem_iUnion.2 ⟨w, mem_iUnion.2 ⟨hw, ?_⟩⟩
  apply mem_ball.2
  have hzw : dist z w < ε / 2 := mem_ball.1 hwz
  have htri := dist_triangle y z w
  linarith
theorem compact_closedBall_of_compact_smaller [CompleteSpace X]
    (hm : ApproximateMidpoints X) {x : X} {r : ℝ} (hr : 0 < r)
    (hsmall : ∀ s : ℝ, s < r → IsCompact (closedBall x s)) :
    IsCompact (closedBall x r) :=
  isCompact_iff_totallyBounded_isComplete.2
    ⟨totallyBounded_closedBall_of_compact_smaller hm hr hsmall,
      isClosed_closedBall.isComplete⟩
theorem properSpace_of_complete_locallyCompact_approximateMidpoints
    [CompleteSpace X] [LocallyCompactSpace X] (hm : ApproximateMidpoints X) :
    ProperSpace X := by
  constructor
  intro x r
  by_contra hbad
  let S : Set ℝ := {s | IsCompact (closedBall x s)}
  obtain ⟨r₀, hr₀, hc₀⟩ := Metric.exists_isCompact_closedBall x
  have hne : S.Nonempty := ⟨r₀, hc₀⟩
  have hb : BddAbove S := by
    refine ⟨r, ?_⟩
    intro s hs
    by_contra hnot
    have hrs : r ≤ s := (lt_of_not_ge hnot).le
    exact hbad (hs.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hrs))
  let R : ℝ := sSup S
  have hR : 0 < R := lt_of_lt_of_le hr₀ (le_csSup hb hc₀)
  have hcR : IsCompact (closedBall x R) := by
    apply compact_closedBall_of_compact_smaller hm hR
    intro s hs
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup hne hs
    exact ht.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hst.le)
  obtain ⟨δ, hδ, hcδ⟩ := compact_closedBall_extend hm hR hcR
  have hle : R + δ ≤ R := le_csSup hb hcδ
  linarith
end StableBernstein.W18
namespace StableBernstein.W04
open Set MeasureTheory
theorem exists_half_speed_integral (v : ℝ → ℝ) (hv : Continuous v)
    (hn : ∀ t, 0 ≤ v t) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      (∫ s in Icc 0 t, v s) = (∫ s in Icc 0 1, v s) / 2 := by
  have hp : ContinuousOn (fun t => ∫ s in Icc 0 t, v s) (Icc (0 : ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_Icc hv.integrableOn_Icc
  have hnonneg : 0 ≤ ∫ s in Icc (0 : ℝ) 1, v s := integral_nonneg hn
  have hzero : (∫ s in Icc (0 : ℝ) 0, v s) = 0 := by simp
  have htarget : (∫ s in Icc (0 : ℝ) 1, v s) / 2 ∈
      Icc (∫ s in Icc (0 : ℝ) 0, v s) (∫ s in Icc (0 : ℝ) 1, v s) := by
    rw [hzero]
    constructor <;> linarith
  exact intermediate_value_Icc zero_le_one hp htarget
end StableBernstein.W04
namespace StableBernstein.W01
section
open scoped ContDiff Bundle
open Manifold
section
variable {M : Type*} [MetricSpace M] [ChartedSpace E6 M] [IsManifold I6 ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I6 x)]
public structure CompleteInducedMetric (F : M → E7) : Prop where
  metric_induced : HasInducedRiemannianMetric F
  metric_smooth : IsContMDiffRiemannianBundle I6 ∞ E6 (fun x : M ↦ TangentSpace I6 x)
  distance_is_path_length : IsRiemannianManifold I6 M
  complete : CompleteSpace M
lemma CompleteInducedMetric.edist_eq {F : M → E7} (h : CompleteInducedMetric F)
    (x y : M) : edist x y = riemannianEDist I6 x y :=
  h.distance_is_path_length.out x y
public instance tangentFiniteDimensional (x : M) : FiniteDimensional ℝ (TangentSpace I6 x) :=
  inferInstanceAs (FiniteDimensional ℝ E6)
end
variable {M : Type*} [MetricSpace M] [ChartedSpace E6 M] [manifold : IsManifold I6 ∞ M]
  [riemannian : Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I6 x)]
local instance tangentCompleteSpace (x : M) : CompleteSpace (TangentSpace I6 x) :=
  FiniteDimensional.complete ℝ (TangentSpace I6 x)
omit manifold riemannian in
lemma tangent_dimension [IsManifold I6 ∞ M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I6 x)]
    (x : M) : Module.finrank ℝ (TangentSpace I6 x) = 6 :=
  finrank_euclideanSpace_fin
public def tangentOrthonormalBasis (x : M) : OrthonormalBasis (Fin 6) ℝ (TangentSpace I6 x) :=
  (stdOrthonormalBasis ℝ (TangentSpace I6 x)).reindex (finCongr (tangent_dimension x))
public def shapeOperator (F ν : M → E7) (x : M) :
    TangentSpace I6 x →L[ℝ] TangentSpace I6 x :=
  InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) (secondFundamentalBilinear F ν x)
public def meanCurvatureTrace (F ν : M → E7) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I6 x) (shapeOperator F ν x).toLinearMap
public def Minimal (F ν : M → E7) : Prop := ∀ x, meanCurvatureTrace F ν x = 0
public def curvatureNormSqInBasis (F ν : M → E7) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I6 x)) : ℝ :=
  ∑ i, ∑ j, secondFundamentalForm F ν x (b i) (b j) ^ 2
public def curvatureNormSq (F ν : M → E7) (x : M) : ℝ :=
  curvatureNormSqInBasis F ν x (tangentOrthonormalBasis x)
end
open scoped ContDiff Topology
open Manifold Bundle ContinuousLinearMap
section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E6 M] [IsManifold I6 ∞ M]
local instance smoothPullbackTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I6 x) :=
  inferInstanceAs (NormedAddCommGroup E6)
local instance smoothPullbackTangentNormedSpace (x : M) : NormedSpace ℝ (TangentSpace I6 x) :=
  inferInstanceAs (NormedSpace ℝ E6)
public def differentialPairingBilinear (F G : M → E7) (x : M) :
    TangentSpace I6 x →L[ℝ] TangentSpace I6 x →L[ℝ] ℝ :=
  (innerSL ℝ (E := E7)).bilinearComp (differential F x) (differential G x)
lemma contMDiff_differentialPairing (F G : M → E7)
    (hF : ContMDiff I6 I7 ∞ F) (hG : ContMDiff I6 I7 ∞ G) :
    ContMDiff I6 (I6.prod 𝓘(ℝ, E6 →L[ℝ] E6 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E6 →L[ℝ] E6 →L[ℝ] ℝ) x
        (differentialPairingBilinear F G x)) := by
  intro x₀
  rw [contMDiffAt_section]
  simp only [hom_trivializationAt_apply]
  let DF := inTangentCoordinates I6 I7 id F (mfderiv I6 I7 F) x₀
  let DG := inTangentCoordinates I6 I7 id G (mfderiv I6 I7 G) x₀
  have hDF : ContMDiffAt I6 𝓘(ℝ, E6 →L[ℝ] E7) ∞ DF x₀ :=
    (hF x₀).mfderiv_const (by simp)
  have hDG : ContMDiffAt I6 𝓘(ℝ, E6 →L[ℝ] E7) ∞ DG x₀ :=
    (hG x₀).mfderiv_const (by simp)
  let realInner : E7 →L[ℝ] E7 →L[ℝ] ℝ := innerSL ℝ
  have hB : ContMDiffAt I6 𝓘(ℝ, E6 →L[ℝ] E6 →L[ℝ] ℝ) ∞
      (fun x ↦ realInner.bilinearComp (DF x) (DG x)) x₀ := by
    convert (hDG.clm_precomp (F₃ := ℝ)).clm_comp
      ((contMDiffAt_const (c := realInner)).clm_comp hDF) using 1
    ext x v w
    rfl
  apply hB.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E6 (TangentSpace I6 (M := M)) x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E6 (TangentSpace I6 (M := M)) x₀)] with x hx
  ext v w
  rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ _)]
  simp [realInner, DF, DG, inTangentCoordinates, inCoordinates, differentialPairingBilinear, differential,
    NormedSpace.fromTangentSpace]
  exact congrArg₂ (fun (u z : TangentSpace I6 x) =>
      inner ℝ (differential F x u) (differential G x z))
    (Trivialization.symmL_apply (R := ℝ) _ hx v).symm
    (Trivialization.symmL_apply (R := ℝ) _ hx w).symm
lemma contMDiff_inducedMetricBilinear (F : M → E7) (hF : ContMDiff I6 I7 ∞ F) :
    ContMDiff I6 (I6.prod 𝓘(ℝ, E6 →L[ℝ] E6 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E6 →L[ℝ] E6 →L[ℝ] ℝ) x (inducedMetricBilinear F x)) :=
  contMDiff_differentialPairing F F hF hF
end
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E6 M] [IsManifold I6 ∞ M]
open scoped Bundle
lemma HasInducedRiemannianMetric.isContMDiffRiemannianBundle
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I6 x)]
    {F : M → E7} (hmetric : HasInducedRiemannianMetric F) (hF : SmoothImmersion F) :
    IsContMDiffRiemannianBundle I6 ∞ E6 (fun x : M ↦ TangentSpace I6 x) :=
  ⟨inducedMetricBilinear F, contMDiff_inducedMetricBilinear F hF.smooth, hmetric⟩
end StableBernstein.W01
namespace StableBernstein.W04
open Manifold MeasureTheory Set Filter
open scoped Bundle ContDiff ENNReal NNReal Topology
open W01
variable {M : Type*} [MetricSpace M] [ChartedSpace E6 M] [IsManifold I6 ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I6 x)]
theorem induced_continuousRiemannianBundle {F : M → E7} (hg : CompleteInducedMetric F) :
    IsContinuousRiemannianBundle E6 (fun x : M ↦ TangentSpace I6 x) := by
  obtain ⟨g, hcont, heq⟩ := hg.metric_smooth.exists_contMDiff
  exact ⟨⟨g, hcont.continuous, heq⟩⟩
theorem continuous_intrinsic_speed {F : M → E7} (hg : CompleteInducedMetric F)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I6 1 γ) :
    Continuous (fun t => ‖mfderiv 𝓘(ℝ, ℝ) I6 γ t (1 : ℝ)‖) := by
  let := induced_continuousRiemannianBundle hg
  have hsection : Continuous (fun t : ℝ =>
      (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun t : ℝ =>
      (⟨γ t, mfderiv 𝓘(ℝ, ℝ) I6 γ t (1 : ℝ)⟩ : TangentBundle I6 M)) :=
    (hγ.continuous_tangentMap le_rfl).comp hsection
  have hi : Continuous (fun t => inner ℝ
      (mfderiv 𝓘(ℝ, ℝ) I6 γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I6 γ t (1 : ℝ))) :=
    hv.inner_bundle hv
  simpa only [norm_eq_sqrt_real_inner, Function.comp_def] using Real.continuous_sqrt.comp hi
theorem pathELength_eq_ofReal_speed_integral {F : M → E7} (hg : CompleteInducedMetric F)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I6 1 γ) (a b : ℝ) :
    pathELength I6 γ a b = ENNReal.ofReal
      (∫ t in Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) I6 γ t (1 : ℝ)‖) := by
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  simp_rw [← ofReal_norm]
  exact (ofReal_integral_eq_lintegral_ofReal
    (continuous_intrinsic_speed hg hγ).integrableOn_Icc
    (Eventually.of_forall fun _ => norm_nonneg _)).symm
theorem induced_approximateMidpoints {F : M → E7} (hg : CompleteInducedMetric F) :
    W18.ApproximateMidpoints M := by
  intro x y ε hε
  have hpositive : 0 < dist x y + ε := add_pos_of_nonneg_of_pos dist_nonneg hε
  have hr : riemannianEDist I6 x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← hg.edist_eq, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hpositive).mpr (by linarith)
  obtain ⟨γ, hx, hy, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr (show (0 : ℝ) < 1 from zero_lt_one)
  let v : ℝ → ℝ := fun t => ‖mfderiv 𝓘(ℝ, ℝ) I6 γ t (1 : ℝ)‖
  let L : ℝ → ℝ → ℝ := fun a b => ∫ t in Icc a b, v t
  have hv : Continuous v := continuous_intrinsic_speed hg hγ
  have hvnonneg : ∀ t, 0 ≤ v t := fun _ => norm_nonneg _
  have hLnonneg (a b : ℝ) : 0 ≤ L a b := integral_nonneg hvnonneg
  have hlength (a b : ℝ) : pathELength I6 γ a b = ENNReal.ofReal (L a b) :=
    pathELength_eq_ofReal_speed_integral hg hγ a b
  obtain ⟨t, ht, hhalf⟩ := exists_half_speed_integral v hv hvnonneg
  change L 0 t = L 0 1 / 2 at hhalf
  have htotal : L 0 1 < dist x y + ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hpositive).mp
    simpa only [hlength] using hlen
  have hadd := pathELength_add (I := I6) (γ := γ) ht.1 ht.2
  rw [hlength 0 t, hlength t 1, hlength 0 1,
    ← ENNReal.ofReal_add (hLnonneg 0 t) (hLnonneg t 1)] at hadd
  have haddReal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_ofReal (add_nonneg (hLnonneg 0 t) (hLnonneg t 1)),
    ENNReal.toReal_ofReal (hLnonneg 0 1)] at haddReal
  have hleft := riemannianEDist_le_pathELength hγ.contMDiffOn hx rfl ht.1
  have hright := riemannianEDist_le_pathELength hγ.contMDiffOn rfl hy ht.2
  rw [← hg.edist_eq, edist_dist, hlength 0 t] at hleft
  rw [← hg.edist_eq, edist_dist, hlength t 1] at hright
  have hleftReal := (ENNReal.ofReal_le_ofReal_iff (hLnonneg 0 t)).mp hleft
  have hrightReal := (ENNReal.ofReal_le_ofReal_iff (hLnonneg t 1)).mp hright
  refine ⟨γ t, ?_, ?_⟩ <;> linarith
theorem induced_properSpace {F : M → E7} (hg : CompleteInducedMetric F) : ProperSpace M := by
  let : CompleteSpace M := hg.complete
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E6 M
  exact W18.properSpace_of_complete_locallyCompact_approximateMidpoints
    (induced_approximateMidpoints hg)
end StableBernstein.W04
namespace StableBernstein.W03
open Manifold Set Bundle
open scoped ContDiff Topology Bundle
open StableBernstein.W01
theorem edist_lt_top_of_preconnected {X : Type*} [PseudoEMetricSpace X]
    [PreconnectedSpace X] (x y : X) : edist x y < ⊤ := by
  have hcl : IsClopen (Metric.eball y ⊤) :=
    ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
  have hall : Metric.eball y ⊤ = univ :=
    hcl.eq_univ ⟨y, Metric.mem_eball_self (by simp)⟩
  have hx : x ∈ Metric.eball y ⊤ := by rw [hall]; trivial
  exact hx
open StableBernstein.W01
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E6 M]
  [IsManifold I6 ∞ M] [hausdorff : T2Space M] [preconnected : PreconnectedSpace M]
omit hausdorff preconnected in
theorem inducedRiemannianBundle_continuous [T2Space M] [PreconnectedSpace M]
    {F : M → E7} (hF : SmoothImmersion F) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
    IsContinuousRiemannianBundle E6 (fun x : M ↦ TangentSpace I6 x) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
  exact ⟨inducedMetricBilinear F,
    (contMDiff_inducedMetricBilinear F hF.smooth).continuous, fun _ _ _ ↦ rfl⟩
public abbrev canonicalInducedMetricSpace {F : M → E7} (hF : SmoothImmersion F) : MetricSpace M := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E6 M
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E6 (fun x : M ↦ TangentSpace I6 x) :=
    inducedRiemannianBundle_continuous hF
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I6 M
  exact EMetricSpace.toMetricSpace (fun x y ↦ (edist_lt_top_of_preconnected x y).ne)
theorem canonicalInducedMetricSpace_edist {F : M → E7} (hF : SmoothImmersion F) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
    letI : MetricSpace M := canonicalInducedMetricSpace hF
    ∀ x y : M, edist x y = riemannianEDist I6 x y := by
  intro x y
  rfl
theorem canonicalInducedMetricSpace_isRiemannian {F : M → E7} (hF : SmoothImmersion F) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
    letI : MetricSpace M := canonicalInducedMetricSpace hF
    IsRiemannianManifold I6 M := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
  let : MetricSpace M := canonicalInducedMetricSpace hF
  exact ⟨canonicalInducedMetricSpace_edist hF⟩
public def CanonicallyCompleteInducedMetric {F : M → E7} (hF : SmoothImmersion F) : Prop :=
  letI : MetricSpace M := canonicalInducedMetricSpace hF
  CompleteSpace M
theorem completeInducedMetric_of_canonical_complete {F : M → E7} (hF : SmoothImmersion F)
    (hcomplete : CanonicallyCompleteInducedMetric hF) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
    letI : MetricSpace M := canonicalInducedMetricSpace hF
    CompleteInducedMetric F := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
  let : MetricSpace M := canonicalInducedMetricSpace hF
  exact ⟨hF.hasInducedRiemannianMetric,
    hF.hasInducedRiemannianMetric.isContMDiffRiemannianBundle hF,
    canonicalInducedMetricSpace_isRiemannian hF, hcomplete⟩
end StableBernstein.W03
namespace StableBernstein
open scoped ContDiff Bundle
open Manifold
universe u
open W01 W02
public def FullConclusion {M : Type*} [TopologicalSpace M] [ChartedSpace E6 M]
    (F ν : M → E7) : Prop :=
  (∀ (x : M) (v w : TangentSpace I6 x), secondFundamentalForm F ν x v w = 0) ∧
  ∃ P : AffineSubspace ℝ E7,
    Module.finrank ℝ P.direction = 6 ∧ Set.range F = (P : Set E7)
end StableBernstein
namespace StableBernstein.W02
section
open MeasureTheory Manifold Matrix
open scoped Bundle ContDiff ENNReal
open StableBernstein.W01
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace E6 M] [IsManifold I6 ∞ M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I6 x)]
public def inverseChartBasisVector (x : M) (y : E6) (i : Fin 6) :
    TangentSpace I6 ((extChartAt I6 x).symm y) :=
  mfderiv I6 I6 (extChartAt I6 x).symm y
    ((NormedSpace.fromTangentSpace y).symm (EuclideanSpace.single i 1))
public def chartMetricMatrix (F : M → E7) (x : M) (y : E6) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => inducedMetric F ((extChartAt I6 x).symm y)
    (inverseChartBasisVector x y i) (inverseChartBasisVector x y j)
public def chartVolumeDensity (F : M → E7) (x : M) (y : E6) : ℝ :=
  Real.sqrt (Matrix.det (chartMetricMatrix F x y))
end
open MeasureTheory Manifold Bundle Set Filter
open scoped Bundle ContDiff Topology ENNReal
section
open StableBernstein.W01
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace E6 M] [IsManifold I6 ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I6 x)]
public def chartInverseExtension (x : M) : E6 → M := by
  classical
  exact (extChartAt I6 x).target.piecewise (extChartAt I6 x).symm (fun _ => x)
public def chartRiemannianMeasure (F : M → E7) (x : M) : Measure M :=
  Measure.map (chartInverseExtension x)
    ((volume.restrict (extChartAt I6 x).target).withDensity
      (fun y => ENNReal.ofReal (chartVolumeDensity F x y)))
end
open StableBernstein.W01
variable {M : Type*} [MetricSpace M] [measurable : MeasurableSpace M] [borel : BorelSpace M]
  [ChartedSpace E6 M] [manifold : IsManifold I6 ∞ M]
  [riemannian : RiemannianBundle (fun x : M => TangentSpace I6 x)]
  [SecondCountableTopology M] [Nonempty M]
omit measurable borel manifold riemannian in
lemma exists_countable_chart_cover [MeasurableSpace M] [BorelSpace M]
    [IsManifold I6 ∞ M] [RiemannianBundle (fun x : M => TangentSpace I6 x)] :
    ∃ c : ℕ → M, (⋃ n, (extChartAt I6 (c n)).source) = univ := by
  obtain ⟨s, hsc, hsU⟩ := countable_cover_nhds
    (fun x : M => (isOpen_extChartAt_source (I := I6) x).mem_nhds (mem_extChartAt_source x))
  have hsne : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hsU
    exact Set.empty_ne_univ (by simpa using hsU)
  obtain ⟨c, hc⟩ := hsc.exists_eq_range hsne
  refine ⟨c, ?_⟩
  simpa only [hc, biUnion_range] using hsU
public def volumeChartCenters : ℕ → M := Classical.choose (exists_countable_chart_cover (M := M))
public def volumeChartPiece (n : ℕ) : Set M :=
  disjointed (fun n => (extChartAt I6 (volumeChartCenters (M := M) n)).source) n
public def riemannianVolume (F : M → E7) : Measure M :=
  Measure.sum (fun n => (chartRiemannianMeasure F (volumeChartCenters n)).restrict (volumeChartPiece n))
end StableBernstein.W02
namespace StableBernstein
open Manifold
open scoped ContDiff Bundle
open W01 W02
universe u
public def RiemannianGeometricStability {M : Type u}
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E6 M] [IsManifold I6 ∞ M]
    [SecondCountableTopology M] [Nonempty M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I6 x)]
    (F ν : M → E7) : Prop :=
  IntrinsicStability I6 (riemannianVolume F) (curvatureNormSq F ν)
end StableBernstein
open Manifold Bundle
open scoped ContDiff Bundle
namespace StableBernstein
open W01 W02 W03
universe u
theorem secondCountable_of_complete_induced_metric
    {M : Type u} [MetricSpace M] [ChartedSpace E6 M] [IsManifold I6 ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I6 x)]
    {F : M → E7} (hmetric : CompleteInducedMetric F) : SecondCountableTopology M := by
  let : ProperSpace M := W04.induced_properSpace hmetric
  infer_instance
theorem canonical_complete_secondCountable
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E6 M] [IsManifold I6 ∞ M] [PreconnectedSpace M]
    {F : M → E7} (hF : SmoothImmersion F)
    (hc : CanonicallyCompleteInducedMetric hF) : SecondCountableTopology M := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
  let : MetricSpace M := canonicalInducedMetricSpace hF
  exact secondCountable_of_complete_induced_metric
    (completeInducedMetric_of_canonical_complete hF hc)
public def IntrinsicStableBernstein : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace E6 M] [IsManifold I6 ∞ M] [Nonempty M] [ConnectedSpace M]
    (F ν : M → E7) (hF : SmoothImmersion F)
    (hc : CanonicallyCompleteInducedMetric hF),
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I6 x) := ⟨hF.toRiemannianMetric⟩
    letI : MetricSpace M := canonicalInducedMetricSpace hF
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    letI : SecondCountableTopology M := canonical_complete_secondCountable hF hc
    GlobalUnitNormal F ν → Minimal F ν → RiemannianGeometricStability F ν →
      FullConclusion F ν
end StableBernstein
end
end


-- === MOD: OAI.Geometry.StableBernstein.Geometry.Geometry ===
section
noncomputable section
open scoped ContDiff
open Manifold
namespace StableBernstein.W01
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E6 M]
local instance (x : M) : NormedAddCommGroup (TangentSpace I6 x) := coordinateTangentNorm x
local instance (x : M) : NormedSpace ℝ (TangentSpace I6 x) := coordinateTangentNormedSpace x
lemma source_dimension : Module.finrank ℝ E6 = 6 := finrank_euclideanSpace_fin
lemma ambient_dimension : Module.finrank ℝ E7 = 7 := finrank_euclideanSpace_fin
lemma SmoothImmersion.mdifferentiable {F : M → E7} (hF : SmoothImmersion F) :
    MDifferentiable I6 I7 F := hF.smooth.mdifferentiable (by simp)
lemma inducedMetric_nonneg (F : M → E7) (x : M) (v : TangentSpace I6 x) :
    0 ≤ inducedMetric F x v v := real_inner_self_nonneg
lemma inducedMetric_add_left (F : M → E7) (x : M) (u v w : TangentSpace I6 x) :
    inducedMetric F x (u + v) w = inducedMetric F x u w + inducedMetric F x v w := by
  simp [inducedMetric, inner_add_left]
lemma inducedMetric_smul_left (F : M → E7) (x : M) (c : ℝ) (v w : TangentSpace I6 x) :
    inducedMetric F x (c • v) w = c * inducedMetric F x v w := by
  simp [inducedMetric, inner_smul_left]
lemma SmoothImmersion.inducedMetric_self_eq_zero_iff {F : M → E7}
    (hF : SmoothImmersion F) (x : M) (v : TangentSpace I6 x) :
    inducedMetric F x v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (ne_of_gt (hF.inducedMetric_pos x v hv)) h
  · rintro rfl
    simp [inducedMetric]
lemma secondFundamentalBilinear_apply (F ν : M → E7) (x : M)
    (v w : TangentSpace I6 x) :
    secondFundamentalBilinear F ν x v w = secondFundamentalForm F ν x v w := rfl
lemma secondFundamentalForm_add_left (F ν : M → E7) (x : M)
    (u v w : TangentSpace I6 x) :
    secondFundamentalForm F ν x (u + v) w =
      secondFundamentalForm F ν x u w + secondFundamentalForm F ν x v w := by
  simp [secondFundamentalForm, inner_add_left, add_comm]
lemma secondFundamentalForm_smul_left (F ν : M → E7) (x : M)
    (c : ℝ) (v w : TangentSpace I6 x) :
    secondFundamentalForm F ν x (c • v) w =
      c * secondFundamentalForm F ν x v w := by
  simp [secondFundamentalForm, inner_smul_left]
lemma GlobalUnitNormal.normal_ne_zero {F ν : M → E7} (hν : GlobalUnitNormal F ν)
    (x : M) : ν x ≠ 0 := by
  intro h
  have := hν.unit x
  simp [h] at this
lemma secondFundamentalForm_eq_zero_of_normal_derivative_eq_zero
    (F ν : M → E7) (x : M) (h : differential ν x = 0)
    (v w : TangentSpace I6 x) : secondFundamentalForm F ν x v w = 0 := by
  simp [secondFundamentalForm, h]
lemma SmoothImmersion.toRiemannianMetric_inner [IsManifold I6 ∞ M]
    {F : M → E7} (hF : SmoothImmersion F) (x : M) (v w : TangentSpace I6 x) :
    hF.toRiemannianMetric.inner x v w = inducedMetric F x v w := rfl
end StableBernstein.W01
end
end
-- === MOD: OAI.Geometry.StableBernstein.Estimates.PuncturedSard ===
section
noncomputable section
namespace StableBernstein.W30
open Set
open scoped ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem iteratedDeriv_affine_line {f : E → ℝ} (hf : ContDiff ℝ 7 f)
    (x v : E) (t : ℝ) (k : ℕ) (hk : k ≤ 7) :
    iteratedDeriv k (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ k f (x + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hs : ContDiff ℝ 7 (fun z : E => f (x + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h := L.iteratedFDeriv_comp_right hs t (i := k) (by exact_mod_cast hk)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simpa [Function.comp_def, L, iteratedFDeriv_comp_add_left,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] using
    congrArg (fun T => T (fun _ : Fin k => (1 : ℝ))) h
theorem taylorWithinEval_eq_of_flat (g : ℝ → ℝ) (s : Set ℝ) (a b : ℝ)
    (n : ℕ) (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ n → iteratedDerivWithin k g s a = 0) :
    taylorWithinEval g n s a b = g a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [taylorWithinEval_succ, ih (fun k hk hkn => hflat k hk (by omega)),
      hflat (n + 1) (by omega) le_rfl]
    simp
theorem flat_taylor_bound_segment {f : E → ℝ} (hf : ContDiff ℝ 7 f)
    (x y : E) (C : ℝ)
    (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 := by
  let g : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hg : ContDiff ℝ 7 g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (k : ℕ) (hk : k ≤ 7) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k g (Icc (0 : ℝ) 1) t =
        iteratedFDeriv ℝ k f (x + t • (y - x)) (fun _ => y - x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hg.of_le (by exact_mod_cast hk)).contDiffAt) ht]
    exact iteratedDeriv_affine_line hf x (y - x) t k hk
  have hp : taylorWithinEval g 6 (Icc (0 : ℝ) 1) 0 1 = g 0 := by
    apply taylorWithinEval_eq_of_flat
    intro k hk hk6
    rw [hd k (by omega) 0 (by simp)]
    simpa using congrArg (fun T => T (fun _ : Fin k => y - x)) (hflat k hk hk6)
  have hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 7 g (Icc (0 : ℝ) 1) t‖ ≤ C * ‖y - x‖ ^ 7 := by
    intro t ht
    rw [hd 7 le_rfl t ht]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ * ‖y - x‖ ^ 7 := by
        simpa using (iteratedFDeriv ℝ 7 f (x + t • (y - x))).le_opNorm
          (fun _ : Fin 7 => y - x)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound t ht) (pow_nonneg (norm_nonneg _) _)
  have h := taylor_mean_remainder_bound (f := g) (n := 6)
    (a := 0) (b := 1) (x := 1) (C := C * ‖y - x‖ ^ 7)
    zero_le_one hg.contDiffOn (by simp) hC
  rw [hp] at h
  simpa [g, Real.norm_eq_abs, Nat.factorial] using h
theorem flat_taylor_bound_convex {f : E → ℝ} (hf : ContDiff ℝ 7 f)
    {s : Set E} (hs : Convex ℝ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (C : ℝ) (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 :=
  flat_taylor_bound_segment hf x y C hflat fun _parameter ht =>
    hbound _ (hs.add_smul_sub_mem hx hy ht)
theorem flat_taylor_bound_ball
    {f : EuclideanSpace ℝ (Fin 6) → ℝ} (hf : ContDiff ℝ 7 f)
    (x : EuclideanSpace ℝ (Fin 6)) {r : ℝ} (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin 6)} (hy : y ∈ Metric.ball x r) (C : ℝ)
    (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ z ∈ Metric.ball x r, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 :=
  flat_taylor_bound_convex hf (convex_ball x r) (Metric.mem_ball_self hr) hy C hflat hbound
end StableBernstein.W30
namespace Bernstein.Sard
open MeasureTheory Manifold Bundle Set Filter
open scoped Topology ContDiff
open StableBernstein.W01
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E6 M]
public def chartExceptionalValues (f : M → ℝ) (S : Set M) (c : M) : Set ℝ :=
  (f ∘ (extChartAt I6 c).symm) ''
    {z | z ∈ (extChartAt I6 c).target ∧ (extChartAt I6 c).symm z ∈ S}
theorem chartExceptionalValues_eq (f : M → ℝ) (S : Set M) (c : M) :
    chartExceptionalValues f S c = f '' (S ∩ (extChartAt I6 c).source) := by
  ext t
  constructor
  · rintro ⟨z, ⟨hz, hzS⟩, hzt⟩
    exact ⟨(extChartAt I6 c).symm z,
      ⟨hzS, (extChartAt I6 c).map_target hz⟩, hzt⟩
  · rintro ⟨x, ⟨hxS, hx⟩, hxt⟩
    refine ⟨extChartAt I6 c x, ⟨(extChartAt I6 c).map_source hx, ?_⟩, ?_⟩
    · simpa only [(extChartAt I6 c).left_inv hx] using hxS
    · simpa only [Function.comp_apply, (extChartAt I6 c).left_inv hx] using hxt
theorem exists_countable_chart_exceptional_cover [SecondCountableTopology M]
    (f : M → ℝ) (S : Set M) :
    ∃ C : Set M, C.Countable ∧ f '' S = ⋃ c ∈ C, chartExceptionalValues f S c := by
  obtain ⟨C, hC, hcover⟩ := countable_cover_nhds
    (fun c : M => extChartAt_source_mem_nhds (I := I6) c)
  refine ⟨C, hC, ?_⟩
  ext t
  constructor
  · rintro ⟨x, hxS, hxt⟩
    have hxcover : x ∈ ⋃ c ∈ C, (extChartAt I6 c).source := by
      simpa only [hcover] using (mem_univ x)
    obtain ⟨c, hc⟩ := mem_iUnion.mp hxcover
    obtain ⟨hcC, hxc⟩ := mem_iUnion.mp hc
    refine mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hcC, ?_⟩⟩
    rw [chartExceptionalValues_eq]
    exact ⟨x, ⟨hxS, hxc⟩, hxt⟩
  · intro ht
    obtain ⟨c, hc⟩ := mem_iUnion.mp ht
    obtain ⟨_, htc⟩ := mem_iUnion.mp hc
    rw [chartExceptionalValues_eq] at htc
    obtain ⟨x, hx, hxt⟩ := htc
    exact ⟨x, hx.1, hxt⟩
theorem exceptionalValues_null_of_chart_null [SecondCountableTopology M]
    (f : M → ℝ) (S : Set M)
    (hlocal : ∀ c : M, volume (chartExceptionalValues f S c) = 0) :
    volume (f '' S) = 0 := by
  obtain ⟨C, hC, hcover⟩ := exists_countable_chart_exceptional_cover f S
  rw [hcover]
  exact (measure_biUnion_null_iff hC).mpr (fun c _ => hlocal c)
variable [IsManifold I6 ∞ M]
theorem chart_fderiv_zero_of_mfderiv_zero (f : M → ℝ)
    (hf : ContMDiff I6 𝓘(ℝ, ℝ) ∞ f) (c : M) {z : E6}
    (hz : z ∈ (extChartAt I6 c).target)
    (hzero : mfderiv I6 𝓘(ℝ, ℝ) f ((extChartAt I6 c).symm z) = 0) :
    fderiv ℝ (f ∘ (extChartAt I6 c).symm) z = 0 := by
  have hinv : MDifferentiableAt I6 I6 (extChartAt I6 c).symm z :=
    (mdifferentiableWithinAt_extChartAt_symm (I := I6) hz).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z
    (hf.mdifferentiable (by simp) ((extChartAt I6 c).symm z)) hinv
  rw [mfderiv_eq_fderiv, hzero, ContinuousLinearMap.zero_comp] at hchain
  exact hchain
theorem criticalValues_null_of_chart_criticalValues_null [SecondCountableTopology M]
    (f : M → ℝ) (hf : ContMDiff I6 𝓘(ℝ, ℝ) ∞ f)
    (hlocal : ∀ c : M, volume ((f ∘ (extChartAt I6 c).symm) ''
      {z | z ∈ (extChartAt I6 c).target ∧
        fderiv ℝ (f ∘ (extChartAt I6 c).symm) z = 0}) = 0) :
    volume (f '' {x | mfderiv I6 𝓘(ℝ, ℝ) f x = 0}) = 0 := by
  apply exceptionalValues_null_of_chart_null
  intro c
  apply measure_mono_null _ (hlocal c)
  rintro t ⟨z, ⟨hz, hzero⟩, hzt⟩
  exact ⟨z, ⟨hz, chart_fderiv_zero_of_mfderiv_zero f hf c hz hzero⟩, hzt⟩
theorem ae_regularValues_of_chart_criticalValues_null [SecondCountableTopology M]
    (f : M → ℝ) (hf : ContMDiff I6 𝓘(ℝ, ℝ) ∞ f)
    (hlocal : ∀ c : M, volume ((f ∘ (extChartAt I6 c).symm) ''
      {z | z ∈ (extChartAt I6 c).target ∧
        fderiv ℝ (f ∘ (extChartAt I6 c).symm) z = 0}) = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ x : M,
      f x = t → Function.Surjective (mfderiv I6 𝓘(ℝ, ℝ) f x) := by
  have hnull := criticalValues_null_of_chart_criticalValues_null f hf hlocal
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht x hxt
  have hne : mfderiv I6 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro hzero
    exact ht ⟨x, hzero, hxt⟩
  exact (mfderiv I6 𝓘(ℝ, ℝ) f x).toLinearMap.surjective
    (fun hzero => hne (ContinuousLinearMap.coe_injective hzero))
theorem ae_regularValues_of_scalarSard [SecondCountableTopology M]
    (scalarSard : ∀ (U : Set E6), IsOpen U → ∀ (g : E6 → ℝ),
      ContDiffOn ℝ ∞ g U → volume (g '' {z | z ∈ U ∧ fderiv ℝ g z = 0}) = 0)
    (f : M → ℝ) (hf : ContMDiff I6 𝓘(ℝ, ℝ) ∞ f) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ x : M,
      f x = t → Function.Surjective (mfderiv I6 𝓘(ℝ, ℝ) f x) := by
  apply ae_regularValues_of_chart_criticalValues_null f hf
  intro c
  apply scalarSard (extChartAt I6 c).target (isOpen_extChartAt_target c)
  rw [← contMDiffOn_iff_contDiffOn]
  exact hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)
end Bernstein.Sard
namespace StableBernstein.W30
open Set
open scoped ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem iteratedDeriv_affine_line_local {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    (x v : E) (t : ℝ) (ht : x + t • v ∈ U) (k : ℕ) (hk : k ≤ 7) :
    iteratedDeriv k (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ k f (x + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let S : Set E := (fun z : E => x + z) ⁻¹' U
  have hS : IsOpen S := hU.preimage (continuous_const.add continuous_id)
  have hLS : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have hs : ContDiffOn ℝ 7 (fun z : E => f (x + z)) S :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have htS : L t ∈ S := ht
  have h := L.iteratedFDerivWithin_comp_right hs hS.uniqueDiffOn
    hLS.uniqueDiffOn htS (i := k) (by exact_mod_cast hk)
  rw [(iteratedFDerivWithin_of_isOpen k hLS) htS,
    (iteratedFDerivWithin_of_isOpen k hS) htS] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simpa [Function.comp_def, L, iteratedFDeriv_comp_add_left,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] using
    congrArg (fun T => T (fun _ : Fin k => (1 : ℝ))) h
theorem flat_taylor_bound_segment_local {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    (x y : E) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) (C : ℝ)
    (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 := by
  let g : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hga (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 7 g t :=
    (hf.contDiffAt (hU.mem_nhds (hseg t ht))).comp t
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt)
  have hg : ContDiffOn ℝ 7 g (Icc (0 : ℝ) 1) :=
    fun t ht => (hga t ht).contDiffWithinAt
  have hd (k : ℕ) (hk : k ≤ 7) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k g (Icc (0 : ℝ) 1) t =
        iteratedFDeriv ℝ k f (x + t • (y - x)) (fun _ => y - x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hga t ht).of_le (by exact_mod_cast hk)) ht]
    exact iteratedDeriv_affine_line_local hU hf x (y - x) t (hseg t ht) k hk
  have hp : taylorWithinEval g 6 (Icc (0 : ℝ) 1) 0 1 = g 0 := by
    apply taylorWithinEval_eq_of_flat
    intro k hk hk6
    rw [hd k (by omega) 0 (by simp)]
    simpa using congrArg (fun T => T (fun _ : Fin k => y - x)) (hflat k hk hk6)
  have hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 7 g (Icc (0 : ℝ) 1) t‖ ≤ C * ‖y - x‖ ^ 7 := by
    intro t ht
    rw [hd 7 le_rfl t ht]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 7 f (x + t • (y - x))‖ * ‖y - x‖ ^ 7 := by
        simpa using (iteratedFDeriv ℝ 7 f (x + t • (y - x))).le_opNorm
          (fun _ : Fin 7 => y - x)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound t ht) (pow_nonneg (norm_nonneg _) _)
  have h := taylor_mean_remainder_bound (f := g) (n := 6)
    (a := 0) (b := 1) (x := 1) (C := C * ‖y - x‖ ^ 7)
    zero_le_one hg (by simp) hC
  rw [hp] at h
  simpa [g, Real.norm_eq_abs, Nat.factorial] using h
theorem flat_taylor_bound_convex_local {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    {s : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (C : ℝ) (hflat : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    |f y - f x| ≤ C * ‖y - x‖ ^ 7 / 720 :=
  flat_taylor_bound_segment_local hU hf x y
    (fun _parameter ht => hsU (hs.add_smul_sub_mem hx hy ht)) C hflat fun _parameter ht =>
      hbound _ (hs.add_smul_sub_mem hx hy ht)
end StableBernstein.W30
namespace Bernstein.Sard
open Set Filter MeasureTheory
open scoped ContDiff
theorem scalar_sard_one_dimensional (U : Set ℝ) (hU : IsOpen U)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 := by
  apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (f' := fderiv ℝ f) volume
  · intro x hx
    exact ((hf.differentiableOn_one.differentiableAt
      (hU.mem_nhds hx.1)).hasFDerivAt).hasFDerivWithinAt
  · intro x hx
    rw [hx.2]
    simp
theorem scalar_sard_one_dimensional_deriv (U : Set ℝ) (hU : IsOpen U)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    volume (f '' {x | x ∈ U ∧ deriv f x = 0}) = 0 := by
  have heq : {x | x ∈ U ∧ deriv f x = 0} =
      {x | x ∈ U ∧ fderiv ℝ f x = 0} := by
    ext x
    constructor
    · rintro ⟨hx, hd⟩
      refine ⟨hx, ?_⟩
      apply ContinuousLinearMap.ext
      intro v
      rw [fderiv_eq_smul_deriv, hd]
      simp
    · rintro ⟨hx, hd⟩
      refine ⟨hx, ?_⟩
      rw [← fderiv_apply_one_eq_deriv, hd]
      rfl
  rw [heq]
  exact scalar_sard_one_dimensional U hU f hf
end Bernstein.Sard
namespace StableBernstein.W30
open Set MeasureTheory
open scoped ContDiff NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem sixFlat_holderOn_local {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    {s K : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) (hKs : K ⊆ s)
    (hflat : ∀ x ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    HolderOnWith ⟨C / 720, div_nonneg hC (by norm_num)⟩ 7 f K := by
  intro x hx y hy
  have h := flat_taylor_bound_convex_local hU hf hs hsU (hKs hx) (hKs hy) C (hflat x hx) hbound
  have hd : dist (f x) (f y) ≤ (C / 720) * dist x y ^ 7 := by
    simpa [Real.dist_eq, dist_eq_norm, abs_sub_comm, norm_sub_rev,
      div_mul_eq_mul_div] using h
  have he := ENNReal.ofReal_le_ofReal hd
  have hc720 : 0 ≤ C / 720 := div_nonneg hC (by norm_num)
  rw [ENNReal.ofReal_mul hc720, ENNReal.ofReal_pow dist_nonneg,
    ENNReal.ofReal_eq_coe_nnreal hc720] at he
  simpa only [edist_dist, NNReal.coe_ofNat, ENNReal.rpow_natCast, ENNReal.rpow_ofNat,
    NNReal.mk] using he
theorem volume_image_sixFlat_local_eq_zero [FiniteDimensional ℝ E]
    (hdim : (Module.finrank ℝ E : ℝ) < 7) {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    {s K : Set E} (hs : Convex ℝ s) (hsU : s ⊆ U) (hKs : K ⊆ s)
    (hflat : ∀ x ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ 7 f z‖ ≤ C) :
    volume (f '' K) = 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hH := (sixFlat_holderOn_local hU hf hs hsU hKs hflat C hC hbound).hausdorffMeasure_image_le
    (by norm_num : (0 : ℝ≥0) < 7) (d := 1) (by norm_num)
  have hzero : (Measure.hausdorffMeasure 7 : Measure E) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (E := E) (d := 7)
      hdim
  have hz : volume (f '' K) ≤ 0 := by
    simpa [MeasureTheory.hausdorffMeasure_real, hzero] using hH
  exact le_antisymm hz zero_le
theorem exists_ball_sixFlat_image_null [FiniteDimensional ℝ E]
    (hdim : (Module.finrank ℝ E : ℝ) < 7)
    {f : E → ℝ} {U K : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 7 f U)
    (hKU : K ⊆ U)
    (hflat : ∀ x ∈ K, ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0)
    {x : E} (hx : x ∈ K) :
    ∃ r : ℝ, 0 < r ∧ volume (f '' (K ∩ Metric.ball x r)) = 0 := by
  let C : ℝ := ‖iteratedFDeriv ℝ 7 f x‖ + 1
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) zero_le_one
  have hc : ContinuousAt (fun z => ‖iteratedFDeriv ℝ 7 f z‖) x :=
    ((hf.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
      (by norm_num)).norm
  have he : {z : E | ‖iteratedFDeriv ℝ 7 f z‖ < C} ∈ 𝓝 x :=
    hc.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds (hKU hx)) he)
  refine ⟨r, hr, ?_⟩
  apply volume_image_sixFlat_local_eq_zero hdim hU hf (convex_ball x r)
    (fun _ hz => (hball hz).1) inter_subset_right
    (fun z hz => hflat z hz.1) C hC
  intro z hz
  exact (hball hz).2.le
end StableBernstein.W30
namespace Bernstein.Sard
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
section FiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem regular_scalar_range [FiniteDimensional ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) : L.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  exact L.toLinearMap.surjective (fun h => hL (ContinuousLinearMap.coe_injective h))
theorem regular_scalar_kernel_dimension (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    Module.finrank ℝ L.ker + 1 = Module.finrank ℝ E := by
  have hd := L.toLinearMap.finrank_range_add_finrank_ker
  have hr := regular_scalar_range L hL
  change L.toLinearMap.range = ⊤ at hr
  rw [hr] at hd
  simpa only [finrank_top, Module.finrank_self, Nat.add_comm] using hd
theorem exists_smooth_regular_stratum_chart (U : Set E) (hU : IsOpen U)
    (h : E → ℝ) (hh : ContDiffOn ℝ ∞ h U) (a : E) (ha : a ∈ U)
    (_ha0 : h a = 0) (hreg : fderiv ℝ h a ≠ 0) :
    ∃ (V : Set E) (W : Set (fderiv ℝ h a).ker)
      (ψ : (fderiv ℝ h a).ker → E) (q : E → (fderiv ℝ h a).ker),
      IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ IsOpen W ∧
      ContDiffOn ℝ ∞ ψ W ∧ MapsTo ψ W U ∧
      (∀ t ∈ W, h (ψ t) = 0 ∧ q (ψ t) = t) ∧
      (∀ x ∈ V, h x = 0 → q x ∈ W ∧ ψ (q x) = x) := by
  let L := fderiv ℝ h a
  have hr : L.range = ⊤ := regular_scalar_range L hreg
  have hs : HasStrictFDerivAt h L a :=
    (hh.contDiffAt (hU.mem_nhds ha)).hasStrictFDerivAt (by simp)
  let hker := L.ker_closedComplemented_of_finiteDimensional_range
  let P : E →L[ℝ] L.ker := Classical.choose hker
  let φ := hs.implicitFunctionDataOfComplemented h L hr hker
  let e := φ.toOpenPartialHomeomorph
  have hae : a ∈ e.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have hg : ContDiffOn ℝ ∞ φ.prodFun U := by
    change ContDiffOn ℝ ∞ (fun x => (h x, P (x - a))) U
    exact hh.prodMk
      ((P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  have hcg : ContinuousAt (fderiv ℝ φ.prodFun) a :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds ha)
  obtain ⟨e₀, he₀⟩ := φ.isInvertible_fderiv_prodFun
  have hpoint : φ.pt = a := rfl
  have hnear : {x : E | ∃ A : E ≃L[ℝ] (ℝ × L.ker),
      (A : E →L[ℝ] (ℝ × L.ker)) = fderiv ℝ φ.prodFun x} ∈ 𝓝 a := by
    have H : Set.range ((↑) : (E ≃L[ℝ] (ℝ × L.ker)) →
        E →L[ℝ] (ℝ × L.ker)) ∈ 𝓝 (fderiv ℝ φ.prodFun a) := by
      simpa only [he₀, hpoint] using e₀.nhds
    exact hcg.preimage_mem_nhds H
  have hnbhd : {x : E | x ∈ U ∧ x ∈ e.source ∧
      ∃ A : E ≃L[ℝ] (ℝ × L.ker),
        (A : E →L[ℝ] (ℝ × L.ker)) = fderiv ℝ φ.prodFun x} ∈ 𝓝 a :=
    inter_mem (hU.mem_nhds ha) (inter_mem (e.open_source.mem_nhds hae) hnear)
  obtain ⟨V, hVs, hV, haV⟩ := mem_nhds_iff.mp hnbhd
  have hVU : V ⊆ U := fun x hx => (hVs hx).1
  have hVe : V ⊆ e.source := fun x hx => (hVs hx).2.1
  let T := e.target ∩ e.symm ⁻¹' V
  have hT : IsOpen T := e.isOpen_inter_preimage_symm hV
  have hTsm : ContDiffOn ℝ ∞ e.symm T := by
    intro p hp
    obtain ⟨A, hA⟩ := (hVs hp.2).2.2
    have hd : HasFDerivAt e (A : E →L[ℝ] (ℝ × L.ker)) (e.symm p) := by
      rw [hA]
      exact ((hg.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hVU hp.2))).hasFDerivAt
    have hc : ContDiffAt ℝ ∞ e (e.symm p) :=
      hg.contDiffAt (hU.mem_nhds (hVU hp.2))
    exact (e.contDiffAt_symm hp.1 hd hc).contDiffWithinAt
  let W : Set L.ker := (fun t : L.ker => ((0 : ℝ), t)) ⁻¹' T
  let ψ : L.ker → E := fun t => e.symm (0, t)
  let q : E → L.ker := fun x => (e x).2
  have hW : IsOpen W := hT.preimage (continuous_const.prodMk continuous_id)
  have hψ : ContDiffOn ℝ ∞ ψ W :=
    hTsm.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ ht => ht)
  refine ⟨V, W, ψ, q, hV, haV, hVU, hW, hψ, ?_, ?_, ?_⟩
  · intro t ht
    exact hVU ht.2
  · intro t ht
    have hi := e.right_inv ht.1
    constructor
    · have hfirst := congrArg Prod.fst hi
      change h (ψ t) = 0 at hfirst
      exact hfirst
    · change (e (e.symm (0, t))).2 = t
      rw [hi]
  · intro x hx hx0
    have hcoords : e x = (0, (e x).2) := by
      apply Prod.ext
      · change h x = 0
        exact hx0
      · rfl
    have ht : (0, (e x).2) ∈ T := by
      rw [← hcoords]
      refine ⟨e.map_source (hVe hx), ?_⟩
      change e.symm (e x) ∈ V
      rw [e.left_inv (hVe hx)]
      exact hx
    refine ⟨ht, ?_⟩
    change e.symm (0, (e x).2) = x
    rw [← hcoords, e.left_inv (hVe hx)]
end FiniteDimensional
theorem restricted_fderiv_zero {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (U : Set E) (hU : IsOpen U) (W : Set K) (hW : IsOpen W)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (ψ : K → E) (hψ : ContDiffOn ℝ ∞ ψ W) (hmap : MapsTo ψ W U)
    {t : K} (ht : t ∈ W) (hzero : fderiv ℝ f (ψ t) = 0) :
    fderiv ℝ (f ∘ ψ) t = 0 := by
  have hdf := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hmap ht))
  have hdψ := (hψ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds ht)
  rw [fderiv_comp t hdf hdψ, hzero, ContinuousLinearMap.zero_comp]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem regular_stratum_local_image_null
    (U : Set E) (hU : IsOpen U) (f h : E → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (S : Set E) (hcrit : ∀ x ∈ S, fderiv ℝ f x = 0)
    (hlevel : ∀ x ∈ S, h x = 0) (a : E) (haU : a ∈ U) (haS : a ∈ S)
    (hreg : fderiv ℝ h a ≠ 0)
    (lowerSard : ∀ W : Set (fderiv ℝ h a).ker, IsOpen W →
      ∀ g : (fderiv ℝ h a).ker → ℝ, ContDiffOn ℝ ∞ g W →
        volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ volume (f '' (S ∩ V)) = 0 := by
  obtain ⟨V, W, ψ, q, hV, haV, hVU, hW, hψ, hmap, _, hrep⟩ :=
    exists_smooth_regular_stratum_chart U hU h hh a haU (hlevel a haS) hreg
  refine ⟨V, hV, haV, hVU, ?_⟩
  have hsm : ContDiffOn ℝ ∞ (f ∘ ψ) W := hf.comp hψ hmap
  have hnull := lowerSard W hW (f ∘ ψ) hsm
  apply measure_mono_null _ hnull
  rintro r ⟨x, ⟨hxS, hxV⟩, hxr⟩
  obtain ⟨hqx, hψqx⟩ := hrep x hxV (hlevel x hxS)
  refine ⟨q x, ⟨hqx, ?_⟩, ?_⟩
  · apply restricted_fderiv_zero U hU W hW f hf ψ hψ hmap hqx
    simpa only [hψqx] using hcrit x hxS
  · simpa only [Function.comp_apply, hψqx] using hxr
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem contDiffOn_iteratedFDeriv_component [FiniteDimensional ℝ E] [CompleteSpace E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (v : Fin k → E) :
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ k f x v) U := by
  let ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v
  intro x hx
  have hd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k f) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
      (WithTop.coe_le_coe.mpr (show (⊤ : ℕ∞) + (k : ℕ∞) ≤ ⊤ from le_top))
  exact (ev.contDiff.contDiffAt.comp x hd).contDiffWithinAt
theorem derivative_component_stratum_local_image_null
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (v : Fin k → E) (S : Set E)
    (hcrit : ∀ x ∈ S, fderiv ℝ f x = 0)
    (hflat : ∀ x ∈ S, iteratedFDeriv ℝ k f x = 0)
    (a : E) (haU : a ∈ U) (haS : a ∈ S)
    (hreg : fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a ≠ 0)
    (lowerSard : ∀ W : Set (fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a).ker,
      IsOpen W → ∀ g : (fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a).ker → ℝ,
      ContDiffOn ℝ ∞ g W → volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ volume (f '' (S ∩ V)) = 0 := by
  apply regular_stratum_local_image_null U hU f
    (fun x => iteratedFDeriv ℝ k f x v) hf
    (contDiffOn_iteratedFDeriv_component U hU f hf k v) S hcrit
    (fun x hx => by rw [hflat x hx]; rfl) a haU haS hreg lowerSard
end
section
open Set MeasureTheory
open scoped ContDiff
theorem scalar_sard_finrank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1) (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 := by
  let e : E ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  let W : Set ℝ := e.symm ⁻¹' U
  have hW : IsOpen W := hU.preimage e.symm.continuous
  have hsm : ContDiffOn ℝ 1 (f ∘ e.symm) W :=
    hf.comp e.symm.contDiff.contDiffOn (fun _ ht => ht)
  have hnull := scalar_sard_one_dimensional W hW (f ∘ e.symm) hsm
  apply measure_mono_null _ hnull
  rintro r ⟨x, ⟨hx, hdx⟩, hxr⟩
  refine ⟨e x, ⟨?_, ?_⟩, ?_⟩
  · change e.symm (e x) ∈ U
    simpa only [e.symm_apply_apply] using hx
  · have hdf := hf.differentiableOn_one.differentiableAt (hU.mem_nhds hx)
    have hdf' : DifferentiableAt ℝ f (e.symm (e x)) := by
      simpa only [e.symm_apply_apply] using hdf
    rw [fderiv_comp (e x) hdf' e.symm.differentiableAt,
      e.symm_apply_apply, hdx, ContinuousLinearMap.zero_comp]
  · simpa only [Function.comp_apply, e.symm_apply_apply] using hxr
theorem exists_regular_iteratedFDeriv_component
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (a : E) (ha : a ∈ U) (k : ℕ)
    (hne : iteratedFDeriv ℝ (k + 1) f a ≠ 0) :
    ∃ v : Fin k → E, fderiv ℝ (fun x => iteratedFDeriv ℝ k f x v) a ≠ 0 := by
  by_contra hnone
  push Not at hnone
  apply hne
  have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) a :=
    ((hf.contDiffAt (hU.mem_nhds ha)).iteratedFDeriv_right
      (m := ∞)
      (WithTop.coe_le_coe.mpr (show (⊤ : ℕ∞) + (k : ℕ∞) ≤ ⊤ from le_top))).differentiableAt (by simp)
  apply ContinuousMultilinearMap.ext
  intro m
  rw [iteratedFDeriv_succ_apply_left]
  let ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (Fin.tail m)
  have heval : fderiv ℝ (fun x => iteratedFDeriv ℝ k f x (Fin.tail m)) a =
      ev.comp (fderiv ℝ (iteratedFDeriv ℝ k f) a) :=
    (ev.hasFDerivAt.comp a hD.hasFDerivAt).fderiv
  have hz := congrArg (fun L : E →L[ℝ] ℝ => L (m 0)) (hnone (Fin.tail m))
  rw [heval] at hz
  exact hz
theorem image_null_of_locally_image_null
    {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    (f : E → ℝ) (S : Set E)
    (hlocal : ∀ a ∈ S, ∃ V : Set E, IsOpen V ∧ a ∈ V ∧
      volume (f '' (S ∩ V)) = 0) : volume (f '' S) = 0 := by
  choose V hV haV hnull using fun a : S => hlocal a a.property
  obtain ⟨C, hC, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  have hsub : f '' S ⊆ ⋃ a ∈ C, f '' (S ∩ V a) := by
    rintro r ⟨x, hx, hxr⟩
    have hxV : x ∈ ⋃ a : S, V a := mem_iUnion.mpr ⟨⟨x, hx⟩, haV ⟨x, hx⟩⟩
    rw [← hcover] at hxV
    obtain ⟨a, ha⟩ := mem_iUnion.mp hxV
    obtain ⟨haC, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haC, ⟨x, ⟨hx, hxa⟩, hxr⟩⟩⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hC).mpr (fun a _ => hnull a))
theorem nonflat_stratum_image_null
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (S : Set E) (hSU : S ⊆ U)
    (hcrit : ∀ x ∈ S, fderiv ℝ f x = 0)
    (hflat : ∀ x ∈ S, iteratedFDeriv ℝ k f x = 0)
    (hnext : ∀ x ∈ S, iteratedFDeriv ℝ (k + 1) f x ≠ 0)
    (lowerSard : ∀ L : E →L[ℝ] ℝ, L ≠ 0 →
      ∀ W : Set L.ker, IsOpen W → ∀ g : L.ker → ℝ,
      ContDiffOn ℝ ∞ g W → volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0) :
    volume (f '' S) = 0 := by
  apply image_null_of_locally_image_null f S
  intro a ha
  obtain ⟨v, hv⟩ := exists_regular_iteratedFDeriv_component U hU f hf a (hSU ha) k
    (hnext a ha)
  obtain ⟨V, hV, haV, _, hnull⟩ := derivative_component_stratum_local_image_null
    U hU f hf k v S hcrit hflat a (hSU ha) ha hv (lowerSard _ hv)
  exact ⟨V, hV, haV, hnull⟩
end
open Set MeasureTheory Manifold
open scoped ContDiff Topology
universe u
section Strata
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def sixFlatSet (U : Set E) (f : E → ℝ) : Set E :=
  {x | x ∈ U ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 → iteratedFDeriv ℝ k f x = 0}
public def nonflatCriticalStratum (U : Set E) (f : E → ℝ) (k : ℕ) : Set E :=
  {x | x ∈ U ∧ fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ k f x = 0 ∧
    iteratedFDeriv ℝ (k + 1) f x ≠ 0}
theorem criticalSet_subset_sixFlat_union_strata (U : Set E) (f : E → ℝ) :
    {x | x ∈ U ∧ fderiv ℝ f x = 0} ⊆
      sixFlatSet U f ∪ ⋃ i : Fin 5, nonflatCriticalStratum U f (i.val + 1) := by
  intro x hx
  have h1 : iteratedFDeriv ℝ 1 f x = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_one_apply, hx.2]
    rfl
  by_cases h2 : iteratedFDeriv ℝ 2 f x = 0
  · by_cases h3 : iteratedFDeriv ℝ 3 f x = 0
    · by_cases h4 : iteratedFDeriv ℝ 4 f x = 0
      · by_cases h5 : iteratedFDeriv ℝ 5 f x = 0
        · by_cases h6 : iteratedFDeriv ℝ 6 f x = 0
          · left
            refine ⟨hx.1, ?_⟩
            intro k hk1 hk6
            interval_cases k <;> assumption
          · right
            exact mem_iUnion.mpr ⟨⟨4, by decide⟩, hx.1, hx.2, h5, h6⟩
        · right
          exact mem_iUnion.mpr ⟨⟨3, by decide⟩, hx.1, hx.2, h4, h5⟩
      · right
        exact mem_iUnion.mpr ⟨⟨2, by decide⟩, hx.1, hx.2, h3, h4⟩
    · right
      exact mem_iUnion.mpr ⟨⟨1, by decide⟩, hx.1, hx.2, h2, h3⟩
  · right
    exact mem_iUnion.mpr ⟨⟨0, by decide⟩, hx.1, hx.2, h1, h2⟩
theorem sixFlatSet_image_null [FiniteDimensional ℝ E] [SecondCountableTopology E]
    (hdim : (Module.finrank ℝ E : ℝ) < 7)
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' sixFlatSet U f) = 0 := by
  apply image_null_of_locally_image_null f (sixFlatSet U f)
  intro x hx
  have hf7 : ContDiffOn ℝ 7 f U := hf.of_le
    (WithTop.coe_le_coe.mpr (show (7 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨r, hr, hnull⟩ := StableBernstein.W30.exists_ball_sixFlat_image_null
    hdim hU hf7 (fun _ hz => hz.1) (fun z hz => hz.2) hx
  exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, hnull⟩
end Strata
theorem scalar_sard_finrank_eq (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [CompleteSpace E] [SecondCountableTopology E],
      Module.finrank ℝ E = n → n ≤ 6 →
      ∀ (U : Set E), IsOpen U → ∀ (f : E → ℝ), ContDiffOn ℝ ∞ f U →
        volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E instN instS instF instC inst2 hdim hn U hU f hf
    by_cases hn0 : n = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp (hdim.trans hn0)
      have hz : volume ({f 0} : Set ℝ) = 0 := measure_singleton _
      apply measure_mono_null _ hz
      rintro t ⟨x, _, hxt⟩
      simpa only [mem_singleton_iff, Subsingleton.elim x 0] using hxt.symm
    · have hlower : ∀ L : E →L[ℝ] ℝ, L ≠ 0 →
          ∀ W : Set L.ker, IsOpen W → ∀ g : L.ker → ℝ,
          ContDiffOn ℝ ∞ g W → volume (g '' {t | t ∈ W ∧ fderiv ℝ g t = 0}) = 0 := by
        intro L hL W hW g hg
        have hk := regular_scalar_kernel_dimension L hL
        rw [hdim] at hk
        have hkn : Module.finrank ℝ L.ker < n := by omega
        have hk6 : Module.finrank ℝ L.ker ≤ 6 := by omega
        exact ih (Module.finrank ℝ L.ker) hkn L.ker rfl hk6 W hW g hg
      have hflat : volume (f '' sixFlatSet U f) = 0 := by
        apply sixFlatSet_image_null _ U hU f hf
        have : Module.finrank ℝ E ≤ 6 := by simpa only [hdim] using hn
        exact lt_of_le_of_lt (Nat.cast_le.mpr this) (by norm_num)
      have hstrata : ∀ i : Fin 5,
          volume (f '' nonflatCriticalStratum U f (i.val + 1)) = 0 := by
        intro i
        apply nonflat_stratum_image_null U hU f hf (i.val + 1)
          (nonflatCriticalStratum U f (i.val + 1))
          (fun _ hx => hx.1) (fun _ hx => hx.2.1)
          (fun _ hx => hx.2.2.1) (fun _ hx => hx.2.2.2) hlower
      have hnull : volume (f '' sixFlatSet U f ∪
          ⋃ i : Fin 5, f '' nonflatCriticalStratum U f (i.val + 1)) = 0 :=
        measure_union_null hflat (measure_iUnion_null_iff.mpr hstrata)
      apply measure_mono_null _ hnull
      rintro t ⟨x, hx, hxt⟩
      rcases criticalSet_subset_sixFlat_union_strata U f hx with hxf | hxs
      · exact Or.inl ⟨x, hxf, hxt⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxs
        exact Or.inr (mem_iUnion.mpr ⟨i, x, hxi, hxt⟩)
theorem scalar_sard_finrank_le_six
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    (hdim : Module.finrank ℝ E ≤ 6)
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 :=
  scalar_sard_finrank_eq (Module.finrank ℝ E) E rfl hdim U hU f hf
theorem scalar_sard_E6 (U : Set StableBernstein.W01.E6) (hU : IsOpen U)
    (f : StableBernstein.W01.E6 → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 :=
  scalar_sard_finrank_le_six (by simp only [StableBernstein.W01.source_dimension, le_refl]) U hU f hf
open StableBernstein.W01
theorem manifold_ae_regularValues
    {M : Type*} [TopologicalSpace M] [ChartedSpace E6 M]
    [IsManifold I6 ∞ M] [SecondCountableTopology M]
    (f : M → ℝ) (hf : ContMDiff I6 𝓘(ℝ, ℝ) ∞ f) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ x : M,
      f x = t → Function.Surjective (mfderiv I6 𝓘(ℝ, ℝ) f x) :=
  ae_regularValues_of_scalarSard scalar_sard_E6 f hf
theorem manifold_ae_noncritical_values
    {M : Type*} [TopologicalSpace M] [ChartedSpace E6 M]
    [IsManifold I6 ∞ M] [SecondCountableTopology M]
    (f : M → ℝ) (hf : ContMDiff I6 𝓘(ℝ, ℝ) ∞ f) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ x : M,
      f x = t → mfderiv I6 𝓘(ℝ, ℝ) f x ≠ 0 := by
  filter_upwards [manifold_ae_regularValues f hf] with t ht x hxt hzero
  obtain ⟨v, hv⟩ := ht x hxt (1 : ℝ)
  rw [hzero] at hv
  change (0 : ℝ) = 1 at hv
  exact zero_ne_one hv
end Bernstein.Sard
open MeasureTheory Manifold Set Filter
open scoped Topology ContDiff
namespace StableBernstein.W26
open W01
universe u
variable {M : Type u} [TopologicalSpace M] [T1Space M]
  [ChartedSpace E6 M] [IsManifold I6 ∞ M]
public def puncturedCriticalSet (o : M) (f : M → ℝ) : Set M :=
  {x | x ≠ o ∧ mfderiv I6 𝓘(ℝ, ℝ) f x = 0}
public def poleCriticalSet (o : M) (f : M → ℝ) : Set M :=
  {o} ∪ puncturedCriticalSet o f
theorem chart_fderiv_zero_of_punctured (o : M) (f : M → ℝ)
    (hf : ContMDiffOn I6 𝓘(ℝ, ℝ) ∞ f ({o}ᶜ : Set M)) (c : M) {z : E6}
    (hz : z ∈ (extChartAt I6 c).target) (hne : (extChartAt I6 c).symm z ≠ o)
    (hzero : mfderiv I6 𝓘(ℝ, ℝ) f ((extChartAt I6 c).symm z) = 0) :
    fderiv ℝ (f ∘ (extChartAt I6 c).symm) z = 0 := by
  have hinv : MDifferentiableAt I6 I6 (extChartAt I6 c).symm z :=
    (mdifferentiableWithinAt_extChartAt_symm (I := I6) hz).mdifferentiableAt (by simp)
  have hdf : MDifferentiableAt I6 𝓘(ℝ, ℝ) f ((extChartAt I6 c).symm z) :=
    (hf.mdifferentiableOn (by simp)).mdifferentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hne))
  have hchain := mfderiv_comp z hdf hinv
  rw [mfderiv_eq_fderiv, hzero, ContinuousLinearMap.zero_comp] at hchain
  exact hchain
variable [SecondCountableTopology M]
theorem punctured_critical_values_null (o : M) (f : M → ℝ)
    (hf : ContMDiffOn I6 𝓘(ℝ, ℝ) ∞ f ({o}ᶜ : Set M)) :
    volume (f '' puncturedCriticalSet o f) = 0 := by
  apply Bernstein.Sard.exceptionalValues_null_of_chart_null
  intro c
  let U : Set E6 := (extChartAt I6 c).target ∩ (extChartAt I6 c).symm ⁻¹' ({o}ᶜ : Set M)
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem ((isOpen_extChartAt_target (I := I6) c).mem_nhds hz.1)
      ((continuousAt_extChartAt_symm'' hz.1).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hz.2))
  have hcomp : ContDiffOn ℝ ∞ (f ∘ (extChartAt I6 c).symm) U := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hf.comp ((contMDiffOn_extChartAt_symm c).mono inter_subset_left) inter_subset_right
  have hnull := Bernstein.Sard.scalar_sard_E6 U hU (f ∘ (extChartAt I6 c).symm) hcomp
  apply measure_mono_null _ hnull
  rintro t ⟨z, ⟨hz, hcrit⟩, hzt⟩
  refine ⟨z, ⟨⟨hz, hcrit.1⟩, ?_⟩, hzt⟩
  exact chart_fderiv_zero_of_punctured o f hf c hz hcrit.1 hcrit.2
theorem pole_critical_values_null (o : M) (f : M → ℝ)
    (hf : ContMDiffOn I6 𝓘(ℝ, ℝ) ∞ f ({o}ᶜ : Set M)) :
    volume (f '' poleCriticalSet o f) = 0 := by
  rw [poleCriticalSet, image_union, image_singleton]
  exact measure_union_null (measure_singleton _) (punctured_critical_values_null o f hf)
public def poleCriticalCarrier (o : M) (f : M → ℝ) : Set ℝ :=
  toMeasurable volume (f '' poleCriticalSet o f)
omit [T1Space M] [IsManifold I6 ∞ M] [SecondCountableTopology M] in
theorem measurableSet_poleCriticalCarrier
    [T1Space M] [IsManifold I6 ∞ M] [SecondCountableTopology M] (o : M) (f : M → ℝ) :
    MeasurableSet (poleCriticalCarrier o f) := measurableSet_toMeasurable _ _
theorem poleCriticalCarrier_null (o : M) (f : M → ℝ)
    (hf : ContMDiffOn I6 𝓘(ℝ, ℝ) ∞ f ({o}ᶜ : Set M)) :
    volume (poleCriticalCarrier o f) = 0 := by
  rw [poleCriticalCarrier, measure_toMeasurable]
  exact pole_critical_values_null o f hf
omit [T1Space M] [IsManifold I6 ∞ M] [SecondCountableTopology M] in
theorem mapsTo_poleCriticalCarrier
    [T1Space M] [IsManifold I6 ∞ M] [SecondCountableTopology M] (o : M) (f : M → ℝ) :
    MapsTo f (poleCriticalSet o f) (poleCriticalCarrier o f) := by
  intro x hx
  exact subset_toMeasurable volume _ ⟨x, hx, rfl⟩
end StableBernstein.W26
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SardProof ===
section
open Set MeasureTheory
open scoped ContDiff
namespace CircleDomainRigidity
theorem smoothPlanarSard : SmoothPlanarSard := by
  intro f hf _
  have h := Bernstein.Sard.scalar_sard_finrank_le_six (E := ℂ)
    (by rw [Complex.finrank_real_complex]; norm_num) univ isOpen_univ f hf.contDiffOn
  simpa only [mem_univ, true_and] using h
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.DerivativeLipschitzPartition ===
section
open Set Function Filter Topology
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma local_derivative_lipschitz_bound
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {x : ℝ} (hx : x ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set ℝ) (K : ℝ≥0), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      LipschitzOnWith K γ U ∧ ∀ y ∈ U, (K : ℝ) ≤ ‖d y‖ + ε := by
  let K : ℝ≥0 := ⟨‖d x‖ + ε / 2, by positivity⟩
  have hK : ‖d x‖₊ < K := by
    change ‖d x‖ < ‖d x‖ + ε / 2
    linarith
  obtain ⟨V, hV, hLip⟩ := (hd x hx).exists_lipschitzOnWith_of_nnnorm_lt K hK
  have hn : {y : ℝ | (K : ℝ) < ‖d y‖ + ε} ∈ 𝓝 x := by
    apply ((hc.continuousAt (hD.mem_nhds hx)).norm.add_const ε).preimage_mem_nhds
    exact Ioi_mem_nhds (by change ‖d x‖ + ε / 2 < ‖d x‖ + ε; linarith)
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp (inter_mem hV (inter_mem (hD.mem_nhds hx) hn))
  exact ⟨U, K, hU, hxU, fun y hy => (hUsub hy).2.1,
    hLip.mono (fun y hy => (hUsub hy).1), fun y hy => (hUsub hy).2.2.le⟩
lemma derivative_lipschitz_partition
    {D : Set ℝ} (hD : IsOpen D) (hne : D.Nonempty)
    {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ℕ → Set ℝ) (K : ℕ → ℝ≥0),
      (∀ n, MeasurableSet (A n)) ∧ Pairwise (Disjoint on A) ∧ (⋃ n, A n) = D ∧
      (∀ n, LipschitzOnWith (K n) γ (A n)) ∧
      ∀ n y, y ∈ A n → (K n : ℝ) ≤ ‖d y‖ + ε := by
  classical
  let : Nonempty D := hne.to_subtype
  choose U K hUo hxU hUD hLip hnorm using fun x : D =>
    local_derivative_lipschitz_bound hD hd hc x.property hε
  have hcov : D ⊆ ⋃ x : D, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have hlin : IsLindelof D := (isLindelof_iff_lindelofSpace).mpr inferInstance
  obtain ⟨v, hv⟩ := hlin.indexed_countable_subcover U hUo hcov
  let A : ℕ → Set ℝ := disjointed (fun n => U (v n))
  have hAU : ∀ n, A n ⊆ U (v n) := fun n => disjointed_subset _ n
  refine ⟨A, fun n => K (v n), (fun n => MeasurableSet.disjointed (fun j => (hUo (v j)).measurableSet) n),
    disjoint_disjointed _, ?_, (fun n => (hLip (v n)).mono (hAU n)), ?_⟩
  · change (⋃ n, disjointed (fun j => U (v j)) n) = D
    rw [iUnion_disjointed]
    exact (iUnion_subset (fun n => hUD (v n))).antisymm hv
  · exact fun n y hy => hnorm (v n) y (hAU n hy)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CurveHausdorffUpper ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
lemma curve_hausdorff_upper_add_error
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {S : Set ℝ} (hS : MeasurableSet S) (hSD : S ⊆ D) {ε : ℝ} (hε : 0 < ε) :
    (μH[1] : Measure ℂ) (γ '' S) ≤
      (∫⁻ t in S, ENNReal.ofReal ‖d t‖) + ENNReal.ofReal ε * volume S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨A, K, hA, hdisj, hcover, hLip, hnorm⟩ :=
    derivative_lipschitz_partition hD (hne.mono hSD) hd hc hε
  have hsets : (⋃ n, S ∩ A n) = S := by
    rw [← inter_iUnion, hcover, inter_eq_left.mpr hSD]
  calc
    (μH[1] : Measure ℂ) (γ '' S) =
        (μH[1] : Measure ℂ) (⋃ n, γ '' (S ∩ A n)) := by rw [← image_iUnion, hsets]
    _ ≤ ∑' n, (μH[1] : Measure ℂ) (γ '' (S ∩ A n)) := measure_iUnion_le _
    _ ≤ ∑' n, ∫⁻ t in S ∩ A n, ENNReal.ofReal (‖d t‖ + ε) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hbound : (μH[1] : Measure ℂ) (γ '' (S ∩ A n)) ≤
          (K n : ℝ≥0∞) * volume (S ∩ A n) := by
        simpa only [ENNReal.rpow_one, hausdorffMeasure_real] using
          ((hLip n).mono inter_subset_right).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
      apply hbound.trans
      rw [← Measure.restrict_apply_univ, ← lintegral_const]
      apply setLIntegral_mono' (hS.inter (hA n))
      intro t ht
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (hnorm n t ht.2)
    _ = ∫⁻ t in S, ENNReal.ofReal (‖d t‖ + ε) := by
      rw [← lintegral_iUnion (fun n => hS.inter (hA n))
        (fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right), hsets]
    _ = (∫⁻ t in S, ENNReal.ofReal ‖d t‖) + ENNReal.ofReal ε * volume S := by
      simp_rw [ENNReal.ofReal_add (norm_nonneg _) hε.le]
      rw [lintegral_add_right (f := fun t => ENNReal.ofReal ‖d t‖)
        (g := fun _ => ENNReal.ofReal ε) measurable_const]
      simp only [lintegral_const, Measure.restrict_apply_univ]
lemma curve_hausdorff_upper
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D) :
    (μH[1] : Measure ℂ) (γ '' S) ≤ ∫⁻ t in S, ENNReal.ofReal ‖d t‖ := by
  have hεlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := (tendsto_const_nhds (x := ∫⁻ t in S, ENNReal.ofReal ‖d t‖)).add
    (ENNReal.Tendsto.mul_const hεlim (Or.inr (hb.measure_lt_top (μ := volume)).ne))
  simp only [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht (fun (n : ℕ) => curve_hausdorff_upper_add_error hD hd hc hS hSD (ε := 1 / (n + 1 : ℝ)) (by exact one_div_pos.mpr (by positivity)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CurveLowerDistance ===
section
open Set Function Filter Topology
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma real_clm_eq_toSpanSingleton (d : ℝ →L[ℝ] ℂ) :
    d = ContinuousLinearMap.toSpanSingleton ℝ (d 1) := by
  apply ContinuousLinearMap.ext
  intro t
  change d t = t • d 1
  simpa using d.map_smul t (1 : ℝ)
lemma norm_real_clm_apply (d : ℝ →L[ℝ] ℂ) (t : ℝ) :
    ‖d t‖ = ‖d‖ * |t| := by
  have hn := congrArg norm (real_clm_eq_toSpanSingleton d)
  rw [ContinuousLinearMap.norm_toSpanSingleton] at hn
  have ht : d t = t • d 1 := by simpa using d.map_smul t (1 : ℝ)
  rw [ht, norm_smul, Real.norm_eq_abs, ← hn, mul_comm]
lemma local_curve_lower_distance
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {x : ℝ} (hx : x ∈ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      (∀ y ∈ U, ‖d y‖ ≤ ‖d x‖ + δ) ∧
      ∀ a ∈ U, ∀ b ∈ U, (‖d x‖ - δ) * dist a b ≤ dist (γ a) (γ b) := by
  have hR := (hd x hx).sub (d x).hasStrictFDerivAt
  let K : ℝ≥0 := ⟨δ, hδ.le⟩
  obtain ⟨V, hV, hLip⟩ := hR.exists_lipschitzOnWith_of_nnnorm_lt K (by simpa [K])
  have hn : {y : ℝ | ‖d y‖ < ‖d x‖ + δ} ∈ 𝓝 x :=
    (hc.continuousAt (hD.mem_nhds hx)).norm.preimage_mem_nhds
      (Iio_mem_nhds (by linarith))
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp (inter_mem hV (inter_mem (hD.mem_nhds hx) hn))
  refine ⟨U, hUo, hxU, (fun y hy => (hUsub hy).2.1),
    (fun y hy => (hUsub hy).2.2.le), ?_⟩
  intro a ha b hb
  have hr := lipschitzOnWith_iff_norm_sub_le.mp hLip (hUsub ha).1 (hUsub hb).1
  have hre : (γ a - d x a) - (γ b - d x b) = (γ a - γ b) - d x (a - b) := by
    rw [map_sub]
    abel
  simp only [Pi.sub_apply] at hr
  rw [hre] at hr
  have ht : ‖d x (a - b)‖ ≤ ‖γ a - γ b‖ + ‖(γ a - γ b) - d x (a - b)‖ := by
    have he : d x (a - b) = (γ a - γ b) - ((γ a - γ b) - d x (a - b)) := by abel
    nth_rw 1 [he]
    exact norm_sub_le _ _
  rw [norm_real_clm_apply] at ht
  change ‖(γ a - γ b) - d x (a - b)‖ ≤ δ * ‖a - b‖ at hr
  rw [Real.norm_eq_abs] at hr
  rw [Real.dist_eq, dist_eq_norm]
  nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CurveHausdorffLower ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
lemma lower_distance_hausdorff
    {γ : ℝ → ℂ} {U S : Set ℝ} (hSU : S ⊆ U) (k : ℝ≥0)
    (h : ∀ a ∈ U, ∀ b ∈ U, (k : ℝ) * dist a b ≤ dist (γ a) (γ b)) :
    (k : ℝ≥0∞) * volume S ≤ (μH[1] : Measure ℂ) (γ '' S) := by
  by_cases hk : k = 0
  · simp [hk]
  have hkR : (0 : ℝ) < k := by exact_mod_cast pos_iff_ne_zero.mpr hk
  let T : Set U := {x | (x : ℝ) ∈ S}
  let g : U → ℂ := fun x => γ x
  have hg : AntilipschitzWith k⁻¹ g := by
    apply AntilipschitzWith.of_le_mul_dist
    intro a b
    change dist (a : ℝ) (b : ℝ) ≤ (k⁻¹ : ℝ≥0) * dist (γ a) (γ b)
    rw [NNReal.coe_inv, inv_mul_eq_div, le_div_iff₀ hkR]
    simpa only [mul_comm] using h a a.property b b.property
  have hT : Subtype.val '' T = S := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, hSU hx⟩, hx, rfl⟩
  have hmeasure : (μH[1] : Measure U) T = volume S := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1)), hT,
      hausdorffMeasure_real]
  have himage : g '' T = γ '' S := by
    change (γ ∘ Subtype.val) '' T = γ '' S
    rw [image_comp, hT]
  have hb := hg.le_hausdorffMeasure_image (by norm_num : (0 : ℝ) ≤ 1) T
  rw [hmeasure, himage, ENNReal.rpow_one, ENNReal.coe_inv hk] at hb
  have hk0 : (k : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hk
  calc
    (k : ℝ≥0∞) * volume S ≤ (k : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹ * (μH[1] : Measure ℂ) (γ '' S)) :=
      mul_le_mul' le_rfl hb
    _ = (μH[1] : Measure ℂ) (γ '' S) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hk0 ENNReal.coe_ne_top, one_mul]
lemma derivative_lower_distance_partition
    {D : Set ℝ} (hD : IsOpen D) (hne : D.Nonempty)
    {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ℕ → Set ℝ) (k : ℕ → ℝ≥0),
      (∀ n, MeasurableSet (A n)) ∧ Pairwise (Disjoint on A) ∧ (⋃ n, A n) = D ∧
      (∀ n a, a ∈ A n → ∀ b ∈ A n, (k n : ℝ) * dist a b ≤ dist (γ a) (γ b)) ∧
      ∀ n y, y ∈ A n → ‖d y‖ ≤ (k n : ℝ) + ε := by
  classical
  let : Nonempty D := hne.to_subtype
  choose U hUo hxU hUD hnorm hdist using fun x : D =>
    local_curve_lower_distance hD hd hc x.property (show 0 < ε / 2 by linarith)
  let k : D → ℝ≥0 := fun x => ⟨max (‖d x‖ - ε / 2) 0, le_max_right _ _⟩
  have hkdist : ∀ x : D, ∀ a ∈ U x, ∀ b ∈ U x,
      (k x : ℝ) * dist a b ≤ dist (γ a) (γ b) := by
    intro x a ha b hb
    change max (‖d (x : ℝ)‖ - ε / 2) 0 * dist a b ≤ dist (γ a) (γ b)
    by_cases hx : 0 ≤ ‖d (x : ℝ)‖ - ε / 2
    · simpa only [max_eq_left hx] using hdist x a ha b hb
    · simp only [max_eq_right (le_of_not_ge hx), zero_mul, dist_nonneg]
  have hknorm : ∀ x : D, ∀ y ∈ U x, ‖d y‖ ≤ (k x : ℝ) + ε := by
    intro x y hy
    have hm := le_max_left (‖d (x : ℝ)‖ - ε / 2) 0
    have hn := hnorm x y hy
    change ‖d y‖ ≤ max (‖d (x : ℝ)‖ - ε / 2) 0 + ε
    linarith
  have hcov : D ⊆ ⋃ x : D, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have hlin : IsLindelof D := (isLindelof_iff_lindelofSpace).mpr inferInstance
  obtain ⟨v, hv⟩ := hlin.indexed_countable_subcover U hUo hcov
  let A : ℕ → Set ℝ := disjointed (fun n => U (v n))
  have hAU : ∀ n, A n ⊆ U (v n) := fun n => disjointed_subset _ n
  refine ⟨A, fun n => k (v n),
    (fun n => MeasurableSet.disjointed (fun j => (hUo (v j)).measurableSet) n),
    disjoint_disjointed _, ?_, ?_, ?_⟩
  · change (⋃ n, disjointed (fun j => U (v j)) n) = D
    rw [iUnion_disjointed]
    exact (iUnion_subset (fun n => hUD (v n))).antisymm hv
  · exact fun n a ha b hb => hkdist (v n) a (hAU n ha) b (hAU n hb)
  · exact fun n y hy => hknorm (v n) y (hAU n hy)
lemma curve_hausdorff_lower_add_error
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hSD : S ⊆ D)
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ t in S, ENNReal.ofReal ‖d t‖) ≤
      (μH[1] : Measure ℂ) (γ '' S) + ENNReal.ofReal ε * volume S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨A, k, hA, hdisj, hcover, hdist, hnorm⟩ :=
    derivative_lower_distance_partition hD (hne.mono hSD) hd hc hε
  have hsets : (⋃ n, S ∩ A n) = S := by
    rw [← inter_iUnion, hcover, inter_eq_left.mpr hSD]
  have hdj : Pairwise (Disjoint on fun n => S ∩ A n) :=
    fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right
  have hcont : ContinuousOn γ D := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have him : ∀ n, MeasurableSet (γ '' (S ∩ A n)) := fun n =>
    (hS.inter (hA n)).image_of_continuousOn_injOn
      (hcont.mono (inter_subset_left.trans hSD)) (hi.mono (inter_subset_left.trans hSD))
  have hidj : Pairwise (Disjoint on fun n => γ '' (S ∩ A n)) := fun i j hij =>
    (hdj hij).image hi (inter_subset_left.trans hSD) (inter_subset_left.trans hSD)
  calc
    (∫⁻ t in S, ENNReal.ofReal ‖d t‖) =
        ∑' n, ∫⁻ t in S ∩ A n, ENNReal.ofReal ‖d t‖ := by
      rw [← lintegral_iUnion (fun n => hS.inter (hA n)) hdj, hsets]
    _ ≤ ∑' n, ((μH[1] : Measure ℂ) (γ '' (S ∩ A n)) + ENNReal.ofReal ε * volume (S ∩ A n)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hb : (∫⁻ t in S ∩ A n, ENNReal.ofReal ‖d t‖) ≤
          ((k n : ℝ≥0∞) + ENNReal.ofReal ε) * volume (S ∩ A n) := by
        rw [← Measure.restrict_apply_univ, ← lintegral_const]
        apply setLIntegral_mono' (hS.inter (hA n))
        intro t ht
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg _) hε.le]
        exact ENNReal.ofReal_le_ofReal (hnorm n t ht.2)
      rw [add_mul] at hb
      exact hb.trans (add_le_add
        (lower_distance_hausdorff inter_subset_right (k n) (hdist n)) le_rfl)
    _ = (∑' n, (μH[1] : Measure ℂ) (γ '' (S ∩ A n))) +
        ENNReal.ofReal ε * ∑' n, volume (S ∩ A n) := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ = (μH[1] : Measure ℂ) (γ '' S) + ENNReal.ofReal ε * volume S := by
      rw [← measure_iUnion hidj him, ← measure_iUnion hdj (fun n => hS.inter (hA n)),
        ← image_iUnion, hsets]
lemma curve_hausdorff_lower
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D) :
    (∫⁻ t in S, ENNReal.ofReal ‖d t‖) ≤ (μH[1] : Measure ℂ) (γ '' S) := by
  have hεlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := (tendsto_const_nhds (x := (μH[1] : Measure ℂ) (γ '' S))).add
    (ENNReal.Tendsto.mul_const hεlim (Or.inr (hb.measure_lt_top (μ := volume)).ne))
  simp only [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht (fun (n : ℕ) => curve_hausdorff_lower_add_error hD hd hc hi hS hSD
    (ε := 1 / (n + 1 : ℝ)) (one_div_pos.mpr (by positivity)))
lemma curve_hausdorff_eq_integral
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D) :
    (μH[1] : Measure ℂ) (γ '' S) = ∫⁻ t in S, ENNReal.ofReal ‖d t‖ :=
  (curve_hausdorff_upper hD hd hc hS hb hSD).antisymm
    (curve_hausdorff_lower hD hd hc hi hS hb hSD)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedCurveLength ===
section
open Set Function MeasureTheory Metric Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
public noncomputable def curveOnSet (S : Set ℝ) (γ : ℝ → ℂ) : ℝ → ℂ := by
  classical
  exact S.piecewise γ (fun _ => 0)
lemma curve_length_map_measure
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D) :
    Measure.map (curveOnSet S γ)
      ((volume.restrict S).withDensity (fun t => ENNReal.ofReal ‖d t‖)) =
      (μH[1] : Measure ℂ).restrict (γ '' S) := by
  classical
  let g : ℝ → ℂ := curveOnSet S γ
  have hγ : ContinuousOn γ S := fun x hx => (hd x (hSD hx)).continuousAt.continuousWithinAt
  have hg : Measurable g := hγ.measurable_piecewise continuousOn_const hS
  apply Measure.ext
  intro B hB
  have hT : MeasurableSet (S ∩ g ⁻¹' B) := hS.inter (hg hB)
  have him : γ '' (S ∩ g ⁻¹' B) = B ∩ γ '' S := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht, htB⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, g, curveOnSet, piecewise_eq_of_mem S γ (fun _ => 0) ht] using htB, ⟨t, ht, rfl⟩⟩
    · rintro ⟨hz, t, ht, rfl⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      simpa only [mem_preimage, g, curveOnSet, piecewise_eq_of_mem S γ (fun _ => 0) ht] using hz
  change Measure.map g _ B = _
  rw [Measure.map_apply hg hB, withDensity_apply _ (hg hB), Measure.restrict_restrict (hg hB),
    Measure.restrict_apply hB]
  rw [inter_comm (g ⁻¹' B) S, ← curve_hausdorff_eq_integral hD hd hc hi hT (hb.subset inter_subset_left)
    (inter_subset_left.trans hSD), him]
lemma weighted_curve_length
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z in γ '' S, q z ∂μH[1]) =
      ∫⁻ t in S, q (γ t) * ENNReal.ofReal ‖d t‖ := by
  classical
  let g : ℝ → ℂ := curveOnSet S γ
  have hγ : ContinuousOn γ S := fun x hx => (hd x (hSD hx)).continuousAt.continuousWithinAt
  have hg : Measurable g := hγ.measurable_piecewise continuousOn_const hS
  have hdmeas : AEMeasurable (fun t => ENNReal.ofReal ‖d t‖) (volume.restrict S) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hc.mono hSD).norm).aemeasurable hS
  rw [← curve_length_map_measure hD hd hc hi hS hb hSD, lintegral_map hq hg,
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun t => q (g t)) hdmeas (hq.comp hg).aemeasurable]
  apply setLIntegral_congr_fun hS
  intro t ht
  simp only [Pi.mul_apply, g, curveOnSet, piecewise_eq_of_mem S γ (fun _ => 0) ht, mul_comm]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LineDerivativeLocality ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma ae_deriv_zero_of_eqOn_const {f : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (h : EqOn f (fun _ => c) S) :
    ∀ᵐ x ∂volume, x ∈ S → deriv f x = 0 := by
  have hnull : volume {x ∈ S | 𝓝[S ∩ Ioi x] x = ⊥} = 0 :=
    countable_setOfPred_isolated_right_within.measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hxs
  let : NeBot (𝓝[S ∩ Ioi x] x) := ⟨fun hbot => hx ⟨hxs, hbot⟩⟩
  have hfreq : ∃ᶠ y in 𝓝[S ∩ Ioi x] x, f y = c := by
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h hy.1
  apply deriv_zero_of_frequently_const
  exact hfreq.filter_mono (nhdsWithin_mono _ (fun y hy => ne_of_gt hy.2))
lemma ae_derivative_eq_of_eqOn {f g : ℝ → ℝ} {S : Set ℝ} (h : EqOn f g S) :
    ∀ᵐ x ∂volume, x ∈ S → ∀ a b : ℝ, HasDerivAt f a x → HasDerivAt g b x → a = b := by
  have he : EqOn (fun x => f x-g x) (fun _ => (0:ℝ)) S := fun x hx => sub_eq_zero.mpr (h hx)
  filter_upwards [ae_deriv_zero_of_eqOn_const he] with x hx hxs a b ha hb
  have hd := (ha.sub hb).deriv
  have hz := hx hxs
  change deriv (f-g) x = 0 at hz
  rw [hd] at hz
  exact sub_eq_zero.mp hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ApproximateCurveDerivative ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma ae_curve_derivative_sub_le {γ : ℝ → ℂ} {A : ℝ →L[ℝ] ℂ}
    {S : Set ℝ} {δ : ℝ≥0} (ha : ApproximatesLinearOn γ A S δ)
    {d : ℝ → ℝ →L[ℝ] ℂ} :
    ∀ᵐ x ∂volume, x ∈ S → HasFDerivWithinAt γ (d x) S x → ‖d x-A‖ ≤ δ := by
  have hnull : volume {x ∈ S | 𝓝[S ∩ Ioi x] x = ⊥} = 0 :=
    countable_setOfPred_isolated_right_within.measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hxS hd
  let : NeBot (𝓝[S ∩ Ioi x] x) := ⟨fun hbot => hx ⟨hxS, hbot⟩⟩
  have hh : HasDerivWithinAt (γ-(A : ℝ → ℂ)) ((d x-A) 1) S x :=
    (hd.sub A.hasFDerivAt.hasFDerivWithinAt).hasDerivWithinAt
  have hl : Tendsto (fun y => ‖slope (γ-(A : ℝ → ℂ)) x y‖)
      (𝓝[S ∩ Ioi x] x) (𝓝 ‖(d x-A) 1‖) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hh).norm.mono_left
      (nhdsWithin_mono _ (fun y hy => ⟨hy.1, ne_of_gt hy.2⟩))
  have hbound : ∀ᶠ y in 𝓝[S ∩ Ioi x] x, ‖slope (γ-(A : ℝ → ℂ)) x y‖ ≤ (δ:ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hdist := ha.lipschitzOnWith.dist_le_mul y hy.1 x hxS
    rw [dist_eq_norm, Real.dist_eq] at hdist
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
    apply (inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hy.2)))).mpr
    simpa only [vsub_eq_sub, mul_comm] using hdist
  have hb := le_of_tendsto hl hbound
  simpa only [norm_real_clm_apply, abs_one, mul_one] using hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ApproximateCurveDistances ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma approximate_curve_lower_distance {γ : ℝ → ℂ} {A : ℝ →L[ℝ] ℂ}
    {S : Set ℝ} {δ : ℝ≥0} (ha : ApproximatesLinearOn γ A S δ) :
    ∀ x ∈ S, ∀ y ∈ S,
      (Real.toNNReal (‖A‖-(δ:ℝ)) : ℝ) * dist x y ≤ dist (γ x) (γ y) := by
  intro x hx y hy
  have hr := ha x hx y hy
  have ht : ‖A (x-y)‖ ≤ ‖γ x-γ y‖ + ‖γ x-γ y-A (x-y)‖ := by
    have he : A (x-y) = (γ x-γ y)-(γ x-γ y-A (x-y)) := by abel
    nth_rw 1 [he]
    exact norm_sub_le _ _
  rw [norm_real_clm_apply] at ht
  rw [Real.dist_eq, dist_eq_norm]
  by_cases hp : 0 ≤ ‖A‖-(δ:ℝ)
  · rw [Real.coe_toNNReal _ hp]
    rw [Real.norm_eq_abs] at hr
    nlinarith
  · rw [Real.toNNReal_of_nonpos (le_of_not_ge hp), NNReal.coe_zero, zero_mul]
    exact norm_nonneg _
lemma differentiable_curve_distance_partition {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    {S : Set ℝ} (hS : MeasurableSet S) (hd : ∀ x ∈ S, HasFDerivWithinAt γ (d x) S x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ℕ → Set ℝ) (K k : ℕ → ℝ≥0),
      (∀ n, MeasurableSet (B n)) ∧ Pairwise (Disjoint on B) ∧ (⋃ n, B n) = S ∧
      (∀ n, LipschitzOnWith (K n) γ (B n)) ∧
      (∀ n x, x ∈ B n → ∀ y ∈ B n, (k n : ℝ)*dist x y ≤ dist (γ x) (γ y)) ∧
      ∀ n, ∀ᵐ x ∂volume.restrict (B n),
        (K n : ℝ) ≤ ‖d x‖+ε ∧ ‖d x‖ ≤ (k n : ℝ)+ε := by
  let δ : ℝ≥0 := ⟨ε/2, (half_pos hε).le⟩
  obtain ⟨t, A, htDisj, htMeas, htCover, htApprox, _⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt γ S d
      hd (fun _ => δ)
      (fun _ => ne_of_gt (show 0 < δ by exact half_pos hε))
  let B : ℕ → Set ℝ := fun n => S ∩ t n
  let K : ℕ → ℝ≥0 := fun n => ‖A n‖₊+δ
  let k : ℕ → ℝ≥0 := fun n => Real.toNNReal (‖A n‖-(δ:ℝ))
  have hB (n : ℕ) : MeasurableSet (B n) := hS.inter (htMeas n)
  refine ⟨B, K, k, hB, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j hij => (htDisj hij).mono inter_subset_right inter_subset_right
  · simp only [B, ← inter_iUnion, inter_eq_left.mpr htCover]
  · intro n
    exact lipschitzOnWith_iff_restrict.mpr (htApprox n).lipschitz
  · intro n
    exact approximate_curve_lower_distance (htApprox n)
  · intro n
    filter_upwards [ae_restrict_of_ae (ae_curve_derivative_sub_le (htApprox n)),
      ae_restrict_mem (hB n)] with x hx hxB
    have hnorm := hx hxB ((hd x hxB.1).mono inter_subset_left)
    have h1 := norm_sub_norm_le (A n) (d x)
    have h2 := norm_sub_norm_le (d x) (A n)
    rw [norm_sub_rev] at h1
    have hk : ‖A n‖-(δ:ℝ) ≤ (k n : ℝ) := Real.le_coe_toNNReal _
    change ‖A n‖+(ε/2) ≤ ‖d x‖+ε ∧ ‖d x‖ ≤ (k n : ℝ)+ε
    change ‖d x-A n‖ ≤ ε/2 at hnorm
    change ‖A n‖-ε/2 ≤ (k n : ℝ) at hk
    constructor <;> linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.DifferentiableCurveLength ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
lemma differentiable_curve_upper_error {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    {S : Set ℝ} (hS : MeasurableSet S) (hd : ∀ x ∈ S, HasFDerivWithinAt γ (d x) S x)
    {ε : ℝ} (hε : 0 < ε) :
    (μH[1] : Measure ℂ) (γ '' S) ≤
      (∫⁻ t in S, ENNReal.ofReal ‖d t‖) + ENNReal.ofReal ε * volume S := by
  obtain ⟨B, K, k, hB, hdj, hcov, hLip, _, hnorm⟩ :=
    differentiable_curve_distance_partition hS hd hε
  calc
    (μH[1] : Measure ℂ) (γ '' S) = (μH[1] : Measure ℂ) (⋃ n, γ '' B n) := by
      rw [← image_iUnion, hcov]
    _ ≤ ∑' n, (μH[1] : Measure ℂ) (γ '' B n) := measure_iUnion_le _
    _ ≤ ∑' n, ∫⁻ t in B n, ENNReal.ofReal (‖d t‖+ε) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hb : (μH[1] : Measure ℂ) (γ '' B n) ≤ (K n : ℝ≥0∞)*volume (B n) := by
        simpa only [ENNReal.rpow_one, hausdorffMeasure_real] using
          (hLip n).hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1)
      apply hb.trans
      rw [← Measure.restrict_apply_univ, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [hnorm n] with t ht
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal ht.1
    _ = ∫⁻ t in S, ENNReal.ofReal (‖d t‖+ε) := by
      rw [← lintegral_iUnion hB hdj, hcov]
    _ = (∫⁻ t in S, ENNReal.ofReal ‖d t‖)+ENNReal.ofReal ε*volume S := by
      simp_rw [ENNReal.ofReal_add (norm_nonneg _) hε.le]
      rw [lintegral_add_right (f := fun t => ENNReal.ofReal ‖d t‖)
        (g := fun _ => ENNReal.ofReal ε) measurable_const]
      simp only [lintegral_const, Measure.restrict_apply_univ]
lemma differentiable_curve_lower_error {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    {S : Set ℝ} (hS : MeasurableSet S) (hd : ∀ x ∈ S, HasFDerivWithinAt γ (d x) S x)
    (hi : InjOn γ S) {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ t in S, ENNReal.ofReal ‖d t‖) ≤
      (μH[1] : Measure ℂ) (γ '' S) + ENNReal.ofReal ε * volume S := by
  obtain ⟨B, K, k, hB, hdj, hcov, _, hdist, hnorm⟩ :=
    differentiable_curve_distance_partition hS hd hε
  have hBS (n : ℕ) : B n ⊆ S := hcov ▸ subset_iUnion B n
  have hcont : ContinuousOn γ S := fun x hx => (hd x hx).continuousWithinAt
  have him (n : ℕ) : MeasurableSet (γ '' B n) :=
    (hB n).image_of_continuousOn_injOn (hcont.mono (hBS n)) (hi.mono (hBS n))
  have hidj : Pairwise (Disjoint on fun n => γ '' B n) := fun i j hij =>
    (hdj hij).image hi (hBS i) (hBS j)
  calc
    (∫⁻ t in S, ENNReal.ofReal ‖d t‖) = ∑' n, ∫⁻ t in B n, ENNReal.ofReal ‖d t‖ := by
      rw [← lintegral_iUnion hB hdj, hcov]
    _ ≤ ∑' n, ((μH[1] : Measure ℂ) (γ '' B n)+ENNReal.ofReal ε*volume (B n)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hb : (∫⁻ t in B n, ENNReal.ofReal ‖d t‖) ≤
          ((k n : ℝ≥0∞)+ENNReal.ofReal ε)*volume (B n) := by
        rw [← Measure.restrict_apply_univ, ← lintegral_const]
        apply lintegral_mono_ae
        filter_upwards [hnorm n] with t ht
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg _) hε.le]
        exact ENNReal.ofReal_le_ofReal ht.2
      rw [add_mul] at hb
      exact hb.trans (add_le_add (lower_distance_hausdorff (Subset.rfl) (k n) (hdist n)) le_rfl)
    _ = (∑' n, (μH[1] : Measure ℂ) (γ '' B n))+ENNReal.ofReal ε*(∑' n, volume (B n)) := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ = (μH[1] : Measure ℂ) (γ '' S)+ENNReal.ofReal ε*volume S := by
      rw [← measure_iUnion hidj him, ← measure_iUnion hdj hB, ← image_iUnion, hcov]
lemma differentiable_curve_hausdorff_eq {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt γ (d x) S x) (hi : InjOn γ S) :
    (μH[1] : Measure ℂ) (γ '' S) = ∫⁻ t in S, ENNReal.ofReal ‖d t‖ := by
  have hεlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1/(n+1:ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hvan : Tendsto (fun n : ℕ => ENNReal.ofReal (1/(n+1:ℝ))*volume S) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hεlim
      (Or.inr (hb.measure_lt_top (μ := volume)).ne)
  apply le_antisymm
  · have ht := (tendsto_const_nhds (x := ∫⁻ t in S, ENNReal.ofReal ‖d t‖)).add hvan
    simp only [add_zero] at ht
    exact ge_of_tendsto' ht (fun n => differentiable_curve_upper_error hS hd
      (ε := 1/(n+1:ℝ)) (one_div_pos.mpr (by positivity)))
  · have ht := (tendsto_const_nhds (x := (μH[1] : Measure ℂ) (γ '' S))).add hvan
    simp only [add_zero] at ht
    exact ge_of_tendsto' ht (fun n => differentiable_curve_lower_error hS hd hi
      (ε := 1/(n+1:ℝ)) (one_div_pos.mpr (by positivity)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzCurveLength ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
lemma lipschitz_curve_hausdorff_eq {γ : ℝ → ℂ} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hi : InjOn γ S) :
    (μH[1] : Measure ℂ) (γ '' S) = ∫⁻ t in S, ENNReal.ofReal ‖deriv γ t‖ := by
  let D := {t | DifferentiableAt ℝ γ t}
  have hD : MeasurableSet D := measurableSet_of_differentiableAt ℝ γ
  have hae : ∀ᵐ t ∂volume, t ∈ D := hγ.ae_differentiableAt
  have hn : volume (S \ D) = 0 := by
    apply measure_mono_null (show S \ D ⊆ Dᶜ from fun _ hx => hx.2)
    exact measure_eq_zero_iff_ae_notMem.mpr (by simpa only [mem_compl_iff, not_not] using hae)
  have hex : (μH[1] : Measure ℂ) (γ '' (S \ D)) = 0 := by
    apply le_antisymm _ (by positivity)
    calc
      _ ≤ (K : ℝ≥0∞)^ (1:ℝ) * (μH[1] : Measure ℝ) (S \ D) :=
        hγ.hausdorffMeasure_image_le (by norm_num) _
      _ = 0 := by rw [hausdorffMeasure_real, hn, mul_zero]
  have he : (μH[1] : Measure ℂ) (γ '' S) = (μH[1] : Measure ℂ) (γ '' (S ∩ D)) := by
    apply le_antisymm _ (measure_mono (image_mono inter_subset_left))
    have hsub : γ '' S ⊆ γ '' (S ∩ D) ∪ γ '' (S \ D) := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases htD : t ∈ D
      · exact Or.inl ⟨t, ⟨ht, htD⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨ht, htD⟩, rfl⟩
    calc
      _ ≤ (μH[1] : Measure ℂ) (γ '' (S ∩ D) ∪ γ '' (S \ D)) := measure_mono hsub
      _ ≤ (μH[1] : Measure ℂ) (γ '' (S ∩ D))+(μH[1] : Measure ℂ) (γ '' (S \ D)) := measure_union_le _ _
      _ = _ := by rw [hex, add_zero]
  have hres : volume.restrict (S ∩ D) = volume.restrict S := by
    apply Measure.restrict_congr_set
    filter_upwards [hae] with t ht
    exact propext ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
  rw [he]
  have hd : ∀ t ∈ S ∩ D, HasFDerivWithinAt γ (fderiv ℝ γ t) (S ∩ D) t :=
    fun t ht => ht.2.hasFDerivAt.hasFDerivWithinAt
  have hformula := differentiable_curve_hausdorff_eq (hS.inter hD) (hb.subset inter_subset_left)
    hd (hi.mono inter_subset_left)
  rw [hres] at hformula
  simpa only [norm_deriv_eq_norm_fderiv] using hformula
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeightedLipschitzCurve ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
lemma lipschitz_curve_length_map_measure {γ : ℝ → ℂ} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hi : InjOn γ S) :
    Measure.map (curveOnSet S γ)
      ((volume.restrict S).withDensity (fun t => ENNReal.ofReal ‖deriv γ t‖)) =
      (μH[1] : Measure ℂ).restrict (γ '' S) := by
  classical
  let g := curveOnSet S γ
  have hg : Measurable g := hγ.continuous.continuousOn.measurable_piecewise continuousOn_const hS
  apply Measure.ext
  intro B hB
  have hT : MeasurableSet (S ∩ g ⁻¹' B) := hS.inter (hg hB)
  have him : γ '' (S ∩ g ⁻¹' B) = B ∩ γ '' S := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht, htB⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, g, curveOnSet, piecewise_eq_of_mem S γ (fun _ => 0) ht] using htB,
        ⟨t, ht, rfl⟩⟩
    · rintro ⟨hz, t, ht, rfl⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      simpa only [mem_preimage, g, curveOnSet, piecewise_eq_of_mem S γ (fun _ => 0) ht] using hz
  change Measure.map g _ B = _
  rw [Measure.map_apply hg hB, withDensity_apply _ (hg hB),
    Measure.restrict_restrict (hg hB), Measure.restrict_apply hB]
  rw [inter_comm (g ⁻¹' B) S,
    ← lipschitz_curve_hausdorff_eq hγ hT (hb.subset inter_subset_left) (hi.mono inter_subset_left), him]
lemma weighted_lipschitz_curve_length {γ : ℝ → ℂ} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hi : InjOn γ S)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z in γ '' S, q z ∂μH[1]) =
      ∫⁻ t in S, q (γ t)*ENNReal.ofReal ‖deriv γ t‖ := by
  classical
  let g := curveOnSet S γ
  have hg : Measurable g := hγ.continuous.continuousOn.measurable_piecewise continuousOn_const hS
  have hd : AEMeasurable (fun t => ENNReal.ofReal ‖deriv γ t‖) (volume.restrict S) :=
    ((measurable_deriv γ).norm.ennreal_ofReal).aemeasurable
  rw [← lipschitz_curve_length_map_measure hγ hS hb hi, lintegral_map hq hg,
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun t => q (g t)) hd (hq.comp hg).aemeasurable]
  apply setLIntegral_congr_fun hS
  intro t ht
  simp only [Pi.mul_apply, g, curveOnSet, piecewise_eq_of_mem S γ (fun _ => 0) ht, mul_comm]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.InverseOnDifferentiation ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma inverseOn_lipschitz {F : ℂ → ℂ} {S : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F)) :
    LipschitzOnWith K (invFunOn F S) (F '' S) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have h := hF.le_mul_dist ⟨invFunOn F S y, invFunOn_mem hy⟩
    ⟨invFunOn F S z, invFunOn_mem hz⟩
  simpa only [Subtype.dist_eq, domRestrict_apply, invFunOn_eq hy, invFunOn_eq hz] using h
lemma inverseOn_injOn {F : ℂ → ℂ} {S : Set ℂ} : InjOn (invFunOn F S) (F '' S) := by
  intro y hy z hz he
  have h := congrArg F he
  rwa [invFunOn_eq hy, invFunOn_eq hz] at h
lemma inverseOn_hasFDerivWithinAt {F : ℂ → ℂ} {S : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F)) {y : ℂ} (hy : y ∈ F '' S)
    (A : ℂ ≃L[ℝ] ℂ)
    (hd : HasFDerivWithinAt F (A : ℂ →L[ℝ] ℂ) S (invFunOn F S y)) :
    HasFDerivWithinAt (invFunOn F S) (A.symm : ℂ →L[ℝ] ℂ) (F '' S) y := by
  have hc := (inverseOn_lipschitz hF).continuousOn y hy
  have hm : MapsTo (invFunOn F S) (F '' S) S := fun _ hv => invFunOn_mem hv
  apply HasFDerivWithinAt.of_local_left_inverse (hc.tendsto_nhdsWithin hm) hd hy
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact invFunOn_eq hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularMapPieces ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
 public def linearInverseApproxRadius (A : ℂ →L[ℝ] ℂ) : ℝ≥0 :=
  (2*(‖A.inverse‖₊+1))⁻¹
lemma linearInverseApproxRadius_ne_zero (A : ℂ →L[ℝ] ℂ) :
    linearInverseApproxRadius A ≠ 0 := by
  unfold linearInverseApproxRadius
  apply inv_ne_zero
  positivity
lemma linearInverseApproxRadius_lt (e : ℂ ≃L[ℝ] ℂ) :
    linearInverseApproxRadius (e : ℂ →L[ℝ] ℂ) < ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
  unfold linearInverseApproxRadius
  rw [ContinuousLinearMap.inverse_equiv]
  have hN : 0 < ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊ := by exact_mod_cast e.symm.norm_pos
  apply (inv_lt_inv₀ (by positivity) hN).mpr
  calc
    _ < ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊+1 := lt_add_one _
    _ ≤ (‖(e.symm : ℂ →L[ℝ] ℂ)‖₊+1)+(‖(e.symm : ℂ →L[ℝ] ℂ)‖₊+1) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := (two_mul _).symm
lemma regular_map_measurable_pieces {F : ℂ → ℂ} {DF : ℂ → ℂ →L[ℝ] ℂ}
    {S : Set ℂ} (hS : MeasurableSet S) (hne : S.Nonempty)
    (hd : ∀ p ∈ S, HasFDerivAt F (DF p) p)
    (hi : ∀ p ∈ S, (DF p).IsInvertible) :
    ∃ (B : ℕ → Set ℂ) (L K : ℕ → ℝ≥0),
      (∀ n, MeasurableSet (B n)) ∧ Pairwise (Disjoint on B) ∧ (⋃ n, B n) = S ∧
      ∀ n, LipschitzOnWith (L n) F (B n) ∧ AntilipschitzWith (K n) ((B n).domRestrict F) := by
  obtain ⟨t, A, htDisj, htMeas, htCover, htApprox, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt F S DF
      (fun p hp => (hd p hp).hasFDerivWithinAt) linearInverseApproxRadius
      linearInverseApproxRadius_ne_zero
  have hAi (n : ℕ) : (A n).IsInvertible := by
    obtain ⟨p, hp, hAp⟩ := hA hne n
    rw [hAp]
    exact hi p hp
  choose e he using hAi
  let B : ℕ → Set ℂ := fun n => S ∩ t n
  let L : ℕ → ℝ≥0 := fun n => ‖A n‖₊+linearInverseApproxRadius (A n)
  let K : ℕ → ℝ≥0 := fun n =>
    (‖((e n).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹-linearInverseApproxRadius (A n))⁻¹
  refine ⟨B, L, K, (fun n => hS.inter (htMeas n)), ?_, ?_, ?_⟩
  · exact fun i j hij => (htDisj hij).mono inter_subset_right inter_subset_right
  · simp only [B, ← inter_iUnion, inter_eq_left.mpr htCover]
  · intro n
    refine ⟨lipschitzOnWith_iff_restrict.mpr (htApprox n).lipschitz, ?_⟩
    have hh := htApprox n
    rw [← he n] at hh
    dsimp only [K, B]
    rw [← he n]
    exact hh.antilipschitz (Or.inr (linearInverseApproxRadius_lt (e n)))
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m28 : Prop := OAI.CircleDomainRigidity.PlanarSchoenflies
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m28
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → OAI.CD_SM.m23 → OAI.CD_SM.m24 → OAI.CD_SM.m25 → OAI.CD_SM.m26 → OAI.CD_SM.m27 → OAI.CD_SM.m28 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
