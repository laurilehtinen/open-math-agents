import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Geometry.Cannon.Beltrami.CauchySymbol ===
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
namespace CannonBeltrami
lemma integral_inverse_fourier_mul {f g : ℂ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ z, (𝓕⁻ f) z*g z = ∫ z, f z*(𝓕⁻ g) z := by
  have hL : Continuous (fun p : ℂ × ℂ => (-(innerₗ ℂ)) p.1 p.2) :=
    continuous_inner.neg
  have he : (-(innerₗ ℂ)).flip= -(innerₗ ℂ) := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have ht := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ ℂ)) Real.continuous_fourierChar hL hf hg
  rw [he] at ht
  exact ht
lemma inverse_fourier_l2_test (f : Lp ℂ 2 (volume : Measure ℂ))
    (hf : Integrable (f : ℂ → ℂ)) (g : SchwartzMap ℂ ℂ) :
    ∫ z, g z*(𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) z =
      ∫ z, g z*(𝓕⁻ (f : ℂ → ℂ)) z := by
  have ht := congrArg (fun u : TemperedDistribution ℂ ℂ => u g)
    (Lp.fourierInv_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,
    smul_eq_mul] at ht
  have hp := integral_inverse_fourier_mul hf g.integrable
  calc
    _ = ∫ z, (𝓕⁻ g) z*f z := ht.symm
    _ = ∫ z, f z*(𝓕⁻ (g : ℂ → ℂ)) z := by
      congr 1; funext z; rw [mul_comm,SchwartzMap.fourierInv_coe]
    _ = ∫ z, (𝓕⁻ (f : ℂ → ℂ)) z*g z := hp.symm
    _ = _ := by congr 1; funext z; exact mul_comm _ _
lemma inverse_fourier_l2_real_test (f : Lp ℂ 2 (volume : Measure ℂ))
    (hf : Integrable (f : ℂ → ℂ)) (g : ℂ → ℝ)
    (hgd : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    ∫ z, g z • (𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) z =
      ∫ z, g z • (𝓕⁻ (f : ℂ → ℂ)) z := by
  have hgs' : HasCompactSupport (fun z => (g z:ℂ)) := HasCompactSupport.comp_left (g := Complex.ofReal) hgs Complex.ofReal_zero
  have hgd' : ContDiff ℝ ∞ (fun z => (g z:ℂ)) := Complex.ofRealCLM.contDiff.comp hgd
  let sg : SchwartzMap ℂ ℂ := hgs'.toSchwartzMap hgd'
  have ht := inverse_fourier_l2_test f hf sg
  change (∫ z, (g z : ℂ)*(𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) z) =
    (∫ z, (g z:ℂ)*(𝓕⁻ (f:ℂ → ℂ)) z) at ht
  simpa only [Complex.real_smul] using ht
lemma continuous_inverse_fourier {f : ℂ → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) :=
  VectorFourier.fourierIntegral_continuous (L := -(innerₗ ℂ))
    Real.continuous_fourierChar continuous_inner.neg hf
theorem inverse_fourier_l2_ae (f : Lp ℂ 2 (volume : Measure ℂ))
    (hf : Integrable (f : ℂ → ℂ)) :
    (𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) =ᵐ[volume] 𝓕⁻ (f : ℂ → ℂ) := by
  have hloc : LocallyIntegrable (𝓕⁻ f : Lp ℂ 2 (volume : Measure ℂ)) volume :=
    (Lp.memLp (𝓕⁻ f)).locallyIntegrable (by norm_num)
  exact ae_eq_of_integral_contDiff_smul_eq hloc
    (continuous_inverse_fourier hf).locallyIntegrable (inverse_fourier_l2_real_test f hf)
end CannonBeltrami
namespace CannonBeltrami
open FourierTransform
open scoped RealInnerProductSpace
lemma SmoothL2.representative_ae {f : PlaneL2} (hf : SmoothL2 f) :
    f =ᵐ[volume] smoothRepresentative f := by
  have h := inverse_fourier_l2_ae (planeFourier f) hf.fourier_integrable
  have he : (𝓕⁻ (planeFourier f) : PlaneL2)=f := planeFourier.symm_apply_apply f
  rw [he] at h
  exact h
lemma SmoothL2.beurling {f : PlaneL2} (hf : SmoothL2 f) : SmoothL2 (beurling f) :=
  fun n => (hf n).beurling
lemma fourierSMulRight_inverse (f : ℂ → ℂ) (z v : ℂ) :
    VectorFourier.fourierSMulRight (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) f z v =
      directionSymbol v z*f z := by
  change -(2*(Real.pi:ℂ)*Complex.I) • (-inner ℝ z v) • f z = directionSymbol v z*f z
  simp only [Complex.real_smul,smul_eq_mul,directionSymbol]
  push_cast
  rw [real_inner_comm z v]
  ring
lemma SmoothL2.integrable_fourierSMulRight {f : PlaneL2} (hf : SmoothL2 f) :
    Integrable (VectorFourier.fourierSMulRight
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) (planeFourier f)) volume := by
  let L := -(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
  apply ((hf.fourier_moments 1).const_mul (2*Real.pi*‖L‖)).mono'
    (Lp.aestronglyMeasurable (planeFourier f)).fourierSMulRight
  filter_upwards with z
  simpa only [pow_one,mul_assoc] using VectorFourier.norm_fourierSMulRight_le L (planeFourier f) z
theorem SmoothL2.representative_derivative {f : PlaneL2} (hf : SmoothL2 f)
    (df : PlaneL2) (v : ℂ)
    (hae : planeFourier df =ᵐ[volume] fun z => directionSymbol v z*planeFourier f z)
    (x : ℂ) :
    fderiv ℝ (smoothRepresentative f) x v = smoothRepresentative df x := by
  let L := -(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
  have hm : Integrable (fun z => ‖z‖*‖planeFourier f z‖) volume := by
    simpa only [pow_one] using hf.fourier_moments 1
  have hd := VectorFourier.hasFDerivAt_fourierIntegral L hf.fourier_integrable hm x
  change HasFDerivAt (smoothRepresentative f) _ x at hd
  rw [hd.fderiv,Real.fourierIntegral_continuousLinearMap_apply' hf.integrable_fourierSMulRight]
  apply congrFun (VectorFourier.fourierIntegral_congr_ae _ _ _ ?_) x
  filter_upwards [hae] with z hz
  rw [fourierSMulRight_inverse,hz]
end CannonBeltrami
namespace CannonBeltrami
lemma smooth_beltrami_equation (μ b : SchwartzMap ℂ ℂ) {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ z, ‖μ z‖ ≤ k) (h : PlaneL2) (hh : SmoothL2 h)
    (he : h-multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h)=b.toLp 2) :
    ∀ z, smoothRepresentative h z-μ z*smoothRepresentative (beurling h) z=b z := by
  have hae : (fun z => smoothRepresentative h z-μ z*smoothRepresentative (beurling h) z) =ᵐ[volume] b := by
    have he' := congrArg (fun f : PlaneL2 => (f : ℂ → ℂ)) he
    have h0 := Lp.coeFn_sub h (multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h))
    rw [he'] at h0
    filter_upwards [h0,multiplier_ae μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h),
      hh.representative_ae,hh.beurling.representative_ae,b.coeFn_toLp 2 volume] with z h1 h2 h3 h4 h5
    simp only [Pi.sub_apply] at h1
    rw [h2,h3,h4,h5] at h1
    exact h1.symm
  have heq := MeasureTheory.Measure.eq_of_ae_eq hae
    (hh.contDiff.continuous.sub (μ.continuous.mul hh.beurling.contDiff.continuous)) b.continuous
  exact congrFun heq
lemma smooth_beltrami_compactSupport (μ b : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) (hcb : HasCompactSupport (b : ℂ → ℂ))
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k) (h : PlaneL2) (hh : SmoothL2 h)
    (he : h-multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h)=b.toLp 2) :
    HasCompactSupport (smoothRepresentative h) := by
  have hp := smooth_beltrami_equation μ b hk hb h hh he
  apply (hcμ.union hcb).of_isClosed_subset isClosed_closure
  apply closure_minimal _ ((isClosed_tsupport μ).union (isClosed_tsupport b))
  intro z hz
  by_contra hn
  have hμz : μ z=0 := image_eq_zero_of_notMem_tsupport (fun hz' => hn (Or.inl hz'))
  have hbz : b z=0 := image_eq_zero_of_notMem_tsupport (fun hz' => hn (Or.inr hz'))
  have hhz : smoothRepresentative h z=0 := by simpa [hμz,hbz] using hp z
  exact hz hhz
theorem solve_compact_smooth_beltrami (μ b : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) (hcb : HasCompactSupport (b : ℂ → ℂ))
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ h : SchwartzMap ℂ ℂ, HasCompactSupport (h : ℂ → ℂ) ∧
      ∀ z, h z-μ z*smoothRepresentative (beurling (h.toLp 2)) z=b z := by
  obtain ⟨h,he,hn,hh⟩ := solve_schwartz_beltrami μ b hk hk1 hb
  change SmoothL2 h at hh
  have hc := smooth_beltrami_compactSupport μ b hcμ hcb hk hb h hh he
  let hs : SchwartzMap ℂ ℂ := hc.toSchwartzMap hh.contDiff
  have hsLp : hs.toLp 2=h := by
    apply Lp.ext
    exact (hs.coeFn_toLp 2 volume).trans hh.representative_ae.symm
  refine ⟨hs,hc,?_⟩
  rw [hsLp]
  exact smooth_beltrami_equation μ b hk hb h hh he
end CannonBeltrami
noncomputable section
open MeasureTheory Filter FourierTransform Set Metric
open scoped Real SchwartzMap ContDiff Topology
namespace CannonBeltrami
public def cauchySymbol (z : ℂ) : ℂ := (Real.pi*Complex.I*z)⁻¹
lemma measurable_cauchySymbol : Measurable cauchySymbol := by
  unfold cauchySymbol
  fun_prop
lemma norm_cauchySymbol (z : ℂ) : ‖cauchySymbol z‖ = Real.pi⁻¹*‖z‖⁻¹ := by
  simp [cauchySymbol,abs_of_pos Real.pi_pos,mul_comm]
lemma cauchySymbol_le_on_compl {z : ℂ} (hz : z ∉ ball (0:ℂ) 1) :
    ‖cauchySymbol z‖ ≤ Real.pi⁻¹ := by
  have hz' : 1 ≤ ‖z‖ := by simpa only [mem_ball_zero_iff,not_lt] using hz
  rw [norm_cauchySymbol]
  exact mul_le_of_le_one_right (inv_pos.mpr Real.pi_pos).le (inv_le_one_of_one_le₀ hz')
lemma cauchy_fourier_moments (f : SchwartzMap ℂ ℂ) (n : ℕ) :
    Integrable (fun z => ‖z‖^n*‖cauchySymbol z*f z‖) volume := by
  let F : ℂ → ℝ := fun z => ‖z‖^n*‖cauchySymbol z*f z‖
  have hm : AEStronglyMeasurable F volume :=
    (continuous_norm.pow n).aestronglyMeasurable.mul
      (measurable_cauchySymbol.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable).norm
  have hi : IntegrableOn F (ball (0:ℂ) 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (by norm_num : 1 ≤ Module.finrank ℝ ℂ)
      (α:=1) (C:=Real.pi⁻¹*SchwartzMap.seminorm ℝ 0 0 f) (by norm_num) _ hm
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have hn : ‖z‖^n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz'
    change ‖‖z‖^n*‖cauchySymbol z*f z‖‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul,norm_cauchySymbol]
    rw [Real.rpow_neg_one]
    calc
      ‖z‖^n*(Real.pi⁻¹*‖z‖⁻¹*‖f z‖) ≤ 1*(Real.pi⁻¹*‖z‖⁻¹*SchwartzMap.seminorm ℝ 0 0 f) := by
        gcongr
        exact f.norm_le_seminorm ℝ z
      _ = _ := by ring
  have ho : IntegrableOn F (ball (0:ℂ) 1)ᶜ volume := by
    apply ((f.integrable_pow_mul volume n).const_mul Real.pi⁻¹).integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    change ‖‖z‖^n*‖cauchySymbol z*f z‖‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul]
    calc
      ‖z‖^n*(‖cauchySymbol z‖*‖f z‖) ≤ ‖z‖^n*(Real.pi⁻¹*‖f z‖) := by
        gcongr
        exact cauchySymbol_le_on_compl hz
      _ = _ := by ring
  have hh := hi.union ho
  simpa only [union_compl_self,integrableOn_univ] using hh
lemma cauchy_fourier_integrable (f : SchwartzMap ℂ ℂ) :
    Integrable (fun z => cauchySymbol z*f z) volume := by
  apply integrable_norm_iff (measurable_cauchySymbol.aestronglyMeasurable.mul
    f.continuous.aestronglyMeasurable) |>.mp
  simpa using cauchy_fourier_moments f 0
public def cauchyTransform (f : SchwartzMap ℂ ℂ) : ℂ → ℂ :=
  𝓕⁻ (fun z => cauchySymbol z*(𝓕 f) z)
lemma contDiff_cauchyTransform (f : SchwartzMap ℂ ℂ) :
    ContDiff ℝ ∞ (cauchyTransform f) := by
  have hc : ContDiff ℝ ∞ (𝓕 (fun z => cauchySymbol z*(𝓕 f) z)) :=
    Real.contDiff_fourier (fun n _ => cauchy_fourier_moments (𝓕 f) n)
  have he : cauchyTransform f=(fun z => (𝓕 (fun w => cauchySymbol w*(𝓕 f) w)) (-z)) := by
    funext z
    exact Real.fourierInv_eq_fourier_neg _ _
  rw [he]
  exact hc.comp contDiff_neg
lemma cauchyTransform_zero_at_infty (f : SchwartzMap ℂ ℂ) :
    Tendsto (cauchyTransform f) (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (𝓕 (fun z => cauchySymbol z*(𝓕 f) z)) (cocompact ℂ) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  have he : cauchyTransform f=(fun z => (𝓕 (fun w => cauchySymbol w*(𝓕 f) w)) (-z)) := by
    funext z
    exact Real.fourierInv_eq_fourier_neg _ _
  rw [he]
  exact ht.comp (Homeomorph.neg ℂ).toCocompactMap.cocompact_tendsto'
end CannonBeltrami
namespace CannonBeltrami
open scoped RealInnerProductSpace
lemma schwartz_smoothL2 (f : SchwartzMap ℂ ℂ) : SmoothL2 (f.toLp 2) :=
  fun n => schwartz_sobolev n f
lemma smoothRepresentative_schwartz (f : SchwartzMap ℂ ℂ) :
    smoothRepresentative (f.toLp 2) = f := by
  exact MeasureTheory.Measure.eq_of_ae_eq
    ((schwartz_smoothL2 f).representative_ae.symm.trans (f.coeFn_toLp 2 volume))
    (schwartz_smoothL2 f).contDiff.continuous f.continuous
public def smoothBeurling (f : SchwartzMap ℂ ℂ) : ℂ → ℂ :=
  smoothRepresentative (beurling (f.toLp 2))
lemma contDiff_smoothBeurling (f : SchwartzMap ℂ ℂ) : ContDiff ℝ ∞ (smoothBeurling f) :=
  (schwartz_smoothL2 f).beurling.contDiff
lemma smoothBeurling_fourier (f : SchwartzMap ℂ ℂ) (x : ℂ) :
    smoothBeurling f x = 𝓕⁻ (fun z => beurlingSymbol z*(𝓕 f) z) x := by
  unfold smoothBeurling smoothRepresentative
  apply Real.fourierInv_congr_ae
  have hf : planeFourier (f.toLp 2)=(𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq _
  have hB := fourier_beurling_ae (f.toLp 2)
  rw [hf] at hB
  filter_upwards [hB,(𝓕 f).coeFn_toLp 2 volume] with z hz hz'
  rw [hz,hz']
lemma inverse_fourier_derivative (f : ℂ → ℂ) (hf : Integrable f volume)
    (hm : Integrable (fun z => ‖z‖*‖f z‖) volume) (x v : ℂ) :
    fderiv ℝ (𝓕⁻ f) x v = 𝓕⁻ (fun z => directionSymbol v z*f z) x := by
  let L := -(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
  have hi : Integrable (VectorFourier.fourierSMulRight L f) volume := by
    apply (hm.const_mul (2*Real.pi*‖L‖)).mono' hf.1.fourierSMulRight
    filter_upwards with z
    simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le L f z
  have hd := VectorFourier.hasFDerivAt_fourierIntegral L hf hm x
  change HasFDerivAt (𝓕⁻ f) _ x at hd
  rw [hd.fderiv,Real.fourierIntegral_continuousLinearMap_apply' hi]
  have he : (fun z => VectorFourier.fourierSMulRight L f z v)=
      (fun z => directionSymbol v z*f z) := funext (fun z => fourierSMulRight_inverse f z v)
  rw [he]
  rfl
lemma cauchySymbol_x {z : ℂ} (hz : z ≠ 0) :
    directionSymbol 1 z*cauchySymbol z=1+beurlingSymbol z := by
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hx : inner ℝ (1:ℂ) z=z.re := by simp [real_inner_eq_re_inner,RCLike.inner_apply]
  rw [directionSymbol,hx,cauchySymbol,beurlingSymbol,if_neg hz]
  field_simp
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.star_def] using (Complex.add_conj z).symm
lemma cauchySymbol_y {z : ℂ} (hz : z ≠ 0) :
    directionSymbol Complex.I z*cauchySymbol z=Complex.I*(beurlingSymbol z-1) := by
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hy : inner ℝ Complex.I z=z.im := by simp [real_inner_eq_re_inner,RCLike.inner_apply]
  rw [directionSymbol,hy,cauchySymbol,beurlingSymbol,if_neg hz]
  field_simp
  have hz' := Complex.sub_conj z
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
lemma integrable_beurling_fourier (f : SchwartzMap ℂ ℂ) :
    Integrable (fun z => beurlingSymbol z*(𝓕 f) z) volume := by
  apply ((𝓕 f).integrable (μ:=volume)).norm.mono'
    (measurable_beurlingSymbol.aestronglyMeasurable.mul (𝓕 f).continuous.aestronglyMeasurable)
  filter_upwards with z
  simp [norm_beurlingSymbol]
lemma inverseFourier_add {f g : ℂ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (x : ℂ) :
    𝓕⁻ (fun z => f z+g z) x=𝓕⁻ f x+𝓕⁻ g x := by
  exact congrFun (VectorFourier.fourierIntegral_add (e:=Real.fourierChar)
    (L:= -innerₗ ℂ) Real.continuous_fourierChar (by exact continuous_inner.neg) hf hg) x
lemma inverseFourier_mul (f : ℂ → ℂ) (a x : ℂ) :
    𝓕⁻ (fun z => a*f z) x=a*𝓕⁻ f x := by
  exact congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
    (-innerₗ ℂ) f a) x
lemma inverseFourier_sub {f g : ℂ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (x : ℂ) :
    𝓕⁻ (fun z => f z-g z) x=𝓕⁻ f x-𝓕⁻ g x := by
  have he : (fun z => f z-g z)=(fun z => f z+(-1)*g z) := by ext z; ring
  rw [he,inverseFourier_add hf (hg.const_mul (-1)),inverseFourier_mul]
  ring
lemma cauchyTransform_derivative_x (f : SchwartzMap ℂ ℂ) (x : ℂ) :
    fderiv ℝ (cauchyTransform f) x 1 = f x+smoothBeurling f x := by
  have hm : Integrable (fun z => ‖z‖*‖cauchySymbol z*(𝓕 f) z‖) volume := by
    simpa only [pow_one] using cauchy_fourier_moments (𝓕 f) 1
  rw [cauchyTransform,inverse_fourier_derivative _ (cauchy_fourier_integrable _) hm]
  have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := volume.ae_ne 0
  have he : (fun z => directionSymbol 1 z*(cauchySymbol z*(𝓕 f) z)) =ᵐ[volume]
      fun z => (𝓕 f) z+beurlingSymbol z*(𝓕 f) z := by
    filter_upwards [hzero] with z hz
    rw [← mul_assoc,cauchySymbol_x hz]
    ring
  rw [Real.fourierInv_congr_ae he]
  rw [inverseFourier_add ((𝓕 f).integrable (μ:=volume)) (integrable_beurling_fourier f)]
  rw [← smoothBeurling_fourier,← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]
lemma cauchyTransform_derivative_y (f : SchwartzMap ℂ ℂ) (x : ℂ) :
    fderiv ℝ (cauchyTransform f) x Complex.I = Complex.I*(smoothBeurling f x-f x) := by
  have hm : Integrable (fun z => ‖z‖*‖cauchySymbol z*(𝓕 f) z‖) volume := by
    simpa only [pow_one] using cauchy_fourier_moments (𝓕 f) 1
  rw [cauchyTransform,inverse_fourier_derivative _ (cauchy_fourier_integrable _) hm]
  have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := volume.ae_ne 0
  have he : (fun z => directionSymbol Complex.I z*(cauchySymbol z*(𝓕 f) z)) =ᵐ[volume]
      fun z => Complex.I*(beurlingSymbol z*(𝓕 f) z-(𝓕 f) z) := by
    filter_upwards [hzero] with z hz
    rw [← mul_assoc,cauchySymbol_y hz]
    ring
  rw [Real.fourierInv_congr_ae he]
  rw [inverseFourier_mul,inverseFourier_sub (integrable_beurling_fourier f) ((𝓕 f).integrable (μ:=volume))]
  rw [← smoothBeurling_fourier,← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]
public def partialZ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1-Complex.I*fderiv ℝ f z Complex.I)/2
public def partialBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1+Complex.I*fderiv ℝ f z Complex.I)/2
theorem cauchyTransform_partials (f : SchwartzMap ℂ ℂ) (z : ℂ) :
    partialBar (cauchyTransform f) z=f z ∧
    partialZ (cauchyTransform f) z=smoothBeurling f z := by
  simp only [partialZ,partialBar,cauchyTransform_derivative_x,cauchyTransform_derivative_y]
  constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring
end CannonBeltrami
namespace CannonBeltrami
lemma realCLM_apply (D : ℂ →L[ℝ] ℂ) (v : ℂ) :
    D v = (v.re:ℂ)*D 1+(v.im:ℂ)*D Complex.I := by
  have hv : v = v.re • (1:ℂ)+v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv,map_add,map_smul,map_smul]
  simp only [Complex.real_smul]
lemma fderiv_wirtinger (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ f z v=partialZ f z*v+partialBar f z*star v := by
  rw [realCLM_apply]
  unfold partialZ partialBar
  have hv := Complex.re_add_im v
  conv_rhs => rw [← hv]
  simp only [map_add,map_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
lemma differentiableAt_of_partialBar_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (h0 : partialBar f z=0) : DifferentiableAt ℂ f z := by
  let A : ℂ →L[ℂ] ℂ := (partialZ f z) • ContinuousLinearMap.id ℂ ℂ
  apply (hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt (f':=A) ?_).differentiableAt
  ext v
  change partialZ f z*v = fderiv ℝ f z v
  rw [fderiv_wirtinger,h0,zero_mul,add_zero]
lemma partialBar_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : partialBar f z=0 := by
  unfold partialBar
  rw [hf.fderiv_restrictScalars ℝ]
  change (fderiv ℂ f z 1+Complex.I*fderiv ℂ f z Complex.I)/2=0
  have he : fderiv ℂ f z Complex.I=Complex.I*fderiv ℂ f z 1 := by
    simpa only [smul_eq_mul,mul_one] using (fderiv ℂ f z).map_smul Complex.I (1:ℂ)
  rw [he]
  calc
    (fderiv ℂ f z 1+Complex.I*(Complex.I*fderiv ℂ f z 1))/2 =
      ((1+Complex.I^2)*fderiv ℂ f z 1)/2 := by ring
    _ = 0 := by simp [Complex.I_sq]
lemma partials_const (a z : ℂ) :
    partialZ (fun _ : ℂ => a) z=0 ∧ partialBar (fun _ : ℂ => a) z=0 := by
  simp [partialZ,partialBar]
lemma partials_id (z : ℂ) : partialZ (fun w : ℂ => w) z=1 ∧
    partialBar (fun w : ℂ => w) z=0 := by
  simp [partialZ,partialBar]
lemma partials_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialZ (fun w => f w+g w) z=partialZ f z+partialZ g z ∧
    partialBar (fun w => f w+g w) z=partialBar f z+partialBar g z := by
  unfold partialZ partialBar
  have hd : HasFDerivAt (fun w => f w+g w) (fderiv ℝ f z+fderiv ℝ g z) z :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [hd.fderiv]
  simp only [add_apply]
  constructor <;> ring
lemma partials_sub {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialZ (fun w => f w-g w) z=partialZ f z-partialZ g z ∧
    partialBar (fun w => f w-g w) z=partialBar f z-partialBar g z := by
  unfold partialZ partialBar
  have hd : HasFDerivAt (fun w => f w-g w) (fderiv ℝ f z-fderiv ℝ g z) z :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [hd.fderiv]
  simp only [sub_apply]
  constructor <;> ring
lemma partials_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialZ (fun w => f w*g w) z=partialZ f z*g z+f z*partialZ g z ∧
    partialBar (fun w => f w*g w) z=partialBar f z*g z+f z*partialBar g z := by
  unfold partialZ partialBar
  rw [show fderiv ℝ (fun w => f w*g w) z =
    f z • fderiv ℝ g z+g z • fderiv ℝ f z from (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  constructor <;> ring
lemma partials_exp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialZ (fun w => Complex.exp (f w)) z=Complex.exp (f z)*partialZ f z ∧
    partialBar (fun w => Complex.exp (f w)) z=Complex.exp (f z)*partialBar f z := by
  simp only [partialZ,partialBar,hf.hasFDerivAt.cexp.fderiv,
    smul_apply,smul_eq_mul]
  constructor <;> ring
lemma contDiff_partials {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialZ f) ∧ ContDiff ℝ ∞ (partialBar f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hx : ContDiff ℝ ∞ (fun z => fderiv ℝ f z 1) := hd.clm_apply contDiff_const
  have hy : ContDiff ℝ ∞ (fun z => fderiv ℝ f z Complex.I) := hd.clm_apply contDiff_const
  exact ⟨(hx.sub (contDiff_const.mul hy)).div_const 2,
    (hx.add (contDiff_const.mul hy)).div_const 2⟩
lemma wirtinger_commute {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    partialBar (partialZ f) z=partialZ (partialBar f) z := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  let Dx : ℂ → ℂ := fun w => fderiv ℝ f w 1
  let Dy : ℂ → ℂ := fun w => fderiv ℝ f w Complex.I
  have hx : DifferentiableAt ℝ Dx z := (hd z).clm_apply (differentiableAt_const _)
  have hy : DifferentiableAt ℝ Dy z := (hd z).clm_apply (differentiableAt_const _)
  have he (v w : ℂ) : fderiv ℝ (fun u => fderiv ℝ f u v) z w =
      fderiv ℝ (fderiv ℝ f) z w v := by
    rw [fderiv_clm_apply (hd z) (differentiableAt_const _)]
    simp
  have hxy : fderiv ℝ Dx z Complex.I = fderiv ℝ Dy z 1 := by
    rw [he,he]
    exact hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact (by decide : (2 : WithTop ℕ∞) ≤ ∞)) _ _
  have hpx : fderiv ℝ (partialZ f) z =
      (2:ℂ)⁻¹ • (fderiv ℝ Dx z-Complex.I • fderiv ℝ Dy z) := by
    have heq : partialZ f=(fun w => (2:ℂ)⁻¹*(Dx w-Complex.I*Dy w)) := by
      ext w; dsimp [partialZ,Dx,Dy]; ring
    rw [heq]
    exact ((hx.hasFDerivAt.sub (hy.hasFDerivAt.const_mul Complex.I)).const_mul (2:ℂ)⁻¹).fderiv
  have hpy : fderiv ℝ (partialBar f) z =
      (2:ℂ)⁻¹ • (fderiv ℝ Dx z+Complex.I • fderiv ℝ Dy z) := by
    have heq : partialBar f=(fun w => (2:ℂ)⁻¹*(Dx w+Complex.I*Dy w)) := by
      ext w; dsimp [partialBar,Dx,Dy]; ring
    rw [heq]
    exact ((hx.hasFDerivAt.add (hy.hasFDerivAt.const_mul Complex.I)).const_mul (2:ℂ)⁻¹).fderiv
  change (fderiv ℝ (partialZ f) z 1+Complex.I*fderiv ℝ (partialZ f) z Complex.I)/2 =
    (fderiv ℝ (partialBar f) z 1-Complex.I*fderiv ℝ (partialBar f) z Complex.I)/2
  rw [hpx,hpy]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
  rw [hxy]
  ring
lemma liouville_partialBar {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hbar : ∀ z, partialBar f z=0) {c : ℂ} (ht : Tendsto f (cocompact ℂ) (𝓝 c)) :
    ∀ z, f z=c := by
  have hc : Differentiable ℂ f := fun z => differentiableAt_of_partialBar_zero (hf z) (hbar z)
  exact fun z => hc.apply_eq_of_tendsto_cocompact z ht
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


-- === MOD: OAI.Geometry.Cannon.Beltrami.TwoPointNormalize ===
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
namespace CannonBeltrami
lemma hasCompactSupport_partialZ {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (partialZ f) := by
  apply hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport f))
  intro z hz
  by_contra hn
  have hd := fderiv_of_notMem_tsupport (𝕜:=ℝ) hn
  exact hz (by simp [partialZ,hd])
lemma smoothBeurling_decay (f : SchwartzMap ℂ ℂ) :
    Tendsto (smoothBeurling f) (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (𝓕 (fun z => beurlingSymbol z*(𝓕 f) z)) (cocompact ℂ) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  have he : smoothBeurling f=(fun z => (𝓕 (fun w => beurlingSymbol w*(𝓕 f) w)) (-z)) := by
    funext z
    rw [smoothBeurling_fourier,Real.fourierInv_eq_fourier_neg]
  rw [he]
  exact ht.comp (Homeomorph.neg ℂ).toCocompactMap.cocompact_tendsto'
lemma smoothBeurling_compatibility (f : SchwartzMap ℂ ℂ) (z : ℂ) :
    partialBar (smoothBeurling f) z=partialZ f z := by
  have hbar : partialBar (cauchyTransform f)=f := funext (fun z => (cauchyTransform_partials f z).1)
  have hz : partialZ (cauchyTransform f)=smoothBeurling f :=
    funext (fun z => (cauchyTransform_partials f z).2)
  rw [← hz,wirtinger_commute (contDiff_cauchyTransform f),hbar]
theorem smooth_nonvanishing_factor (μ : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ (h : SchwartzMap ℂ ℂ) (q : ℂ → ℂ), HasCompactSupport (h : ℂ → ℂ) ∧
      ContDiff ℝ ∞ q ∧ (∀ z, q z ≠ 0) ∧
      (∀ z, h z=μ z*q z) ∧ (∀ z, 1+smoothBeurling h z=q z) := by
  have hμ : ContDiff ℝ ∞ (μ : ℂ → ℂ) := μ.smooth ⊤
  let b : SchwartzMap ℂ ℂ := (hasCompactSupport_partialZ hcμ).toSchwartzMap (contDiff_partials hμ).1
  obtain ⟨w,hcw,hw⟩ := solve_compact_smooth_beltrami μ b hcμ
    (hasCompactSupport_partialZ hcμ) hk hk1 hb
  let q : ℂ → ℂ := fun z => Complex.exp (cauchyTransform w z)
  have hq : ContDiff ℝ ∞ q := (contDiff_cauchyTransform w).cexp
  have hc : HasCompactSupport (fun z => μ z*q z) := hcμ.mul_right
  let h : SchwartzMap ℂ ℂ := hc.toSchwartzMap (hμ.mul hq)
  refine ⟨h,q,hc,hq,fun z => Complex.exp_ne_zero _,fun z => rfl,?_⟩
  let g : ℂ → ℂ := fun z => q z-1-smoothBeurling h z
  have hg : ContDiff ℝ ∞ g := (hq.sub contDiff_const).sub (contDiff_smoothBeurling h)
  have hgz (z : ℂ) : partialBar g z=0 := by
    have hdq : DifferentiableAt ℝ q z := hq.differentiable (by simp) z
    have hdμ : DifferentiableAt ℝ (μ : ℂ → ℂ) z := hμ.differentiable (by simp) z
    have hdC : DifferentiableAt ℝ (cauchyTransform w) z :=
      (contDiff_cauchyTransform w).differentiable (by simp) z
    have hbq : partialBar q z=q z*w z := by
      rw [partials_exp hdC |>.2,(cauchyTransform_partials w z).1]
    have hpq : partialZ q z=q z*smoothBeurling w z := by
      rw [partials_exp hdC |>.1,(cauchyTransform_partials w z).2]
    have hwp : w z-μ z*smoothBeurling w z=partialZ μ z := hw z
    have hph : partialZ h z=partialZ μ z*q z+μ z*partialZ q z :=
      (partials_mul hdμ hdq).1
    change partialBar (fun z => (q z-1)-smoothBeurling h z) z=0
    rw [(partials_sub (f:=fun z => q z-1) (g:=smoothBeurling h) (hdq.sub (differentiableAt_const 1))
      ((contDiff_smoothBeurling h).differentiable (by simp) z)).2]
    rw [(partials_sub (g:=fun _ => (1:ℂ)) hdq (differentiableAt_const 1)).2,(partials_const 1 z).2,
      smoothBeurling_compatibility,hph,hbq,hpq]
    linear_combination q z*hwp
  have hqt : Tendsto q (cocompact ℂ) (𝓝 1) := by
    simpa [q, Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp (cauchyTransform_zero_at_infty w)
  have hgt : Tendsto g (cocompact ℂ) (𝓝 0) := by
    simpa [g] using (hqt.sub (tendsto_const_nhds (x:=(1:ℂ)))).sub (smoothBeurling_decay h)
  intro z
  have he := liouville_partialBar (hg.differentiable (by simp)) hgz hgt z
  change q z-1-smoothBeurling h z=0 at he
  linear_combination -he
theorem smooth_beltrami_nondegenerate (μ : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧
      Tendsto (fun z => F z-z) (cocompact ℂ) (𝓝 0) ∧
      (∀ z, partialBar F z=μ z*partialZ F z) ∧ (∀ z, partialZ F z ≠ 0) := by
  obtain ⟨h,q,hch,hq,hqne,hh,hB⟩ := smooth_nonvanishing_factor μ hcμ hk hk1 hb
  let F : ℂ → ℂ := fun z => z+cauchyTransform h z
  have hp (z : ℂ) : partialZ F z=q z ∧ partialBar F z=h z := by
    have hs := partials_add (f:=fun z : ℂ => z) (differentiableAt_id (𝕜:=ℝ))
      ((contDiff_cauchyTransform h).differentiable (by simp) z)
    refine ⟨?_,?_⟩
    · change partialZ (fun w => w+cauchyTransform h w) z=q z
      rw [hs.1,(partials_id z).1,(cauchyTransform_partials h z).2,hB]
    · change partialBar (fun w => w+cauchyTransform h w) z=h z
      rw [hs.2,(partials_id z).2,(cauchyTransform_partials h z).1,zero_add]
  refine ⟨F,contDiff_id.add (contDiff_cauchyTransform h),?_,?_,?_⟩
  · simpa [F] using cauchyTransform_zero_at_infty h
  · intro z; rw [(hp z).1,(hp z).2,hh]
  · intro z; rw [(hp z).1]; exact hqne z
lemma beltrami_fderiv_injective {F : ℂ → ℂ} {z μ : ℂ}
    (hμ : ‖μ‖ < 1) (he : partialBar F z=μ*partialZ F z)
    (hn : partialZ F z ≠ 0) : Function.Injective (fderiv ℝ F z) := by
  apply (fderiv ℝ F z).toLinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℝ F z v=0 at hv
  rw [fderiv_wirtinger,he] at hv
  have hv' : v+μ*star v=0 := by
    apply (mul_eq_zero.mp (show partialZ F z*(v+μ*star v)=0 by linear_combination hv)).resolve_left hn
  have hnorm : ‖v‖ ≤ ‖μ‖*‖v‖ := by
    have heq : v= -(μ*star v) := eq_neg_iff_add_eq_zero.mpr hv'
    nth_rw 1 [heq]
    simp
  have hz : ‖v‖=0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp hz
lemma localHomeomorph_of_beltrami {F : ℂ → ℂ} (hf : ContDiff ℝ ∞ F)
    (μ : ℂ → ℂ) (hb : ∀ z, ‖μ z‖ < 1)
    (he : ∀ z, partialBar F z=μ z*partialZ F z) (hn : ∀ z, partialZ F z ≠ 0) :
    IsLocalHomeomorphOn F univ := by
  intro z _
  have hi := beltrami_fderiv_injective (hb z) (he z) (hn z)
  let A : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ F z)
    (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hd : HasFDerivAt F (A : ℂ →L[ℝ] ℂ) z :=
    (hf.differentiable (by simp) z).hasFDerivAt
  exact ⟨hf.contDiffAt.toOpenPartialHomeomorph F hd (by simp),
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),rfl⟩
lemma isProperMap_of_asymptotic_id {F : ℂ → ℂ} (hc : Continuous F)
    (ht : Tendsto (fun z => F z-z) (cocompact ℂ) (𝓝 0)) : IsProperMap F := by
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨hc,?_⟩
  apply (show Tendsto (fun z => ‖F z‖) (cocompact ℂ) atTop →
    Tendsto F (cocompact ℂ) (cocompact ℂ) from fun h => by
      simpa only [← cobounded_eq_cocompact] using tendsto_norm_atTop_iff_cobounded.mp h)
  have he : ∀ᶠ z in cocompact ℂ, ‖F z-z‖ ≤ 1 :=
    (ht.norm.eventually (eventually_le_nhds (by norm_num : ‖(0:ℂ)‖ < 1)))
  have hn : Tendsto (fun z : ℂ => ‖z‖-1) (cocompact ℂ) atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (cocompact ℂ) (-1)
      (tendsto_norm_cocompact_atTop (E:=ℂ))
  apply tendsto_atTop_mono' _ ?_ hn
  filter_upwards [he] with z hz
  have h := norm_sub_le (F z) (F z-z)
  have hh : F z-(F z-z)=z := by ring
  rw [hh] at h
  linarith
lemma global_homeomorph_of_proper_local {F : ℂ → ℂ} (hp : IsProperMap F)
    (hl : IsLocalHomeomorphOn F univ) : ∃ e : ℂ ≃ₜ ℂ, (e : ℂ → ℂ)=F := by
  have hcov : IsCoveringMap F := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    · intro z _
      apply (hp.isCompact_preimage isCompact_singleton).finite
      apply IsDiscrete.of_openPartialHomeomorph F subset_rfl
      intro x hx
      obtain ⟨e,he,hFe⟩ := hl x (mem_univ _)
      exact ⟨e,he,hFe.symm⟩
    · simpa only [preimage_univ] using hl
  obtain ⟨g,⟨hg0,hg⟩,huniq⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id ℂ) (F 0) 0 rfl
  have hright : Function.RightInverse g F := fun x => congrFun hg x
  have hleft : Function.LeftInverse g F := by
    have he : F ∘ (g ∘ F)=F ∘ id := by ext x; exact hright (F x)
    have hh := hcov.eq_of_comp_eq (g.continuous.comp hp.continuous) continuous_id he 0 hg0
    exact fun x => congrFun hh x
  exact ⟨{ toFun := F
           invFun := g
           left_inv := hleft
           right_inv := hright
           continuous_toFun := hp.continuous
           continuous_invFun := g.continuous },rfl⟩
theorem smooth_beltrami_homeomorph (μ : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ F : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ (F : ℂ → ℂ) ∧
      Tendsto (fun z => F z-z) (cocompact ℂ) (𝓝 0) ∧
      (∀ z, partialBar F z=μ z*partialZ F z) ∧ (∀ z, partialZ F z ≠ 0) := by
  obtain ⟨F,hF,ht,he,hn⟩ := smooth_beltrami_nondegenerate μ hcμ hk hk1 hb
  obtain ⟨e,heF⟩ := global_homeomorph_of_proper_local
    (isProperMap_of_asymptotic_id hF.continuous ht)
    (localHomeomorph_of_beltrami hF μ (fun z => (hb z).trans_lt hk1) he hn)
  refine ⟨e,?_⟩
  simpa only [heF] using And.intro hF (And.intro ht (And.intro he hn))
lemma contDiff_symm_beltrami (F : ℂ ≃ₜ ℂ) (hf : ContDiff ℝ ∞ (F : ℂ → ℂ))
    (μ : ℂ → ℂ) (hb : ∀ z, ‖μ z‖ < 1)
    (he : ∀ z, partialBar F z=μ z*partialZ F z) (hn : ∀ z, partialZ F z ≠ 0) :
    ContDiff ℝ ∞ (F.symm : ℂ → ℂ) := by
  let A (z : ℂ) : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ F z)
    (LinearMap.ker_eq_bot.mpr (beltrami_fderiv_injective (hb z) (he z) (hn z)))
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (beltrami_fderiv_injective (hb z) (he z) (hn z))))
  exact F.contDiff_symm (f₀':=A) (fun z => (hf.differentiable (by simp) z).hasFDerivAt) hf
lemma smooth_beltrami_l2_bound (μ h : SchwartzMap ℂ ℂ)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k)
    (he : ∀ z, h z-μ z*smoothBeurling h z=μ z) :
    ‖h.toLp 2 (μ:=volume)‖ ≤ ‖μ.toLp 2 (μ:=volume)‖/(1-k) := by
  obtain ⟨w,hw,hn,hunique⟩ := solve_beltrami_l2 μ μ.continuous.aestronglyMeasurable
    hk hk1 (.of_forall hb) (μ.toLp 2 (μ:=volume))
  have hh : h.toLp 2 (μ:=volume)-multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb)
      (beurling (h.toLp 2 (μ:=volume)))=μ.toLp 2 (μ:=volume) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (h.toLp 2 (μ:=volume))
      (multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling (h.toLp 2 (μ:=volume)))),
      multiplier_ae μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling (h.toLp 2 (μ:=volume))),
      h.coeFn_toLp 2 volume,μ.coeFn_toLp 2 volume,(schwartz_smoothL2 h).beurling.representative_ae]
      with z h1 h2 h3 h4 h5
    simp only [Pi.sub_apply] at h1
    rw [h1,h2,h3,h4,h5]
    exact he z
  rw [hunique _ hh]
  exact hn
theorem smooth_principal_solution (μ : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ (h : SchwartzMap ℂ ℂ) (F : ℂ ≃ₜ ℂ),
      HasCompactSupport (h : ℂ → ℂ) ∧
      (∀ z, F z=z+cauchyTransform h z) ∧
      ContDiff ℝ ∞ (F : ℂ → ℂ) ∧ ContDiff ℝ ∞ (F.symm : ℂ → ℂ) ∧
      (∀ z, partialBar F z=μ z*partialZ F z) ∧
      (∀ z, partialBar F z=h z ∧ partialZ F z=1+smoothBeurling h z) ∧
      ‖h.toLp 2 (μ:=volume)‖ ≤ ‖μ.toLp 2 (μ:=volume)‖/(1-k) := by
  obtain ⟨h,q,hch,hq,hqne,hh,hB⟩ := smooth_nonvanishing_factor μ hcμ hk hk1 hb
  let F : ℂ → ℂ := fun z => z+cauchyTransform h z
  have hF : ContDiff ℝ ∞ F := contDiff_id.add (contDiff_cauchyTransform h)
  have hp (z : ℂ) : partialBar F z=h z ∧ partialZ F z=1+smoothBeurling h z := by
    have hs := partials_add (f:=fun z : ℂ => z) (differentiableAt_id (𝕜:=ℝ))
      ((contDiff_cauchyTransform h).differentiable (by simp) z)
    refine ⟨?_,?_⟩
    · change partialBar (fun w => w+cauchyTransform h w) z=h z
      rw [hs.2,(partials_id z).2,(cauchyTransform_partials h z).1,zero_add]
    · change partialZ (fun w => w+cauchyTransform h w) z=1+smoothBeurling h z
      rw [hs.1,(partials_id z).1,(cauchyTransform_partials h z).2]
  have he (z : ℂ) : partialBar F z=μ z*partialZ F z := by rw [(hp z).1,(hp z).2,hB,hh]
  have hn (z : ℂ) : partialZ F z ≠ 0 := by rw [(hp z).2,hB]; exact hqne z
  have ht : Tendsto (fun z => F z-z) (cocompact ℂ) (𝓝 0) := by
    simpa [F] using cauchyTransform_zero_at_infty h
  obtain ⟨e,heF⟩ := global_homeomorph_of_proper_local
    (isProperMap_of_asymptotic_id hF.continuous ht)
    (localHomeomorph_of_beltrami hF μ (fun z => (hb z).trans_lt hk1) he hn)
  have heq (z : ℂ) : h z-μ z*smoothBeurling h z=μ z := by
    rw [hh]
    linear_combination -μ z*hB z
  refine ⟨h,e,hch,?_,?_,?_,?_,?_,smooth_beltrami_l2_bound μ h hk hk1 hb heq⟩
  · intro z; rw [heF]
  · simpa only [heF] using hF
  · apply contDiff_symm_beltrami e (by simpa only [heF] using hF) μ
      (fun z => (hb z).trans_lt hk1)
    · simpa only [heF] using he
    · simpa only [heF] using hn
  · simpa only [heF] using he
  · simpa only [heF] using hp
end CannonBeltrami
namespace CannonBeltrami
lemma partials_comp {F G : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ F (G z)) (hg : DifferentiableAt ℝ G z) :
    partialZ (F ∘ G) z=partialZ F (G z)*partialZ G z+partialBar F (G z)*star (partialBar G z) ∧
    partialBar (F ∘ G) z=partialZ F (G z)*partialBar G z+partialBar F (G z)*star (partialZ G z) := by
  have hd := (hf.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  constructor
  · change (fderiv ℝ (F ∘ G) z 1-Complex.I*fderiv ℝ (F ∘ G) z Complex.I)/2= _
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply]
    rw [fderiv_wirtinger F (G z),fderiv_wirtinger F (G z)]
    simp only [partialZ,partialBar,map_div₀,map_add,map_mul,Complex.star_def,
      Complex.conj_I,map_ofNat]
    ring_nf
  · change (fderiv ℝ (F ∘ G) z 1+Complex.I*fderiv ℝ (F ∘ G) z Complex.I)/2= _
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply]
    rw [fderiv_wirtinger F (G z),fderiv_wirtinger F (G z)]
    simp only [partialZ,partialBar,map_div₀,map_sub,map_mul,Complex.star_def,
      Complex.conj_I,map_ofNat]
    ring_nf
lemma inverse_partialBar (F : ℂ ≃ₜ ℂ) (hf : Differentiable ℝ (F : ℂ → ℂ))
    (hg : Differentiable ℝ (F.symm : ℂ → ℂ)) (μ : ℂ → ℂ)
    (he : ∀ z, partialBar F z=μ z*partialZ F z)
    (hn : ∀ z, partialZ F z ≠ 0) (z : ℂ) :
    partialBar F.symm z= -μ (F.symm z)*star (partialZ F.symm z) := by
  have hp := (partials_comp (hf (F.symm z)) (hg z)).2
  have hid : (F : ℂ → ℂ) ∘ F.symm=id := funext F.apply_symm_apply
  rw [hid] at hp
  change partialBar (fun w : ℂ => w) z = _ at hp
  rw [(partials_id z).2,he] at hp
  apply mul_left_cancel₀ (hn (F.symm z))
  linear_combination -hp
end CannonBeltrami
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace CannonBeltrami
lemma realCLM_det_wirtinger (D : ℂ →L[ℝ] ℂ) (a b : ℂ)
    (hD : ∀ v, D v=a*v+b*star v) :
    D.det = ‖a‖^2-‖b‖^2 := by
  change LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe,
    Complex.coe_basisOneI,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.coe_basisOneI_repr,hD,
    star_one,mul_one,Complex.star_def,Complex.conj_I]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im]
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply]
  ring
lemma realCLM_opNorm_wirtinger (D : ℂ →L[ℝ] ℂ) (a b : ℂ)
    (hD : ∀ v, D v=a*v+b*star v) : ‖D‖ ≤ ‖a‖+‖b‖ := by
  apply D.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [hD]
  calc
    _ ≤ ‖a*v‖+‖b*star v‖ := norm_add_le _ _
    _ = (‖a‖+‖b‖)*‖v‖ := by simp only [norm_mul,norm_star]; ring
theorem wirtinger_energy_distortion (D : ℂ →L[ℝ] ℂ) (a b : ℂ)
    (hD : ∀ v, D v=a*v+b*star v) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hba : ‖b‖ ≤ k*‖a‖) :
    0 ≤ D.det ∧ ‖D‖^2 ≤ ((1+k)/(1-k))*|D.det| := by
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hnorm_sq : ‖b‖^2 ≤ k^2*‖a‖^2 := by
    simpa only [mul_pow] using (sq_le_sq₀ hb (mul_nonneg hk ha)).mpr hba
  have hk_sq : k^2 ≤ 1 := by nlinarith
  have hd := realCLM_det_wirtinger D a b hD
  have hdet : 0 ≤ D.det := by
    rw [hd]
    exact sub_nonneg.mpr (hnorm_sq.trans
      ((mul_le_mul_of_nonneg_right hk_sq (sq_nonneg ‖a‖)).trans_eq (one_mul _)))
  refine ⟨hdet,?_⟩
  rw [abs_of_nonneg hdet,hd]
  have hn := realCLM_opNorm_wirtinger D a b hD
  have hns : ‖D‖^2 ≤ (‖a‖+‖b‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg ha hb)).mpr hn
  have hprod : 0 ≤ (k*‖a‖-‖b‖)*(‖a‖+‖b‖) :=
    mul_nonneg (sub_nonneg.mpr hba) (add_nonneg ha hb)
  apply hns.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hk1)).mpr
  nlinarith
end CannonBeltrami
namespace CannonBeltrami
public def twoPointNormalize (F : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ where
  toFun z := (F z-F 0)/(F 1-F 0)
  invFun w := F.symm ((F 1-F 0)*w+F 0)
  left_inv z := by
    have hc : F 1-F 0 ≠ 0 := sub_ne_zero.mpr (fun h => one_ne_zero (F.injective h))
    simp [mul_div_cancel₀ _ hc]
  right_inv w := by
    have hc : F 1-F 0 ≠ 0 := sub_ne_zero.mpr (fun h => one_ne_zero (F.injective h))
    simp [hc]
  continuous_toFun := (F.continuous.sub continuous_const).div_const _
  continuous_invFun := F.symm.continuous.comp ((continuous_const.mul continuous_id).add continuous_const)
@[simp] lemma twoPointNormalize_apply (F : ℂ ≃ₜ ℂ) (z : ℂ) :
    twoPointNormalize F z=(F z-F 0)/(F 1-F 0) := rfl
@[simp] lemma twoPointNormalize_symm_apply (F : ℂ ≃ₜ ℂ) (z : ℂ) :
    (twoPointNormalize F).symm z=F.symm ((F 1-F 0)*z+F 0) := rfl
lemma twoPointNormalize_zero (F : ℂ ≃ₜ ℂ) : twoPointNormalize F 0=0 := by simp
lemma twoPointNormalize_one (F : ℂ ≃ₜ ℂ) : twoPointNormalize F 1=1 := by
  rw [twoPointNormalize_apply,div_self]
  exact sub_ne_zero.mpr (fun h => one_ne_zero (F.injective h))
lemma twoPointNormalize_contDiff (F : ℂ ≃ₜ ℂ)
    (hF : ContDiff ℝ ∞ (F : ℂ → ℂ)) (hF' : ContDiff ℝ ∞ (F.symm : ℂ → ℂ)) :
    ContDiff ℝ ∞ (twoPointNormalize F : ℂ → ℂ) ∧
      ContDiff ℝ ∞ ((twoPointNormalize F).symm : ℂ → ℂ) := by
  exact ⟨(hF.sub contDiff_const).div_const _,
    hF'.comp ((contDiff_const.mul contDiff_id).add contDiff_const)⟩
lemma twoPointNormalize_partials (F : ℂ ≃ₜ ℂ) (hF : Differentiable ℝ (F : ℂ → ℂ)) (z : ℂ) :
    partialZ (twoPointNormalize F) z=partialZ F z/(F 1-F 0) ∧
      partialBar (twoPointNormalize F) z=partialBar F z/(F 1-F 0) := by
  have hd : fderiv ℝ (twoPointNormalize F : ℂ → ℂ) z=
      (F 1-F 0)⁻¹ • fderiv ℝ (F : ℂ → ℂ) z := by
    change fderiv ℝ (fun w => (F w-F 0)/(F 1-F 0)) z = _
    have he : (fun w => (F w-F 0)/(F 1-F 0))=(fun w => (F 1-F 0)⁻¹*(F w-F 0)) := by
      funext w; ring
    rw [he]
    simpa using (((hF z).hasFDerivAt.sub_const (F 0)).const_mul (F 1-F 0)⁻¹).fderiv
  unfold partialZ partialBar
  rw [hd]
  simp only [smul_apply,smul_eq_mul]
  constructor <;> ring
theorem normalized_smooth_beltrami_solution (μ : SchwartzMap ℂ ℂ)
    (hcμ : HasCompactSupport (μ : ℂ → ℂ)) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ F : ℂ ≃ₜ ℂ, F 0=0 ∧ F 1=1 ∧
      ContDiff ℝ ∞ (F : ℂ → ℂ) ∧ ContDiff ℝ ∞ (F.symm : ℂ → ℂ) ∧
      (∀ z, partialBar F z=μ z*partialZ F z) ∧
      (∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤ ((1+k)/(1-k))*|(fderiv ℝ (F : ℂ → ℂ) z).det|) ∧
      (∀ z, ‖fderiv ℝ (F.symm : ℂ → ℂ) z‖^2 ≤ ((1+k)/(1-k))*|(fderiv ℝ (F.symm : ℂ → ℂ) z).det|) := by
  obtain ⟨G,hG,ht,he,hn⟩ := smooth_beltrami_homeomorph μ hcμ hk hk1 hb
  have hG' := contDiff_symm_beltrami G hG μ (fun z => (hb z).trans_lt hk1) he hn
  let F := twoPointNormalize G
  have hs := twoPointNormalize_contDiff G hG hG'
  have hp (z : ℂ) := twoPointNormalize_partials G (hG.differentiable (by simp)) z
  have heF (z : ℂ) : partialBar F z=μ z*partialZ F z := by
    change partialBar (twoPointNormalize G) z=_
    rw [(hp z).2,he,(hp z).1]
    ring
  have hnF (z : ℂ) : partialZ F z ≠ 0 := by
    rw [(hp z).1]
    exact div_ne_zero (hn z) (sub_ne_zero.mpr (fun h => one_ne_zero (G.injective h)))
  refine ⟨F,twoPointNormalize_zero G,twoPointNormalize_one G,hs.1,hs.2,heF,?_,?_⟩
  · intro z
    exact (wirtinger_energy_distortion _ _ _ (fderiv_wirtinger F z) hk hk1 (by
      rw [heF,norm_mul]
      exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))).2
  · intro z
    have hi := inverse_partialBar F (hs.1.differentiable (by simp))
      (hs.2.differentiable (by simp)) μ heF hnF z
    exact (wirtinger_energy_distortion _ _ _ (fderiv_wirtinger F.symm z) hk hk1 (by
      rw [hi,norm_mul,norm_neg,norm_star]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))).2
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


-- === MOD: OAI.Analysis.CircleDomains.Probability.PrincipalDensityStability ===
section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma schwartz_principal_density_equation (μ h : SchwartzMap ℂ ℂ)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k)
    (he : ∀ z, h z-μ z*smoothBeurling h z=μ z) :
    h.toLp 2 (μ:=volume)-multiplier μ μ.continuous.aestronglyMeasurable hk
      (.of_forall hb) (beurling (h.toLp 2 (μ:=volume)))=μ.toLp 2 (μ:=volume) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (h.toLp 2 (μ:=volume))
    (multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb)
      (beurling (h.toLp 2 (μ:=volume)))),
    multiplier_ae μ μ.continuous.aestronglyMeasurable hk (.of_forall hb)
      (beurling (h.toLp 2 (μ:=volume))),
    h.coeFn_toLp 2 volume, μ.coeFn_toLp 2 volume,
    (schwartz_smoothL2 h).beurling.representative_ae] with z h1 h2 h3 h4 h5
  simp only [Pi.sub_apply] at h1
  rw [h1,h2,h3,h4,h5]
  exact he z
lemma principal_density_strong_convergence
    (μ : ℂ → ℂ) (ν : ℕ → ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume)
    (hn : ∀ n, AEStronglyMeasurable (ν n) volume)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hc : ∀ n, ∀ᵐ z ∂volume, ‖ν n z‖ ≤ k)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)))
    (g b : PlaneL2) (gₙ bₙ : ℕ → PlaneL2)
    (he : g-multiplier μ hm hk hb (beurling g)=b)
    (heₙ : ∀ n, gₙ n-multiplier (ν n) (hn n) hk (hc n) (beurling (gₙ n))=bₙ n)
    (hlim : Tendsto bₙ atTop (𝓝 b)) : Tendsto gₙ atTop (𝓝 g) := by
  have hmul := multiplier_strong_convergence_filter ν μ hn hm hk hc hb ht (beurling g)
  have hbn := (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
  have hmn := (tendsto_iff_norm_sub_tendsto_zero.mp hmul)
  have hmajor := (hbn.add hmn).div_const (1-k)
  simp only [zero_add, zero_div] at hmajor
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hmajor
  exact beltrami_solution_difference μ (ν n) hm (hn n) hk hk1 hb (hc n)
    g (gₙ n) b (bₙ n) he (heₙ n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.PrincipalCoefficientConvergence ===
section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma compact_coefficient_memLp {μ : ℂ → ℂ} {K : Set ℂ} {k : ℝ}
    (hm : AEStronglyMeasurable μ volume) (hK : IsCompact K)
    (hk : 0 ≤ k) (hb : ∀ z, ‖μ z‖ ≤ k) (hs : ∀ z ∉ K, μ z = 0) :
    MemLp μ 2 volume := by
  have hB : MemLp (K.indicator (fun _ : ℂ => (k : ℂ))) 2 volume :=
    memLp_indicator_const 2 hK.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  apply hB.of_le hm
  filter_upwards [] with z
  by_cases hz : z ∈ K
  · simpa only [indicator_of_mem hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hk] using hb z
  · simp only [hs z hz, norm_zero, indicator_of_notMem hz, le_refl]
lemma compact_coefficient_L2_convergence {μ : ℂ → ℂ} {ν : ℕ → ℂ → ℂ}
    {K : Set ℂ} {k : ℝ}
    (hm : AEStronglyMeasurable μ volume)
    (hn : ∀ n, AEStronglyMeasurable (ν n) volume)
    (hK : IsCompact K) (hk : 0 ≤ k)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hc : ∀ n z, ‖ν n z‖ ≤ k)
    (hs : ∀ z ∉ K, μ z = 0) (ht : ∀ n z, z ∉ K → ν n z = 0)
    (hl : ∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z))) :
    Tendsto (fun n => (compact_coefficient_memLp (hn n) hK hk (hc n) (ht n)).toLp (ν n))
      atTop (𝓝 ((compact_coefficient_memLp hm hK hk hb hs).toLp μ)) := by
  let hμ := compact_coefficient_memLp hm hK hk hb hs
  let hν := fun n => compact_coefficient_memLp (hn n) hK hk (hc n) (ht n)
  have hB : MemLp (K.indicator (fun _ : ℂ => ((2*k : ℝ) : ℂ))) 2 volume :=
    memLp_indicator_const 2 hK.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  have hdom : ∀ n, ∀ᵐ z ∂volume,
      ‖(ν n - μ) z‖ ≤ ‖K.indicator (fun _ : ℂ => ((2*k : ℝ) : ℂ)) z‖ := by
    intro n
    filter_upwards [] with z
    by_cases hz : z ∈ K
    · simp only [Pi.sub_apply, indicator_of_mem hz, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2*k by linarith)]
      exact (norm_sub_le _ _).trans (by linarith [hc n z, hb z])
    · simp only [Pi.sub_apply, hs z hz, ht n z hz, sub_self, norm_zero,
        indicator_of_notMem hz, le_refl]
  have hzero := dominated_toLp_zero_filter (fun n => (hν n).sub hμ) hB hdom
    (hl.mono (fun z hz => by simpa only [Pi.sub_apply, sub_self] using hz.sub_const (μ z)))
  change Tendsto (fun n => (hν n).toLp (ν n) - hμ.toLp μ) atTop (𝓝 0) at hzero
  simpa only [zero_add, sub_add_cancel] using hzero.add_const (hμ.toLp μ)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Geometry.Cannon.Beltrami.DirichletPullback ===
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
namespace CannonBeltrami
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem dirichlet_pullback_le (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ 1 (F : ℂ → ℂ))
    (u : ℂ → E) (hu : ContDiff ℝ 1 u) {S : Set ℂ} (hS : IsCompact S)
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F : ℂ → ℂ) z).det|) :
    (∫ z in S, ‖fderiv ℝ (u ∘ F) z‖^2) ≤
      K*(∫ w in F '' S, ‖fderiv ℝ u w‖^2) := by
  have huD : Continuous (fun z => ‖fderiv ℝ u z‖^2) :=
    (hu.continuous_fderiv (by simp)).norm.pow 2
  have hFi : ∀ z ∈ S, HasFDerivWithinAt (F : ℂ → ℂ) (fderiv ℝ (F : ℂ → ℂ) z) S z :=
    fun z _ => (hF.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet
    hFi F.injective.injOn (fun z => ‖fderiv ℝ u z‖^2)
  have hint : IntegrableOn (fun z => |(fderiv ℝ (F : ℂ → ℂ) z).det| *‖fderiv ℝ u (F z)‖^2) S volume := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS.measurableSet
      hFi F.injective.injOn (fun z => ‖fderiv ℝ u z‖^2)).mp
    exact huD.continuousOn.integrableOn_compact (hS.image F.continuous)
  have hlint : IntegrableOn (fun z => ‖fderiv ℝ (u ∘ F) z‖^2) S volume :=
    ((hu.comp hF).continuous_fderiv (by simp)).norm.pow 2 |>.continuousOn.integrableOn_compact hS
  calc
    _ ≤ ∫ z in S, K*(|(fderiv ℝ (F : ℂ → ℂ) z).det| *‖fderiv ℝ u (F z)‖^2) := by
      apply setIntegral_mono_on hlint (hint.const_mul K) hS.measurableSet
      intro z _hz
      rw [fderiv_comp z (hu.differentiable (by simp) (F z)) (hF.differentiable (by simp) z)]
      have hn := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ u (F z)) (fderiv ℝ (F : ℂ → ℂ) z)
      have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
      have hdistortion := mul_le_mul (hD z) (le_refl (‖fderiv ℝ u (F z)‖^2))
        (sq_nonneg _) (mul_nonneg hK (abs_nonneg _))
      nlinarith [hdistortion]
    _ = K*(∫ z in S, |(fderiv ℝ (F : ℂ → ℂ) z).det| *‖fderiv ℝ u (F z)‖^2) := integral_const_mul _ _
    _ = _ := by rw [hchange]; rfl
theorem beltrami_dirichlet_pullback (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ 1 (F : ℂ → ℂ))
    (a b : ℂ → ℂ) (he : ∀ z v, fderiv ℝ (F : ℂ → ℂ) z v=a z*v+b z*star v)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖b z‖ ≤ k*‖a z‖)
    (u : ℂ → E) (hu : ContDiff ℝ 1 u) {S : Set ℂ} (hS : IsCompact S) :
    (∫ z in S, ‖fderiv ℝ (u ∘ F) z‖^2) ≤
      ((1+k)/(1-k))*(∫ w in F '' S, ‖fderiv ℝ u w‖^2) :=
  dirichlet_pullback_le F hF u hu hS (div_nonneg (by linarith) (by linarith))
    (fun z => (wirtinger_energy_distortion (fderiv ℝ (F : ℂ → ℂ) z) (a z) (b z) (he z) hk hk1 (hb z)).2)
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


-- === MOD: OAI.Geometry.Cannon.Model ===
section
noncomputable section
namespace CannonRelease
universe u
public structure CayleyData (G : Type u) [Group G] where
  generators : Finset G
  symmetric : ∀ x ∈ generators, x⁻¹ ∈ generators
  connected : (SimpleGraph.mulCayley (generators : Set G)).Connected
public def CayleyData.graph {G : Type u} [Group G] (D : CayleyData G) : SimpleGraph G :=
  SimpleGraph.mulCayley (D.generators : Set G)
public def CayleyData.ThinTriangles {G : Type u} [Group G] (D : CayleyData G) : Prop :=
  ∃ δ : ℕ, ∀ x y z : G,
    ∀ p : D.graph.Walk x y, ∀ q : D.graph.Walk y z, ∀ r : D.graph.Walk z x,
      p.length = D.graph.dist x y → q.length = D.graph.dist y z →
      r.length = D.graph.dist z x →
      ∀ a ∈ p.support, ∃ b ∈ q.support ++ r.support, D.graph.dist a b ≤ δ
public def BasedRay {G : Type u} [Group G] (D : CayleyData G) :=
  {r : ℕ → G // r 0 = 1 ∧ ∀ i j, D.graph.dist (r i) (r j) = Nat.dist i j}
public instance {G : Type u} [Group G] [TopologicalSpace G] (D : CayleyData G) :
    TopologicalSpace (BasedRay D) := inferInstanceAs (TopologicalSpace {r : ℕ → G //
      r 0 = 1 ∧ ∀ i j, D.graph.dist (r i) (r j) = Nat.dist i j})
public def raySetoid {G : Type u} [Group G] (D : CayleyData G) : Setoid (BasedRay D) where
  r r s := ∃ C : ℕ, ∀ n, D.graph.dist (r.val n) (s.val n) ≤ C
  iseqv := by
    constructor
    · intro r
      exact ⟨0, fun n => by simp⟩
    · rintro r s ⟨C, hC⟩
      exact ⟨C, fun n => by rw [SimpleGraph.dist_comm]; exact hC n⟩
    · rintro r s t ⟨C, hC⟩ ⟨E, hE⟩
      refine ⟨C + E, fun n => ?_⟩
      exact le_trans ((D.connected (r.val n) (s.val n)).dist_triangle_left (t.val n))
        (Nat.add_le_add (hC n) (hE n))
public def Boundary {G : Type u} [Group G] (D : CayleyData G) := Quotient (raySetoid D)
public instance {G : Type u} [Group G] [TopologicalSpace G] (D : CayleyData G) :
    TopologicalSpace (Boundary D) :=
  inferInstanceAs (TopologicalSpace (Quotient (raySetoid D)))
public abbrev SphereTwo := {x : EuclideanSpace ℝ (Fin 3) // x ∈ Metric.sphere 0 1}
public def HyperbolicThree := {x : Fin 3 → ℝ // 0 < x 2}
public instance : TopologicalSpace HyperbolicThree :=
  inferInstanceAs (TopologicalSpace {x : Fin 3 → ℝ // 0 < x 2})
public def hyperbolicDist (x y : HyperbolicThree) : ℝ :=
  Real.arcosh (1 + (∑ i : Fin 3, (x.val i - y.val i) ^ 2) / (2 * x.val 2 * y.val 2))
public def hyperbolicIsometries : Subgroup (HyperbolicThree ≃ₜ HyperbolicThree) where
  carrier := {f | ∀ x y, hyperbolicDist (f x) (f y) = hyperbolicDist x y}
  one_mem' := by
    change ∀ x y, hyperbolicDist x y = hyperbolicDist x y
    intros
    rfl
  mul_mem' := by
    intro f g hf hg x y
    exact (hf (g x) (g y)).trans (hg x y)
  inv_mem' := by
    intro f hf x y
    simpa using (hf (f.symm x) (f.symm y)).symm
public abbrev H3Isom := ↥hyperbolicIsometries
public def ProperAction {G : Type u} [Group G] (ρ : G →* H3Isom) : Prop :=
  ∀ K : Set HyperbolicThree, IsCompact K →
    {g : G | ∃ x ∈ K, (ρ g).val x ∈ K}.Finite
public def CocompactAction {G : Type u} [Group G] (ρ : G →* H3Isom) : Prop :=
  ∃ K : Set HyperbolicThree, IsCompact K ∧
    ∀ x : HyperbolicThree, ∃ g : G, ∃ y ∈ K, (ρ g).val y = x
end CannonRelease
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.Thin ===
section
section
section
section
section
section
section
noncomputable section
namespace CannonGraph
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
public def Thin (G : SimpleGraph V) (δ : ℕ) : Prop :=
  ∀ x y z : V, ∀ p : G.Walk x y, ∀ q : G.Walk y z, ∀ r : G.Walk z x,
    p.length = G.dist x y → q.length = G.dist y z → r.length = G.dist z x →
    ∀ a ∈ p.support, ∃ b ∈ q.support ++ r.support, G.dist a b ≤ δ
lemma start_getVert_dist (hG : G.Connected) {x y : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) {k : ℕ} (hk : k ≤ p.length) :
    G.dist x (p.getVert k) = k := by
  have ht := G.dist_le (p.take k)
  have hd := G.dist_le (p.drop k)
  have htri := @Connected.dist_triangle _ G x (p.getVert k) y hG
  rw [Walk.take_length, min_eq_left hk] at ht
  rw [Walk.drop_length] at hd
  omega
lemma getVert_end_dist (hG : G.Connected) {x y : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) {k : ℕ} (hk : k ≤ p.length) :
    G.dist (p.getVert k) y = p.length - k := by
  have ht := start_getVert_dist hG p hp hk
  have hd := G.dist_le (p.drop k)
  have htri := @Connected.dist_triangle _ G x (p.getVert k) y hG
  rw [Walk.drop_length] at hd
  omega
lemma getVert_dist_le {x y : V} (p : G.Walk x y) {i j : ℕ} (hij : i ≤ j) :
    G.dist (p.getVert i) (p.getVert j) ≤ j-i := by
  have h := G.dist_le ((p.drop i).take (j-i))
  rw [Walk.take_length, Walk.drop_getVert, Nat.add_sub_of_le hij] at h
  exact h.trans (min_le_left _ _)
lemma of_mem_geodesic (hG : G.Connected) {x y b : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) (hb : b ∈ p.support) :
    G.dist x b + G.dist b y = G.dist x y := by
  classical
  have h₁ := G.dist_le (p.takeUntil b hb)
  have h₂ := G.dist_le (p.dropUntil b hb)
  have h₃ := @Connected.dist_triangle _ G x b y hG
  have he : (p.takeUntil b hb).length + (p.dropUntil b hb).length = p.length := by
    rw [← Walk.length_append]; congr 1; exact p.take_spec hb
  omega
lemma opposite_side_bound (hG : G.Connected) {o x y a b : V}
    (q : G.Walk x y) (hq : q.length = G.dist x y) (hb : b ∈ q.support) :
    G.dist o x + G.dist o y ≤ 2 * G.dist o a + 2 * G.dist a b + G.dist x y := by
  have h₁ := @Connected.dist_triangle _ G o a b hG
  have h₂ := @Connected.dist_triangle _ G o b x hG
  have h₃ := @Connected.dist_triangle _ G o b y hG
  have hb' := of_mem_geodesic hG q hq hb
  rw [SimpleGraph.dist_comm (u := b) (v := x)] at h₂
  omega
lemma synchronous_of_near (hG : G.Connected) {o x y : V}
    (p : G.Walk o x) (q : G.Walk o y)
    (hp : p.length = G.dist o x) (hq : q.length = G.dist o y)
    {k δ : ℕ} (hkp : k ≤ p.length) (_hkq : k ≤ q.length)
    {b : V} (hb : b ∈ q.support) (hab : G.dist (p.getVert k) b ≤ δ) :
    G.dist (p.getVert k) (q.getVert k) ≤ 2*δ := by
  obtain ⟨j,hjb,hj⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  subst b
  have hpk := start_getVert_dist hG p hp hkp
  have hqj := start_getVert_dist hG q hq hj
  have h₁ := @Connected.dist_triangle _ G o (p.getVert k) (q.getVert j) hG
  have h₂ := @Connected.dist_triangle _ G o (q.getVert j) (p.getVert k) hG
  rw [SimpleGraph.dist_comm (u := q.getVert j) (v := p.getVert k)] at h₂
  have hd : G.dist (q.getVert j) (q.getVert k) ≤ δ := by
    rcases le_total j k with hjk | hkj
    · have h := getVert_dist_le q hjk
      omega
    · have h := getVert_dist_le q hkj
      rw [SimpleGraph.dist_comm (u := q.getVert k) (v := q.getVert j)] at h
      omega
  have h₃ := @Connected.dist_triangle _ G (p.getVert k) (q.getVert j) (q.getVert k) hG
  omega
lemma fellow_travel_below_product (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    {o x y : V} (p : G.Walk o x) (q : G.Walk o y)
    (hp : p.length = G.dist o x) (hq : q.length = G.dist o y)
    {k : ℕ} (hkp : k ≤ p.length) (hkq : k ≤ q.length)
    (hprod : 2*k + 2*δ + G.dist x y < G.dist o x + G.dist o y) :
    G.dist (p.getVert k) (q.getVert k) ≤ 2*δ := by
  obtain ⟨s,hs⟩ := hG.exists_walk_length_eq_dist x y
  have hqr : q.reverse.length = G.dist y o := by simpa [SimpleGraph.dist_comm] using hq
  obtain ⟨b,hb,hab⟩ := hthin o x y p s q.reverse hp hs hqr
    (p.getVert k) (p.getVert_mem_support k)
  rcases List.mem_append.mp hb with hb | hb
  · have hh := opposite_side_bound hG s hs hb (a := p.getVert k) (o := o)
    rw [start_getVert_dist hG p hp hkp] at hh
    omega
  · apply synchronous_of_near hG p q hp hq hkp hkq _ hab
    simpa using hb
theorem synchronous_prefix (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    {o x y : V} (p : G.Walk o x) (q : G.Walk o y)
    (hp : p.length = G.dist o x) (hq : q.length = G.dist o y)
    {k C : ℕ} (hkp : k ≤ p.length) (hkq : k ≤ q.length)
    (hprod : 2*k + G.dist x y ≤ G.dist o x + G.dist o y + 2*C) :
    G.dist (p.getVert k) (q.getVert k) ≤ 4*δ + 2*C + 2 := by
  by_cases hk : k ≤ δ+C+1
  · have h₁ := start_getVert_dist hG p hp hkp
    have h₂ := start_getVert_dist hG q hq hkq
    have h₃ := @Connected.dist_triangle _ G (p.getVert k) o (q.getVert k) hG
    rw [SimpleGraph.dist_comm (u := p.getVert k) (v := o)] at h₃
    omega
  · let j := k - (δ+C+1)
    have hjk : j ≤ k := Nat.sub_le _ _
    have hjprod : 2*j + 2*δ + G.dist x y < G.dist o x + G.dist o y := by
      dsimp [j]
      omega
    have hj := fellow_travel_below_product hG hthin p q hp hq
      (hjk.trans hkp) (hjk.trans hkq) hjprod
    have h₁ := getVert_dist_le p hjk
    have h₂ := getVert_dist_le q hjk
    have h₃ := @Connected.dist_triangle _ G (p.getVert k) (p.getVert j) (q.getVert j) hG
    have h₄ := @Connected.dist_triangle _ G (p.getVert k) (q.getVert j) (q.getVert k) hG
    rw [SimpleGraph.dist_comm (u := p.getVert j) (v := p.getVert k)] at h₁
    dsimp [j] at *
    omega
public def raySegment (r : ℕ → V) (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j) :
    (n : ℕ) → G.Walk (r 0) (r n)
  | 0 => .nil
  | n+1 => (raySegment r hr n).concat (dist_eq_one_iff_adj.mp (by rw [hr]; simp [Nat.dist]))
@[simp] lemma raySegment_length (r : ℕ → V)
    (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j) (n : ℕ) :
    (raySegment r hr n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [raySegment, ih]
lemma raySegment_getVert (r : ℕ → V)
    (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j) {n k : ℕ} (hk : k ≤ n) :
    (raySegment r hr n).getVert k = r k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · simp only [raySegment, Walk.concat_eq_append, Walk.getVert_append',
        raySegment_length, if_pos hkn]
      exact ih hkn
    · have : k = n+1 := by omega
      subst k
      have h := (raySegment r hr (n+1)).getVert_length
      simpa using h
theorem asymptotic_rays_uniform (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    (r s : ℕ → V) (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j)
    (hs : ∀ i j, G.dist (s i) (s j) = Nat.dist i j) (h₀ : r 0 = s 0)
    (hbounded : ∃ C : ℕ, ∀ n, G.dist (r n) (s n) ≤ C) :
    ∀ n, G.dist (r n) (s n) ≤ 2*δ := by
  obtain ⟨C,hC⟩ := hbounded
  intro n
  let N := n+δ+C+1
  let p := raySegment r hr N
  let q := (raySegment s hs N).copy h₀.symm rfl
  have hp : p.length = G.dist (r 0) (r N) := by simp [p,hr,Nat.dist]
  have hq : q.length = G.dist (r 0) (s N) := by simp [q,h₀,hs,Nat.dist]
  have hnp : n ≤ p.length := by simp only [p,raySegment_length]; dsimp [N]; omega
  have hnq : n ≤ q.length := by simp only [q,Walk.length_copy,raySegment_length]; dsimp [N]; omega
  have hprod : 2*n+2*δ+G.dist (r N) (s N) < G.dist (r 0) (r N)+G.dist (r 0) (s N) := by
    rw [hr, h₀, hs]
    simp only [Nat.dist_zero_left]
    have := hC N
    dsimp [N] at *
    omega
  have h := fellow_travel_below_product hG hthin p q hp hq hnp hnq hprod
  simpa only [p,q,Walk.getVert_copy, raySegment_getVert r hr (show n ≤ N by dsimp [N]; omega),
    raySegment_getVert s hs (show n ≤ N by dsimp [N]; omega)] using h
end CannonGraph
namespace CannonGraph
open SimpleGraph Set
variable {V : Type*} {G : SimpleGraph V}
lemma finite_short_walk_ends (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) (n : ℕ) :
    {v | ∃ p : G.Walk o v, p.length ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton o).subset
    rintro v ⟨p,hp⟩
    exact Set.mem_singleton_iff.mpr (Walk.eq_of_length_eq_zero (p := p) (by omega)).symm
  | succ n ih =>
    apply ((Set.finite_singleton o).union (ih.biUnion (fun v _ => hfin v))).subset
    rintro v ⟨p,hp⟩
    by_cases hz : p.length = 0
    · exact Or.inl (Walk.eq_of_length_eq_zero hz).symm
    · right
      refine Set.mem_iUnion₂.mpr ⟨p.penultimate, ?_, p.adj_penultimate (by simpa only [← Walk.length_eq_zero_iff] using hz)⟩
      refine ⟨p.dropLast, ?_⟩
      rw [Walk.length_dropLast]
      omega
lemma finite_graph_ball (hG : G.Connected) (hfin : ∀ v, (G.neighborSet v).Finite)
    (o : V) (n : ℕ) : {v | G.dist o v ≤ n}.Finite := by
  apply (finite_short_walk_ends hfin o n).subset
  intro v hv
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist o v
  exact ⟨p, hp ▸ hv⟩
lemma finite_cayley_neighbors {M : Type*} [Group M] (S : Finset M) (v : M) :
    ((SimpleGraph.mulCayley (S : Set M)).neighborSet v).Finite := by
  apply ((S.finite_toSet.image (v * ·)).union (S.finite_toSet.image (fun g => v * g⁻¹))).subset
  intro w hw
  obtain ⟨_,g,hg,he⟩ := (SimpleGraph.mulCayley_adj' (S : Set M) v w).mp hw
  rcases he with he | he
  · exact Or.inl ⟨g,hg,he⟩
  · exact Or.inr ⟨g,hg,by rw [he]; simp⟩
theorem compact_ray_space [TopologicalSpace V] [DiscreteTopology V]
    (hG : G.Connected) (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) :
    IsCompact {r : ℕ → V | r 0 = o ∧ ∀ i j, G.dist (r i) (r j) = Nat.dist i j} := by
  let A : Set (ℕ → V) := {r | r 0 = o ∧ ∀ i j, G.dist (r i) (r j) = Nat.dist i j}
  have hA : IsClosed A := by
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
    change IsClosed {r : ℕ → V | ∀ i j, G.dist (r i) (r j) = Nat.dist i j}
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    have hp : Continuous (fun r : ℕ → V => (r i, r j)) :=
      (continuous_apply i).prodMk (continuous_apply j)
    exact isClosed_eq ((continuous_of_discreteTopology : Continuous (fun p : V × V => G.dist p.1 p.2)).comp hp) continuous_const
  have hpi : IsCompact {r : ℕ → V | ∀ n, G.dist o (r n) ≤ n} :=
    isCompact_pi_infinite (fun n => (finite_graph_ball hG hfin o n).isCompact)
  apply hpi.of_isClosed_subset hA
  intro r hr n
  rw [← hr.1, hr.2, Nat.dist_zero_left]
end CannonGraph
namespace CannonGraph
open SimpleGraph Set Filter
open scoped Topology
variable {V : Type*} {G : SimpleGraph V}
lemma geodesic_getVert_dist (hG : G.Connected) {x y : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = Nat.dist i j := by
  have hai := start_getVert_dist hG p hp hi
  have haj := start_getVert_dist hG p hp hj
  rcases le_total i j with hij | hji
  · have hu := getVert_dist_le p hij
    have hl := @Connected.dist_triangle _ G x (p.getVert i) (p.getVert j) hG
    simp only [Nat.dist_eq_sub_of_le hij]
    omega
  · have hu := getVert_dist_le p hji
    have hl := @Connected.dist_triangle _ G x (p.getVert j) (p.getVert i) hG
    rw [SimpleGraph.dist_comm (u := p.getVert j) (v := p.getVert i)] at hu hl
    simp only [Nat.dist_eq_sub_of_le_right hji]
    omega
lemma different_bases_same_endpoint (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    {o b w : V} (p : G.Walk o w) (q : G.Walk b w)
    (hp : p.length = G.dist o w) (hq : q.length = G.dist b w)
    {k : ℕ} (hkp : k ≤ p.length) (hkq : k ≤ q.length) :
    G.dist (p.getVert k) (q.getVert k) ≤ 3 * G.dist o b + 2*δ := by
  obtain ⟨s,hs⟩ := hG.exists_walk_length_eq_dist b o
  have hqr : q.reverse.length = G.dist w b := by simpa [SimpleGraph.dist_comm] using hq
  obtain ⟨z,hz,haz⟩ := hthin o w b p q.reverse s hp hqr hs
    (p.getVert k) (p.getVert_mem_support k)
  have hpk := start_getVert_dist hG p hp hkp
  have hqk := start_getVert_dist hG q hq hkq
  rcases List.mem_append.mp hz with hz | hz
  · have hzq : z ∈ q.support := by simpa using hz
    obtain ⟨j,hjz,hj⟩ := Walk.mem_support_iff_exists_getVert.mp hzq
    subst z
    have hqj := start_getVert_dist hG q hq hj
    have h₁ := @Connected.dist_triangle _ G o b (q.getVert j) hG
    have h₂ := @Connected.dist_triangle _ G o (q.getVert j) (p.getVert k) hG
    have h₃ := @Connected.dist_triangle _ G b o (p.getVert k) hG
    have h₄ := @Connected.dist_triangle _ G b (p.getVert k) (q.getVert j) hG
    rw [SimpleGraph.dist_comm (u := q.getVert j) (v := p.getVert k)] at h₂
    rw [SimpleGraph.dist_comm (u := b) (v := o)] at h₃
    have hd : G.dist (q.getVert j) (q.getVert k) ≤ G.dist o b + δ := by
      rcases le_total j k with hjk | hkj
      · have hh := getVert_dist_le q hjk
        omega
      · have hh := getVert_dist_le q hkj
        rw [SimpleGraph.dist_comm (u := q.getVert k) (v := q.getVert j)] at hh
        omega
    have hh := @Connected.dist_triangle _ G (p.getVert k) (q.getVert j) (q.getVert k) hG
    omega
  · have hz' := of_mem_geodesic hG s hs hz
    have h₁ := @Connected.dist_triangle _ G o z (p.getVert k) hG
    rw [SimpleGraph.dist_comm (u := z) (v := p.getVert k),
      SimpleGraph.dist_comm (u := o) (v := z)] at h₁
    rw [SimpleGraph.dist_comm (u := b) (v := o)] at hz'
    have h₂ := @Connected.dist_triangle _ G (p.getVert k) o b hG
    have h₃ := @Connected.dist_triangle _ G (p.getVert k) b (q.getVert k) hG
    rw [SimpleGraph.dist_comm (u := p.getVert k) (v := o)] at h₂
    omega
theorem exists_rebased_ray [TopologicalSpace V] [DiscreteTopology V]
    (hG : G.Connected) (hfin : ∀ v, (G.neighborSet v).Finite)
    {δ : ℕ} (hthin : Thin G δ) (r : ℕ → V)
    (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j) (o : V) :
    ∃ s : ℕ → V, s 0 = o ∧
      (∀ i j, G.dist (s i) (s j) = Nat.dist i j) ∧
      ∀ n, G.dist (s n) (r n) ≤ 3 * G.dist o (r 0) + 2*δ := by
  choose p hp using fun n => hG.exists_walk_length_eq_dist o (r n)
  let f : ℕ → ℕ → V := fun N k => (p N).getVert k
  have hfball : ∀ N, f N ∈ {s : ℕ → V | ∀ n, G.dist o (s n) ≤ n} := by
    intro N n
    have hh := G.dist_le ((p N).take n)
    rw [Walk.take_length] at hh
    exact hh.trans (min_le_left _ _)
  have hbox : IsCompact {s : ℕ → V | ∀ n, G.dist o (s n) ≤ n} :=
    isCompact_pi_infinite (fun n => (finite_graph_ball hG hfin o n).isCompact)
  obtain ⟨s,hs,φ,hφ,ht⟩ := hbox.tendsto_subseq hfball
  have hlength : ∀ N k, k + G.dist o (r 0) ≤ N → k ≤ (p N).length := by
    intro N k hNk
    have hh := @Connected.dist_triangle _ G (r 0) o (r N) hG
    rw [hr, Nat.dist_zero_left, SimpleGraph.dist_comm (u := r 0) (v := o), ← hp N] at hh
    omega
  have hstart : s 0 = o := by
    have hclosed : IsClosed {s : ℕ → V | s 0 = o} :=
      isClosed_eq (continuous_apply 0) continuous_const
    apply hclosed.mem_of_tendsto ht
    exact Filter.Eventually.of_forall (fun n => by simp [f])
  refine ⟨s,hstart,?_,?_⟩
  · intro i j
    have hclosed : IsClosed {s : ℕ → V | G.dist (s i) (s j) = Nat.dist i j} := by
      exact (isClosed_discrete {n : ℕ | n = Nat.dist i j}).preimage
        ((continuous_of_discreteTopology : Continuous (fun p : V × V => G.dist p.1 p.2)).comp
          ((continuous_apply i : Continuous (fun s : ℕ → V => s i)).prodMk
            (continuous_apply j : Continuous (fun s : ℕ → V => s j))))
    apply hclosed.mem_of_tendsto ht
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (max i j + G.dist o (r 0))] with N hN
    exact geodesic_getVert_dist hG (p (φ N)) (hp (φ N))
      (hlength _ _ (by omega)) (hlength _ _ (by omega))
  · intro k
    have hclosed : IsClosed {s : ℕ → V | G.dist (s k) (r k) ≤ 3 * G.dist o (r 0) + 2*δ} := by
      exact (isClosed_discrete {n : ℕ | n ≤ 3 * G.dist o (r 0) + 2*δ}).preimage
        ((continuous_of_discreteTopology : Continuous (fun v : V => G.dist v (r k))).comp
          (continuous_apply k))
    apply hclosed.mem_of_tendsto ht
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (k + G.dist o (r 0))] with N hN
    have hNk : k ≤ φ N := by omega
    have hh := different_bases_same_endpoint hG hthin (p (φ N)) (raySegment r hr (φ N))
      (hp (φ N)) (by simp [hr, Nat.dist]) (hlength _ _ hN)
      (by simpa only [raySegment_length] using hNk)
    simpa only [Function.comp_apply, f, raySegment_getVert r hr hNk] using hh
end CannonGraph
noncomputable section
open Set Topology
namespace CannonBoundary
lemma quotient_closedMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : Setoid X) (hs : IsClosed {p : X × X | s.r p.1 p.2}) :
    IsClosedMap (@Quotient.mk' X s) := by
  intro F hF
  apply isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage.mp
  have h := isClosedMap_fst_of_compactSpace (X := X) (Y := X)
    _ (hs.inter (isClosed_univ.prod hF))
  convert h using 1
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    refine ⟨(x,y),⟨?_,⟨trivial,hy⟩⟩,rfl⟩
    exact s.symm (Quotient.exact hxy)
  · rintro ⟨⟨x',y⟩,⟨hxy,_,hy⟩,rfl⟩
    exact ⟨y,hy,Quotient.sound (s.symm hxy)⟩
theorem quotient_t2_of_closed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : Setoid X) (hs : IsClosed {p : X × X | s.r p.1 p.2}) :
    T2Space (Quotient s) := by
  have hcont : Continuous (@Quotient.mk' X s) := continuous_quotient_mk'
  have hcl := quotient_closedMap s hs
  have hfib : ∀ y : Quotient s, IsCompact ((@Quotient.mk' X s) ⁻¹' {y}) := by
    intro y
    induction y using Quotient.inductionOn with
    | h x =>
      have h : IsClosed {z : X | s.r x z} := hs.preimage (continuous_const.prodMk continuous_id)
      convert h.isCompact using 1
      ext z
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun hz => s.symm (Quotient.exact hz), fun hz => Quotient.sound (s.symm hz)⟩
  have hproper := isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hcont,hcl,hfib⟩
  apply t2_iff_isClosed_diagonal.mpr
  have hh := hproper.prodMap hproper
  have he : Set.diagonal (Quotient s) =
      Prod.map (@Quotient.mk' X s) (@Quotient.mk' X s) '' {p : X × X | s.r p.1 p.2} := by
    ext p
    constructor
    · intro hp
      obtain ⟨x,hx⟩ := Quotient.mk'_surjective p.1
      refine ⟨(x,x),s.refl x,?_⟩
      apply Prod.ext
      · exact hx
      · exact hx.trans (Set.mem_diagonal_iff.mp hp)
    · rintro ⟨⟨x,y⟩,hxy,rfl⟩
      exact Quotient.sound hxy
  rw [he]
  exact hh.isClosedMap _ hs
end CannonBoundary
noncomputable section
namespace CannonRelease
universe u
public def CannonStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (D : CayleyData G), D.ThinTriangles → Nonempty (Boundary D ≃ₜ SphereTwo) →
    ∃ ρ : G →* H3Isom, ProperAction ρ ∧ CocompactAction ρ ∧
      (ρ.ker : Set G).Finite
theorem finite_kernel_of_proper {G : Type u} [Group G] (ρ : G →* H3Isom)
    (hρ : ProperAction ρ) : (ρ.ker : Set G).Finite := by
  let o : HyperbolicThree := ⟨fun i => if i = 2 then 1 else 0, by norm_num⟩
  have h := hρ {o} isCompact_singleton
  apply h.subset
  intro g hg
  refine ⟨o, Set.mem_singleton o, ?_⟩
  have hg' : ρ g = 1 := MonoidHom.mem_ker.mp hg
  simp [hg']
end CannonRelease
namespace CannonRelease
open Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] (D : CayleyData G)
public instance basedRay_compactSpace : CompactSpace (BasedRay D) := by
  apply isCompact_iff_compactSpace.mp
  exact CannonGraph.compact_ray_space D.connected
    (CannonGraph.finite_cayley_neighbors D.generators) 1
public instance boundary_compactSpace : CompactSpace (Boundary D) :=
  inferInstanceAs (CompactSpace (Quotient (raySetoid D)))
lemma raySetoid_isClosed (hthin : D.ThinTriangles) :
    IsClosed {p : BasedRay D × BasedRay D | (raySetoid D).r p.1 p.2} := by
  obtain ⟨δ,hδ⟩ := hthin
  have hr : {p : BasedRay D × BasedRay D | (raySetoid D).r p.1 p.2} =
    ⋂ n : ℕ, {p | D.graph.dist (p.1.val n) (p.2.val n) ≤ 2*δ} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hp
      exact CannonGraph.asymptotic_rays_uniform D.connected hδ p.1.val p.2.val
        p.1.property.2 p.2.property.2 (p.1.property.1.trans p.2.property.1.symm) hp
    · intro hp
      exact ⟨2*δ,hp⟩
  rw [hr]
  apply isClosed_iInter
  intro n
  have h₁ : Continuous (fun p : BasedRay D × BasedRay D => p.1.val n) :=
    (continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)
  have h₂ : Continuous (fun p : BasedRay D × BasedRay D => p.2.val n) :=
    (continuous_apply n).comp (continuous_subtype_val.comp continuous_snd)
  exact (isClosed_discrete {k : ℕ | k ≤ 2*δ}).preimage
    ((continuous_of_discreteTopology : Continuous (fun p : G × G => D.graph.dist p.1 p.2)).comp
      (h₁.prodMk h₂))
 theorem boundary_t2Space (hthin : D.ThinTriangles) : T2Space (Boundary D) :=
  CannonBoundary.quotient_t2_of_closed (raySetoid D) (raySetoid_isClosed D hthin)
end CannonRelease
namespace CannonGraph
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
lemma iso_dist (hG : G.Connected) (e : G ≃g G) (x y : V) :
    G.dist (e x) (e y) = G.dist x y := by
  apply le_antisymm
  · obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist x y
    simpa [hp] using G.dist_le (p.map e.toHom)
  · obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist (e x) (e y)
    simpa [hp] using G.dist_le (p.map e.symm.toHom)
theorem asymptotic_rays_different_bases_uniform
    [TopologicalSpace V] [DiscreteTopology V]
    (hG : G.Connected) (hfin : ∀ v, (G.neighborSet v).Finite)
    {δ : ℕ} (hthin : Thin G δ) (r s : ℕ → V)
    (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j)
    (hs : ∀ i j, G.dist (s i) (s j) = Nat.dist i j)
    (hbounded : ∃ C : ℕ, ∀ n, G.dist (r n) (s n) ≤ C) :
    ∀ n, G.dist (r n) (s n) ≤ 3 * G.dist (r 0) (s 0) + 4*δ := by
  obtain ⟨t,ht₀,ht,hts⟩ := exists_rebased_ray hG hfin hthin s hs (r 0)
  obtain ⟨C,hC⟩ := hbounded
  have hrt : ∃ C : ℕ, ∀ n, G.dist (r n) (t n) ≤ C := by
    refine ⟨C + (3 * G.dist (r 0) (s 0) + 2*δ), fun n => ?_⟩
    have h := @Connected.dist_triangle _ G (r n) (s n) (t n) hG
    rw [SimpleGraph.dist_comm (u := s n) (v := t n)] at h
    exact h.trans (Nat.add_le_add (hC n) (hts n))
  have hrt' := asymptotic_rays_uniform hG hthin r t hr ht ht₀.symm hrt
  intro n
  have h := @Connected.dist_triangle _ G (r n) (t n) (s n) hG
  have := hrt' n
  have := hts n
  omega
end CannonGraph
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G)
public def CayleyData.leftIso (g : G) : D.graph ≃g D.graph where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma CayleyData.dist_mul_left (g x y : G) :
    D.graph.dist (g*x) (g*y) = D.graph.dist x y :=
  CannonGraph.iso_dist D.connected (D.leftIso g) x y
public def Asymptotic (r s : ℕ → G) : Prop := ∃ C : ℕ, ∀ n, D.graph.dist (r n) (s n) ≤ C
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma Asymptotic.refl (r : ℕ → G) : Asymptotic D r r := ⟨0, fun _ => by simp⟩
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma Asymptotic.symm {r s : ℕ → G} (h : Asymptotic D r s) : Asymptotic D s r := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C, fun n => by rw [SimpleGraph.dist_comm]; exact hC n⟩
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma Asymptotic.trans {r s t : ℕ → G} (h : Asymptotic D r s)
    (h' : Asymptotic D s t) : Asymptotic D r t := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨E,hE⟩ := h'
  exact ⟨C+E, fun n => (@SimpleGraph.Connected.dist_triangle _ D.graph (r n) (s n) (t n) D.connected).trans
    (Nat.add_le_add (hC n) (hE n))⟩
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma Asymptotic.mul_left {r s : ℕ → G} (h : Asymptotic D r s) (g : G) :
    Asymptotic D (fun n => g*r n) (fun n => g*s n) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun n => by rw [D.dist_mul_left]; exact hC n⟩
variable (hthin : D.ThinTriangles)
include hthin in
lemma exists_translate_ray (g : G) (r : BasedRay D) :
    ∃ s : BasedRay D, Asymptotic D s.val (fun n => g*r.val n) := by
  obtain ⟨δ,hδ⟩ := hthin
  have hg : ∀ i j, D.graph.dist (g*r.val i) (g*r.val j) = Nat.dist i j :=
    fun i j => (D.dist_mul_left g _ _).trans (r.property.2 i j)
  obtain ⟨s,hs,hr,ha⟩ := CannonGraph.exists_rebased_ray D.connected
    (CannonGraph.finite_cayley_neighbors D.generators) hδ (fun n => g*r.val n)
    hg 1
  exact ⟨⟨s,hs,hr⟩,_,ha⟩
public def translateRay (g : G) (r : BasedRay D) : BasedRay D :=
  (exists_translate_ray D hthin g r).choose
lemma translateRay_spec (g : G) (r : BasedRay D) :
    Asymptotic D (translateRay D hthin g r).val (fun n => g*r.val n) :=
  (exists_translate_ray D hthin g r).choose_spec
lemma translateRay_respects (g : G) {r s : BasedRay D}
    (h : (raySetoid D).r r s) :
    (raySetoid D).r (translateRay D hthin g r) (translateRay D hthin g s) :=
  Asymptotic.trans D (Asymptotic.trans D (translateRay_spec D hthin g r)
    (Asymptotic.mul_left D h g)) (Asymptotic.symm D (translateRay_spec D hthin g s))
local instance : Setoid (BasedRay D) := raySetoid D
public def boundaryTranslate (g : G) : Boundary D → Boundary D :=
  Quotient.map (translateRay D hthin g) (by
    intro r s hrs
    exact translateRay_respects D hthin g hrs)
@[simp] lemma boundaryTranslate_mk (g : G) (r : BasedRay D) :
    boundaryTranslate D hthin g (Quotient.mk' r) = Quotient.mk' (translateRay D hthin g r) := rfl
lemma boundaryTranslate_one (x : Boundary D) : boundaryTranslate D hthin 1 x = x := by
  induction x using Quotient.inductionOn with
  | h r =>
    apply Quotient.sound
    change Asymptotic D (translateRay D hthin 1 r).val r.val
    simpa only [one_mul] using translateRay_spec D hthin 1 r
lemma boundaryTranslate_mul (g h : G) (x : Boundary D) :
    boundaryTranslate D hthin (g*h) x =
      boundaryTranslate D hthin g (boundaryTranslate D hthin h x) := by
  induction x using Quotient.inductionOn with
  | h r =>
    apply Quotient.sound
    have h₁ := Asymptotic.mul_left D (translateRay_spec D hthin h r) g
    have h₂ := Asymptotic.trans D (translateRay_spec D hthin g (translateRay D hthin h r)) h₁
    exact Asymptotic.trans D (translateRay_spec D hthin (g*h) r)
      (Asymptotic.symm D (by simpa only [mul_assoc] using h₂))
end CannonRelease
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


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Arc ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
namespace CannonEmbeddedArc
public structure Arc (X : Type*) [TopologicalSpace X] where
  map : C(I, X)
  injective : Function.Injective map
variable {X : Type*} [TopologicalSpace X]
public instance : CoeFun (Arc X) (fun _ => I → X) := ⟨fun a => a.map⟩
namespace Arc
lemma continuous (a : Arc X) : Continuous a := a.map.continuous
lemma compact_range (a : Arc X) : IsCompact (range a) := isCompact_range a.continuous
lemma endpoints_ne (a : Arc X) : a 0 ≠ a 1 := fun h => by
  have := a.injective h
  exact zero_ne_one this
public def path (a : Arc X) : Path (a 0) (a 1) :=
  { toContinuousMap := a.map, source' := rfl, target' := rfl }
@[simp] lemma path_apply (a : Arc X) (t : I) : a.path t = a t := rfl
public def subarc (a : Arc X) (u v : I) (huv : u ≠ v) : Arc X where
  map := ⟨fun t => a (Icc.convexComb u v t),
    a.continuous.comp (Icc.continuous_convexComb u v)⟩
  injective := by
    intro s t h
    have hh := congrArg Subtype.val (a.injective h)
    simp only [Icc.coe_convexComb] at hh
    apply Subtype.ext
    have hn : (u : ℝ) ≠ v := fun h => huv (Subtype.ext h)
    have : ((s : ℝ) - t) * ((v : ℝ) - u) = 0 := by nlinarith [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hn.symm))
@[simp] lemma subarc_zero (a : Arc X) (u v : I) (huv : u ≠ v) :
    a.subarc u v huv 0 = a u := by simp [subarc]
@[simp] lemma subarc_one (a : Arc X) (u v : I) (huv : u ≠ v) :
    a.subarc u v huv 1 = a v := by simp [subarc]
lemma subarc_range_subset (a : Arc X) (u v : I) (huv : u ≠ v) :
    range (a.subarc u v huv) ⊆ range a := by
  rintro _ ⟨t,rfl⟩
  exact mem_range_self _
public def spliceFun (a b : Arc X) (u v : I) (t : I) : X :=
  if t ≤ u then a t else if t ≤ v then b.path.extend (((t : ℝ)-u)/((v : ℝ)-u)) else a t
lemma spliceFun_left (a b : Arc X) (u v t : I) (ht : t ≤ u) :
    spliceFun a b u v t = a t := by simp [spliceFun,ht]
lemma spliceFun_right (a b : Arc X) {u v t : I} (huv : u < v)
    (hend : b 1 = a v) (ht : v ≤ t) : spliceFun a b u v t = a t := by
  by_cases htv : t = v
  · subst t
    simp [spliceFun,not_le.mpr huv,div_self (sub_ne_zero.mpr (show (v : ℝ) ≠ u from ne_of_gt huv)),hend]
  · have hvt : v < t := lt_of_le_of_ne ht (Ne.symm htv)
    simp [spliceFun,not_le.mpr (huv.trans hvt),not_le.mpr hvt]
lemma continuous_spliceFun (a b : Arc X) {u v : I} (huv : u < v)
    (hstart : b 0 = a u) (hend : b 1 = a v) :
    Continuous (spliceFun a b u v) := by
  have hd : (v : ℝ)-u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
  have hb : Continuous (fun t : I => b.path.extend (((t : ℝ)-u)/((v : ℝ)-u))) :=
    b.path.continuous_extend.comp (by fun_prop)
  unfold spliceFun
  apply a.continuous.if_le
    (hb.if_le a.continuous continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro t ht
    change t = v at ht
    subst t
    simpa [div_self hd] using hend
  · intro t ht
    change t = u at ht
    subst t
    simp [huv.le,hstart]
public def sliceParam {u v : I} (huv : u < v) (t : I) (ht : t ∈ Icc u v) : I :=
  ⟨((t : ℝ)-u)/((v : ℝ)-u), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr (show (u : ℝ) < v from huv)).le
    · apply (div_le_one (sub_pos.mpr (show (u : ℝ)<v from huv))).2
      exact sub_le_sub_right (show (t : ℝ) ≤ v from ht.2) _⟩
lemma spliceFun_middle (a b : Arc X) {u v : I} (huv : u < v)
    (hstart : b 0 = a u) (t : I) (ht : t ∈ Icc u v) :
    spliceFun a b u v t = b (sliceParam huv t ht) := by
  by_cases htu : t ≤ u
  · have he : t=u := le_antisymm htu ht.1
    subst t
    have hs : sliceParam huv u ht=0 := by ext; simp [sliceParam]
    simp [spliceFun,hs,hstart]
  · simp only [spliceFun,htu,ite_false,ht.2,ite_true]
    exact b.path.extend_apply (sliceParam huv t ht).property
lemma spliceFun_outside (a b : Arc X) {u v t : I} (ht : t ∉ Icc u v) :
    spliceFun a b u v t = a t := by
  by_cases htu : t ≤ u
  · exact spliceFun_left a b u v t htu
  · have htv : ¬t ≤ v := fun h => ht ⟨(not_le.mp htu).le,h⟩
    simp [spliceFun,htu,htv]
lemma injective_spliceFun (a b : Arc X) {u v : I} (huv : u < v)
    (hstart : b 0 = a u) (havoid : ∀ t : I, t ∉ Icc u v → a t ∉ range b) :
    Function.Injective (spliceFun a b u v) := by
  intro s t he
  by_cases hs : s ∈ Icc u v <;> by_cases ht : t ∈ Icc u v
  · rw [spliceFun_middle a b huv hstart s hs,
      spliceFun_middle a b huv hstart t ht] at he
    have h := congrArg Subtype.val (b.injective he)
    simp only [sliceParam] at h
    have hd : (v : ℝ)-u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
    have hst := (div_left_inj' hd).mp h
    apply Subtype.ext
    linarith
  · rw [spliceFun_middle a b huv hstart s hs,spliceFun_outside a b ht] at he
    exact False.elim (havoid t ht ⟨sliceParam huv s hs,he⟩)
  · rw [spliceFun_outside a b hs,spliceFun_middle a b huv hstart t ht] at he
    exact False.elim (havoid s hs ⟨sliceParam huv t ht,he.symm⟩)
  · rw [spliceFun_outside a b hs,spliceFun_outside a b ht] at he
    exact a.injective he
public def splice (a b : Arc X) {u v : I} (huv : u < v)
    (hstart : b 0 = a u) (hend : b 1 = a v)
    (havoid : ∀ t : I, t ∉ Icc u v → a t ∉ range b) : Arc X :=
  ⟨⟨spliceFun a b u v,continuous_spliceFun a b huv hstart hend⟩,
    injective_spliceFun a b huv hstart havoid⟩
lemma splice_range_subset (a b : Arc X) {u v : I} (huv : u < v)
    (hs : b 0 = a u) (he : b 1 = a v)
    (ha : ∀ t : I, t ∉ Icc u v → a t ∉ range b) :
    range (splice a b huv hs he ha) ⊆ range a ∪ range b := by
  rintro _ ⟨t,rfl⟩
  change spliceFun a b u v t ∈ range a ∪ range b
  by_cases ht : t ∈ Icc u v
  · rw [spliceFun_middle a b huv hs t ht]
    exact Or.inr (mem_range_self _)
  · rw [spliceFun_outside a b ht]
    exact Or.inl (mem_range_self _)
@[simp] lemma splice_zero (a b : Arc X) {u v : I} (huv : u < v)
    (hs : b 0 = a u) (he : b 1 = a v)
    (ha : ∀ t : I, t ∉ Icc u v → a t ∉ range b) :
    splice a b huv hs he ha 0 = a 0 :=
  spliceFun_left a b u v 0 (unitInterval.nonneg u)
@[simp] lemma splice_one (a b : Arc X) {u v : I} (huv : u < v)
    (hs : b 0 = a u) (he : b 1 = a v)
    (ha : ∀ t : I, t ∉ Icc u v → a t ∉ range b) :
    splice a b huv hs he ha 1 = a 1 :=
  spliceFun_right a b huv he (unitInterval.le_one v)
lemma sliceParam_interior {u v t : I} (huv : u < v) (ht : t ∈ Ioo u v) :
    0 < sliceParam huv t ⟨ht.1.le,ht.2.le⟩ ∧
    sliceParam huv t ⟨ht.1.le,ht.2.le⟩ < 1 := by
  constructor
  · change 0 < ((t : ℝ)-u)/((v : ℝ)-u)
    exact div_pos (sub_pos.mpr ht.1) (sub_pos.mpr huv)
  · change ((t : ℝ)-u)/((v : ℝ)-u) < 1
    rw [div_lt_one (sub_pos.mpr (show (u : ℝ)<v from huv))]
    exact sub_lt_sub_right (show (t : ℝ)<v from ht.2) _
lemma spliceFun_same_outside_open (a b : Arc X) {u v t : I} (huv : u < v)
    (hend : b 1 = a v) (ht : t ∉ Ioo u v) :
    spliceFun a b u v t = a t := by
  rcases le_or_gt t u with h|h
  · exact spliceFun_left a b u v t h
  · exact spliceFun_right a b huv hend (le_of_not_gt (fun h' => ht ⟨h,h'⟩))
lemma splice_preimage (a b : Arc X) {u v : I} (huv : u < v)
    (hs : b 0 = a u) (he : b 1 = a v)
    (ha : ∀ t : I, t ∉ Icc u v → a t ∉ range b)
    (S : Set X) (hS : ∀ t : I, 0<t → t<1 → b t ∉ S) :
    (splice a b huv hs he ha) ⁻¹' S = (a ⁻¹' S) \ Ioo u v := by
  ext t
  change spliceFun a b u v t ∈ S ↔ a t ∈ S ∧ t ∉ Ioo u v
  by_cases ht : t ∈ Ioo u v
  · rw [spliceFun_middle a b huv hs t ⟨ht.1.le,ht.2.le⟩]
    have hi := sliceParam_interior huv ht
    simp [ht,hS _ hi.1 hi.2]
  · rw [spliceFun_same_outside_open a b huv he ht]
    simp [ht]
lemma ordConnected_sdiff_Ioo {S : Set I} (hS : OrdConnected S) {u v : I}
    (huv : u < v) (hne : ¬(u ∈ S ∧ v ∈ S)) : OrdConnected (S \ Ioo u v) := by
  constructor
  intro x hx y hy t ht
  refine ⟨hS.out hx.1 hy.1 ht,?_⟩
  intro htm
  have hxu : x ≤ u := le_of_not_gt (fun h => hx.2 ⟨h,ht.1.trans_lt htm.2⟩)
  have hvy : v ≤ y := le_of_not_gt (fun h => hy.2 ⟨htm.1.trans_le ht.2,h⟩)
  exact hne ⟨hS.out hx.1 hy.1 ⟨hxu,huv.le.trans hvy⟩,
    hS.out hx.1 hy.1 ⟨hxu.trans huv.le,hvy⟩⟩
lemma splice_ordConnected (a b : Arc X) {u v : I} (huv : u < v)
    (hs : b 0 = a u) (he : b 1 = a v)
    (ha : ∀ t : I, t ∉ Icc u v → a t ∉ range b)
    (S : Set X) (hS : ∀ t : I, 0<t → t<1 → b t ∉ S)
    (hc : OrdConnected (a ⁻¹' S)) (hne : ¬(b 0 ∈ S ∧ b 1 ∈ S)) :
    OrdConnected ((splice a b huv hs he ha) ⁻¹' S) := by
  rw [splice_preimage a b huv hs he ha S hS]
  apply ordConnected_sdiff_Ioo hc huv
  simpa only [mem_preimage,←hs,←he] using hne
lemma first_last [T2Space X] (a e : Arc X) (hne : (a ⁻¹' range e).Nonempty) :
    ∃ u v : I, u≤v ∧ a u ∈ range e ∧ a v ∈ range e ∧
      ∀ t : I, a t ∈ range e → t ∈ Icc u v := by
  have hc : IsCompact (a ⁻¹' range e) :=
    (e.compact_range.isClosed.preimage a.continuous).isCompact
  obtain ⟨u,hu⟩ := hc.exists_isLeast hne
  obtain ⟨v,hv⟩ := hc.exists_isGreatest hne
  exact ⟨u,v,hu.2 hv.1,hu.1,hv.1,fun t ht => ⟨hu.2 ht,hv.2 ht⟩⟩
lemma splice_target_preimage (a b e : Arc X) {u v : I} (huv : u < v)
    (hs : b 0 = a u) (he : b 1 = a v)
    (ha : ∀ t : I, t ∉ Icc u v → a t ∉ range b)
    (hb : range b ⊆ range e)
    (hfirstlast : ∀ t : I, a t ∈ range e → t ∈ Icc u v) :
    (splice a b huv hs he ha) ⁻¹' range e = Icc u v := by
  ext t
  change spliceFun a b u v t ∈ range e ↔ t ∈ Icc u v
  by_cases ht : t ∈ Icc u v
  · rw [spliceFun_middle a b huv hs t ht]
    exact ⟨fun _ => ht,fun _ => hb (mem_range_self _)⟩
  · rw [spliceFun_outside a b ht]
    exact ⟨fun hm => (ht (hfirstlast t hm)).elim,fun hm => (ht hm).elim⟩
lemma subarc_interior_parameter {p q t : I} (hpq : p≠q) (ht₀ : 0<t) (ht₁ : t<1) :
    0 < Icc.convexComb p q t ∧ Icc.convexComb p q t < 1 := by
  have hpq' : (p : ℝ)≠q := fun h => hpq (Subtype.ext h)
  have ht₀' : (0:ℝ)<t := ht₀
  have ht₁' : (t:ℝ)<1 := ht₁
  rcases lt_or_gt_of_ne hpq' with h|h
  · have h₀ : (p:ℝ)<(1-(t:ℝ))*p+(t:ℝ)*q := by nlinarith
    have h₁ : (1-(t:ℝ))*p+(t:ℝ)*q<(q:ℝ) := by nlinarith
    exact ⟨lt_of_le_of_lt p.property.1 h₀,lt_of_lt_of_le h₁ q.property.2⟩
  · have h₀ : (q:ℝ)<(1-(t:ℝ))*p+(t:ℝ)*q := by nlinarith
    have h₁ : (1-(t:ℝ))*p+(t:ℝ)*q<(p:ℝ) := by nlinarith
    exact ⟨lt_of_le_of_lt q.property.1 h₀,lt_of_lt_of_le h₁ p.property.2⟩
public def Compatible (e f : Arc X) : Prop :=
  (∀ s t : I, e s = f t → (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) ∧
  (range e ∩ range f).Subsingleton
lemma Compatible.symm {e f : Arc X} (h : Compatible e f) : Compatible f e := by
  constructor
  · intro s t he
    exact (h.1 t s he.symm).symm
  · simpa [inter_comm] using h.2
lemma Compatible.subarc_avoids {e f : Arc X} (h : Compatible e f)
    {p q : I} (hpq : p≠q) (t : I) (ht₀ : 0<t) (ht₁ : t<1) :
    e.subarc p q hpq t ∉ range f := by
  rintro ⟨s,hs⟩
  have hi := subarc_interior_parameter hpq ht₀ ht₁
  rcases (h.1 (Icc.convexComb p q t) s hs.symm).1 with he|he
  · exact (ne_of_gt hi.1) he
  · exact (ne_of_lt hi.2) he
lemma Compatible.subarc_not_both {e f : Arc X} (h : Compatible e f)
    {p q : I} (hpq : p≠q) : ¬(e.subarc p q hpq 0 ∈ range f ∧
      e.subarc p q hpq 1 ∈ range f) := by
  simp only [subarc_zero,subarc_one]
  rintro ⟨hp,hq⟩
  exact hpq (e.injective (h.2 ⟨mem_range_self _,hp⟩ ⟨mem_range_self _,hq⟩))
theorem repair_one [T2Space X] (a e : Arc X) :
    ∃ a' : Arc X, a' 0 = a 0 ∧ a' 1 = a 1 ∧
      OrdConnected (a' ⁻¹' range e) ∧
      range a' ⊆ range a ∪ range e ∧
      (∀ f : Arc X, Compatible e f →
        range a' ∩ range f ⊆ range a ∩ range f) ∧
      (∀ f : Arc X, Compatible e f → OrdConnected (a ⁻¹' range f) →
        OrdConnected (a' ⁻¹' range f)) ∧
      ((range a ∩ range e).Nonempty ∨ a'=a) := by
  classical
  by_cases hne : (a ⁻¹' range e).Nonempty
  · obtain ⟨u,v,huv,hu,hv,hfl⟩ := first_last a e hne
    have hmeet : (range a ∩ range e).Nonempty := ⟨a u,mem_range_self _,hu⟩
    rcases eq_or_lt_of_le huv with heq|huv
    · have hsingle : a ⁻¹' range e = {u} := by
        ext t
        constructor
        · intro ht
          apply mem_singleton_iff.mpr
          have h := hfl t ht
          exact le_antisymm (heq ▸ h.2) h.1
        · intro ht
          have htu : t=u := mem_singleton_iff.mp ht
          subst t
          exact hu
      refine ⟨a,rfl,rfl,?_,subset_union_left,fun _ _ => subset_rfl,
        fun _ _ h => h,Or.inl hmeet⟩
      rw [hsingle]
      exact ordConnected_singleton
    · obtain ⟨p,hp⟩ := hu
      obtain ⟨q,hq⟩ := hv
      have hpq : p≠q := by
        intro h
        have hav : a u = a v := hp.symm.trans ((congrArg e h).trans hq)
        exact huv.ne (a.injective hav)
      let b := e.subarc p q hpq
      have hs : b 0 = a u := (subarc_zero e p q hpq).trans hp
      have he : b 1 = a v := (subarc_one e p q hpq).trans hq
      have hb : range b ⊆ range e := subarc_range_subset e p q hpq
      have ha : ∀ t : I, t ∉ Icc u v → a t ∉ range b :=
        fun t ht hm => ht (hfl t (hb hm))
      let a' := splice a b huv hs he ha
      refine ⟨a',splice_zero a b huv hs he ha,splice_one a b huv hs he ha,?_,?_,?_,?_,
        Or.inl hmeet⟩
      · rw [splice_target_preimage a b e huv hs he ha hb hfl]
        exact ordConnected_Icc
      · exact (splice_range_subset a b huv hs he ha).trans (union_subset_union subset_rfl hb)
      · intro f hf x hx
        obtain ⟨t,ht⟩ := hx.1
        have ht' : t ∈ a' ⁻¹' range f := by
          change a' t ∈ range f
          rw [ht]
          exact hx.2
        rw [splice_preimage a b huv hs he ha (range f)
          (fun t ht₀ ht₁ => hf.subarc_avoids hpq t ht₀ ht₁)] at ht'
        have heval : a' t = a t := spliceFun_same_outside_open a b huv he ht'.2
        exact ⟨⟨t,heval.symm.trans ht⟩,hx.2⟩
      · intro f hf hc
        exact splice_ordConnected a b huv hs he ha (range f)
          (fun t ht₀ ht₁ => hf.subarc_avoids hpq t ht₀ ht₁) hc
          (hf.subarc_not_both hpq)
  · have hempty : a ⁻¹' range e = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨a,rfl,rfl,?_,subset_union_left,fun _ _ => subset_rfl,
      fun _ _ h => h,Or.inr rfl⟩
    rw [hempty]
    exact ordConnected_empty
theorem repair_finite [T2Space X] {ι : Type*} (E : ι → Arc X) (S : Finset ι)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i≠j → Compatible (E i) (E j)) (a : Arc X) :
    ∃ a' : Arc X, a' 0 = a 0 ∧ a' 1 = a 1 ∧
      (∀ i ∈ S, OrdConnected (a' ⁻¹' range (E i))) ∧
      (∀ x ∈ range a', x ∈ range a ∨ ∃ i ∈ S,
        x ∈ range (E i) ∧ (range a ∩ range (E i)).Nonempty) ∧
      (∀ f : Arc X, (∀ i ∈ S, Compatible (E i) f) →
        range a' ∩ range f ⊆ range a ∩ range f) ∧
      (∀ f : Arc X, (∀ i ∈ S, Compatible (E i) f) →
        OrdConnected (a ⁻¹' range f) → OrdConnected (a' ⁻¹' range f)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨a,rfl,rfl,by simp,fun _ hx => Or.inl hx,fun _ _ => subset_rfl,
      fun _ _ h => h⟩
  | @insert i S hi ih =>
    have hpairS : ∀ i ∈ S, ∀ j ∈ S, i≠j → Compatible (E i) (E j) :=
      fun j hj k hk hjk => hpair j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk) hjk
    obtain ⟨a₁,h₀,h₁,hconn,hsupp,hold,hretain⟩ := ih hpairS
    have hcomp : ∀ j ∈ S, Compatible (E j) (E i) := by
      intro j hj
      exact hpair j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
        (fun h => hi (h ▸ hj))
    have hcross := hold (E i) hcomp
    obtain ⟨a₂,h₂₀,h₂₁,h₂conn,h₂supp,h₂old,h₂retain,h₂change⟩ := repair_one a₁ (E i)
    refine ⟨a₂,h₂₀.trans h₀,h₂₁.trans h₁,?_,?_,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact h₂conn
      · exact h₂retain (E j) (hcomp j hj).symm (hconn j hj)
    · intro x hx
      by_cases hx₁ : x ∈ range a₁
      · rcases hsupp x hx₁ with hx₀|⟨j,hj,hxj,hjmeet⟩
        · exact Or.inl hx₀
        · exact Or.inr ⟨j,Finset.mem_insert_of_mem hj,hxj,hjmeet⟩
      · have hxi : x ∈ range (E i) := (h₂supp hx).resolve_left hx₁
        have hmeet : (range a ∩ range (E i)).Nonempty := by
          rcases h₂change with ⟨y,hy⟩|heq
          · exact ⟨y,hcross hy⟩
          · exact False.elim (hx₁ (heq ▸ hx))
        exact Or.inr ⟨i,Finset.mem_insert_self _ _,hxi,hmeet⟩
    · intro f hf
      exact (h₂old f (hf i (Finset.mem_insert_self _ _))).trans
        (hold f (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    · intro f hf hc
      exact h₂retain f (hf i (Finset.mem_insert_self _ _))
        (hretain f (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hc)
lemma intersection_preconnected (a e : Arc X) (hc : OrdConnected (a ⁻¹' range e)) :
    IsPreconnected (range a ∩ range e) := by
  have h := hc.isPreconnected.image a a.continuous.continuousOn
  rwa [image_preimage_eq_inter_range,inter_comm] at h
section Metric
variable {Y : Type*} [MetricSpace Y]
theorem repair_finite_bounded {ι : Type*} (E : ι → Arc Y) (S : Finset ι)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i≠j → Compatible (E i) (E j))
    (a : Arc Y) {B : ℝ} (hB : 0≤B) (hb : ∀ i ∈ S, Metric.diam (range (E i)) ≤ B) :
    ∃ a' : Arc Y, a' 0 = a 0 ∧ a' 1 = a 1 ∧
      (∀ i ∈ S, OrdConnected (a' ⁻¹' range (E i))) ∧
      (∀ x ∈ range a', ∃ y ∈ range a, dist x y ≤ B) ∧
      Metric.diam (range a') ≤ Metric.diam (range a)+2*B := by
  obtain ⟨a',h₀,h₁,hconn,hsupp,_⟩ := repair_finite E S hpair a
  have hnear : ∀ x ∈ range a', ∃ y ∈ range a, dist x y ≤ B := by
    intro x hx
    rcases hsupp x hx with hxa|⟨i,hi,hxe,y,hya,hye⟩
    · exact ⟨x,hxa,by simpa using hB⟩
    · exact ⟨y,hya,(Metric.dist_le_diam_of_mem (E i).compact_range.isBounded hxe hye).trans
        (hb i hi)⟩
  refine ⟨a',h₀,h₁,hconn,hnear,?_⟩
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨x₀,hx₀,hxx₀⟩ := hnear x hx
  obtain ⟨y₀,hy₀,hyy₀⟩ := hnear y hy
  have hxy₀ := Metric.dist_le_diam_of_mem a.compact_range.isBounded hx₀ hy₀
  have htri := dist_triangle4 x x₀ y₀ y
  rw [dist_comm y₀ y] at htri
  linarith
lemma separated_of_near (a b a' b' : Arc Y) {B L : ℝ}
    (ha : ∀ x ∈ range a', ∃ y ∈ range a, dist x y ≤ B)
    (hb : ∀ x ∈ range b', ∃ y ∈ range b, dist x y ≤ B)
    (hsep : ∀ x ∈ range a, ∀ y ∈ range b, L+2*B < dist x y) :
    ∀ x ∈ range a', ∀ y ∈ range b', L < dist x y := by
  intro x hx y hy
  obtain ⟨x₀,hx₀,hxx₀⟩ := ha x hx
  obtain ⟨y₀,hy₀,hyy₀⟩ := hb y hy
  have hfar := hsep x₀ hx₀ y₀ hy₀
  have htri := dist_triangle4 x₀ x y y₀
  rw [dist_comm x₀ x] at htri
  linarith
lemma meets_at_most_one (a b e : Arc Y) {B : ℝ}
    (hsep : ∀ x ∈ range a, ∀ y ∈ range b, B < dist x y)
    (he : Metric.diam (range e) ≤ B) :
    ¬ ((range a ∩ range e).Nonempty ∧ (range b ∩ range e).Nonempty) := by
  rintro ⟨⟨x,hxa,hxe⟩,⟨y,hyb,hye⟩⟩
  exact (hsep x hxa y hyb).not_ge
    ((Metric.dist_le_diam_of_mem e.compact_range.isBounded hxe hye).trans he)
end Metric
section Convex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]
public def mappedSegment (e : E → X) (he : Continuous e) (hinj : Function.Injective e)
    (x y : E) (hxy : x≠y) : Arc X where
  map := ⟨fun t => e (Path.segment x y t),he.comp (Path.segment x y).continuous⟩
  injective := hinj.comp (Path.segment_injective_of_ne hxy)
@[simp] lemma mappedSegment_zero (e : E → X) (he : Continuous e)
    (hinj : Function.Injective e) (x y : E) (hxy : x≠y) :
    mappedSegment e he hinj x y hxy 0 = e x := by simp [mappedSegment]
@[simp] lemma mappedSegment_one (e : E → X) (he : Continuous e)
    (hinj : Function.Injective e) (x y : E) (hxy : x≠y) :
    mappedSegment e he hinj x y hxy 1 = e y := by simp [mappedSegment]
lemma mappedSegment_range (e : E → X) (he : Continuous e)
    (hinj : Function.Injective e) (x y : E) (hxy : x≠y)
    {C : Set E} (hC : Convex ℝ C) (hx : x∈C) (hy : y∈C) :
    range (mappedSegment e he hinj x y hxy) ⊆ e '' C := by
  rintro _ ⟨t,rfl⟩
  refine ⟨Path.segment x y t,?_,rfl⟩
  rw [Path.segment_apply]
  exact hC.segment_subset hx hy (lineMap_mem_segment ℝ x y t.property)
end Convex
end Arc
end CannonEmbeddedArc
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Consecutive ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
namespace CannonEmbeddedArc
open Set unitInterval
namespace Arc
variable {X : Type*} [TopologicalSpace X]
lemma interval_of_ordConnected [T2Space X] (a e : Arc X)
    (hc : OrdConnected (a ⁻¹' range e)) :
    (a ⁻¹' range e)=∅ ∨ ∃ u v : I, u≤v ∧ a ⁻¹' range e=Icc u v := by
  by_cases hne : (a ⁻¹' range e).Nonempty
  · obtain ⟨u,v,huv,hu,hv,hfl⟩ := first_last a e hne
    exact Or.inr ⟨u,v,huv,Subset.antisymm hfl (hc.out hu hv)⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
lemma intersection_ordConnected_symm [T2Space X] (a e : Arc X)
    (hc : OrdConnected (a ⁻¹' range e)) : OrdConnected (e ⁻¹' range a) := by
  apply IsPreconnected.ordConnected
  apply (e.continuous.isClosedEmbedding e.injective).isEmbedding.isInducing.isPreconnected_image.mp
  rw [image_preimage_eq_inter_range]
  exact intersection_preconnected a e hc
theorem finite_breakpoints [T2Space X] {ι : Type*} (E : ι → Arc X)
    (S : Finset ι) (a : Arc X) (hc : ∀ i ∈ S, OrdConnected (a ⁻¹' range (E i))) :
    ∃ P : Finset I, 0∈P ∧ 1∈P ∧ P.card ≤ 2*S.card+2 ∧
      ∀ i ∈ S, (a ⁻¹' range (E i))=∅ ∨
        ∃ u∈P, ∃ v∈P, u≤v ∧ a ⁻¹' range (E i)=Icc u v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{0,1},by simp,by simp,by simp,?_⟩
    simp
  | @insert i S hi ih =>
    obtain ⟨P,hP₀,hP₁,hcard,hP⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    rcases interval_of_ordConnected a (E i) (hc i (Finset.mem_insert_self _ _)) with he|⟨u,v,huv,he⟩
    · refine ⟨P,hP₀,hP₁,hcard.trans ?_,?_⟩
      · simp only [Finset.card_insert_of_notMem hi]
        omega
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Or.inl he
        · exact hP j hj
    · let Q := insert u (insert v P)
      have hPQ : P ⊆ Q := Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _)
      refine ⟨Q,hPQ hP₀,hPQ hP₁,?_,?_⟩
      · have hv := Finset.card_insert_le v P
        have hu := Finset.card_insert_le u (insert v P)
        simp only [Finset.card_insert_of_notMem hi]
        change (insert u (insert v P)).card ≤ _
        omega
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Or.inr ⟨u,Finset.mem_insert_self _ _,v,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),huv,he⟩
        · rcases hP j hj with he|⟨p,hp,q,hq,hpq,he⟩
          · exact Or.inl he
          · exact Or.inr ⟨p,hPQ hp,q,hPQ hq,hpq,he⟩
public def Consecutive (P : Finset I) (p q : I) : Prop :=
  p∈P ∧ q∈P ∧ p<q ∧ ∀ t∈P, p<t → t<q → False
lemma consecutive_cover (P : Finset I) (h₀ : 0∈P) (h₁ : 1∈P) (t : I) :
    ∃ p q : I, Consecutive P p q ∧ t ∈ Icc p q := by
  classical
  by_cases ht : t<1
  · let L := P.filter (· ≤ t)
    let R := P.filter (t < ·)
    have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h₀,unitInterval.nonneg t⟩⟩
    have hR : R.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h₁,ht⟩⟩
    let p := L.max' hL
    let q := R.min' hR
    have hp := Finset.mem_filter.mp (Finset.max'_mem L hL)
    have hq := Finset.mem_filter.mp (Finset.min'_mem R hR)
    refine ⟨p,q,⟨hp.1,hq.1,hp.2.trans_lt hq.2,?_⟩,hp.2,hq.2.le⟩
    intro z hz hpz hzq
    rcases le_or_gt z t with hzt|htz
    · exact hpz.not_ge (Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz,hzt⟩))
    · exact hzq.not_ge (Finset.min'_le R z (Finset.mem_filter.mpr ⟨hz,htz⟩))
  · have ht₁ : t=1 := le_antisymm (unitInterval.le_one t) (le_of_not_gt ht)
    subst t
    let L := P.filter (· < 1)
    have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h₀,zero_lt_one⟩⟩
    let p := L.max' hL
    have hp := Finset.mem_filter.mp (Finset.max'_mem L hL)
    refine ⟨p,1,⟨hp.1,h₁,hp.2,?_⟩,hp.2.le,le_rfl⟩
    intro z hz hpz hz₁
    exact hpz.not_ge (Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz,hz₁⟩))
lemma convexComb_sliceParam {u v : I} (huv : u<v) (t : I) (ht : t∈Icc u v) :
    Icc.convexComb u v (sliceParam huv t ht)=t := by
  exact (Icc.eq_convexComb ht.1 ht.2).symm
lemma subarc_range_eq (a : Arc X) {p q : I} (hpq : p<q) :
    range (a.subarc p q hpq.ne) = a '' Icc p q := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨Icc.convexComb p q t,⟨Icc.le_convexComb hpq.le t,Icc.convexComb_le hpq.le t⟩,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨sliceParam hpq t ht,?_⟩
    change a (Icc.convexComb p q (sliceParam hpq t ht))=a t
    rw [convexComb_sliceParam]
lemma Consecutive.ordered {P : Finset I} {p q r s : I}
    (hpq : Consecutive P p q) (hrs : Consecutive P r s)
    (hne : (p,q) ≠ (r,s)) : q≤r ∨ s≤p := by
  rcases lt_trichotomy p r with hpr|hpr|hrp
  · exact Or.inl (le_of_not_gt (fun hrq => hpq.2.2.2 r hrs.1 hpr hrq))
  · subst r
    rcases lt_trichotomy q s with hqs|hqs|hsq
    · exact False.elim (hrs.2.2.2 q hpq.2.1 hpq.2.2.1 hqs)
    · exact False.elim (hne (by simp [hqs]))
    · exact False.elim (hpq.2.2.2 s hrs.2.1 hrs.2.2.1 hsq)
  · exact Or.inr (le_of_not_gt (fun hps => hrs.2.2.2 p hpq.1 hrp hps))
lemma ordered_subarcs_meeting (a : Arc X) {p q r s : I} (hpq : p<q) (hrs : r<s)
    (hqr : q≤r) (t w : I)
    (he : a.subarc p q hpq.ne t=a.subarc r s hrs.ne w) : t=1 ∧ w=0 := by
  have hc : Icc.convexComb p q t=Icc.convexComb r s w := a.injective he
  have htq : Icc.convexComb p q t=q := le_antisymm (Icc.convexComb_le hpq.le t)
    (hqr.trans ((Icc.le_convexComb hrs.le w).trans_eq hc.symm))
  have hwr : Icc.convexComb r s w=r := le_antisymm
    (hc.symm.trans_le ((Icc.convexComb_le hpq.le t).trans hqr)) (Icc.le_convexComb hrs.le w)
  constructor
  · apply (a.subarc p q hpq.ne).injective
    change a (Icc.convexComb p q t)=a (Icc.convexComb p q 1)
    rw [htq,Icc.convexComb_one]
  · apply (a.subarc r s hrs.ne).injective
    change a (Icc.convexComb r s w)=a (Icc.convexComb r s 0)
    rw [hwr,Icc.convexComb_zero]
lemma ordered_subarcs_compatible (a : Arc X) {p q r s : I}
    (hpq : p<q) (hrs : r<s) (hqr : q≤r) :
    Compatible (a.subarc p q hpq.ne) (a.subarc r s hrs.ne) := by
  constructor
  · intro t w he
    obtain ⟨ht,hw⟩ := ordered_subarcs_meeting a hpq hrs hqr t w he
    exact ⟨Or.inr ht,Or.inl hw⟩
  · intro x hx y hy
    obtain ⟨t,ht⟩ := hx.1
    obtain ⟨w,hw⟩ := hx.2
    obtain ⟨u,hu⟩ := hy.1
    obtain ⟨v,hv⟩ := hy.2
    have ht₁ := (ordered_subarcs_meeting a hpq hrs hqr t w (ht.trans hw.symm)).1
    have hu₁ := (ordered_subarcs_meeting a hpq hrs hqr u v (hu.trans hv.symm)).1
    exact ht.symm.trans ((congrArg (a.subarc p q hpq.ne) (ht₁.trans hu₁.symm)).trans hu)
public def segments (P : Finset I) : Finset (I×I) := by
  classical
  exact (P.product P).filter (fun z => Consecutive P z.1 z.2)
lemma mem_segments (P : Finset I) (p q : I) :
    (p,q)∈segments P ↔ Consecutive P p q := by
  classical
  unfold segments
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨Finset.mem_product.mpr ⟨h.1,h.2.1⟩,h⟩⟩
lemma segments_card (P : Finset I) : (segments P).card ≤ P.card^2 := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_product,pow_two])
lemma segment_consecutive (P : Finset I) (z : segments P) :
    Consecutive P z.val.1 z.val.2 := (mem_segments P _ _).mp z.property
public def subdivArc (a : Arc X) (P : Finset I) (z : segments P) : Arc X :=
  a.subarc z.val.1 z.val.2 (segment_consecutive P z).2.2.1.ne
@[simp] lemma subdivArc_zero (a : Arc X) (P : Finset I) (z : segments P) :
    subdivArc a P z 0=a z.val.1 := subarc_zero _ _ _ _
@[simp] lemma subdivArc_one (a : Arc X) (P : Finset I) (z : segments P) :
    subdivArc a P z 1=a z.val.2 := subarc_one _ _ _ _
lemma subdivArc_range_eq (a : Arc X) (P : Finset I) (z : segments P) :
    range (subdivArc a P z)=a '' Icc z.val.1 z.val.2 :=
  subarc_range_eq a (segment_consecutive P z).2.2.1
lemma subdivision_cover (a : Arc X) (P : Finset I) (h₀ : 0∈P) (h₁ : 1∈P) :
    range a=⋃ z : segments P, range (subdivArc a P z) := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    obtain ⟨p,q,hpq,ht⟩ := consecutive_cover P h₀ h₁ t
    let z : segments P := ⟨(p,q),(mem_segments P p q).mpr hpq⟩
    apply mem_iUnion.mpr
    refine ⟨z,?_⟩
    rw [subdivArc_range_eq]
    exact ⟨t,ht,rfl⟩
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact subarc_range_subset a _ _ _ hz
lemma subdivision_compatible (a : Arc X) (P : Finset I) :
    ∀ z w : segments P, z≠w → Compatible (subdivArc a P z) (subdivArc a P w) := by
  intro z w hzw
  have hz := segment_consecutive P z
  have hw := segment_consecutive P w
  have hne : z.val ≠ w.val := fun h => hzw (Subtype.ext h)
  rcases hz.ordered hw hne with h|h
  · exact ordered_subarcs_compatible a hz.2.2.1 hw.2.2.1 h
  · exact (ordered_subarcs_compatible a hw.2.2.1 hz.2.2.1 h).symm
lemma convexComb_injective {p q : I} (hpq : p<q) : Function.Injective (Icc.convexComb p q) := by
  intro s t h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  simp only [Icc.coe_convexComb] at hh
  have : ((s : ℝ)-t)*((q : ℝ)-p)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (ne_of_gt (sub_pos.mpr hpq)))
lemma Consecutive.marked_parameter {P : Finset I} {p q : I}
    (hpq : Consecutive P p q) (t : I) (ht : Icc.convexComb p q t∈P) : t=0 ∨ t=1 := by
  have hlo := Icc.le_convexComb hpq.2.2.1.le t
  have hhi := Icc.convexComb_le hpq.2.2.1.le t
  by_cases hl : Icc.convexComb p q t=p
  · exact Or.inl (convexComb_injective hpq.2.2.1 (hl.trans (Icc.convexComb_zero p q).symm))
  · have hr : Icc.convexComb p q t=q := by
      by_contra hr
      exact hpq.2.2.2 _ ht (lt_of_le_of_ne hlo (Ne.symm hl)) (lt_of_le_of_ne hhi hr)
    exact Or.inr (convexComb_injective hpq.2.2.1 (hr.trans (Icc.convexComb_one p q).symm))
lemma subarc_parameter_endpoint {p q t : I} (hpq : p<q)
    (ht : Icc.convexComb p q t=0 ∨ Icc.convexComb p q t=1) : t=0 ∨ t=1 := by
  have hlo := Icc.le_convexComb hpq.le t
  have hhi := Icc.convexComb_le hpq.le t
  rcases ht with ht|ht
  · have hp : p=0 := le_antisymm (ht ▸ hlo) (unitInterval.nonneg p)
    exact Or.inl (convexComb_injective hpq (ht.trans (hp.symm.trans (Icc.convexComb_zero p q).symm)))
  · have hq : q=1 := le_antisymm (unitInterval.le_one q) (ht ▸ hhi)
    exact Or.inr (convexComb_injective hpq (ht.trans (hq.symm.trans (Icc.convexComb_one p q).symm)))
lemma Compatible.subarcs {a b : Arc X} (hab : Compatible a b)
    {p q r s : I} (hpq : p<q) (hrs : r<s) :
    Compatible (a.subarc p q hpq.ne) (b.subarc r s hrs.ne) := by
  constructor
  · intro t w he
    obtain ⟨ht,hw⟩ := hab.1 (Icc.convexComb p q t) (Icc.convexComb r s w) he
    exact ⟨subarc_parameter_endpoint hpq ht,subarc_parameter_endpoint hrs hw⟩
  · exact hab.2.anti (inter_subset_inter (subarc_range_subset a p q hpq.ne)
      (subarc_range_subset b r s hrs.ne))
lemma Consecutive.interval_dichotomy {P : Finset I} {p q u v : I}
    (hpq : Consecutive P p q) (hu : u∈P) (hv : v∈P) :
    Icc p q ⊆ Icc u v ∨ ∀ t∈Icc p q ∩ Icc u v, t=p ∨ t=q := by
  by_cases hs : Icc p q ⊆ Icc u v
  · exact Or.inl hs
  · refine Or.inr (fun t ht => ?_)
    by_cases htp : t=p
    · exact Or.inl htp
    by_cases htq : t=q
    · exact Or.inr htq
    have hpt : p<t := lt_of_le_of_ne ht.1.1 (Ne.symm htp)
    have htq : t<q := lt_of_le_of_ne ht.1.2 htq
    have hup : u≤p := le_of_not_gt (fun hpu => hpq.2.2.2 u hu hpu (ht.2.1.trans_lt htq))
    have hqv : q≤v := le_of_not_gt (fun hvq => hpq.2.2.2 v hv (hpt.trans_le ht.2.2) hvq)
    exact False.elim (hs (Icc_subset_Icc hup hqv))
lemma free_segment_intersection {a e : Arc X} {P : Finset I} {p q : I}
    (hpq : Consecutive P p q)
    (he : (a ⁻¹' range e)=∅ ∨ ∃ u∈P, ∃ v∈P, u≤v ∧ a ⁻¹' range e=Icc u v)
    (hfree : ¬ range (a.subarc p q hpq.2.2.1.ne) ⊆ range e) :
    (∀ t : I, a.subarc p q hpq.2.2.1.ne t∈range e → t=0 ∨ t=1) ∧
    (range (a.subarc p q hpq.2.2.1.ne) ∩ range e).Subsingleton := by
  rcases he with he|⟨u,hu,v,hv,huv,he⟩
  · have hn (t : I) (ht : a.subarc p q hpq.2.2.1.ne t∈range e) : False := by
      have : Icc.convexComb p q t∈a ⁻¹' range e := ht
      rw [he] at this
      exact this
    exact ⟨fun t ht => (hn t ht).elim,fun x ⟨⟨t,ht⟩,hx⟩ y _ => (hn t (ht ▸ hx)).elim⟩
  · have hns : ¬ Icc p q ⊆ Icc u v := by
      intro hs
      apply hfree
      rw [subarc_range_eq a hpq.2.2.1]
      rintro x ⟨t,ht,rfl⟩
      change t∈a ⁻¹' range e
      rw [he]
      exact hs ht
    have hends := (hpq.interval_dichotomy hu hv).resolve_left hns
    have hend (t : I) (ht : a.subarc p q hpq.2.2.1.ne t∈range e) : t=0 ∨ t=1 := by
      have ht' : Icc.convexComb p q t∈Icc u v := he ▸ ht
      rcases hends _ ⟨⟨Icc.le_convexComb hpq.2.2.1.le t,Icc.convexComb_le hpq.2.2.1.le t⟩,ht'⟩ with hl|hr
      · exact Or.inl (convexComb_injective hpq.2.2.1 (hl.trans (Icc.convexComb_zero p q).symm))
      · exact Or.inr (convexComb_injective hpq.2.2.1 (hr.trans (Icc.convexComb_one p q).symm))
    refine ⟨hend,?_⟩
    have hnotboth : ¬ (a p∈range e ∧ a q∈range e) := by
      rintro ⟨hp,hq⟩
      apply hns
      have hp' : p∈Icc u v := he ▸ hp
      have hq' : q∈Icc u v := he ▸ hq
      exact Icc_subset_Icc hp'.1 hq'.2
    rintro x ⟨⟨t,rfl⟩,ht⟩ y ⟨⟨w,rfl⟩,hw⟩
    rcases hend t ht with rfl|rfl <;> rcases hend w hw with rfl|rfl
    · rfl
    · exact (hnotboth (by simpa using And.intro ht hw)).elim
    · exact (hnotboth (by simpa using And.intro hw ht)).elim
    · rfl
theorem old_breakpoints (a e : Arc X) (P : Finset I) :
    ∃ Q : Finset I, 0∈Q ∧ 1∈Q ∧ Q.card ≤ P.card+2 ∧
      ∀ t : I, e t∈a '' (P : Set I) → t∈Q := by
  classical
  let T : Set I := e ⁻¹' (a '' (P : Set I))
  have hTf : T.Finite := ((Finset.finite_toSet P).image a).preimage e.injective.injOn
  let Q := insert 0 (insert 1 hTf.toFinset)
  have hcard : hTf.toFinset.card ≤ P.card := by
    calc
      _ = T.ncard := (Set.ncard_eq_toFinset_card T hTf).symm
      _ ≤ (a '' (P : Set I)).ncard := Set.ncard_le_ncard_of_injOn e (fun _ ht => ht) e.injective.injOn ((Finset.finite_toSet P).image a)
      _ ≤ (P : Set I).ncard := Set.ncard_image_le
      _ = P.card := Set.ncard_coe_finset P
  refine ⟨Q,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),?_,?_⟩
  · have h₁ := Finset.card_insert_le 1 hTf.toFinset
    have h₀ := Finset.card_insert_le 0 (insert 1 hTf.toFinset)
    dsimp [Q]
    omega
  · intro t ht
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hTf.mem_toFinset.mpr ht))
lemma free_segment_compatible_old_subdivision {a e : Arc X} {P Q : Finset I}
    {p q r s : I} (hpq : Consecutive P p q) (hrs : Consecutive Q r s)
    (he : (a ⁻¹' range e)=∅ ∨ ∃ u∈P, ∃ v∈P, u≤v ∧ a ⁻¹' range e=Icc u v)
    (hfree : ¬ range (a.subarc p q hpq.2.2.1.ne) ⊆ range e)
    (hmark : ∀ t : I, e t∈a '' (P : Set I) → t∈Q) :
    Compatible (a.subarc p q hpq.2.2.1.ne) (e.subarc r s hrs.2.2.1.ne) := by
  obtain ⟨hend,hsub⟩ := free_segment_intersection hpq he hfree
  constructor
  · intro t w heq
    have ht := hend t ⟨Icc.convexComb r s w,heq.symm⟩
    refine ⟨ht,hrs.marked_parameter w (hmark _ ?_)⟩
    rcases ht with rfl|rfl
    · exact ⟨p,hpq.1,(subarc_zero a _ _ _).symm.trans heq⟩
    · exact ⟨q,hpq.2.1,(subarc_one a _ _ _).symm.trans heq⟩
  · exact hsub.anti (inter_subset_inter_right _ (subarc_range_subset e r s _))
end Arc
end CannonEmbeddedArc
noncomputable section
namespace CannonEmbeddedArc
open Set unitInterval
namespace Arc
variable {X : Type*} [TopologicalSpace X]
lemma subdivArc_range_subset (a : Arc X) (P : Finset I) (z : segments P) :
    range (subdivArc a P z) ⊆ range a :=
  subarc_range_subset a _ _ (segment_consecutive P z).2.2.1.ne
lemma Compatible.of_disjoint {a b : Arc X} (h : Disjoint (range a) (range b)) :
    Compatible a b := by
  constructor
  · intro t w heq
    exact (Set.disjoint_left.mp h (mem_range_self t) ⟨w,heq.symm⟩).elim
  · intro x hx y _
    exact (Set.disjoint_left.mp h hx.1 hx.2).elim
public def Vertex {ι : Type*} (E : ι → Arc X) (x : X) : Prop :=
  ∃ i, E i 0=x ∨ E i 1=x
lemma subdivision_mark_vertex (a : Arc X) (P : Finset I) (h₀ : 0∈P) (h₁ : 1∈P)
    {t : I} (ht : t∈P) : Vertex (subdivArc a P) (a t) := by
  obtain ⟨p,q,hpq,hpt,htq⟩ := consecutive_cover P h₀ h₁ t
  let z : segments P := ⟨(p,q),(mem_segments P p q).mpr hpq⟩
  refine ⟨z,?_⟩
  by_cases htp : t=p
  · exact Or.inl (by simp [z,htp])
  · have htq : t=q := by
      by_contra h
      exact hpq.2.2.2 t ht (lt_of_le_of_ne hpt (Ne.symm htp)) (lt_of_le_of_ne htq h)
    exact Or.inr (by simp [z,htq])
variable {ι κ : Type*} (E : ι → Arc X) (A : κ → Arc X)
    (P : κ → Finset I) (Q : ι → Finset I)
public def FreeSegment (i : κ) (z : segments (P i)) : Prop :=
  ∀ e, ¬range (subdivArc (A i) (P i) z) ⊆ range (E e)
public def RefinementIndex := (Σ e : ι, segments (Q e)) ⊕
  (Σ i : κ, {z : segments (P i) // FreeSegment E A P i z})
public instance [Fintype ι] [Fintype κ] : Fintype (RefinementIndex E A P Q) := by
  classical
  unfold RefinementIndex
  infer_instance
public def refinementArc : RefinementIndex E A P Q → Arc X
  | Sum.inl ⟨e,z⟩ => subdivArc (E e) (Q e) z
  | Sum.inr ⟨i,z⟩ => subdivArc (A i) (P i) z.val
variable (hE : Pairwise (fun e f => Compatible (E e) (E f)))
    (hA : Pairwise (fun i j => Disjoint (range (A i)) (range (A j))))
    (hinterval : ∀ i e, (A i ⁻¹' range (E e))=∅ ∨
      ∃ u∈P i, ∃ v∈P i, u≤v ∧ A i ⁻¹' range (E e)=Icc u v)
    (hmark : ∀ i e t, E e t∈A i '' (P i : Set I) → t∈Q e)
include hE hA hinterval hmark in
lemma refinement_compatible : Pairwise (fun z w : RefinementIndex E A P Q =>
    Compatible (refinementArc E A P Q z) (refinementArc E A P Q w)) := by
  intro z w hzw
  rcases z with ⟨e,z⟩|⟨i,z⟩ <;> rcases w with ⟨f,w⟩|⟨j,w⟩
  · by_cases hef : e=f
    · subst f
      have hne : z≠w := fun h => hzw (by cases h; rfl)
      exact subdivision_compatible (E e) (Q e) z w hne
    · exact (hE hef).subarcs (segment_consecutive (Q e) z).2.2.1
        (segment_consecutive (Q f) w).2.2.1
  · exact (free_segment_compatible_old_subdivision
      (segment_consecutive (P j) w.val) (segment_consecutive (Q e) z)
      (hinterval j e) (w.property e) (hmark j e)).symm
  · exact free_segment_compatible_old_subdivision
      (segment_consecutive (P i) z.val) (segment_consecutive (Q f) w)
      (hinterval i f) (z.property f) (hmark i f)
  · by_cases hij : i=j
    · subst j
      have hne : z.val≠w.val := fun h => hzw (by have heq : z=w := Subtype.ext h; cases heq; rfl)
      exact subdivision_compatible (A i) (P i) z.val w.val hne
    · apply Compatible.of_disjoint
      exact (hA hij).mono (subdivArc_range_subset (A i) (P i) z.val) (subdivArc_range_subset (A j) (P j) w.val)
variable (hP₀ : ∀ i, 0∈P i) (hP₁ : ∀ i, 1∈P i)
    (hQ₀ : ∀ e, 0∈Q e) (hQ₁ : ∀ e, 1∈Q e)
include hQ₀ hQ₁ in
lemma refinement_old_subset (e : ι) : range (E e) ⊆ ⋃ z, range (refinementArc E A P Q z) := by
  rw [subdivision_cover (E e) (Q e) (hQ₀ e) (hQ₁ e)]
  intro x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp hx
  exact mem_iUnion_of_mem (Sum.inl ⟨e,z⟩) hz
include hP₀ hP₁ hQ₀ hQ₁ in
lemma refinement_cover : (⋃ e, range (E e)) ∪ (⋃ i, range (A i)) =
    ⋃ z, range (refinementArc E A P Q z) := by
  classical
  apply Subset.antisymm
  · intro x hx
    rcases hx with hx|hx
    · obtain ⟨e,he⟩ := mem_iUnion.mp hx
      exact refinement_old_subset E A P Q hQ₀ hQ₁ e he
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [subdivision_cover (A i) (P i) (hP₀ i) (hP₁ i)] at hi
      obtain ⟨z,hz⟩ := mem_iUnion.mp hi
      by_cases hf : FreeSegment E A P i z
      · exact mem_iUnion_of_mem (Sum.inr ⟨i,⟨z,hf⟩⟩) hz
      · obtain ⟨e,he⟩ : ∃ e, range (subdivArc (A i) (P i) z) ⊆ range (E e) := by
          simpa only [FreeSegment,not_forall,not_not] using hf
        exact refinement_old_subset E A P Q hQ₀ hQ₁ e (he hz)
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    rcases z with ⟨e,z⟩|⟨i,z⟩
    · exact Or.inl (mem_iUnion_of_mem e (subdivArc_range_subset (E e) (Q e) z hz))
    · exact Or.inr (mem_iUnion_of_mem i (subdivArc_range_subset (A i) (P i) z.val hz))
include hQ₀ hQ₁ in
lemma refinement_old_mark_vertex (e : ι) {t : I} (ht : t∈Q e) :
    Vertex (refinementArc E A P Q) (E e t) := by
  obtain ⟨z,hz⟩ := subdivision_mark_vertex (E e) (Q e) (hQ₀ e) (hQ₁ e) ht
  exact ⟨Sum.inl ⟨e,z⟩,hz⟩
include hmark hP₀ hP₁ hQ₀ hQ₁ in
lemma refinement_new_mark_vertex (i : κ) {t : I} (ht : t∈P i) :
    Vertex (refinementArc E A P Q) (A i t) := by
  classical
  by_cases h : ∃ e, A i t∈range (E e)
  · obtain ⟨e,w,hw⟩ := h
    rw [← hw]
    apply refinement_old_mark_vertex E A P Q hQ₀ hQ₁ e
    exact hmark i e w ⟨t,ht,hw.symm⟩
  · obtain ⟨z,hz⟩ := subdivision_mark_vertex (A i) (P i) (hP₀ i) (hP₁ i) ht
    have hf : FreeSegment E A P i z := by
      intro e he
      apply h
      refine ⟨e,he ?_⟩
      rcases hz with hz|hz
      · exact ⟨0,hz⟩
      · exact ⟨1,hz⟩
    exact ⟨Sum.inr ⟨i,⟨z,hf⟩⟩,hz⟩
lemma refinement_card [Fintype ι] [Fintype κ] : Fintype.card (RefinementIndex E A P Q) ≤
    (∑ e, (Q e).card^2)+(∑ i, (P i).card^2) := by
  classical
  unfold RefinementIndex
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum (fun e _ => by
      simpa only [Fintype.card_coe] using segments_card (Q e))
  · apply Finset.sum_le_sum
    intro i _
    exact (Fintype.card_subtype_le _).trans (by
      simpa only [Fintype.card_coe] using segments_card (P i))
end Arc
end CannonEmbeddedArc
namespace CannonEmbeddedArc
open Set unitInterval
open scoped BigOperators
namespace Arc
variable {X : Type*} [TopologicalSpace X]
lemma range_subset_of_interior {S : Set X} (hS : IsClosed S) (a : Arc X)
    (h : ∀ t : I, t≠0 → t≠1 → a t∈S) : range a ⊆ S := by
  have hc : closure (Ioo (0 : I) 1) ⊆ a ⁻¹' S :=
    (hS.preimage a.continuous).closure_subset_iff.mpr
      (fun t ht => h t (ne_of_gt ht.1) (ne_of_lt ht.2))
  rintro _ ⟨t,rfl⟩
  apply hc
  rw [closure_Ioo (show (0 : I)≠1 from zero_ne_one)]
  exact ⟨unitInterval.nonneg t,unitInterval.le_one t⟩
lemma free_segment_original [T2Space X] {ι : Type*} (E : ι → Arc X)
    (a b : Arc X) (P : Finset I) (z : segments P)
    (hinterval : ∀ e, (b ⁻¹' range (E e))=∅ ∨
      ∃ u∈P, ∃ v∈P, u≤v ∧ b ⁻¹' range (E e)=Icc u v)
    (hfree : ∀ e, ¬range (subdivArc b P z) ⊆ range (E e))
    (hsupp : ∀ x∈range b, x∈range a ∨ ∃ e, x∈range (E e)) :
    range (subdivArc b P z) ⊆ range a := by
  apply range_subset_of_interior a.compact_range.isClosed
  intro t ht₀ ht₁
  rcases hsupp _ (subdivArc_range_subset b P z (mem_range_self t)) with h|⟨e,he⟩
  · exact h
  · obtain h|h := (free_segment_intersection (segment_consecutive P z)
      (hinterval e) (hfree e)).1 t he
    · exact (ht₀ h).elim
    · exact (ht₁ h).elim
public noncomputable def intersectionCount {ι : Type*} [Fintype ι] (E : ι → Arc X) (S : Set X) : ℕ := by
  classical
  exact ∑ i, if (range (E i) ∩ S).Nonempty then 1 else 0
lemma intersectionCount_eq_card {ι : Type*} [Fintype ι] (E : ι → Arc X) (S : Set X) :
    intersectionCount E S = by classical exact (Finset.univ.filter
      (fun i => (range (E i) ∩ S).Nonempty)).card := by
  classical
  simp only [intersectionCount,Finset.sum_boole,Nat.cast_id]
lemma sum_indicator_le_card {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∑ i, if p i then 1 else 0) ≤ Fintype.card ι := by
  calc
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum (fun i _ => by split <;> omega)
    _ = _ := by simp
lemma refinement_local_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → Arc X) (A B : κ → Arc X) (P : κ → Finset I) (Q : ι → Finset I)
    (hsource : ∀ i z, FreeSegment E A P i z → range (subdivArc (A i) (P i) z) ⊆ range (B i))
    (p q : ℕ) (hP : ∀ i, (P i).card≤p) (hQ : ∀ e, (Q e).card≤q) (S : Set X) :
    intersectionCount (refinementArc E A P Q) S ≤
      intersectionCount E S*q^2 + intersectionCount B S*p^2 := by
  classical
  unfold intersectionCount
  change (∑ z : (Σ e : ι, segments (Q e)) ⊕
    (Σ i : κ, {z : segments (P i) // FreeSegment E A P i z}),
    if (range (refinementArc E A P Q z) ∩ S).Nonempty then 1 else 0) ≤ _
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
  apply Nat.add_le_add
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    by_cases he : (range (E e) ∩ S).Nonempty
    · simp only [he,ite_true,one_mul]
      calc
        _ ≤ Fintype.card (segments (Q e)) := sum_indicator_le_card _
        _ = (segments (Q e)).card := Fintype.card_coe _
        _ ≤ (Q e).card^2 := segments_card _
        _ ≤ q^2 := Nat.pow_le_pow_left (hQ e) 2
    · simp only [he,ite_false,zero_mul]
      apply Nat.le_zero.mpr
      apply Finset.sum_eq_zero
      intro z _
      apply if_neg
      rintro ⟨x,hx,hS⟩
      exact he ⟨x,subdivArc_range_subset (E e) (Q e) z hx,hS⟩
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : (range (B i) ∩ S).Nonempty
    · simp only [hi,ite_true,one_mul]
      calc
        _ ≤ Fintype.card {z : segments (P i) // FreeSegment E A P i z} := sum_indicator_le_card _
        _ ≤ Fintype.card (segments (P i)) := Fintype.card_subtype_le _
        _ = (segments (P i)).card := Fintype.card_coe _
        _ ≤ (P i).card^2 := segments_card _
        _ ≤ p^2 := Nat.pow_le_pow_left (hP i) 2
    · simp only [hi,ite_false,zero_mul]
      apply Nat.le_zero.mpr
      apply Finset.sum_eq_zero
      intro z _
      apply if_neg
      rintro ⟨x,hx,hS⟩
      exact hi ⟨x,hsource i z.val z.property hx,hS⟩
end Arc
end CannonEmbeddedArc
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Straight ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
namespace CannonEmbeddedArc
open Set unitInterval
namespace Arc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def IsStraight (a : Arc E) : Prop :=
  ∃ f : ℝ →ᵃ[ℝ] E, ∀ t : I, a t=f (t:ℝ)
public def lineArc (a b : E) (hab : a≠b) : Arc E :=
  ⟨(Path.segment a b).toContinuousMap,Path.segment_injective_of_ne hab⟩
@[simp] lemma lineArc_zero (a b : E) (hab : a≠b) : lineArc a b hab 0=a := (Path.segment a b).source
@[simp] lemma lineArc_one (a b : E) (hab : a≠b) : lineArc a b hab 1=b := (Path.segment a b).target
lemma lineArc_straight (a b : E) (hab : a≠b) : IsStraight (lineArc a b hab) :=
  ⟨AffineMap.lineMap a b,Path.segment_apply a b⟩
lemma lineArc_range (a b : E) (hab : a≠b) :
    range (lineArc a b hab)=segment ℝ a b := Path.range_segment a b
lemma IsStraight.range_eq {a : Arc E} (ha : IsStraight a) :
    range a=segment ℝ (a 0) (a 1) := by
  obtain ⟨f,hf⟩ := ha
  have he : range a=f '' Set.Icc (0:ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t,t.property,(hf t).symm⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,hf ⟨t,ht⟩⟩
  rw [he,←segment_eq_Icc (show (0:ℝ)≤1 by norm_num),image_segment]
  rw [hf 0,hf 1]
  rfl
lemma IsStraight.subarc {a : Arc E} (ha : IsStraight a) (u v : I) (huv : u≠v) :
    IsStraight (a.subarc u v huv) := by
  obtain ⟨f,hf⟩ := ha
  refine ⟨f.comp (AffineMap.lineMap (u:ℝ) (v:ℝ)),fun t => ?_⟩
  change a (Icc.convexComb u v t)=f (AffineMap.lineMap (u:ℝ) (v:ℝ) (t:ℝ))
  rw [hf]
  congr 1
  simp only [Icc.coe_convexComb,AffineMap.lineMap_apply_module,smul_eq_mul]
lemma IsStraight.preimage_convex {a : Arc E} (ha : IsStraight a)
    {S : Set E} (hS : Convex ℝ S) : OrdConnected (a ⁻¹' S) := by
  obtain ⟨f,hf⟩ := ha
  refine ⟨fun u hu v hv t ht => ?_⟩
  have htseg : (t:ℝ)∈segment ℝ (u:ℝ) (v:ℝ) := by
    rw [segment_eq_Icc (show (u:ℝ)≤v from ht.1.trans ht.2)]
    exact ht
  have hft : f (t:ℝ)∈segment ℝ (f u) (f v) := by
    rw [←image_segment]
    exact ⟨t,htseg,rfl⟩
  rw [←hf u,←hf v] at hft
  change a t∈S
  rw [hf]
  exact hS.segment_subset hu hv hft
theorem insert_straight_arrangement {ι : Type*} [Fintype ι]
    (F : ι → Arc E) (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (hFs : ∀ i, IsStraight (F i)) (a : Arc E) (ha : IsStraight a) :
    ∃ n : ℕ, ∃ B : Fin n → Arc E,
      Pairwise (fun i j => Compatible (B i) (B j)) ∧
      (∀ i, IsStraight (B i)) ∧ (⋃ i, range (B i))=(⋃ i, range (F i))∪range a := by
  classical
  have hc (i : ι) : OrdConnected (a ⁻¹' range (F i)) := by
    apply ha.preimage_convex
    rw [(hFs i).range_eq]
    exact convex_segment ..
  obtain ⟨P,hP₀,hP₁,_,hP⟩ := finite_breakpoints F Finset.univ a (fun i _ => hc i)
  choose Q hQ₀ hQ₁ hQc hQ using fun i => old_breakpoints a (F i) P
  let A : Unit → Arc E := fun _ => a
  let PP : Unit → Finset I := fun _ => P
  have hA : Pairwise (fun i j => Disjoint (range (A i)) (range (A j))) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hinterval : ∀ i e, (A i ⁻¹' range (F e))=∅ ∨
      ∃ u∈PP i, ∃ v∈PP i, u≤v ∧ A i ⁻¹' range (F e)=Icc u v :=
    fun _ e => hP e (Finset.mem_univ e)
  have hmark : ∀ i e t, F e t∈A i '' (PP i:Set I) → t∈Q e := fun _ e => hQ e
  let R := refinementArc F A PP Q
  have hRc : Pairwise (fun z w => Compatible (R z) (R w)) :=
    refinement_compatible F A PP Q hF hA hinterval hmark
  have hRs (z : RefinementIndex F A PP Q) : IsStraight (R z) := by
    rcases z with ⟨i,z⟩|⟨i,z⟩
    · exact (hFs i).subarc _ _ (segment_consecutive (Q i) z).2.2.1.ne
    · exact ha.subarc _ _ (segment_consecutive (PP i) z.val).2.2.1.ne
  have hcover : (⋃ z, range (R z))=(⋃ i, range (F i))∪range a := by
    have hh := (refinement_cover F A PP Q (fun _ => hP₀) (fun _ => hP₁) hQ₀ hQ₁).symm
    simpa only [A,iUnion_const] using hh
  let e := Fintype.equivFin (RefinementIndex F A PP Q)
  refine ⟨_,R ∘ e.symm,?_,fun i => hRs (e.symm i),?_⟩
  · intro i j hij
    exact hRc (fun h => hij (e.symm.injective h))
  · rw [←hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e.symm i,hi⟩
    · intro hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e z,by simpa using hz⟩
theorem straight_arrangement (P : Finset (E×E)) (hne : ∀ p∈P, p.1≠p.2) :
    ∃ n : ℕ, ∃ F : Fin n → Arc E,
      Pairwise (fun i j => Compatible (F i) (F j)) ∧
      (∀ i, IsStraight (F i)) ∧ (⋃ i, range (F i))=⋃ p∈P, segment ℝ p.1 p.2 := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨0,Fin.elim0,?_,?_,?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · simp
  | @insert p P hp ih =>
    obtain ⟨n,F,hFc,hFs,hFr⟩ := ih (fun q hq => hne q (Finset.mem_insert_of_mem hq))
    have hn := hne p (Finset.mem_insert_self p P)
    obtain ⟨m,B,hBc,hBs,hBr⟩ := insert_straight_arrangement F hFc hFs
      (lineArc p.1 p.2 hn) (lineArc_straight p.1 p.2 hn)
    refine ⟨m,B,hBc,hBs,?_⟩
    rw [hBr,hFr,lineArc_range]
    simp only [Finset.mem_insert,iUnion_iUnion_eq_or_left]
    exact union_comm ..
end Arc
end CannonEmbeddedArc
noncomputable section
open Set unitInterval
namespace CannonTame
variable {X : Type*} [TopologicalSpace X]
lemma connected_in_finite_closed_cover {ι : Type*} [Finite ι]
    (F : ι → Set X) (hF : ∀ i, IsClosed (F i))
    {C : Set X} (hC : IsConnected C) (hcov : C⊆⋃ i, F i)
    (hdisj : ∀ i j, i≠j → C∩(F i∩F j)=∅) :
    ∃ i, C⊆F i := by
  classical
  obtain ⟨x,hx⟩ := hC.nonempty
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (hcov hx)
  refine ⟨i,?_⟩
  let W := ⋃ j : {j : ι // j≠i}, F j.val
  have hW : IsClosed W := isClosed_iUnion_of_finite (fun j => hF j.val)
  have hxW : x∉W := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hh : x∈C∩(F j.val∩F i) := ⟨hx,hj,hxi⟩
    rw [hdisj j.val i j.property] at hh
    exact hh
  intro y hy
  by_contra hyi
  have hcover : C⊆Wᶜ∪(F i)ᶜ := by
    intro z hz
    by_cases hzi : z∈F i
    · left
      intro hzW
      obtain ⟨j,hj⟩ := mem_iUnion.mp hzW
      have hh : z∈C∩(F j.val∩F i) := ⟨hz,hj,hzi⟩
      rw [hdisj j.val i j.property] at hh
      exact hh
    · exact Or.inr hzi
  obtain ⟨z,hz,hzW,hzi⟩ := hC.isPreconnected _ _ hW.isOpen_compl (hF i).isOpen_compl
    hcover ⟨x,hx,hxW⟩ ⟨y,hy,hyi⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov hz)
  by_cases hji : j=i
  · exact hzi (hji ▸ hj)
  · exact hzW (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
end CannonTame
namespace CannonEmbeddedArc.Arc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma IsStraight.image_Icc {a : Arc E} (ha : IsStraight a) {u v : I} (huv : u≤v) :
    a '' Icc u v=segment ℝ (a u) (a v) := by
  obtain ⟨f,hf⟩ := ha
  have he : a '' Icc u v=f '' Icc (u:ℝ) (v:ℝ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,(hf t).symm⟩
    · rintro ⟨t,ht,rfl⟩
      let w : I := ⟨t,⟨u.property.1.trans ht.1,ht.2.trans v.property.2⟩⟩
      exact ⟨w,ht,hf w⟩
  rw [he,←segment_eq_Icc (show (u:ℝ)≤v from huv),image_segment,hf u,hf v]
lemma range_eq_segment_of_subset {a b : Arc E} (ha : IsStraight a)
    (hsub : range b⊆range a) : range b=segment ℝ (b 0) (b 1) := by
  let e := (a.continuous.isClosedEmbedding a.injective).isEmbedding.toHomeomorph
  let f : I → range a := fun t => ⟨b t,hsub (mem_range_self t)⟩
  let g : I → I := e.symm ∘ f
  have hfc : Continuous f := b.continuous.subtype_mk _
  have hgc : Continuous g := e.symm.continuous.comp hfc
  have hgf (t : I) : a (g t)=b t := by
    have hh := congrArg Subtype.val (e.apply_symm_apply (f t))
    exact hh
  have hgi : Function.Injective g := by
    intro s t hst
    apply b.injective
    rw [←hgf s,←hgf t,hst]
  have hgr : range b=a '' range g := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨g t,mem_range_self t,hgf t⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,(hgf t).symm⟩
  have hc : OrdConnected (range g) := (isPreconnected_range hgc).ordConnected
  rcases hgc.strictMono_of_inj_boundedOrder' hgi with hm|hm
  · have he : range g=Icc (g 0) (g 1) := by
      apply Subset.antisymm
      · rintro _ ⟨t,rfl⟩
        exact ⟨hm.monotone (unitInterval.nonneg t),hm.monotone (unitInterval.le_one t)⟩
      · exact hc.out (mem_range_self 0) (mem_range_self 1)
    rw [hgr,he,ha.image_Icc (hm.monotone zero_le_one),hgf 0,hgf 1]
  · have he : range g=Icc (g 1) (g 0) := by
      apply Subset.antisymm
      · rintro _ ⟨t,rfl⟩
        exact ⟨hm.antitone (unitInterval.le_one t),hm.antitone (unitInterval.nonneg t)⟩
      · exact hc.out (mem_range_self 1) (mem_range_self 0)
    rw [hgr,he,ha.image_Icc (hm.antitone zero_le_one),hgf 0,hgf 1,segment_symm]
variable {X : Type*} [TopologicalSpace X] [T2Space X]
omit [T2Space X] in
lemma Compatible.congr_endpoints_range {a b c d : Arc X} (hab : Compatible a b)
    (hca : range c=range a) (hdb : range d=range b)
    (hc₀ : c 0=a 0) (hc₁ : c 1=a 1) (hd₀ : d 0=b 0) (hd₁ : d 1=b 1) :
    Compatible c d := by
  constructor
  · intro t s hts
    obtain ⟨u,hu⟩ : c t∈range a := hca ▸ mem_range_self t
    obtain ⟨v,hv⟩ : d s∈range b := hdb ▸ mem_range_self s
    obtain ⟨hua,hvb⟩ := hab.1 u v (hu.trans (hts.trans hv.symm))
    constructor
    · rcases hua with rfl|rfl
      · exact Or.inl (c.injective (hu.symm.trans hc₀.symm))
      · exact Or.inr (c.injective (hu.symm.trans hc₁.symm))
    · rcases hvb with rfl|rfl
      · exact Or.inl (d.injective (hv.symm.trans hd₀.symm))
      · exact Or.inr (d.injective (hv.symm.trans hd₁.symm))
  · rw [hca,hdb]
    exact hab.2
lemma subarc_in_one_edge {ι : Type*} [Finite ι] (F : ι → Arc X)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (a : Arc X) (P : Finset I) {p q : I} (hpq : Consecutive P p q)
    (hcov : ∀ t : I, t≠0 → t≠1 →
      a.subarc p q hpq.2.2.1.ne t∈⋃ i, range (F i))
    (hmark : ∀ t, Vertex F (a t) → t∈P) :
    ∃ i, range (a.subarc p q hpq.2.2.1.ne)⊆range (F i) := by
  let b := a.subarc p q hpq.2.2.1.ne
  let C := b '' Ioo (0:I) 1
  have hC : IsConnected C :=
    (isConnected_Ioo (show (0:I)<1 from zero_lt_one)).image b b.continuous.continuousOn
  have hcover : C⊆⋃ i, range (F i) := by
    rintro _ ⟨t,ht,rfl⟩
    exact hcov t (ne_of_gt ht.1) (ne_of_lt ht.2)
  have hdisj (i j : ι) (hij : i≠j) : C∩(range (F i)∩range (F j))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨t,ht,he⟩,⟨u,hu⟩,⟨v,hv⟩⟩
    obtain ⟨hui,_⟩ := (hF hij).1 u v (hu.trans hv.symm)
    have hvtx : Vertex F (b t) := by
      refine ⟨i,?_⟩
      rcases hui with rfl|rfl
      · exact Or.inl (hu.trans he.symm)
      · exact Or.inr (hu.trans he.symm)
    have hm := hmark (Icc.convexComb p q t) hvtx
    rcases hpq.marked_parameter t hm with h|h
    · exact (ne_of_gt ht.1) h
    · exact (ne_of_lt ht.2) h
  obtain ⟨i,hi⟩ := CannonTame.connected_in_finite_closed_cover
    (fun i => range (F i)) (fun i => (F i).compact_range.isClosed) hC hcover hdisj
  refine ⟨i,range_subset_of_interior (F i).compact_range.isClosed b ?_⟩
  intro t ht₀ ht₁
  apply hi
  refine ⟨t,⟨?_,?_⟩,rfl⟩
  · exact lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm ht₀)
  · exact lt_of_le_of_ne (unitInterval.le_one t) ht₁
end CannonEmbeddedArc.Arc
noncomputable section
namespace CannonEmbeddedArc.Arc
open Set unitInterval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem arc_in_arrangement_subdivision {ι : Type*} [Finite ι]
    (F : ι → Arc E) (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (hFs : ∀ i, IsStraight (F i)) (T : Finset E)
    (a : Arc E) (hsub : range a⊆(⋃ i, range (F i))∪(T:Set E)) :
    ∃ P : Finset I, 0∈P ∧ 1∈P ∧
      ∀ z : segments P, range (subdivArc a P z)=
        segment ℝ (a z.val.1) (a z.val.2) := by
  classical
  let V : Set E := (range (fun i => F i 0)∪range (fun i => F i 1))∪(T:Set E)
  have hV : V.Finite := ((finite_range _).union (finite_range _)).union T.finite_toSet
  have hpre : (a ⁻¹' V).Finite := hV.preimage a.injective.injOn
  let P := insert 0 (insert 1 hpre.toFinset)
  have hmarkV (t : I) (ht : a t∈V) : t∈P :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hpre.mem_toFinset.mpr ht))
  refine ⟨P,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),?_⟩
  intro z
  have hz := segment_consecutive P z
  have havoid (t : I) (ht₀ : t≠0) (ht₁ : t≠1) :
      subdivArc a P z t∉V := by
    intro hv
    have hmem := hmarkV (Icc.convexComb z.val.1 z.val.2 t) hv
    rcases hz.marked_parameter t hmem with h|h
    · exact ht₀ h
    · exact ht₁ h
  have hcover (t : I) (ht₀ : t≠0) (ht₁ : t≠1) :
      subdivArc a P z t∈⋃ i, range (F i) := by
    rcases hsub (subdivArc_range_subset a P z (mem_range_self t)) with h|h
    · exact h
    · exact (havoid t ht₀ ht₁ (Or.inr h)).elim
  have hmark (t : I) (ht : Vertex F (a t)) : t∈P := by
    apply hmarkV
    obtain ⟨i,hi|hi⟩ := ht
    · exact Or.inl (Or.inl ⟨i,hi⟩)
    · exact Or.inl (Or.inr ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := subarc_in_one_edge F hF a P hz hcover hmark
  have hh := range_eq_segment_of_subset (hFs i) hi
  change range (subdivArc a P z)=segment ℝ
    (subdivArc a P z 0) (subdivArc a P z 1) at hh
  simpa only [subdivArc_zero,subdivArc_one] using hh
theorem finite_segment_arc_subdivision (Q : Finset (E×E)) (a : Arc E)
    (hsub : range a⊆⋃ q∈Q, segment ℝ q.1 q.2) :
    ∃ P : Finset I, 0∈P ∧ 1∈P ∧
      ∀ z : segments P, range (subdivArc a P z)=
        segment ℝ (a z.val.1) (a z.val.2) := by
  classical
  let R := Q.filter (fun q => q.1≠q.2)
  obtain ⟨n,F,hFc,hFs,hFr⟩ := straight_arrangement R
    (fun p hp => (Finset.mem_filter.mp hp).2)
  let T := Q.image Prod.fst
  apply arc_in_arrangement_subdivision F hFc hFs T a
  intro x hx
  obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hsub hx)
  by_cases hn : q.1=q.2
  · right
    have hxq' : x=q.1 := by simpa only [←hn,segment_same,mem_singleton_iff] using hxq
    exact hxq' ▸ Finset.mem_image_of_mem Prod.fst hq
  · left
    rw [hFr]
    exact mem_iUnion₂.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hn⟩,hxq⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval
lemma consecutive_neighbors (P : Finset I) (h₀ : 0∈P) (h₁ : 1∈P)
    {t : I} (ht₀ : 0<t) (ht₁ : t<1) (ht : t∈P) :
    ∃ p q, Consecutive P p t ∧ Consecutive P t q := by
  classical
  let L := P.filter (· < t)
  let R := P.filter (t < ·)
  have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h₀,ht₀⟩⟩
  have hR : R.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h₁,ht₁⟩⟩
  let p := L.max' hL
  let q := R.min' hR
  have hp := Finset.mem_filter.mp (Finset.max'_mem L hL)
  have hq := Finset.mem_filter.mp (Finset.min'_mem R hR)
  refine ⟨p,q,⟨hp.1,ht,hp.2,?_⟩,⟨ht,hq.1,hq.2,?_⟩⟩
  · intro z hz hpz hzt
    exact hpz.not_ge (Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz,hzt⟩))
  · intro z hz htz hzq
    exact hzq.not_ge (Finset.min'_le R z (Finset.mem_filter.mpr ⟨hz,htz⟩))
lemma consecutive_refinement {P Q : Finset I} (h₀ : 0∈P) (h₁ : 1∈P)
    (hPQ : P⊆Q) {p q : I} (hpq : Consecutive Q p q) :
    ∃ u v, Consecutive P u v ∧ Icc p q⊆Icc u v := by
  obtain ⟨m,hpm,hmq⟩ := exists_between hpq.2.2.1
  obtain ⟨u,v,huv,hum,hmv⟩ := consecutive_cover P h₀ h₁ m
  have hup : u≤p := by
    by_contra h
    exact hpq.2.2.2 u (hPQ huv.1) (lt_of_not_ge h) (hum.trans_lt hmq)
  have hqv : q≤v := by
    by_contra h
    exact hpq.2.2.2 v (hPQ huv.2.1) (hpm.trans_le hmv) (lt_of_not_ge h)
  exact ⟨u,v,huv,fun _ h => ⟨hup.trans h.1,h.2.trans hqv⟩⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma segment_subarc_image (a : Arc E) {p q u v : I} (hpq : p<q) (huv : u<v)
    (he : a '' Icc p q=segment ℝ (a p) (a q)) (hsub : Icc u v⊆Icc p q) :
    a '' Icc u v=segment ℝ (a u) (a v) := by
  let b := a.subarc u v huv.ne
  have hsub' : range b⊆range (lineArc (a p) (a q) (a.injective.ne hpq.ne)) := by
    rw [lineArc_range,←he]
    exact (subarc_range_eq a huv).subset.trans (image_mono hsub)
  have hh := range_eq_segment_of_subset
    (lineArc_straight (a p) (a q) (a.injective.ne hpq.ne)) hsub'
  change range (a.subarc u v huv.ne)=segment ℝ
    (a.subarc u v huv.ne 0) (a.subarc u v huv.ne 1) at hh
  rw [←subarc_range_eq a huv]
  simpa only [subarc_zero,subarc_one] using hh
lemma straight_subdivision_refines (a : Arc E) {P Q : Finset I} (h₀ : 0∈P) (h₁ : 1∈P)
    (hPQ : P⊆Q) (hP : ∀ z : segments P,
      range (subdivArc a P z)=segment ℝ (a z.val.1) (a z.val.2)) :
    ∀ z : segments Q, range (subdivArc a Q z)=segment ℝ (a z.val.1) (a z.val.2) := by
  intro z
  have hz := segment_consecutive Q z
  obtain ⟨u,v,huv,hsub⟩ := consecutive_refinement h₀ h₁ hPQ hz
  let w : segments P := ⟨(u,v),(mem_segments P u v).mpr huv⟩
  have hw := hP w
  rw [subdivArc_range_eq] at hw ⊢
  exact segment_subarc_image a huv.2.2.1 hz.2.2.1 hw hsub
lemma corner_not_sameRay (a : Arc E) {p t q : I} (hpt : p<t) (htq : t<q)
    (hleft : a '' Icc p t=segment ℝ (a p) (a t))
    (hright : a '' Icc t q=segment ℝ (a t) (a q)) :
    ¬SameRay ℝ (a p-a t) (a q-a t) := by
  intro h
  have hu : a p-a t≠0 := sub_ne_zero.mpr (a.injective.ne hpt.ne)
  have hv : a q-a t≠0 := sub_ne_zero.mpr (a.injective.ne htq.ne.symm)
  obtain ⟨r,hr,he⟩ := h.exists_pos_left hu hv
  by_cases hr₁ : r≤1
  · have hmem : a q∈segment ℝ (a t) (a p) := by
      rw [segment_eq_image']
      exact ⟨r,⟨hr.le,hr₁⟩,by dsimp only; rw [he]; abel⟩
    rw [segment_symm,←hleft] at hmem
    obtain ⟨s,hs,hse⟩ := hmem
    have hsq := a.injective hse
    subst s
    exact htq.not_ge hs.2
  · have hr₁' : 1≤r := (lt_of_not_ge hr₁).le
    have hei : r⁻¹ • (a q-a t)=a p-a t := by
      rw [←he,inv_smul_smul₀ hr.ne']
    have hmem : a p∈segment ℝ (a t) (a q) := by
      rw [segment_eq_image']
      exact ⟨r⁻¹,⟨inv_nonneg.mpr hr.le,inv_le_one_of_one_le₀ hr₁'⟩,by dsimp only; rw [hei]; abel⟩
    rw [←hright] at hmem
    obtain ⟨s,hs,hse⟩ := hmem
    have hsp := a.injective hse
    subst s
    exact hpt.not_ge hs.1
theorem tame_interior_corner (Q : Finset (E×E)) (a : Arc E)
    (hsub : range a⊆⋃ q∈Q, segment ℝ q.1 q.2)
    {t : I} (ht₀ : 0<t) (ht₁ : t<1) :
    ∃ p q : I, p<t ∧ t<q ∧
      a '' Icc p t=segment ℝ (a p) (a t) ∧
      a '' Icc t q=segment ℝ (a t) (a q) ∧
      ¬SameRay ℝ (a p-a t) (a q-a t) := by
  classical
  obtain ⟨P,hP₀,hP₁,hP⟩ := finite_segment_arc_subdivision Q a hsub
  let R := insert t P
  have hPR : P⊆R := Finset.subset_insert _ _
  obtain ⟨p,q,hpt,htq⟩ := consecutive_neighbors R (hPR hP₀) (hPR hP₁) ht₀ ht₁
    (Finset.mem_insert_self _ _)
  have hR := straight_subdivision_refines a hP₀ hP₁ hPR hP
  have hleft := hR ⟨(p,t),(mem_segments R p t).mpr hpt⟩
  have hright := hR ⟨(t,q),(mem_segments R t q).mpr htq⟩
  rw [subdivArc_range_eq] at hleft hright
  exact ⟨p,q,hpt.2.2.1,htq.2.2.1,hleft,hright,
    corner_not_sameRay a hpt.2.2.1 htq.2.2.1 hleft hright⟩
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
open Set unitInterval
variable {X : Type*} [TopologicalSpace X] [T2Space X]
theorem isolate_edge_interior {ι : Type*} [Finite ι] (F : ι → Arc X)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (i : ι) {p t q : I} (hpt : p<t) (htq : t<q) :
    ∃ W : Set X, IsOpen W ∧ F i t∈W ∧
      ∀ z∈W, (z∈⋃ j, range (F j) ↔ z∈F i '' Icc p q) := by
  classical
  let A : Set X := ⋃ j : {j // j≠i}, range (F j.val)
  let B : Set X := F i '' (Iic p∪Ici q)
  have hA : IsClosed A := isClosed_iUnion_of_finite (fun j => (F j.val).compact_range.isClosed)
  have hB : IsClosed B :=
    ((isClosed_Iic.union isClosed_Ici).isCompact.image (F i).continuous).isClosed
  let W := (A∪B)ᶜ
  have ht₀ : t≠0 := ne_of_gt ((unitInterval.nonneg p).trans_lt hpt)
  have ht₁ : t≠1 := ne_of_lt (htq.trans_le (unitInterval.le_one q))
  have htA : F i t∉A := by
    intro hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    obtain ⟨s,hs⟩ := hj
    have hh := (hF j.property.symm).1 t s hs.symm
    exact hh.1.elim ht₀ ht₁
  have htB : F i t∉B := by
    rintro ⟨s,hs,hst⟩
    have he := (F i).injective hst
    subst s
    exact hs.elim hpt.not_ge htq.not_ge
  refine ⟨W,(hA.union hB).isOpen_compl,fun h => h.elim htA htB,?_⟩
  intro z hz
  constructor
  · intro hzF
    obtain ⟨j,s,hs⟩ := mem_iUnion.mp hzF
    by_cases hji : j=i
    · subst j
      refine ⟨s,?_,hs⟩
      have hsB : s∉Iic p∪Ici q := fun hsB => hz (Or.inr ⟨s,hsB,hs⟩)
      constructor
      · exact (lt_of_not_ge (fun h => hsB (Or.inl h))).le
      · exact (lt_of_not_ge (fun h => hsB (Or.inr h))).le
    · exact (hz (Or.inl (mem_iUnion.mpr ⟨⟨j,hji⟩,⟨s,hs⟩⟩))).elim
  · rintro ⟨s,_,rfl⟩
    exact mem_iUnion.mpr ⟨i,mem_range_self s⟩
end CannonEmbeddedArc.Arc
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


-- === MOD: OAI.Geometry.Cannon.Beltrami.ContinuousMemLpRestrict ===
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
namespace CannonBeltrami
open MeasureTheory Set Metric
lemma continuous_memLp_restrict_compact {f : ℂ → ℂ} (hf : Continuous f)
    {S : Set ℂ} (hS : IsCompact S) : MemLp f 2 (volume.restrict S) := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_ne_top
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (hS.image hf).isBounded
  apply MemLp.of_bound hf.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
  exact hB _ ⟨z,hz,rfl⟩
lemma partialZ_norm_le (F : ℂ → ℂ) (z : ℂ) : ‖partialZ F z‖ ≤ ‖fderiv ℝ F z‖ := by
  unfold partialZ
  rw [norm_div]
  have hx := (fderiv ℝ F z).le_opNorm (1:ℂ)
  have hy := (fderiv ℝ F z).le_opNorm Complex.I
  have hh := norm_sub_le (fderiv ℝ F z 1) (Complex.I*fderiv ℝ F z Complex.I)
  simp only [norm_one,mul_one,Complex.norm_I,norm_mul,one_mul] at hx hy hh
  norm_num
  linarith
lemma l2_restrict_integral_norm_sq {f : ℂ → ℂ} {S : Set ℂ}
    (hf : MemLp f 2 (volume.restrict S)) :
    (∫ z in S, ‖f z‖^2)=‖hf.toLp‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz,real_inner_self_eq_norm_sq]
theorem smooth_local_energy_bound (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ 1 (F : ℂ → ℂ))
    {S : Set ℂ} (hS : IsCompact S) {K B : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F : ℂ → ℂ) z).det|)
    (hb : ∀ z ∈ S, ‖F z‖ ≤ B) :
    (∫ z in S, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2) ≤ K*volume.real (closedBall (0:ℂ) B) := by
  have hh := dirichlet_pullback_le F hF (fun z : ℂ => z) contDiff_id hS hK hD
  have hi : (∫ z in S, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2) ≤ K*volume.real (F '' S) := by
    have hid (w : ℂ) : fderiv ℝ (fun z : ℂ => z) w=ContinuousLinearMap.id ℝ ℂ :=
      fderiv_id
    simp only [Function.comp_def,hid,ContinuousLinearMap.norm_id,one_pow,
      setIntegral_const,smul_eq_mul,mul_one] at hh
    exact hh
  apply hi.trans
  apply mul_le_mul_of_nonneg_left _ hK
  apply measureReal_mono _ (isCompact_closedBall (0:ℂ) B).measure_ne_top
  rintro _ ⟨z,hz,rfl⟩
  simpa only [mem_closedBall,dist_zero_right] using hb z hz
lemma smooth_partialZ_l2_bound (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ ∞ (F : ℂ → ℂ))
    {S : Set ℂ} (hS : IsCompact S) {K B : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z, ‖fderiv ℝ (F : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F : ℂ → ℂ) z).det|)
    (hb : ∀ z ∈ S, ‖F z‖ ≤ B) :
    let h := continuous_memLp_restrict_compact (contDiff_partials hF).1.continuous hS
    ‖h.toLp‖ ≤ K*volume.real (closedBall (0:ℂ) B)+1 := by
  dsimp only
  let h := continuous_memLp_restrict_compact (contDiff_partials hF).1.continuous hS
  have hs : ‖h.toLp‖^2 ≤ K*volume.real (closedBall (0:ℂ) B) := by
    rw [← l2_restrict_integral_norm_sq h]
    apply le_trans ?_ (smooth_local_energy_bound F (hF.of_le (by simp)) hS hK hD hb)
    apply setIntegral_mono_on h.norm.integrable_sq
      (((hF.of_le (by simp) : ContDiff ℝ 1 (F : ℂ → ℂ)).continuous_fderiv (by simp)).norm.pow 2
        |>.continuousOn.integrableOn_compact hS) hS.measurableSet
    intro z _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (partialZ_norm_le F z)
  have hp : 0 ≤ K*volume.real (closedBall (0:ℂ) B) := mul_nonneg hK measureReal_nonneg
  nlinarith [norm_nonneg h.toLp]
end CannonBeltrami
namespace CannonBeltrami
open MeasureTheory Filter Set Metric
open scoped Topology SchwartzMap ContDiff
lemma smooth_integration_by_parts (F : ℂ → ℂ) (hf : ContDiff ℝ 1 F)
    (φ : SchwartzMap ℂ ℂ) (hc : HasCompactSupport (φ : ℂ → ℂ)) (v : ℂ) :
    (∫ z, F z*fderiv ℝ (φ : ℂ → ℂ) z v) = -(∫ z, fderiv ℝ F z v*φ z) := by
  have hdf : Continuous (fun z => fderiv ℝ F z v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun z => fderiv ℝ (φ : ℂ → ℂ) z v) :=
    (φ.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hdf.mul φ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul hdφ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  · exact (hf.continuous.mul φ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · intro z _; exact hf.differentiable (by simp) z
  · intro z _; exact φ.differentiable z
lemma tendsto_l2_test (f : ℕ → Lp ℂ 2 (volume : Measure ℂ))
    {g : Lp ℂ 2 (volume : Measure ℂ)} (ht : Tendsto f atTop (𝓝 g)) (φ : SchwartzMap ℂ ℂ) :
    Tendsto (fun n => ∫ z, φ z*f n z) atTop (𝓝 (∫ z, φ z*g z)) := by
  have h := ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.tendsto g).comp ht
  have h' := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp h φ
  simpa only [Function.comp_def,Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] using h'
lemma integral_test_add_const (f : Lp ℂ 2 (volume : Measure ℂ))
    (φ : SchwartzMap ℂ ℂ) (v : ℂ) :
    (∫ z, (v+f z)*φ z) = v*(∫ z, φ z)+(∫ z, φ z*f z) := by
  have hi : Integrable (fun z => φ z*f z) := (φ.memLp 2 volume).integrable_mul (Lp.memLp f)
  simp_rw [add_mul]
  rw [integral_add (φ.integrable.const_mul v) (by simpa only [mul_comm] using hi),integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact .of_forall (fun z => mul_comm _ _)
lemma bounded_displacement_test_tendsto (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ)
    (hf : ∀ n, Continuous (F n)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n z, ‖F n z-z‖ ≤ C)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (G z)))
    (φ : SchwartzMap ℂ ℂ) (hc : HasCompactSupport (φ : ℂ → ℂ)) (v : ℂ) :
    Tendsto (fun n => ∫ z, F n z*fderiv ℝ (φ : ℂ → ℂ) z v) atTop
      (𝓝 (∫ z, G z*fderiv ℝ (φ : ℂ → ℂ) z v)) := by
  let D : ℂ → ℂ := fun z => fderiv ℝ (φ : ℂ → ℂ) z v
  have hd : Continuous D := (φ.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcD : HasCompactSupport D := hc.fderiv_apply ℝ v
  have hdom : Integrable (fun z => (‖z‖+‖C‖)*‖D z‖) :=
    ((continuous_norm.add continuous_const).mul hd.norm).integrable_of_hasCompactSupport
      hcD.norm.mul_left
  apply tendsto_integral_of_dominated_convergence (fun z => (‖z‖+‖C‖)*‖D z‖)
    (fun n => ((hf n).mul hd).aestronglyMeasurable) hdom
  · intro n
    exact .of_forall (fun z => by
      change ‖F n z*D z‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg hC]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hh := norm_le_norm_add_norm_sub z (F n z)
      rw [norm_sub_rev] at hh
      exact hh.trans (add_le_add le_rfl (hb n z)))
  · exact .of_forall (fun z => (ht z).mul_const (D z))
theorem smooth_limit_weak_derivative (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ)
    (hf : ∀ n, ContDiff ℝ 1 (F n)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n z, ‖F n z-z‖ ≤ C) (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (G z)))
    (v : ℂ) (d : ℕ → Lp ℂ 2 (volume : Measure ℂ)) (a : Lp ℂ 2 (volume : Measure ℂ))
    (hd : ∀ n, ∀ᵐ z ∂volume, fderiv ℝ (F n) z v=v+d n z)
    (hdt : Tendsto d atTop (𝓝 a)) :
    ∀ φ : SchwartzMap ℂ ℂ, HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, G z*fderiv ℝ (φ : ℂ → ℂ) z v) = -(∫ z, (v+a z)*φ z) := by
  intro φ hc
  have hleft := bounded_displacement_test_tendsto F G (fun n => (hf n).continuous) hC hb ht φ hc v
  have hright : Tendsto (fun n => -(∫ z, (v+d n z)*φ z)) atTop
      (𝓝 (-(∫ z, (v+a z)*φ z))) := by
    simp_rw [integral_test_add_const]
    exact (tendsto_const_nhds.add (tendsto_l2_test d hdt φ)).neg
  apply tendsto_nhds_unique hleft
  apply hright.congr
  intro n
  rw [smooth_integration_by_parts (F n) (hf n) φ hc v]
  congr 1
  apply integral_congr_ae
  filter_upwards [hd n] with z hz
  rw [hz]
end CannonBeltrami
namespace CannonBeltrami
lemma smooth_partial_integration_by_parts (F : ℂ → ℂ) (hf : ContDiff ℝ 1 F)
    (φ : SchwartzMap ℂ ℂ) (hc : HasCompactSupport (φ : ℂ → ℂ)) :
    (∫ z, F z*partialZ φ z)=-(∫ z, partialZ F z*φ z) ∧
    (∫ z, F z*partialBar φ z)=-(∫ z, partialBar F z*φ z) := by
  have hfx (v : ℂ) : Integrable (fun z => F z*fderiv ℝ (φ : ℂ → ℂ) z v) :=
    (hf.continuous.mul ((φ.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  have hdx (v : ℂ) : Integrable (fun z => fderiv ℝ F z v*φ z) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul φ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h1 := smooth_integration_by_parts F hf φ hc 1
  have hI := smooth_integration_by_parts F hf φ hc Complex.I
  have hz1 : (fun z => F z*partialZ φ z)=
      (fun z => (F z*fderiv ℝ (φ : ℂ → ℂ) z 1-Complex.I*(F z*fderiv ℝ (φ : ℂ → ℂ) z Complex.I))/2) := by
    ext z; unfold partialZ; ring
  have hz2 : (fun z => partialZ F z*φ z)=
      (fun z => (fderiv ℝ F z 1*φ z-Complex.I*(fderiv ℝ F z Complex.I*φ z))/2) := by
    ext z; unfold partialZ; ring
  have hb1 : (fun z => F z*partialBar φ z)=
      (fun z => (F z*fderiv ℝ (φ : ℂ → ℂ) z 1+Complex.I*(F z*fderiv ℝ (φ : ℂ → ℂ) z Complex.I))/2) := by
    ext z; unfold partialBar; ring
  have hb2 : (fun z => partialBar F z*φ z)=
      (fun z => (fderiv ℝ F z 1*φ z+Complex.I*(fderiv ℝ F z Complex.I*φ z))/2) := by
    ext z; unfold partialBar; ring
  rw [hz1,hz2,hb1,hb2]
  simp only [integral_div,integral_sub (hfx 1) ((hfx Complex.I).const_mul _),
    integral_sub (hdx 1) ((hdx Complex.I).const_mul _),
    integral_add (hfx 1) ((hfx Complex.I).const_mul _),
    integral_add (hdx 1) ((hdx Complex.I).const_mul _),integral_const_mul,h1,hI]
  constructor <;> ring
lemma compact_test_tendsto (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ)
    (hf : ∀ n, Continuous (F n))
    (hb : ∀ S : Set ℂ, IsCompact S → ∃ B : ℝ, 0 ≤ B ∧ ∀ n z, z ∈ S → ‖F n z‖ ≤ B)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (G z)))
    (ψ : ℂ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ z, F n z*ψ z) atTop (𝓝 (∫ z, G z*ψ z)) := by
  obtain ⟨B,hB,hbB⟩ := hb (tsupport ψ) hc
  have hdom : Integrable (fun z => B*‖ψ z‖) :=
    (continuous_const.mul hψ.norm).integrable_of_hasCompactSupport hc.norm.mul_left
  apply tendsto_integral_of_dominated_convergence (fun z => B*‖ψ z‖)
    (fun n => ((hf n).mul hψ).aestronglyMeasurable) hdom
  · intro n
    exact .of_forall (fun z => by
      change ‖F n z*ψ z‖ ≤ _
      rw [norm_mul]
      by_cases hz : ψ z=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_right (hbB n z (subset_tsupport _ hz)) (norm_nonneg _))
  · exact .of_forall (fun z => (ht z).mul_const (ψ z))
lemma hasCompactSupport_partials {φ : ℂ → ℂ} (hc : HasCompactSupport φ) :
    HasCompactSupport (partialZ φ) ∧ HasCompactSupport (partialBar φ) := by
  unfold partialZ partialBar
  simp only [div_eq_mul_inv]
  exact ⟨((hc.fderiv_apply ℝ 1).sub ((hc.fderiv_apply ℝ Complex.I).mul_left)).mul_right,
    ((hc.fderiv_apply ℝ 1).add ((hc.fderiv_apply ℝ Complex.I).mul_left)).mul_right⟩
end CannonBeltrami
noncomputable section
open Set Filter Topology
namespace CannonHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
lemma real_hilbert_biddual_surjective :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro A
  let R := InnerProductSpace.toDual ℝ E
  let B : E →L[ℝ] ℝ := A.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  let x := R.symm B
  refine ⟨x,?_⟩
  ext L
  obtain ⟨y,rfl⟩ := R.surjective L
  change R y x=A (R y)
  have h : R x y=A (R y) := by
    change (R (R.symm B)) y=A (R y)
    rw [R.apply_symm_apply]
    rfl
  dsimp only [R] at h ⊢
  rw [InnerProductSpace.toDual_apply_apply,real_inner_comm,← InnerProductSpace.toDual_apply_apply]
  exact h
lemma bounded_weak_closure_compact (S : Set E) (hS : Bornology.IsBounded S) :
    IsCompact (closure (toWeakSpace ℝ E '' S)) := by
  apply NormedSpace.isCompact_closure_of_isBounded
  · simpa only [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective] using hS
  · have hs : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ E) := by
      intro A
      obtain ⟨x,hx⟩ := real_hilbert_biddual_surjective (StrongDual.toWeakDual.symm A)
      refine ⟨toWeakSpace ℝ E x,?_⟩
      change StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E x)=A
      rw [hx]
      exact StrongDual.toWeakDual.apply_symm_apply A
    rw [hs.range_eq]
    exact subset_univ _
theorem bounded_weak_filter_limit (f : ℕ → E) {B : ℝ} (hB : ∀ n, ‖f n‖ ≤ B) :
    ∃ a : E, ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
      Tendsto (fun n => toWeakSpace ℝ E (f n)) l (𝓝 (toWeakSpace ℝ E a)) := by
  have hb : Bornology.IsBounded (range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨B,by rintro _ ⟨n,rfl⟩; exact hB n⟩
  have hc := bounded_weak_closure_compact (range f) hb
  let g : ℕ → WeakSpace ℝ E := fun n => toWeakSpace ℝ E (f n)
  obtain ⟨a,_,ha⟩ := hc.exists_mapClusterPt (u:=g) (f:=atTop) (Filter.le_principal_iff.mpr (by
    change ∀ᶠ n : ℕ in atTop, g n ∈ closure (toWeakSpace ℝ E '' range f)
    exact .of_forall (fun n => subset_closure ⟨f n,mem_range_self n,rfl⟩)))
  refine ⟨(toWeakSpace ℝ E).symm a,atTop ⊓ Filter.comap g (𝓝 a),?_,inf_le_left,?_⟩
  · exact Filter.neBot_inf_comap_iff_map.mpr (by simpa only [MapClusterPt,ClusterPt,inf_comm] using ha)
  · simp only [(toWeakSpace ℝ E).apply_symm_apply]
    exact Filter.map_le_iff_le_comap.mpr inf_le_right
end CannonHilbert
namespace CannonHilbert
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma weak_real_eval_tendsto {ι : Type*} {l : Filter ι} {f : ι → E} {a : E}
    (ht : Tendsto (fun i => toWeakSpace ℝ E (f i)) l (𝓝 (toWeakSpace ℝ E a)))
    (A : E →L[ℝ] ℝ) : Tendsto (fun i => A (f i)) l (𝓝 (A a)) := by
  exact (WeakBilin.eval_continuous _ A).tendsto (toWeakSpace ℝ E a) |>.comp ht
lemma weak_complex_eval_tendsto {ι : Type*} {l : Filter ι} {f : ι → E} {a : E}
    (ht : Tendsto (fun i => toWeakSpace ℝ E (f i)) l (𝓝 (toWeakSpace ℝ E a)))
    (A : E →L[ℝ] ℂ) : Tendsto (fun i => A (f i)) l (𝓝 (A a)) := by
  have hre := weak_real_eval_tendsto ht (Complex.reCLM.comp A)
  have him := weak_real_eval_tendsto ht (Complex.imCLM.comp A)
  have h := ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  simpa only [ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    Function.comp_def,Complex.re_add_im] using h
variable [InnerProductSpace ℂ E]
lemma weak_inner_tendsto {ι : Type*} {l : Filter ι} {f : ι → E} {a : E}
    (ht : Tendsto (fun i => toWeakSpace ℝ E (f i)) l (𝓝 (toWeakSpace ℝ E a)))
    (v : E) : Tendsto (fun i => inner ℂ v (f i)) l (𝓝 (inner ℂ v a)) :=
  weak_complex_eval_tendsto ht ((innerSL ℂ v).restrictScalars ℝ)
theorem strong_weak_inner_tendsto {ι : Type*} {l : Filter ι} {f v : ι → E} {a b : E}
    (ht : Tendsto (fun i => toWeakSpace ℝ E (f i)) l (𝓝 (toWeakSpace ℝ E a)))
    (hv : Tendsto v l (𝓝 b)) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, ‖f i‖ ≤ B) :
    Tendsto (fun i => inner ℂ (v i) (f i)) l (𝓝 (inner ℂ b a)) := by
  have hz : Tendsto (fun i => ‖v i-b‖*‖B‖) l (𝓝 0) := by
    simpa using ((hv.sub_const b).norm.mul_const ‖B‖)
  have he : Tendsto (fun i => inner ℂ (v i-b) (f i)) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_) hz
    rw [Real.norm_of_nonneg hB]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))
  have hh := he.add (weak_inner_tendsto ht b)
  simpa only [inner_sub_left,sub_add_cancel,zero_add] using hh
end CannonHilbert
open MeasureTheory
open scoped ENNReal
namespace CannonHilbert
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
lemma dominated_toLp_zero {f : ℕ → X → ℂ} (hf : ∀ n, MemLp (f n) 2 ν)
    {g : X → ℂ} (hg : MemLp g 2 ν)
    (hb : ∀ n, ∀ᵐ x ∂ν, ‖f n x‖ ≤ ‖g x‖)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 0) := by
  have hb' : ∀ n, (fun x => ‖f n x‖ₑ ^ (2:ℝ)) ≤ᵐ[ν] (fun x => ‖g x‖ₑ ^ (2:ℝ)) := by
    intro n
    filter_upwards [hb n] with x hx
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr hx) (by norm_num)
  have hfin : (∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂ν) ≠ ⊤ := by
    exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num) hg.eLpNorm_lt_top).ne
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => ‖f n x‖ₑ ^ (2:ℝ)) atTop (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [hl] with x hx
    have hc : Continuous (fun t : ℝ≥0∞ => t^(2:ℝ)) := ENNReal.continuous_rpow_const
    simpa only [Function.comp_def,enorm, nnnorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)] using
      hc.continuousAt.tendsto.comp (ENNReal.tendsto_coe.mpr hx.nnnorm)
  have hi := tendsto_lintegral_of_dominated_convergence' _
    (fun n => (hf n).aestronglyMeasurable.enorm.pow_const (2:ℝ)) hb' hfin hlim
  have heLp : Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
    have hc : Continuous (fun t : ℝ≥0∞ => t^(1/2:ℝ)) := ENNReal.continuous_rpow_const
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hi
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf (0 : X → ℂ) (MemLp.zero : MemLp (0 : X → ℂ) 2 ν)).mpr
    (by simpa using heLp)
  simpa using h
lemma bounded_mul_memLp {μ ψ : X → ℂ} (hm : AEStronglyMeasurable μ ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖μ x‖ ≤ k) (hψ : MemLp ψ 2 ν) :
    MemLp (fun x => μ x*ψ x) 2 ν := by
  apply hψ.of_le_mul (c:=k) (hm.mul hψ.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change ‖μ x*ψ x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
lemma integral_mul_eq_inner (a : Lp ℂ 2 ν) {ψ : X → ℂ} (hψ : MemLp ψ 2 ν) :
    (∫ x, a x*ψ x ∂ν)=inner ℂ hψ.star.toLp a := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hψ.star.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply,hx,Pi.star_apply]
  change a x*ψ x=a x*star (star (ψ x))
  rw [star_star]
lemma weak_integral_test_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → Lp ℂ 2 ν} {a : Lp ℂ 2 ν}
    (ht : Tendsto (fun i => toWeakSpace ℝ (Lp ℂ 2 ν) (f i)) l
      (𝓝 (toWeakSpace ℝ (Lp ℂ 2 ν) a))) {ψ : X → ℂ} (hψ : MemLp ψ 2 ν) :
    Tendsto (fun i => ∫ x, f i x*ψ x ∂ν) l (𝓝 (∫ x, a x*ψ x ∂ν)) := by
  simp only [integral_mul_eq_inner _ hψ]
  exact weak_inner_tendsto ht hψ.star.toLp
lemma coefficient_test_strong_tendsto (μ : ℕ → X → ℂ) (m : X → ℂ)
    (hm : ∀ n, AEStronglyMeasurable (μ n) ν) (hm₀ : AEStronglyMeasurable m ν)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ n, ∀ᵐ x ∂ν, ‖μ n x‖ ≤ k)
    (hb₀ : ∀ᵐ x ∂ν, ‖m x‖ ≤ k)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => μ n x) atTop (𝓝 (m x)))
    {ψ : X → ℂ} (hψ : MemLp ψ 2 ν) :
    Tendsto (fun n => (bounded_mul_memLp (hm n) (hb n) hψ).star.toLp) atTop
      (𝓝 (bounded_mul_memLp hm₀ hb₀ hψ).star.toLp) := by
  let u (n : ℕ) : Lp ℂ 2 ν := (bounded_mul_memLp (hm n) (hb n) hψ).star.toLp
  let v : Lp ℂ 2 ν := (bounded_mul_memLp hm₀ hb₀ hψ).star.toLp
  have he (n : ℕ) : (u n-v : Lp ℂ 2 ν) =ᵐ[ν] fun x => star (μ n x*ψ x)-star (m x*ψ x) := by
    filter_upwards [Lp.coeFn_sub (u n) v,
      (bounded_mul_memLp (hm n) (hb n) hψ).star.coeFn_toLp,
      (bounded_mul_memLp hm₀ hb₀ hψ).star.coeFn_toLp] with x h1 h2 h3
    change (u n : X → ℂ) x=star (μ n x*ψ x) at h2
    change (v : X → ℂ) x=star (m x*ψ x) at h3
    simpa only [Pi.sub_apply,h2,h3] using h1
  have hd (n : ℕ) : ∀ᵐ x ∂ν, ‖(u n-v : Lp ℂ 2 ν) x‖ ≤ ‖((2*k:ℝ):ℂ)*ψ x‖ := by
    filter_upwards [he n,hb n,hb₀] with x hx h1 h2
    rw [hx,← star_sub,norm_star,← sub_mul,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤2*k)]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => (u n-v : Lp ℂ 2 ν) x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr he,ht] with x h1 h2
    simp only [h1]
    simpa using ((h2.mul_const (ψ x)).star.sub_const (star (m x*ψ x)))
  have hh := dominated_toLp_zero (fun n => Lp.memLp (u n-v))
    (hψ.const_mul ((2*k:ℝ):ℂ)) hd hl
  simp only [Lp.toLp_coeFn] at hh
  exact tendsto_sub_nhds_zero_iff.mp hh
lemma weak_moving_integral_test_tendsto {l : Filter ℕ} (hl : l ≤ atTop)
    {f : ℕ → Lp ℂ 2 ν} {a : Lp ℂ 2 ν}
    (hw : Tendsto (fun n => toWeakSpace ℝ (Lp ℂ 2 ν) (f n)) l
      (𝓝 (toWeakSpace ℝ (Lp ℂ 2 ν) a))) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ n, ‖f n‖ ≤ B)
    (μ : ℕ → X → ℂ) (m : X → ℂ)
    (hm : ∀ n, AEStronglyMeasurable (μ n) ν) (hm₀ : AEStronglyMeasurable m ν)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ n, ∀ᵐ x ∂ν, ‖μ n x‖ ≤ k)
    (hb₀ : ∀ᵐ x ∂ν, ‖m x‖ ≤ k)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => μ n x) atTop (𝓝 (m x)))
    {ψ : X → ℂ} (hψ : MemLp ψ 2 ν) :
    Tendsto (fun n => ∫ x, f n x*(μ n x*ψ x) ∂ν) l
      (𝓝 (∫ x, a x*(m x*ψ x) ∂ν)) := by
  simp only [integral_mul_eq_inner _ (bounded_mul_memLp (hm _) (hb _) hψ),
    integral_mul_eq_inner _ (bounded_mul_memLp hm₀ hb₀ hψ)]
  exact strong_weak_inner_tendsto hw
    ((coefficient_test_strong_tendsto μ m hm hm₀ hk hb hb₀ ht hψ).mono_left hl) hB hfB
end CannonHilbert
namespace CannonBeltrami
open CannonHilbert
theorem local_weak_beltrami_limit (F : ℕ → ℂ ≃ₜ ℂ) (G : ℂ → ℂ)
    (hf : ∀ n, ContDiff ℝ ∞ (F n : ℂ → ℂ))
    (hlocal : ∀ S : Set ℂ, IsCompact S → ∃ B : ℝ, 0 ≤ B ∧ ∀ n z, z ∈ S → ‖F n z‖ ≤ B)
    (hlim : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (G z)))
    {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ n z, ‖fderiv ℝ (F n : ℂ → ℂ) z‖^2 ≤ K*|(fderiv ℝ (F n : ℂ → ℂ) z).det|)
    (μ : ℕ → ℂ → ℂ) (m : ℂ → ℂ)
    (hm : ∀ n, AEStronglyMeasurable (μ n) volume) (hm₀ : AEStronglyMeasurable m volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ n z, ‖μ n z‖ ≤ k) (hb₀ : ∀ z, ‖m z‖ ≤ k)
    (hμ : ∀ᵐ z ∂volume, Tendsto (fun n => μ n z) atTop (𝓝 (m z)))
    (he : ∀ n z, partialBar (F n) z=μ n z*partialZ (F n) z)
    {S : Set ℂ} (hS : IsCompact S) :
    ∃ a : Lp ℂ 2 (volume.restrict S),
      ∀ φ : SchwartzMap ℂ ℂ, tsupport (φ : ℂ → ℂ) ⊆ S →
        (∫ z, G z*partialZ φ z)=-(∫ z in S, a z*φ z) ∧
        (∫ z, G z*partialBar φ z)=-(∫ z in S, a z*(m z*φ z)) := by
  let ν := volume.restrict S
  have hLp (n : ℕ) : MemLp (partialZ (F n)) 2 ν :=
    continuous_memLp_restrict_compact (contDiff_partials (hf n)).1.continuous hS
  let f (n : ℕ) : Lp ℂ 2 ν := (hLp n).toLp
  obtain ⟨B,hB,hbB⟩ := hlocal S hS
  let C := K*volume.real (closedBall (0:ℂ) B)+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (n : ℕ) : ‖f n‖ ≤ C :=
    smooth_partialZ_l2_bound (F n) (hf n) hS hK (hD n) (hbB n)
  obtain ⟨a,l,hl,hlTop,ha⟩ := bounded_weak_filter_limit f hbound
  let : l.NeBot := hl
  refine ⟨a,?_⟩
  intro φ hφS
  have hcφ : HasCompactSupport (φ : ℂ → ℂ) := hS.of_isClosed_subset (isClosed_tsupport _) hφS
  have hφ : MemLp (φ : ℂ → ℂ) 2 ν := continuous_memLp_restrict_compact φ.continuous hS
  have hφout (z : ℂ) (hz : z ∉ S) : φ z=0 := by
    by_contra hn
    exact hz (hφS (subset_tsupport _ hn))
  have htestZ := weak_integral_test_tendsto ha hφ
  have htestBar := weak_moving_integral_test_tendsto hlTop ha hC hbound μ m
    (fun n => (hm n).restrict) hm₀.restrict hk
    (fun n => .of_forall (hb n)) (.of_forall hb₀) (ae_restrict_of_ae hμ) hφ
  have hidZ (n : ℕ) : (∫ z in S, f n z*φ z)=(∫ z, partialZ (F n) z*φ z) := by
    calc
      _ = ∫ z in S, partialZ (F n) z*φ z := by
        apply integral_congr_ae
        filter_upwards [(hLp n).coeFn_toLp] with z hz
        rw [hz]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hφout z hz,mul_zero])
  have hidBar (n : ℕ) : (∫ z in S, f n z*(μ n z*φ z))=(∫ z, partialBar (F n) z*φ z) := by
    calc
      _ = ∫ z in S, partialBar (F n) z*φ z := by
        apply integral_congr_ae
        filter_upwards [(hLp n).coeFn_toLp] with z hz
        rw [hz,he]; ring
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hφout z hz,mul_zero])
  have hp := hasCompactSupport_partials hcφ
  have hz := compact_test_tendsto (fun n z => F n z) G (fun n => (F n).continuous)
    hlocal hlim (partialZ φ) (contDiff_partials φ.smooth').1.continuous hp.1
  have hb' := compact_test_tendsto (fun n z => F n z) G (fun n => (F n).continuous)
    hlocal hlim (partialBar φ) (contDiff_partials φ.smooth').2.continuous hp.2
  have hparts (n : ℕ) := smooth_partial_integration_by_parts (F n)
    ((hf n).of_le (by simp)) φ hcφ
  constructor
  · have ht : Tendsto (fun n => ∫ z, F n z*partialZ φ z) l (𝓝 (-(∫ z in S, a z*φ z))) := by
      simpa only [ν,hidZ, (hparts _).1] using htestZ.neg
    exact tendsto_nhds_unique (hz.mono_left hlTop) ht
  · have ht : Tendsto (fun n => ∫ z, F n z*partialBar φ z) l (𝓝 (-(∫ z in S, a z*(m z*φ z)))) := by
      simpa only [ν,hidBar, (hparts _).2] using htestBar.neg
    exact tendsto_nhds_unique (hb'.mono_left hlTop) ht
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


-- === MOD: OAI.Geometry.Cannon.Energy.ClopenNeighborhoodComponent ===
section
section
section
section
noncomputable section
section
section
section
section
open Set MeasureTheory
open scoped BigOperators
open Set Topology
namespace CannonContinuum
lemma clopen_neighborhood_of_component {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] (x : X) {U : Set X} (hU : IsOpen U)
    (hC : connectedComponent x ⊆ U) :
    ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ W ⊆ U := by
  let S := {s : Set X // IsClopen s ∧ x ∈ s}
  have hnull : Uᶜ ∩ ⋂ s : S, (s : Set X) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    exact disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff_subset.mpr hC)
  obtain ⟨T, hT⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun s : S => (s : Set X)) (fun s => s.property.1.isClosed)
    hnull
  refine ⟨⋂ s ∈ T, (s : Set X), isClopen_biInter_finset (fun s _ => s.property.1),
    mem_iInter₂.mpr (fun s _ => s.property.2), ?_⟩
  exact disjoint_compl_left_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr hT)
theorem component_meets_level {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (f : X → ℝ) (hf : Continuous f) (r : ℝ)
    (x : {z : X // r ≤ f z}) (hbelow : ∃ y : X, f y < r) :
    ∃ z ∈ connectedComponent x, f (z : X) = r := by
  let K : Set X := {z | r ≤ f z}
  have hK : IsClosed K := isClosed_le continuous_const hf
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  by_contra hn
  push Not at hn
  have hC : connectedComponent x ⊆ {z : K | r < f (z : X)} := by
    intro z hz
    exact lt_of_le_of_ne z.property (Ne.symm (hn z hz))
  obtain ⟨W, hW, hxW, hWU⟩ := clopen_neighborhood_of_component (X := K) x
    (isOpen_lt continuous_const (hf.comp continuous_subtype_val)) hC
  let V : Set X := Subtype.val '' W
  have hVc : IsClosed V := hK.isClosedMap_subtype_val W hW.isClosed
  have hVo : IsOpen V := by
    obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW.isOpen
    have hV : V = O ∩ {z | r < f z} := by
      ext z
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact ⟨by simpa only [← hOW, mem_preimage] using hz', hWU hz'⟩
      · rintro ⟨hzO, hzr⟩
        refine ⟨⟨z, show r ≤ f z from hzr.le⟩, ?_, rfl⟩
        simpa only [← hOW, mem_preimage] using hzO
    rw [hV]
    exact hO.inter (isOpen_lt continuous_const hf)
  have hVall : V = univ := (show IsClopen V from ⟨hVc, hVo⟩).eq_univ ⟨x, x, hxW, rfl⟩
  obtain ⟨y, hy⟩ := hbelow
  have hyV : y ∈ V := by rw [hVall]; trivial
  obtain ⟨z, hz, hzy⟩ := hyV
  have := z.property
  rw [hzy] at this
  exact (not_lt_of_ge this) hy
theorem stop_continuum {X : Type*} [MetricSpace X]
    {D : Set X} (hD : IsCompact D) (hconn : IsConnected D)
    {p x : X} {r : ℝ} (hx : x ∈ D) (hxr : r < dist x p)
    (hin : ∃ y ∈ D, dist y p < r) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ C ⊆ D ∧ x ∈ C ∧
      (∃ z ∈ C, dist z p = r) ∧ ∀ z ∈ C, r ≤ dist z p := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : PreconnectedSpace D := Subtype.preconnectedSpace hconn.isPreconnected
  let f : D → ℝ := fun z => dist (z : X) p
  have hf : Continuous f := continuous_subtype_val.dist continuous_const
  let K : Set D := {z | r ≤ f z}
  let xK : K := ⟨⟨x, hx⟩, hxr.le⟩
  have hK : IsClosed K := isClosed_le continuous_const hf
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hbelow : ∃ y : D, f y < r := by
    obtain ⟨y, hyD, hyr⟩ := hin
    exact ⟨⟨y, hyD⟩, hyr⟩
  obtain ⟨z, hz, hzr⟩ := component_meets_level f hf r xK hbelow
  let g : K → X := fun z => z.val.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  refine ⟨g '' connectedComponent xK, isClosed_connectedComponent.isCompact.image hg,
    isConnected_connectedComponent.image g hg.continuousOn, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact y.val.property
  · exact ⟨xK, mem_connectedComponent, rfl⟩
  · exact ⟨g z, ⟨z, hz, rfl⟩, hzr⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact y.property
end CannonContinuum
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Energy.StopInside ===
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
namespace CannonContinuum
theorem stop_inside {X : Type*} [MetricSpace X]
    {D : Set X} (hD : IsCompact D) (hconn : IsConnected D)
    {p x : X} {r : ℝ} (hx : x ∈ D) (hxr : dist x p < r)
    (hout : ∃ y ∈ D, r < dist y p) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ C ⊆ D ∧ x ∈ C ∧
      (∃ z ∈ C, dist z p = r) ∧ ∀ z ∈ C, dist z p ≤ r := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : PreconnectedSpace D := Subtype.preconnectedSpace hconn.isPreconnected
  let f : D → ℝ := fun z => -dist (z : X) p
  have hf : Continuous f := (continuous_subtype_val.dist continuous_const).neg
  let K : Set D := {z | -r ≤ f z}
  let xK : K := ⟨⟨x,hx⟩,neg_le_neg hxr.le⟩
  have hK : IsClosed K := isClosed_le continuous_const hf
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hbelow : ∃ y : D, f y < -r := by
    obtain ⟨y,hy,hyr⟩ := hout
    exact ⟨⟨y,hy⟩,neg_lt_neg hyr⟩
  obtain ⟨z,hz,hzr⟩ := component_meets_level f hf (-r) xK hbelow
  let g : K → X := fun z => z.val.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  refine ⟨g '' connectedComponent xK,isClosed_connectedComponent.isCompact.image hg,
    isConnected_connectedComponent.image g hg.continuousOn,?_,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact y.val.property
  · exact ⟨xK,mem_connectedComponent,rfl⟩
  · refine ⟨g z,⟨z,hz,rfl⟩,?_⟩
    exact neg_injective hzr
  · rintro _ ⟨y,hy,rfl⟩
    exact neg_le_neg_iff.mp y.property
end CannonContinuum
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


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.Plane ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
namespace CannonFiniteFaces
theorem finite_components_of_dense_regions {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {V : Set X} (hV : IsOpen V)
    {ι : Type*} [Finite ι] (S : ι → Set X)
    (hS : ∀ i, S i⊆V) (hc : ∀ i, IsPreconnected (S i))
    (hd : Dense (⋃ i, S i)) : Finite (ConnectedComponents V) := by
  classical
  let _ : LocallyConnectedSpace V := hV.locallyConnectedSpace
  let f : V → ConnectedComponents V := ConnectedComponents.mk
  have hf : Continuous f := ConnectedComponents.continuous_coe
  let U : ι → Set V := fun i => Subtype.val ⁻¹' S i
  have hUi (i : ι) : IsPreconnected (U i) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have he : Subtype.val '' U i=S i := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x,hS i hx⟩,hx,rfl⟩
    rw [he]
    exact hc i
  have hfi (i : ι) : (f '' U i).Finite :=
    ((hUi i).image f hf.continuousOn).subsingleton.finite
  have hfin : (f '' (⋃ i, U i)).Finite := by
    rw [image_iUnion]
    exact finite_iUnion hfi
  have hden : Dense (⋃ i, U i) := by
    have hh := hd.preimage hV.isOpenMap_subtype_val
    simpa only [preimage_iUnion] using hh
  have hdenf : Dense (f '' (⋃ i, U i)) :=
    ConnectedComponents.surjective_coe.denseRange.dense_image hf hden
  have he : f '' (⋃ i, U i)=univ := hfin.isClosed.closure_eq.symm.trans hdenf.closure_eq
  exact finite_univ_iff.mp (he ▸ hfin)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma nonzero_functional_surjective (f : E →L[ℝ] ℝ) (hf : f≠0) :
    Function.Surjective f := by
  obtain ⟨v,hv⟩ : ∃ v, f v≠0 := by
    by_contra hn
    push Not at hn
    apply hf
    ext v
    exact hn v
  intro y
  refine ⟨(y/f v) • v,?_⟩
  simp only [map_smul,smul_eq_mul]
  exact div_mul_cancel₀ y hv
theorem hyperplane_chambers {ι : Type*} [Finite ι]
    (f : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (hf : ∀ i, f i≠0) :
    ∃ S : (ι → Bool) → Set E,
      (∀ s, Convex ℝ (S s)) ∧ Dense (⋃ s, S s) ∧
      (∀ s, S s⊆{x | ∀ i, f i x≠c i}) := by
  classical
  let S : (ι → Bool) → Set E := fun s => ⋂ i,
    if s i=true then {x | c i<f i x} else {x | f i x<c i}
  have hconv (s : ι → Bool) : Convex ℝ (S s) := by
    apply convex_iInter
    intro i
    split_ifs
    · exact (convex_Ioi (c i)).linear_preimage (f i).toLinearMap
    · exact (convex_Iio (c i)).linear_preimage (f i).toLinearMap
  have heq : (⋃ s, S s)={x | ∀ i, f i x≠c i} := by
    ext x
    constructor
    · intro hx i
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      have hh := mem_iInter.mp hs i
      split_ifs at hh with h
      · exact ne_of_gt hh
      · exact ne_of_lt hh
    · intro hx
      refine mem_iUnion.mpr ⟨fun i => decide (c i<f i x),?_⟩
      apply mem_iInter.mpr
      intro i
      dsimp
      split_ifs with hi
      · exact of_decide_eq_true hi
      · have hh : ¬c i<f i x := by simpa using hi
        exact lt_of_le_of_ne (le_of_not_gt hh) (hx i)
  have hopen (i : ι) : IsOpen {x | f i x≠c i} :=
    isOpen_compl_singleton.preimage (f i).continuous
  have hdense (i : ι) : Dense {x | f i x≠c i} :=
    (dense_compl_singleton (c i)).preimage
      ((f i).isOpenMap (nonzero_functional_surjective (f i) (hf i)))
  have hden : Dense {x | ∀ i, f i x≠c i} := by
    have hh := dense_iInter_of_isOpen hopen hdense
    simpa only [mem_iInter,ofPred_forall] using hh
  refine ⟨S,hconv,heq ▸ hden,?_⟩
  intro s
  rw [←heq]
  exact subset_iUnion S s
theorem finite_components_hyperplane_support {K : Set E} (hK : IsClosed K)
    {ι : Type*} [Finite ι] (f : ι → E →L[ℝ] ℝ) (c : ι → ℝ)
    (hf : ∀ i, f i≠0) (hs : K⊆⋃ i, {x | f i x=c i}) :
    Finite (ConnectedComponents (Kᶜ : Set E)) := by
  obtain ⟨S,hconv,hden,havoid⟩ := hyperplane_chambers f c hf
  apply finite_components_of_dense_regions hK.isOpen_compl S _
    (fun s => (hconv s).isPreconnected) hden
  intro s x hx hxK
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hxK)
  exact havoid s hx i hi
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
theorem segment_supporting_line (a b : Plane) :
    ∃ f : Plane →L[ℝ] ℝ, f≠0 ∧ segment ℝ a b⊆{x | f x=f a} := by
  classical
  let x₀ : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let x₁ : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  by_cases hd : b 0=a 0
  · refine ⟨x₀,?_,?_⟩
    · intro h
      have hh := congrArg (fun f : Plane →L[ℝ] ℝ => f (EuclideanSpace.single 0 1)) h
      norm_num [x₀] at hh
    · have hcv : Convex ℝ {x | x₀ x=x₀ a} :=
        (convex_singleton (x₀ a)).linear_preimage x₀.toLinearMap
      exact hcv.segment_subset rfl hd
  · let f := x₁-((b 1-a 1)/(b 0-a 0)) • x₀
    refine ⟨f,?_,?_⟩
    · intro h
      have hh := congrArg (fun f : Plane →L[ℝ] ℝ => f (EuclideanSpace.single 1 1)) h
      norm_num [f,x₀,x₁,PiLp.single_apply] at hh
    · have hab : f b=f a := by
        change b 1-((b 1-a 1)/(b 0-a 0))*b 0=a 1-((b 1-a 1)/(b 0-a 0))*a 0
        have hn : b 0-a 0≠0 := sub_ne_zero.mpr hd
        field_simp [hn]
        ring
      have hcv : Convex ℝ {x | f x=f a} :=
        (convex_singleton (f a)).linear_preimage f.toLinearMap
      exact hcv.segment_subset rfl hab
theorem finite_components_segment_support {K : Set Plane} (hK : IsClosed K)
    (P : Finset (Plane×Plane)) (hs : K⊆⋃ p∈P, segment ℝ p.1 p.2) :
    Finite (ConnectedComponents (Kᶜ : Set Plane)) := by
  classical
  choose f hf hseg using fun p : P => segment_supporting_line p.val.1 p.val.2
  apply finite_components_hyperplane_support hK f (fun p => f p p.val.1) hf
  intro x hx
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨⟨p,hp⟩,hseg ⟨p,hp⟩ hxp⟩
theorem finite_components_chart_support {X : Type*} [TopologicalSpace X]
    [T2Space X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    (e : Plane → X) (he : IsOpenEmbedding e) (p : X) (heR : range e={p}ᶜ)
    {K : Set X} (hK : IsClosed K) (P : Finset (Plane×Plane))
    (hs : K⊆e '' (⋃ q∈P, segment ℝ q.1 q.2)) :
    Finite (ConnectedComponents (Kᶜ : Set X)) := by
  classical
  choose f hf hseg using fun q : P => segment_supporting_line q.val.1 q.val.2
  obtain ⟨S,hconv,hden,havoid⟩ := hyperplane_chambers f (fun q => f q q.val.1) hf
  have hsub (s : P → Bool) : e '' S s⊆Kᶜ := by
    rintro _ ⟨x,hx,rfl⟩ hxK
    obtain ⟨y,hy,hexy⟩ := hs hxK
    have hey : y=x := he.injective hexy
    subst y
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hy
    exact havoid s hx ⟨q,hq⟩ (hseg ⟨q,hq⟩ hxq)
  have hde : DenseRange e := by
    change Dense (range e)
    rw [heR,dense_compl_singleton_iff_not_open]
    intro hopen
    have hall : ({p} : Set X)=univ :=
      (show IsClopen ({p} : Set X) from ⟨isClosed_singleton,hopen⟩).eq_univ
        (singleton_nonempty p)
    have hep : e 0=p := mem_singleton_iff.mp (hall.symm ▸ mem_univ (e 0))
    have hn : e 0∈({p}ᶜ : Set X) := heR ▸ mem_range_self 0
    exact hn (mem_singleton_iff.mpr hep)
  apply finite_components_of_dense_regions hK.isOpen_compl (fun s => e '' S s)
    hsub (fun s => (hconv s).isPreconnected.image e he.continuous.continuousOn)
  rw [←image_iUnion]
  exact hde.dense_image he.continuous hden
end CannonFiniteFaces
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


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryHomeomorph ===
section
section
section
section
section
section
section
noncomputable section
noncomputable section
open Set Topology
noncomputable section
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) (hthin : D.ThinTriangles)
local instance : Setoid (BasedRay D) := raySetoid D
include hthin in
lemma translated_relation_closed (g : G) :
    IsClosed {p : BasedRay D × BasedRay D |
      Asymptotic D p.2.val (fun n => g*p.1.val n)} := by
  obtain ⟨δ,hδ⟩ := hthin
  have he : {p : BasedRay D × BasedRay D |
      Asymptotic D p.2.val (fun n => g*p.1.val n)} =
      ⋂ n : ℕ, {p | D.graph.dist (p.2.val n) (g*p.1.val n) ≤ 3*D.graph.dist 1 g + 4*δ} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hp
      have hh := CannonGraph.asymptotic_rays_different_bases_uniform D.connected
        (CannonGraph.finite_cayley_neighbors D.generators) hδ p.2.val
        (fun n => g*p.1.val n) p.2.property.2
        (fun i j => (D.dist_mul_left g _ _).trans (p.1.property.2 i j)) hp
      simpa only [p.1.property.1, p.2.property.1, mul_one, CayleyData.graph] using hh
    · intro hp
      exact ⟨_,hp⟩
  rw [he]
  apply isClosed_iInter
  intro n
  have h₁ : Continuous (fun p : BasedRay D × BasedRay D => p.2.val n) :=
    (continuous_apply n).comp (continuous_subtype_val.comp continuous_snd)
  have h₂ : Continuous (fun p : BasedRay D × BasedRay D => g*p.1.val n) :=
    (continuous_of_discreteTopology : Continuous (fun x : G => g*x)).comp
      ((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst))
  exact (isClosed_discrete {k : ℕ | k ≤ 3*D.graph.dist 1 g + 4*δ}).preimage
    ((continuous_of_discreteTopology : Continuous (fun p : G × G => D.graph.dist p.1 p.2)).comp
      (h₁.prodMk h₂))
lemma boundaryTranslate_graph_closed (g : G) :
    IsClosed {p : Boundary D × Boundary D | boundaryTranslate D hthin g p.1 = p.2} := by
  let _ : T2Space (Boundary D) := boundary_t2Space D hthin
  let _ : T2Space (Quotient (raySetoid D)) := boundary_t2Space D hthin
  let _ : T2Space (Quotient (inferInstance : Setoid (BasedRay D))) := boundary_t2Space D hthin
  have he : {p : Boundary D × Boundary D | boundaryTranslate D hthin g p.1 = p.2} =
      Prod.map (Quotient.mk' : BasedRay D → Boundary D) Quotient.mk' ''
      {p : BasedRay D × BasedRay D | Asymptotic D p.2.val (fun n => g*p.1.val n)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨r,hr⟩ := Quotient.mk'_surjective p.1
      obtain ⟨s,hs⟩ := Quotient.mk'_surjective p.2
      have hq : (raySetoid D).r (translateRay D hthin g r) s := by
        apply Quotient.exact
        change boundaryTranslate D hthin g (Quotient.mk' r) = Quotient.mk' s
        rw [hr, hs]
        exact hp
      refine ⟨(r,s),?_,Prod.ext hr hs⟩
      exact Asymptotic.trans D (Asymptotic.symm D hq) (translateRay_spec D hthin g r)
    · rintro ⟨⟨r,s⟩,hrs,rfl⟩
      exact Quotient.sound (Asymptotic.trans D (translateRay_spec D hthin g r)
        (Asymptotic.symm D hrs))
  rw [he]
  exact ((translated_relation_closed D hthin g).isCompact.image
    (continuous_quotient_mk'.prodMap continuous_quotient_mk')).isClosed
lemma boundaryTranslate_continuous (g : G) : Continuous (boundaryTranslate D hthin g) := by
  apply continuous_iff_isClosed.mpr
  intro F hF
  have he : boundaryTranslate D hthin g ⁻¹' F =
      Prod.fst '' ({p : Boundary D × Boundary D | boundaryTranslate D hthin g p.1 = p.2} ∩
        (Set.univ ×ˢ F)) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x,boundaryTranslate D hthin g x),⟨rfl,trivial,hx⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hxy,_,hy⟩,rfl⟩
      change boundaryTranslate D hthin g x ∈ F
      change boundaryTranslate D hthin g x = y at hxy
      rwa [hxy]
  rw [he]
  exact isClosedMap_fst_of_compactSpace _
    ((boundaryTranslate_graph_closed D hthin g).inter (isClosed_univ.prod hF))
public def boundaryHomeomorph (g : G) : Boundary D ≃ₜ Boundary D where
  toFun := boundaryTranslate D hthin g
  invFun := boundaryTranslate D hthin g⁻¹
  left_inv x := by
    rw [← boundaryTranslate_mul, inv_mul_cancel, boundaryTranslate_one]
  right_inv x := by
    rw [← boundaryTranslate_mul, mul_inv_cancel, boundaryTranslate_one]
  continuous_toFun := boundaryTranslate_continuous D hthin g
  continuous_invFun := boundaryTranslate_continuous D hthin g⁻¹
public def boundaryAction : G →* (Boundary D ≃ₜ Boundary D) where
  toFun := boundaryHomeomorph D hthin
  map_one' := by
    ext x
    exact boundaryTranslate_one D hthin x
  map_mul' g h := by
    ext x
    exact boundaryTranslate_mul D hthin g h x
end CannonRelease
namespace CannonGraph
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
public def product2 (o x y : V) : ℕ := G.dist o x + G.dist o y - G.dist x y
lemma product2_add_dist (hG : G.Connected) (o x y : V) :
    product2 (G := G) o x y + G.dist x y = G.dist o x + G.dist o y := by
  apply Nat.sub_add_cancel
  have := @Connected.dist_triangle _ G x o y hG
  rwa [SimpleGraph.dist_comm (u := x) (v := o)] at this
lemma product2_le_twice_left (hG : G.Connected) (o x y : V) :
    product2 (G := G) o x y ≤ 2*G.dist o x := by
  have h := product2_add_dist hG o x y
  have h' := @Connected.dist_triangle _ G o x y hG
  omega
lemma product2_comm (o x y : V) : product2 (G := G) o x y = product2 (G := G) o y x := by
  simp only [product2, SimpleGraph.dist_comm (u := x) (v := y), Nat.add_comm]
lemma product2_le_twice_right (hG : G.Connected) (o x y : V) :
    product2 (G := G) o x y ≤ 2*G.dist o y := by
  rw [product2_comm]
  exact product2_le_twice_left hG o y x
theorem product2_hyperbolic (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    (o x y z : V) :
    min (product2 (G := G) o x y) (product2 (G := G) o y z) ≤
      product2 (G := G) o x z + 8*δ+6 := by
  let m := min (product2 (G := G) o x y) (product2 (G := G) o y z)
  by_cases hm : m ≤ 2*δ+2
  · change m ≤ _
    omega
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist o x
  obtain ⟨q,hq⟩ := hG.exists_walk_length_eq_dist o y
  obtain ⟨r,hr⟩ := hG.exists_walk_length_eq_dist o z
  let k := m/2-δ-1
  have hm₁ : m ≤ product2 (G := G) o x y := min_le_left _ _
  have hm₂ : m ≤ product2 (G := G) o y z := min_le_right _ _
  have hk : 2*k+2*δ < m := by dsimp [k]; omega
  have hkp : k ≤ p.length := by
    have := product2_le_twice_left hG o x y
    dsimp [k]; omega
  have hkq : k ≤ q.length := by
    have := product2_le_twice_right hG o x y
    dsimp [k]; omega
  have hkr : k ≤ r.length := by
    have := product2_le_twice_right hG o y z
    dsimp [k]; omega
  have hxy := product2_add_dist hG o x y
  have hyz := product2_add_dist hG o y z
  have h₁ := fellow_travel_below_product hG hthin p q hp hq hkp hkq (by omega)
  have h₂ := fellow_travel_below_product hG hthin q r hq hr hkq hkr (by omega)
  have hpx := getVert_end_dist hG p hp hkp
  have hrz := getVert_end_dist hG r hr hkr
  have h₃ := @Connected.dist_triangle _ G (p.getVert k) (q.getVert k) (r.getVert k) hG
  have h₄ := @Connected.dist_triangle _ G x (p.getVert k) (r.getVert k) hG
  have h₅ := @Connected.dist_triangle _ G x (r.getVert k) z hG
  rw [SimpleGraph.dist_comm (u := x) (v := p.getVert k)] at h₄
  have hxz := product2_add_dist hG o x z
  change m ≤ _
  dsimp [k] at *
  omega
lemma product2_ray_mono (hG : G.Connected) (r s : ℕ → V)
    (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j)
    (hs : ∀ i j, G.dist (s i) (s j) = Nat.dist i j) (h₀ : r 0 = s 0) :
    Monotone (fun n => product2 (G := G) (r 0) (r n) (s n)) := by
  intro i j hij
  have h₁ := @Connected.dist_triangle _ G (r j) (r i) (s i) hG
  have h₂ := @Connected.dist_triangle _ G (r j) (s i) (s j) hG
  rw [hr] at h₁
  rw [hs] at h₂
  have hi := product2_add_dist hG (r 0) (r i) (s i)
  have hj := product2_add_dist hG (r 0) (r j) (s j)
  have hi₀ : G.dist (r 0) (s i) = i := by
    simpa only [h₀, Nat.dist_zero_left] using hs 0 i
  have hj₀ : G.dist (r 0) (s j) = j := by
    simpa only [h₀, Nat.dist_zero_left] using hs 0 j
  rw [hr, hi₀] at hi
  rw [hr, hj₀] at hj
  simp only [Nat.dist_zero_left, Nat.dist_eq_sub_of_le hij,
    Nat.dist_eq_sub_of_le_right hij] at *
  omega
end CannonGraph
namespace CannonVisual
open SimpleGraph Filter Topology
open scoped Topology NNReal
variable {V : Type*} {G : SimpleGraph V} {o : V}
public abbrev Ray (G : SimpleGraph V) (o : V) :=
  {r : ℕ → V // r 0 = o ∧ ∀ i j, G.dist (r i) (r j) = Nat.dist i j}
public noncomputable def decay (ε : ℝ) (r s : Ray G o) (n : ℕ) : ℝ≥0 :=
  ⟨Real.exp (-ε * (CannonGraph.product2 (G := G) o (r.val n) (s.val n))), (Real.exp_pos _).le⟩
public noncomputable def preDist (ε : ℝ) (r s : Ray G o) : ℝ≥0 := ⨅ n : ℕ, decay ε r s n
lemma preDist_le_decay (ε : ℝ) (r s : Ray G o) (n : ℕ) :
    preDist ε r s ≤ decay ε r s n := ciInf_le (OrderBot.bddBelow _) n
lemma decay_comm (ε : ℝ) (r s : Ray G o) (n : ℕ) : decay ε r s n = decay ε s r n := by
  apply NNReal.coe_injective
  change Real.exp _ = Real.exp _
  rw [CannonGraph.product2_comm (o := o) (x := r.val n) (y := s.val n)]
lemma preDist_comm (ε : ℝ) (r s : Ray G o) : preDist ε r s = preDist ε s r := by
  simp only [preDist, decay_comm ε r s]
lemma decay_antitone (hG : G.Connected) {ε : ℝ} (hε : 0 ≤ ε) (r s : Ray G o) :
    Antitone (decay ε r s) := by
  intro i j hij
  change Real.exp (-ε * (CannonGraph.product2 (G := G) o (r.val j) (s.val j))) ≤
    Real.exp (-ε * (CannonGraph.product2 (G := G) o (r.val i) (s.val i)))
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hε)
  have h := CannonGraph.product2_ray_mono hG r.val s.val r.property.2 s.property.2
    (r.property.1.trans s.property.1.symm) hij
  rw [r.property.1] at h
  exact_mod_cast h
lemma product2_self (r : Ray G o) (n : ℕ) :
    CannonGraph.product2 (G := G) o (r.val n) (r.val n) = 2*n := by
  have hr := r.property.2 0 n
  rw [r.property.1] at hr
  simp only [CannonGraph.product2, SimpleGraph.dist_self, Nat.sub_zero, hr, Nat.dist_zero_left]
  omega
lemma preDist_self {ε : ℝ} (hε : 0 < ε) (r : Ray G o) : preDist ε r r = 0 := by
  apply NNReal.coe_injective
  let f : ℕ → ℝ := fun n => Real.exp (-(2*ε) * (n : ℝ))
  have ht : Tendsto f atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2*ε)
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hb : ∀ n, (preDist ε r r : ℝ) ≤ f n := by
    intro n
    have h := preDist_le_decay ε r r n
    change (preDist ε r r : ℝ) ≤ Real.exp (-ε * (CannonGraph.product2 (G := G) o (r.val n) (r.val n))) at h
    rw [product2_self, Nat.cast_mul, Nat.cast_ofNat] at h
    simpa only [f, neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using h
  have hh : (preDist ε r r : ℝ) ≤ 0 := ge_of_tendsto ht (Filter.Eventually.of_forall hb)
  exact le_antisymm hh (NNReal.coe_nonneg _)
end CannonVisual
namespace CannonVisual
open SimpleGraph Filter Topology
open scoped Topology NNReal
variable {V : Type*} {G : SimpleGraph V} {o : V}
lemma exp_neg_mul_min {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) :
    Real.exp (-ε * min a b) = max (Real.exp (-ε*a)) (Real.exp (-ε*b)) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hε))
  · rw [min_eq_right h, max_eq_right]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hε))
lemma product2_four (hG : G.Connected) {δ : ℕ} (hthin : CannonGraph.Thin G δ)
    (o x₁ x₂ x₃ x₄ : V) :
    min (CannonGraph.product2 (G := G) o x₁ x₂)
      (min (CannonGraph.product2 (G := G) o x₂ x₃) (CannonGraph.product2 (G := G) o x₃ x₄)) ≤
      CannonGraph.product2 (G := G) o x₁ x₄ + 2*(8*δ+6) := by
  have h₁ := CannonGraph.product2_hyperbolic hG hthin o x₁ x₂ x₄
  have h₂ := CannonGraph.product2_hyperbolic hG hthin o x₂ x₃ x₄
  omega
lemma decay_four (hG : G.Connected) {δ : ℕ} (hthin : CannonGraph.Thin G δ)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : Real.exp (ε * (2*(8*δ+6) : ℕ)) ≤ 2)
    (r₁ r₂ r₃ r₄ : Ray G o) (n : ℕ) :
    decay ε r₁ r₄ n ≤ 2 * max (decay ε r₁ r₂ n) (max (decay ε r₂ r₃ n) (decay ε r₃ r₄ n)) := by
  let p₁₂ : ℝ := CannonGraph.product2 (G := G) o (r₁.val n) (r₂.val n)
  let p₂₃ : ℝ := CannonGraph.product2 (G := G) o (r₂.val n) (r₃.val n)
  let p₃₄ : ℝ := CannonGraph.product2 (G := G) o (r₃.val n) (r₄.val n)
  let p₁₄ : ℝ := CannonGraph.product2 (G := G) o (r₁.val n) (r₄.val n)
  have hp : min p₁₂ (min p₂₃ p₃₄) ≤ p₁₄ + (2*(8*δ+6) : ℕ) := by
    dsimp [p₁₂, p₂₃, p₃₄, p₁₄]
    exact_mod_cast product2_four hG hthin o (r₁.val n) (r₂.val n) (r₃.val n) (r₄.val n)
  have hh : -ε*p₁₄ ≤ ε*(2*(8*δ+6) : ℕ) + -ε * min p₁₂ (min p₂₃ p₃₄) := by
    nlinarith
  have hh' := Real.exp_le_exp.mpr hh
  rw [Real.exp_add, exp_neg_mul_min hε, exp_neg_mul_min hε] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right hsmall (by positivity))
lemma tendsto_decay (hG : G.Connected) {ε : ℝ} (hε : 0 ≤ ε) (r s : Ray G o) :
    Tendsto (decay ε r s) atTop (𝓝 (preDist ε r s)) :=
  tendsto_atTop_ciInf (decay_antitone hG hε r s) (OrderBot.bddBelow _)
lemma preDist_four (hG : G.Connected) {δ : ℕ} (hthin : CannonGraph.Thin G δ)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : Real.exp (ε * (2*(8*δ+6) : ℕ)) ≤ 2)
    (r₁ r₂ r₃ r₄ : Ray G o) :
    preDist ε r₁ r₄ ≤ 2 * max (preDist ε r₁ r₂) (max (preDist ε r₂ r₃) (preDist ε r₃ r₄)) := by
  apply le_of_tendsto_of_tendsto (tendsto_decay hG hε r₁ r₄)
    (((tendsto_decay hG hε r₁ r₂).max ((tendsto_decay hG hε r₂ r₃).max
      (tendsto_decay hG hε r₃ r₄))).const_mul 2)
  exact Filter.Eventually.of_forall (decay_four hG hthin hε hsmall r₁ r₂ r₃ r₄)
public noncomputable def visualExponent (δ : ℕ) : ℝ := Real.log 2 / (2*(8*δ+6) : ℕ)
lemma visualExponent_pos (δ : ℕ) : 0 < visualExponent δ := by
  unfold visualExponent
  apply div_pos (Real.log_pos (by norm_num))
  positivity
lemma visualExponent_small (δ : ℕ) : Real.exp (visualExponent δ * (2*(8*δ+6) : ℕ)) ≤ 2 := by
  have h : ((2*(8*δ+6) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [visualExponent, div_mul_cancel₀ _ h, Real.exp_log (by norm_num : (0:ℝ)<2)]
public noncomputable abbrev rayPseudoMetric (δ : ℕ) : PseudoMetricSpace (Ray G o) :=
  PseudoMetricSpace.ofPreNNDist (preDist (visualExponent δ))
    (preDist_self (visualExponent_pos δ)) (preDist_comm (visualExponent δ))
lemma visual_distance_le (δ : ℕ) (r s : Ray G o) :
    @dist _ (rayPseudoMetric (G := G) (o := o) δ).toDist r s ≤ preDist (visualExponent δ) r s :=
  PseudoMetricSpace.dist_ofPreNNDist_le _ _ _ _ _
lemma preDist_le_twice_visual_distance (hG : G.Connected) {δ : ℕ} (hthin : CannonGraph.Thin G δ)
    (r s : Ray G o) :
    (preDist (visualExponent δ) r s : ℝ) ≤ 2 * @dist _ (rayPseudoMetric δ).toDist r s :=
  PseudoMetricSpace.le_two_mul_dist_ofPreNNDist _ _ _
    (preDist_four hG hthin (visualExponent_pos δ).le (visualExponent_small δ)) _ _
end CannonVisual
namespace CannonVisual
open SimpleGraph Filter Topology CannonGraph
open scoped Topology NNReal
variable {V : Type*} {G : SimpleGraph V} {o : V}
lemma product2_ray_sum (hG : G.Connected) (r s : Ray G o) (n : ℕ) :
    product2 (G := G) o (r.val n) (s.val n) + G.dist (r.val n) (s.val n) = 2*n := by
  have hr := r.property.2 0 n
  have hs := s.property.2 0 n
  rw [r.property.1, Nat.dist_zero_left] at hr
  rw [s.property.1, Nat.dist_zero_left] at hs
  simpa only [hr, hs, two_mul] using product2_add_dist hG o (r.val n) (s.val n)
lemma product2_le_of_separated (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    (r s : Ray G o) {k : ℕ} (hsep : 2*δ < G.dist (r.val k) (s.val k)) (n : ℕ) :
    product2 (G := G) o (r.val n) (s.val n) ≤ 2*k+2*δ := by
  by_cases hk : k ≤ n
  · by_contra hn
    let p := raySegment r.val r.property.2 n
    let q := (raySegment s.val s.property.2 n).copy
      (s.property.1.trans r.property.1.symm) rfl
    have hp : p.length = G.dist (r.val 0) (r.val n) := by
      simp [p, r.property.2, Nat.dist]
    have hq : q.length = G.dist (r.val 0) (s.val n) := by
      have h := s.property.2 0 n
      rw [s.property.1] at h
      simpa [q, r.property.1, Nat.dist] using h.symm
    have hkp : k ≤ p.length := by simpa [p] using hk
    have hkq : k ≤ q.length := by simpa [q] using hk
    have hsum := product2_ray_sum hG r s n
    have hnear := fellow_travel_below_product hG hthin p q hp hq hkp hkq (by
      rw [r.property.2, r.property.1]
      have hs := s.property.2 0 n
      rw [s.property.1, Nat.dist_zero_left] at hs
      rw [hs, Nat.dist_zero_left]
      omega)
    have hnear' : G.dist (r.val k) (s.val k) ≤ 2*δ := by
      simpa only [p, q, Walk.getVert_copy, raySegment_getVert _ _ hk] using hnear
    omega
  · have hp := product2_le_twice_left hG o (r.val n) (s.val n)
    have hr := r.property.2 0 n
    rw [r.property.1, Nat.dist_zero_left] at hr
    rw [hr] at hp
    omega
lemma preDist_pos_of_separated (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    {ε : ℝ} (hε : 0 ≤ ε) (r s : Ray G o) {k : ℕ}
    (hsep : 2*δ < G.dist (r.val k) (s.val k)) : 0 < preDist ε r s := by
  let a : ℝ≥0 := ⟨Real.exp (-ε*(2*k+2*δ : ℕ)), (Real.exp_pos _).le⟩
  have ha : 0 < a := Real.exp_pos _
  refine ha.trans_le (le_ciInf fun n => ?_)
  change Real.exp _ ≤ Real.exp _
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hε)
  exact_mod_cast product2_le_of_separated hG hthin r s hsep n
lemma tendsto_exp_linear {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Real.exp (-(2*ε)*(n:ℝ))) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2*ε)
      (tendsto_natCast_atTop_atTop (R := ℝ)))
lemma preDist_zero_of_bounded (hG : G.Connected) {ε : ℝ} (hε : 0 < ε)
    (r s : Ray G o) (hbounded : ∃ C : ℕ, ∀ n, G.dist (r.val n) (s.val n) ≤ C) :
    preDist ε r s = 0 := by
  obtain ⟨C,hC⟩ := hbounded
  apply NNReal.coe_injective
  have hb : ∀ n : ℕ, (preDist ε r s : ℝ) ≤ Real.exp (ε*C) * Real.exp (-(2*ε)*(n:ℝ)) := by
    intro n
    have hp := product2_ray_sum hG r s n
    have hpn : (product2 (G := G) o (r.val n) (s.val n) : ℝ) + (C : ℝ) ≥ 2*(n:ℝ) := by
      exact_mod_cast (show 2*n ≤ product2 (G := G) o (r.val n) (s.val n)+C by have := hC n; omega)
    have hh : -ε*(product2 (G := G) o (r.val n) (s.val n) : ℝ) ≤ ε*C + -(2*ε)*(n:ℝ) := by
      nlinarith
    have hle : (preDist ε r s : ℝ) ≤ (decay ε r s n : ℝ) := preDist_le_decay ε r s n
    exact hle.trans (by
      change Real.exp _ ≤ _
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hh)
  have ht := Filter.Tendsto.const_mul (Real.exp (ε*C)) (tendsto_exp_linear hε)
  simp only [mul_zero] at ht
  exact le_antisymm (ge_of_tendsto ht (Filter.Eventually.of_forall hb)) (NNReal.coe_nonneg _)
theorem preDist_zero_iff_bounded (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    {ε : ℝ} (hε : 0 < ε) (r s : Ray G o) :
    preDist ε r s = 0 ↔ ∃ C : ℕ, ∀ n, G.dist (r.val n) (s.val n) ≤ C := by
  constructor
  · intro h
    refine ⟨2*δ,fun n => ?_⟩
    by_contra hn
    have hp := preDist_pos_of_separated hG hthin hε.le r s (Nat.lt_of_not_ge hn)
    rw [h] at hp
    exact (lt_irrefl _ hp)
  · exact preDist_zero_of_bounded hG hε r s
theorem visual_distance_zero_iff_bounded (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    (r s : Ray G o) :
    @dist _ (rayPseudoMetric δ).toDist r s = 0 ↔
      ∃ C : ℕ, ∀ n, G.dist (r.val n) (s.val n) ≤ C := by
  rw [← preDist_zero_iff_bounded hG hthin (visualExponent_pos δ) r s]
  constructor
  · intro h
    have hp := preDist_le_twice_visual_distance hG hthin r s
    rw [h, mul_zero] at hp
    exact NNReal.coe_eq_zero.mp (le_antisymm hp (NNReal.coe_nonneg _))
  · intro h
    have hp := visual_distance_le δ r s
    rw [h, NNReal.coe_zero] at hp
    let := rayPseudoMetric (G := G) (o := o) δ
    exact le_antisymm hp dist_nonneg
end CannonVisual
namespace CannonVisual
open SimpleGraph Filter Topology CannonGraph
open scoped Topology NNReal
variable {V : Type*} {G : SimpleGraph V} {o : V}
public def raySetoid (hG : G.Connected) (o : V) : Setoid (Ray G o) where
  r r s := ∃ C : ℕ, ∀ n, G.dist (r.val n) (s.val n) ≤ C
  iseqv := by
    constructor
    · intro r
      exact ⟨0,fun n => by simp⟩
    · rintro r s ⟨C,hC⟩
      exact ⟨C,fun n => by rw [SimpleGraph.dist_comm]; exact hC n⟩
    · rintro r s t ⟨C,hC⟩ ⟨E,hE⟩
      exact ⟨C+E,fun n => (@Connected.dist_triangle _ G (r.val n) (s.val n) (t.val n) hG).trans
        (Nat.add_le_add (hC n) (hE n))⟩
public def MetricBoundary (G : SimpleGraph V) (o : V) (hG : G.Connected) := ULift.{0} (Quotient (raySetoid hG o))
public noncomputable def boundaryDist (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ)
    (x y : MetricBoundary G o hG) : ℝ :=
  Quotient.liftOn₂ x.down y.down (fun r s => @dist _ (rayPseudoMetric δ).toDist r s) (by
    intro r₁ s₁ r₂ s₂ hr hs
    let := rayPseudoMetric (G := G) (o := o) δ
    have hr₀ := (visual_distance_zero_iff_bounded hG hthin r₁ r₂).mpr hr
    have hs₀ := (visual_distance_zero_iff_bounded hG hthin s₁ s₂).mpr hs
    change dist r₁ s₁ = dist r₂ s₂
    rw [dist_comm r₁ s₁, PseudoMetricSpace.dist_eq_of_dist_zero s₁ hr₀,
      dist_comm s₁ r₂, PseudoMetricSpace.dist_eq_of_dist_zero r₂ hs₀])
public noncomputable abbrev boundaryMetricSpace (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ) :
    MetricSpace (MetricBoundary G o hG) where
  dist := boundaryDist hG hthin
  dist_self x := by
    obtain ⟨x⟩ := x
    induction x using Quotient.inductionOn with | h r =>
      exact @dist_self _ (rayPseudoMetric δ) r
  dist_comm x y := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    induction x,y using Quotient.inductionOn₂ with | h r s =>
      exact @dist_comm _ (rayPseudoMetric δ) r s
  dist_triangle x y z := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨z⟩ := z
    induction x,y,z using Quotient.inductionOn₃ with | h r s t =>
      exact @dist_triangle _ (rayPseudoMetric δ) r s t
  eq_of_dist_eq_zero := by
    intro x y h
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    induction x,y using Quotient.inductionOn₂ with | h r s =>
      exact congrArg ULift.up (Quotient.sound ((visual_distance_zero_iff_bounded hG hthin r s).mp h))
lemma boundary_dist_mk (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ) (r s : Ray G o) :
    @dist _ (boundaryMetricSpace hG hthin).toDist (ULift.up (Quotient.mk'' r)) (ULift.up (Quotient.mk'' s)) =
      @dist _ (rayPseudoMetric δ).toDist r s := rfl
end CannonVisual
namespace CannonVisual
open SimpleGraph Filter Topology CannonGraph
open scoped Topology NNReal
variable {V : Type*} {G : SimpleGraph V} {o : V}
lemma decay_of_agree (ε : ℝ) (r s : Ray G o) {n : ℕ} (h : r.val n = s.val n) :
    (decay ε r s n : ℝ) = Real.exp (-(2*ε)*(n:ℝ)) := by
  change Real.exp _ = _
  rw [← h, product2_self, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  ring
lemma continuous_boundary_mk [TopologicalSpace V] [DiscreteTopology V]
    (hG : G.Connected) {δ : ℕ} (hthin : Thin G δ) :
    @Continuous (Ray G o) (MetricBoundary G o hG) inferInstance
      (boundaryMetricSpace (o := o) hG hthin).toUniformSpace.toTopologicalSpace (fun r => ULift.up (Quotient.mk'' r)) := by
  let := boundaryMetricSpace (o := o) hG hthin
  apply continuous_iff_continuousAt.mpr
  intro r
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := (tendsto_exp_linear (visualExponent_pos δ)).eventually (gt_mem_nhds hε)
  obtain ⟨n,hn⟩ := he.exists
  have hc : Continuous (fun s : Ray G o => s.val n) :=
    (continuous_apply n).comp continuous_subtype_val
  have hopen : IsOpen {s : Ray G o | s.val n = r.val n} :=
    (isOpen_discrete {r.val n}).preimage hc
  filter_upwards [hopen.mem_nhds (show r.val n = r.val n from rfl)] with s hs
  change @dist _ (rayPseudoMetric δ).toDist s r < ε
  have hle : (preDist (visualExponent δ) s r : ℝ) ≤ (decay (visualExponent δ) s r n : ℝ) :=
    preDist_le_decay _ _ _ _
  exact ((visual_distance_le δ s r).trans hle).trans_lt ((decay_of_agree _ s r hs) ▸ hn)
public noncomputable def quotientVisualHomeomorph [TopologicalSpace V] [DiscreteTopology V]
    (hG : G.Connected) (hfin : ∀ v, (G.neighborSet v).Finite) {δ : ℕ} (hthin : Thin G δ) :
    @Homeomorph (Quotient (raySetoid hG o)) (MetricBoundary G o hG) inferInstance
      (boundaryMetricSpace (o := o) hG hthin).toUniformSpace.toTopologicalSpace := by
  let := boundaryMetricSpace (o := o) hG hthin
  let : CompactSpace (Ray G o) := isCompact_iff_compactSpace.mp (compact_ray_space hG hfin o)
  let e : Quotient (raySetoid hG o) ≃ MetricBoundary G o hG := Equiv.ulift.symm
  have hc : Continuous e := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_boundary_mk hG hthin
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap
end CannonVisual
namespace CannonRelease
open CannonGraph CannonVisual
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
public noncomputable abbrev visualMetricSpace : MetricSpace (Boundary D) := by
  let _ : MetricSpace (CannonVisual.MetricBoundary D.graph 1 D.connected) :=
    CannonVisual.boundaryMetricSpace (o := (1:G)) D.connected hδ
  let e : Boundary D ≃ₜ CannonVisual.MetricBoundary D.graph 1 D.connected :=
    CannonVisual.quotientVisualHomeomorph D.connected
      (finite_cayley_neighbors D.generators) hδ
  exact e.isEmbedding.comapMetricSpace e
lemma visualMetric_dist_ray (r s : BasedRay D) :
    @dist _ (visualMetricSpace D hδ).toDist (Quotient.mk' r) (Quotient.mk' s) =
      @dist _ (CannonVisual.rayPseudoMetric δ).toDist r s := rfl
lemma visualMetric_comparison (r s : BasedRay D) :
    @dist _ (visualMetricSpace D hδ).toDist (Quotient.mk' r) (Quotient.mk' s) ≤
        (preDist (visualExponent δ) r s : ℝ) ∧
      (preDist (visualExponent δ) r s : ℝ) ≤
        2 * @dist _ (visualMetricSpace D hδ).toDist (Quotient.mk' r) (Quotient.mk' s) :=
  ⟨visual_distance_le δ r s, preDist_le_twice_visual_distance D.connected hδ r s⟩
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
lemma translateRay_uniform (g : G) (r : BasedRay D) (n : ℕ) :
    D.graph.dist ((translateRay D ⟨δ,hδ⟩ g r).val n) (g*r.val n) ≤
      3*D.graph.dist 1 g+4*δ := by
  have h := asymptotic_rays_different_bases_uniform D.connected
    (finite_cayley_neighbors D.generators) hδ
    (translateRay D ⟨δ,hδ⟩ g r).val (fun n => g*r.val n)
    (translateRay D ⟨δ,hδ⟩ g r).property.2
    (fun i j => (D.dist_mul_left g _ _).trans (r.property.2 i j))
    (translateRay_spec D ⟨δ,hδ⟩ g r) n
  simpa only [(translateRay D ⟨δ,hδ⟩ g r).property.1, r.property.1, mul_one, CayleyData.graph] using h
lemma translated_product2_bound (g : G) (r s : BasedRay D) (n : ℕ) :
    product2 (G := D.graph) 1 (r.val n) (s.val n) ≤
      product2 (G := D.graph) 1 ((translateRay D ⟨δ,hδ⟩ g r).val n)
        ((translateRay D ⟨δ,hδ⟩ g s).val n) + 2*(3*D.graph.dist 1 g+4*δ) := by
  let r' := translateRay D ⟨δ,hδ⟩ g r
  let s' := translateRay D ⟨δ,hδ⟩ g s
  have hp := product2_ray_sum D.connected r s n
  have hp' := product2_ray_sum D.connected r' s' n
  have ht₁ := @SimpleGraph.Connected.dist_triangle _ D.graph (r'.val n) (g*r.val n) (s'.val n) D.connected
  have ht₂ := @SimpleGraph.Connected.dist_triangle _ D.graph (g*r.val n) (g*s.val n) (s'.val n) D.connected
  rw [D.dist_mul_left g, SimpleGraph.dist_comm (u := g*s.val n) (v := s'.val n)] at ht₂
  have hr := translateRay_uniform D hδ g r n
  have hs := translateRay_uniform D hδ g s n
  change D.graph.dist (r'.val n) (g*r.val n) ≤ _ at hr
  change D.graph.dist (s'.val n) (g*s.val n) ≤ _ at hs
  change _ ≤ product2 (G := D.graph) 1 (r'.val n) (s'.val n) + _
  dsimp only [CayleyData.graph] at *
  omega
lemma translated_preDist_le (g : G) (r s : BasedRay D) :
    (preDist (visualExponent δ) (translateRay D ⟨δ,hδ⟩ g r)
      (translateRay D ⟨δ,hδ⟩ g s) : ℝ) ≤
    Real.exp (visualExponent δ * (2*(3*D.graph.dist 1 g+4*δ):ℕ)) *
      (preDist (visualExponent δ) r s : ℝ) := by
  let r' := translateRay D ⟨δ,hδ⟩ g r
  let s' := translateRay D ⟨δ,hδ⟩ g s
  apply le_of_tendsto_of_tendsto
    (NNReal.continuous_coe.tendsto _ |>.comp (tendsto_decay D.connected (visualExponent_pos δ).le r' s'))
    ((NNReal.continuous_coe.tendsto _ |>.comp
      (tendsto_decay D.connected (visualExponent_pos δ).le r s)).const_mul _)
  apply Filter.Eventually.of_forall
  intro n
  change Real.exp _ ≤ Real.exp _ * Real.exp _
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : (product2 (G := D.graph) 1 (r.val n) (s.val n) : ℝ) ≤
      (product2 (G := D.graph) 1 (r'.val n) (s'.val n) : ℝ) +
        (2*(3*D.graph.dist 1 g+4*δ) : ℕ) := by
    exact_mod_cast translated_product2_bound D hδ g r s n
  have he := visualExponent_pos δ
  change -visualExponent δ * _ ≤ _ + -visualExponent δ * _
  dsimp only [CayleyData.graph] at *
  nlinarith
lemma boundaryTranslate_lipschitz_bound (g : G) (x y : Boundary D) :
    @dist _ (visualMetricSpace D hδ).toDist (boundaryTranslate D ⟨δ,hδ⟩ g x)
      (boundaryTranslate D ⟨δ,hδ⟩ g y) ≤
      (2*Real.exp (visualExponent δ * (2*(3*D.graph.dist 1 g+4*δ):ℕ))) *
        @dist _ (visualMetricSpace D hδ).toDist x y := by
  induction x,y using Quotient.inductionOn₂ with
  | h r s =>
    have h₁ := (visualMetric_comparison D hδ (translateRay D ⟨δ,hδ⟩ g r)
      (translateRay D ⟨δ,hδ⟩ g s)).1
    have h₂ := translated_preDist_le D hδ g r s
    have h₃ := (visualMetric_comparison D hδ r s).2
    have h₄ := mul_le_mul_of_nonneg_left h₃
      (Real.exp_pos (visualExponent δ * (2*(3*D.graph.dist 1 g+4*δ):ℕ))).le
    exact (h₁.trans h₂).trans (h₄.trans_eq (by
      dsimp only [Quotient.mk', CayleyData.graph, Thin]
      ring))
end CannonRelease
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
-- === MOD: OAI.Geometry.Cannon.Boundary.VisualScale ===
section
section
section
section
section
section
section
noncomputable section
noncomputable section
open Set Topology
noncomputable section
namespace CannonGraph
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
lemma product2_base_upper (hG : G.Connected) (o v x y : V) :
    product2 (G := G) o x y ≤ product2 (G := G) v x y + 2*G.dist o v := by
  have h₁ := product2_add_dist hG o x y
  have h₂ := product2_add_dist hG v x y
  have h₃ := @Connected.dist_triangle _ G o v x hG
  have h₄ := @Connected.dist_triangle _ G o v y hG
  omega
lemma product2_replace_endpoints (hG : G.Connected) {δ : ℕ} (hδ : Thin G δ)
    (o a b a' b' : V)
    (ha : product2 (G := G) o a b + 2*(8*δ+6) < product2 (G := G) o a a')
    (hb : product2 (G := G) o a b + 2*(8*δ+6) < product2 (G := G) o b b') :
    product2 (G := G) o a b ≤ product2 (G := G) o a' b' + 2*(8*δ+6) ∧
    product2 (G := G) o a' b' ≤ product2 (G := G) o a b + 2*(8*δ+6) := by
  have h₁ := CannonVisual.product2_four hG hδ o a' a b b'
  have h₂ := CannonVisual.product2_four hG hδ o a a' b' b
  rw [product2_comm (o := o) (x := a') (y := a)] at h₁
  rw [product2_comm (o := o) (x := b') (y := b)] at h₂
  omega
lemma product2_base_cross (hG : G.Connected) (o v a b c d : V) :
    product2 (G := G) o a b + product2 (G := G) o c d +
      product2 (G := G) v a d + product2 (G := G) v b c =
    product2 (G := G) o a d + product2 (G := G) o b c +
      product2 (G := G) v a b + product2 (G := G) v c d := by
  have h₁ := product2_add_dist hG o a b
  have h₂ := product2_add_dist hG o c d
  have h₃ := product2_add_dist hG o a d
  have h₄ := product2_add_dist hG o b c
  have h₅ := product2_add_dist hG v a b
  have h₆ := product2_add_dist hG v c d
  have h₇ := product2_add_dist hG v a d
  have h₈ := product2_add_dist hG v b c
  omega
end CannonGraph
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma product2_mul (g o x y : G) :
    product2 (G := D.graph) (g*o) (g*x) (g*y) = product2 (G := D.graph) o x y := by
  simp only [product2, D.dist_mul_left]
omit [TopologicalSpace G] [DiscreteTopology G] in
include hδ in
lemma product2_ray_bounded {r s : BasedRay D} (h : ¬ (raySetoid D).r r s) :
    ∃ C : ℕ, ∀ n, product2 (G := D.graph) 1 (r.val n) (s.val n) ≤ C := by
  have hn : ∃ n, 2*δ < D.graph.dist (r.val n) (s.val n) := by
    by_contra hn
    push Not at hn
    exact h ⟨2*δ,hn⟩
  obtain ⟨k,hk⟩ := hn
  exact ⟨2*k+2*δ,product2_le_of_separated D.connected hδ r s hk⟩
lemma translated_mixed_product_large (g : G) (r : BasedRay D) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C < product2 (G := D.graph) 1 (g*r.val n)
      ((translateRay D ⟨δ,hδ⟩ g r).val n) := by
  let r' := translateRay D ⟨δ,hδ⟩ g r
  filter_upwards [Filter.eventually_ge_atTop (C+4*D.graph.dist 1 g+4*δ+1)] with n hn
  have hr := translateRay_uniform D hδ g r n
  have hp := product2_add_dist D.connected 1 (g*r.val n) (r'.val n)
  have ht := @SimpleGraph.Connected.dist_triangle _ D.graph g 1 (g*r.val n) D.connected
  have hg : D.graph.dist g (g*r.val n) = n := by
    simpa only [mul_one, r.property.1, Nat.dist_zero_left] using
      (D.dist_mul_left g 1 (r.val n)).trans (by simpa only [r.property.1, Nat.dist_zero_left] using r.property.2 0 n)
  have hr' : D.graph.dist 1 (r'.val n) = n := by
    simpa only [r'.property.1, Nat.dist_zero_left] using r'.property.2 0 n
  rw [hg, SimpleGraph.dist_comm (u := g) (v := 1)] at ht
  dsimp only [CayleyData.graph] at hr' hp
  rw [hr', SimpleGraph.dist_comm (u := g*r.val n) (v := r'.val n)] at hp
  change D.graph.dist (r'.val n) (g*r.val n) ≤ _ at hr
  change C < product2 (G := D.graph) 1 (g*r.val n) (r'.val n)
  dsimp only [CayleyData.graph] at *
  omega
lemma translated_product_independent_error (g : G) (r s : BasedRay D)
    (h : ¬ (raySetoid D).r r s) :
    ∀ᶠ n : ℕ in atTop,
      product2 (G := D.graph) 1 (g*r.val n) (g*s.val n) ≤
        product2 (G := D.graph) 1 ((translateRay D ⟨δ,hδ⟩ g r).val n)
          ((translateRay D ⟨δ,hδ⟩ g s).val n) + 2*(8*δ+6) ∧
      product2 (G := D.graph) 1 ((translateRay D ⟨δ,hδ⟩ g r).val n)
          ((translateRay D ⟨δ,hδ⟩ g s).val n) ≤
        product2 (G := D.graph) 1 (g*r.val n) (g*s.val n) + 2*(8*δ+6) := by
  obtain ⟨C,hC⟩ := product2_ray_bounded D hδ h
  let B := C + 2*D.graph.dist 1 g + 2*(8*δ+6)
  filter_upwards [translated_mixed_product_large D hδ g r B,
    translated_mixed_product_large D hδ g s B] with n hr hs
  have hp := product2_base_upper D.connected 1 g (g*r.val n) (g*s.val n)
  have he : product2 (G := D.graph) g (g*r.val n) (g*s.val n) =
      product2 (G := D.graph) 1 (r.val n) (s.val n) := by
    simpa only [mul_one] using product2_mul D g 1 (r.val n) (s.val n)
  dsimp only [CayleyData.graph] at hp he
  rw [he] at hp
  have hbound := hC n
  dsimp only [CayleyData.graph] at hbound
  apply product2_replace_endpoints D.connected hδ
  · dsimp [B] at hr
    dsimp only [CayleyData.graph] at *
    omega
  · dsimp [B] at hs
    dsimp only [CayleyData.graph] at *
    omega
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
omit [TopologicalSpace G] [DiscreteTopology G] in
lemma translated_product2_cross (g a b c d : G) :
    product2 (G := D.graph) 1 (g*a) (g*b) + product2 (G := D.graph) 1 (g*c) (g*d) +
      product2 (G := D.graph) 1 a d + product2 (G := D.graph) 1 b c =
    product2 (G := D.graph) 1 (g*a) (g*d) + product2 (G := D.graph) 1 (g*b) (g*c) +
      product2 (G := D.graph) 1 a b + product2 (G := D.graph) 1 c d := by
  have hm (x y : G) : product2 (G := D.graph) g (g*x) (g*y) = product2 (G := D.graph) 1 x y := by
    simpa only [mul_one] using product2_mul D g 1 x y
  have h := product2_base_cross D.connected 1 g (g*a) (g*b) (g*c) (g*d)
  dsimp only [CayleyData.graph] at h hm ⊢
  simpa only [hm] using h
lemma translated_preDist_crossratio (g : G) (a b c d : BasedRay D)
    (hab : ¬ (raySetoid D).r a b) (hcd : ¬ (raySetoid D).r c d)
    (had : ¬ (raySetoid D).r a d) (hbc : ¬ (raySetoid D).r b c) :
    (preDist (visualExponent δ) (translateRay D ⟨δ,hδ⟩ g a) (translateRay D ⟨δ,hδ⟩ g b) : ℝ) *
      preDist (visualExponent δ) (translateRay D ⟨δ,hδ⟩ g c) (translateRay D ⟨δ,hδ⟩ g d) *
      preDist (visualExponent δ) a d * preDist (visualExponent δ) b c ≤
    Real.exp (visualExponent δ * (8*(8*δ+6) : ℕ)) *
      ((preDist (visualExponent δ) (translateRay D ⟨δ,hδ⟩ g a) (translateRay D ⟨δ,hδ⟩ g d) : ℝ) *
      preDist (visualExponent δ) (translateRay D ⟨δ,hδ⟩ g b) (translateRay D ⟨δ,hδ⟩ g c) *
      preDist (visualExponent δ) a b * preDist (visualExponent δ) c d) := by
  let a' := translateRay D ⟨δ,hδ⟩ g a
  let b' := translateRay D ⟨δ,hδ⟩ g b
  let c' := translateRay D ⟨δ,hδ⟩ g c
  let d' := translateRay D ⟨δ,hδ⟩ g d
  have hlim (r s : BasedRay D) : Tendsto (fun n => (decay (visualExponent δ) r s n : ℝ)) atTop
      (𝓝 (preDist (visualExponent δ) r s : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp (tendsto_decay D.connected (visualExponent_pos δ).le r s)
  apply le_of_tendsto_of_tendsto
    ((((hlim a' b').mul (hlim c' d')).mul (hlim a d)).mul (hlim b c))
    (((((hlim a' d').mul (hlim b' c')).mul (hlim a b)).mul (hlim c d)).const_mul _)
  filter_upwards [translated_product_independent_error D hδ g a b hab,
    translated_product_independent_error D hδ g c d hcd,
    translated_product_independent_error D hδ g a d had,
    translated_product_independent_error D hδ g b c hbc] with n hab' hcd' had' hbc'
  have hident := translated_product2_cross D g (a.val n) (b.val n) (c.val n) (d.val n)
  have hsum : product2 (G := D.graph) 1 (a'.val n) (d'.val n) +
      product2 (G := D.graph) 1 (b'.val n) (c'.val n) +
      product2 (G := D.graph) 1 (a.val n) (b.val n) +
      product2 (G := D.graph) 1 (c.val n) (d.val n) ≤
    product2 (G := D.graph) 1 (a'.val n) (b'.val n) +
      product2 (G := D.graph) 1 (c'.val n) (d'.val n) +
      product2 (G := D.graph) 1 (a.val n) (d.val n) +
      product2 (G := D.graph) 1 (b.val n) (c.val n) + 8*(8*δ+6) := by
    dsimp only [a',b',c',d']
    omega
  have hsum' : (product2 (G := D.graph) 1 (a'.val n) (d'.val n) : ℝ) +
      product2 (G := D.graph) 1 (b'.val n) (c'.val n) +
      product2 (G := D.graph) 1 (a.val n) (b.val n) +
      product2 (G := D.graph) 1 (c.val n) (d.val n) ≤
    (product2 (G := D.graph) 1 (a'.val n) (b'.val n) : ℝ) +
      product2 (G := D.graph) 1 (c'.val n) (d'.val n) +
      product2 (G := D.graph) 1 (a.val n) (d.val n) +
      product2 (G := D.graph) 1 (b.val n) (c.val n) + (8*(8*δ+6) : ℕ) := by
    exact_mod_cast hsum
  change Real.exp _ * Real.exp _ * Real.exp _ * Real.exp _ ≤
    Real.exp _ * (Real.exp _ * Real.exp _ * Real.exp _ * Real.exp _)
  repeat rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he := visualExponent_pos δ
  dsimp only [CayleyData.graph] at *
  nlinarith
end CannonRelease
namespace CannonReal
lemma mul_four_le {a b c d A B C D : ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (hc : c ≤ C) (hd : d ≤ D) (hb₀ : 0 ≤ b) (hd₀ : 0 ≤ d)
    (hc₀ : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    a*b*c*d ≤ A*B*C*D := by
  have h₁ := mul_le_mul ha hb hb₀ hA
  have h₂ := mul_le_mul hc hd hd₀ hC
  simpa only [mul_assoc] using mul_le_mul h₁ h₂ (mul_nonneg hc₀ hd₀) (mul_nonneg hA hB)
end CannonReal
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
theorem boundary_uniform_cross_bound (g : G) (x y z w : Boundary D)
    (hxy : x ≠ y) (hzw : z ≠ w) (hxw : x ≠ w) (hyz : y ≠ z) :
    let _ := visualMetricSpace D hδ
    (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (boundaryTranslate D ⟨δ,hδ⟩ g x) (boundaryTranslate D ⟨δ,hδ⟩ g y) *
      (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (boundaryTranslate D ⟨δ,hδ⟩ g z) (boundaryTranslate D ⟨δ,hδ⟩ g w) *
      (@dist (Boundary D) (visualMetricSpace D hδ).toDist) x w * (@dist (Boundary D) (visualMetricSpace D hδ).toDist) y z ≤
    (16*Real.exp (visualExponent δ * (8*(8*δ+6):ℕ))) *
      ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (boundaryTranslate D ⟨δ,hδ⟩ g x) (boundaryTranslate D ⟨δ,hδ⟩ g w) *
      (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (boundaryTranslate D ⟨δ,hδ⟩ g y) (boundaryTranslate D ⟨δ,hδ⟩ g z) *
      (@dist (Boundary D) (visualMetricSpace D hδ).toDist) x y * (@dist (Boundary D) (visualMetricSpace D hδ).toDist) z w) := by
  let _ := visualMetricSpace D hδ
  induction x,y using Quotient.inductionOn₂ with | h a b =>
    induction z,w using Quotient.inductionOn₂ with | h c d =>
      let a' := translateRay D ⟨δ,hδ⟩ g a
      let b' := translateRay D ⟨δ,hδ⟩ g b
      let c' := translateRay D ⟨δ,hδ⟩ g c
      let d' := translateRay D ⟨δ,hδ⟩ g d
      have hab : ¬ (raySetoid D).r a b := fun h => hxy (Quotient.sound h)
      have hcd : ¬ (raySetoid D).r c d := fun h => hzw (Quotient.sound h)
      have had : ¬ (raySetoid D).r a d := fun h => hxw (Quotient.sound h)
      have hbc : ¬ (raySetoid D).r b c := fun h => hyz (Quotient.sound h)
      have huv := translated_preDist_crossratio D hδ g a b c d hab hcd had hbc
      have hlow := CannonReal.mul_four_le
        (visualMetric_comparison D hδ a' b').1 (visualMetric_comparison D hδ c' d').1
        (visualMetric_comparison D hδ a d).1 (visualMetric_comparison D hδ b c).1
        dist_nonneg dist_nonneg dist_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      have hupp := CannonReal.mul_four_le
        (visualMetric_comparison D hδ a' d').2 (visualMetric_comparison D hδ b' c').2
        (visualMetric_comparison D hδ a b).2 (visualMetric_comparison D hδ c d).2
        (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
        (mul_nonneg (by norm_num) dist_nonneg) (mul_nonneg (by norm_num) dist_nonneg)
        (mul_nonneg (by norm_num) dist_nonneg)
      have hfinal := (hlow.trans huv).trans (mul_le_mul_of_nonneg_left hupp
        (Real.exp_pos (visualExponent δ * (8*(8*δ+6):ℕ))).le)
      change (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' a' : Boundary D) (Quotient.mk' b' : Boundary D) * (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' c' : Boundary D) (Quotient.mk' d' : Boundary D) *
        (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' a : Boundary D) (Quotient.mk' d : Boundary D) * (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' b : Boundary D) (Quotient.mk' c : Boundary D) ≤
        (16*Real.exp (visualExponent δ * (8*(8*δ+6):ℕ))) *
          ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' a' : Boundary D) (Quotient.mk' d' : Boundary D) * (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' b' : Boundary D) (Quotient.mk' c' : Boundary D) *
            (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' a : Boundary D) (Quotient.mk' b : Boundary D) * (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' c : Boundary D) (Quotient.mk' d : Boundary D))
      exact hfinal.trans_eq (by ring)
end CannonRelease
namespace CannonGraph
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {o : V}
lemma product2_prefix (hG : G.Connected) {δ : ℕ} (hδ : Thin G δ)
    (r s : CannonVisual.Ray G o) {k n : ℕ} (hkn : k ≤ n) :
    product2 (G := G) o (r.val k) (s.val n) ≤
      min (2*k) (product2 (G := G) o (r.val n) (s.val n)) ∧
    min (2*k) (product2 (G := G) o (r.val n) (s.val n)) ≤
      product2 (G := G) o (r.val k) (s.val n) + (8*δ+6) := by
  have hr (j : ℕ) : G.dist o (r.val j) = j := by
    simpa only [r.property.1, Nat.dist_zero_left] using r.property.2 0 j
  have hs (j : ℕ) : G.dist o (s.val j) = j := by
    simpa only [s.property.1, Nat.dist_zero_left] using s.property.2 0 j
  have h₁ := product2_add_dist hG o (r.val k) (s.val n)
  have h₂ := product2_add_dist hG o (r.val n) (s.val n)
  have ht := @Connected.dist_triangle _ G (r.val n) (r.val k) (s.val n) hG
  rw [r.property.2, Nat.dist_eq_sub_of_le_right hkn] at ht
  rw [hr, hs] at h₁ h₂
  have hup := product2_le_twice_left hG o (r.val k) (s.val n)
  rw [hr] at hup
  have hself : product2 (G := G) o (r.val k) (r.val n) = 2*k := by
    unfold product2
    rw [hr,hr,r.property.2,Nat.dist_eq_sub_of_le hkn]
    omega
  have hlow := product2_hyperbolic hG hδ o (r.val k) (r.val n) (s.val n)
  rw [hself] at hlow
  constructor <;> omega
lemma product2_base_change (hG : G.Connected) (o v y z : V) :
    product2 (G := G) v y z + product2 (G := G) o v y + product2 (G := G) o v z =
      product2 (G := G) o y z + 2*G.dist o v := by
  have h₁ := product2_add_dist hG v y z
  have h₂ := product2_add_dist hG o v y
  have h₃ := product2_add_dist hG o v z
  have h₄ := product2_add_dist hG o y z
  omega
end CannonGraph
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
lemma expansion_product_sums (x y z : BasedRay D) (k : ℕ)
    (hyz : ¬ (raySetoid D).r y z) :
    let g := (x.val k)⁻¹
    ∀ᶠ n : ℕ in atTop,
      product2 (G := D.graph) 1 ((translateRay D ⟨δ,hδ⟩ g y).val n)
        ((translateRay D ⟨δ,hδ⟩ g z).val n) +
        min (2*k) (product2 (G := D.graph) 1 (x.val n) (y.val n)) +
        min (2*k) (product2 (G := D.graph) 1 (x.val n) (z.val n)) ≤
          product2 (G := D.graph) 1 (y.val n) (z.val n) + 2*k + 4*(8*δ+6) ∧
      product2 (G := D.graph) 1 (y.val n) (z.val n) + 2*k ≤
        product2 (G := D.graph) 1 ((translateRay D ⟨δ,hδ⟩ g y).val n)
          ((translateRay D ⟨δ,hδ⟩ g z).val n) +
        min (2*k) (product2 (G := D.graph) 1 (x.val n) (y.val n)) +
        min (2*k) (product2 (G := D.graph) 1 (x.val n) (z.val n)) + 2*(8*δ+6) := by
  let g := (x.val k)⁻¹
  filter_upwards [translated_product_independent_error D hδ g y z hyz,
    Filter.eventually_ge_atTop k] with n hn hkn
  have hy := product2_prefix D.connected hδ x y hkn
  have hz := product2_prefix D.connected hδ x z hkn
  have hid := product2_base_change D.connected 1 (x.val k) (y.val n) (z.val n)
  have hd : D.graph.dist 1 (x.val k) = k := by
    simpa only [x.property.1, Nat.dist_zero_left] using x.property.2 0 k
  have he : product2 (G := D.graph) 1 (g*y.val n) (g*z.val n) =
      product2 (G := D.graph) (x.val k) (y.val n) (z.val n) := by
    simpa only [g,inv_mul_cancel] using product2_mul D ((x.val k)⁻¹) (x.val k) (y.val n) (z.val n)
  dsimp only [CayleyData.graph] at *
  rw [hd] at hid
  rw [he] at hn
  dsimp only [g] at *
  constructor <;> omega
end CannonRelease
namespace CannonReal
lemma exp_neg_nat_min (ε : ℝ) (hε : 0 ≤ ε) (a b : ℕ) :
    Real.exp (-ε * (min a b : ℕ)) =
      max (Real.exp (-ε * (a : ℝ))) (Real.exp (-ε * (b : ℝ))) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hab) (neg_nonpos.mpr hε)
  · rw [min_eq_right hba, max_eq_right]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hba) (neg_nonpos.mpr hε)
lemma exp_expansion (ε : ℝ) (hε : 0 ≤ ε) (E A B C K k : ℕ)
    (h₁ : E + min (2*k) A + min (2*k) B ≤ C+2*k+4*K)
    (h₂ : C+2*k ≤ E+min (2*k) A+min (2*k) B+2*K) :
    Real.exp (-ε*(E:ℝ)) * max (Real.exp (-ε*(2*k:ℕ))) (Real.exp (-ε*(A:ℝ))) *
        max (Real.exp (-ε*(2*k:ℕ))) (Real.exp (-ε*(B:ℝ))) ≤
      Real.exp (ε*(2*K:ℕ)) * Real.exp (-ε*(2*k:ℕ)) * Real.exp (-ε*(C:ℝ)) ∧
    Real.exp (-ε*(2*k:ℕ)) * Real.exp (-ε*(C:ℝ)) ≤
      Real.exp (ε*(4*K:ℕ)) * (Real.exp (-ε*(E:ℝ)) *
        max (Real.exp (-ε*(2*k:ℕ))) (Real.exp (-ε*(A:ℝ))) *
        max (Real.exp (-ε*(2*k:ℕ))) (Real.exp (-ε*(B:ℝ)))) := by
  rw [← exp_neg_nat_min ε hε, ← exp_neg_nat_min ε hε]
  have h₁' : (E:ℝ) + (min (2*k) A : ℕ) + (min (2*k) B : ℕ) ≤
      (C:ℝ) + (2*k:ℕ) + (4*K:ℕ) := by exact_mod_cast h₁
  have h₂' : (C:ℝ)+(2*k:ℕ) ≤ (E:ℝ)+(min (2*k) A : ℕ)+(min (2*k) B : ℕ)+(2*K:ℕ) := by
    exact_mod_cast h₂
  constructor <;> repeat rw [← Real.exp_add]
  · apply Real.exp_le_exp.mpr
    nlinarith
  · apply Real.exp_le_exp.mpr
    nlinarith
end CannonReal
namespace CannonVisual
public noncomputable def visualScale (δ k : ℕ) : ℝ := Real.exp (-visualExponent δ * (2*k:ℕ))
lemma visualScale_pos (δ k : ℕ) : 0 < visualScale δ k := Real.exp_pos _
end CannonVisual
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
lemma preDist_expansion (x y z : BasedRay D) (k : ℕ)
    (hyz : ¬ (raySetoid D).r y z) :
    let g := (x.val k)⁻¹
    let R := visualScale δ k
    let E := (preDist (visualExponent δ) (translateRay D ⟨δ,hδ⟩ g y)
      (translateRay D ⟨δ,hδ⟩ g z) : ℝ)
    let A := max R (preDist (visualExponent δ) x y : ℝ)
    let B := max R (preDist (visualExponent δ) x z : ℝ)
    E*A*B ≤ Real.exp (visualExponent δ * (2*(8*δ+6):ℕ))*R*(preDist (visualExponent δ) y z : ℝ) ∧
    R*(preDist (visualExponent δ) y z : ℝ) ≤ Real.exp (visualExponent δ * (4*(8*δ+6):ℕ))*(E*A*B) := by
  let g := (x.val k)⁻¹
  let y' := translateRay D ⟨δ,hδ⟩ g y
  let z' := translateRay D ⟨δ,hδ⟩ g z
  have hlim (r s : BasedRay D) : Tendsto (fun n => (decay (visualExponent δ) r s n : ℝ)) atTop
      (𝓝 (preDist (visualExponent δ) r s : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp (tendsto_decay D.connected (visualExponent_pos δ).le r s)
  have he : ∀ᶠ n : ℕ in atTop,
      (decay (visualExponent δ) y' z' n : ℝ) *
        max (visualScale δ k) (decay (visualExponent δ) x y n : ℝ) *
        max (visualScale δ k) (decay (visualExponent δ) x z n : ℝ) ≤
      Real.exp (visualExponent δ * (2*(8*δ+6):ℕ))*visualScale δ k*(decay (visualExponent δ) y z n : ℝ) ∧
      visualScale δ k*(decay (visualExponent δ) y z n : ℝ) ≤
      Real.exp (visualExponent δ * (4*(8*δ+6):ℕ)) *
        ((decay (visualExponent δ) y' z' n : ℝ) *
        max (visualScale δ k) (decay (visualExponent δ) x y n : ℝ) *
        max (visualScale δ k) (decay (visualExponent δ) x z n : ℝ)) := by
    filter_upwards [expansion_product_sums D hδ x y z k hyz] with n hn
    exact CannonReal.exp_expansion (visualExponent δ) (visualExponent_pos δ).le _ _ _ _ _ _ hn.1 hn.2
  have hf := ((hlim y' z').mul ((tendsto_const_nhds (x := visualScale δ k)).max (hlim x y))).mul
    ((tendsto_const_nhds (x := visualScale δ k)).max (hlim x z))
  constructor
  · exact le_of_tendsto_of_tendsto hf ((hlim y z).const_mul _) (he.mono fun _ h => h.1)
  · exact le_of_tendsto_of_tendsto ((hlim y z).const_mul _) (hf.const_mul _) (he.mono fun _ h => h.2)
end CannonRelease
namespace CannonReal
lemma max_le_twice_max {R d p : ℝ} (hR : 0 ≤ R) (hp : p ≤ 2*d) :
    max R p ≤ 2*max R d := by
  apply max_le
  · have := le_max_left R d
    nlinarith
  · exact hp.trans (mul_le_mul_of_nonneg_left (le_max_right R d) (by norm_num))
lemma mul_three_le {a b c A B C : ℝ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    a*b*c ≤ A*B*C :=
  mul_le_mul (mul_le_mul ha hb hb₀ hA) hc hc₀ (mul_nonneg hA hB)
end CannonReal
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
theorem visual_expansion_ray (r : BasedRay D) (k : ℕ) (y z : Boundary D) :
    let _ := visualMetricSpace D hδ
    let g := (r.val k)⁻¹
    let x : Boundary D := Quotient.mk' r
    let R := visualScale δ k
    let E := (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (boundaryTranslate D ⟨δ,hδ⟩ g y) (boundaryTranslate D ⟨δ,hδ⟩ g z)
    let A := max R ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) x y)
    let B := max R ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) x z)
    E*A*B ≤ (2*Real.exp (visualExponent δ * (2*(8*δ+6):ℕ)))*R*(@dist (Boundary D) (visualMetricSpace D hδ).toDist) y z ∧
      R*(@dist (Boundary D) (visualMetricSpace D hδ).toDist) y z ≤ (8*Real.exp (visualExponent δ * (4*(8*δ+6):ℕ)))*(E*A*B) := by
  let _ := visualMetricSpace D hδ
  by_cases hyz : y = z
  · subst z
    simp only [dist_self,zero_mul,mul_zero,le_refl,and_self]
  induction y,z using Quotient.inductionOn₂ with | h a b =>
    let g := (r.val k)⁻¹
    let a' := translateRay D ⟨δ,hδ⟩ g a
    let b' := translateRay D ⟨δ,hδ⟩ g b
    let R := visualScale δ k
    have hR : 0 ≤ R := (visualScale_pos δ k).le
    have hab : ¬ (raySetoid D).r a b := fun h => hyz (Quotient.sound h)
    have hh := preDist_expansion D hδ r a b k hab
    have hc (s t : BasedRay D) := visualMetric_comparison D hδ s t
    have hm (s : BasedRay D) : max R (preDist (visualExponent δ) r s : ℝ) ≤
        2*max R ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' r : Boundary D) (Quotient.mk' s : Boundary D)) :=
      CannonReal.max_le_twice_max hR (hc r s).2
    have hn₁ : 0 ≤ max R ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' r : Boundary D) (Quotient.mk' a : Boundary D)) := hR.trans (le_max_left _ _)
    have hn₂ : 0 ≤ max R ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' r : Boundary D) (Quotient.mk' b : Boundary D)) := hR.trans (le_max_left _ _)
    have hp₁ : 0 ≤ max R (preDist (visualExponent δ) r a : ℝ) := hR.trans (le_max_left _ _)
    have hp₂ : 0 ≤ max R (preDist (visualExponent δ) r b : ℝ) := hR.trans (le_max_left _ _)
    have hlo := CannonReal.mul_three_le (hc a' b').1
      (max_le_max_left R (hc r a).1) (max_le_max_left R (hc r b).1)
      hn₁ hn₂ (NNReal.coe_nonneg _) hp₁
    have hup := CannonReal.mul_three_le (hc a' b').2 (hm a) (hm b)
      hp₁ hp₂ (mul_nonneg (by norm_num) dist_nonneg) (mul_nonneg (by norm_num) hn₁)
    change (@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' a' : Boundary D) (Quotient.mk' b' : Boundary D) *
        max R ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' r : Boundary D) (Quotient.mk' a : Boundary D)) * max R ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' r : Boundary D) (Quotient.mk' b : Boundary D)) ≤
      (2*Real.exp (visualExponent δ * (2*(8*δ+6):ℕ)))*R*(@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' a : Boundary D) (Quotient.mk' b : Boundary D) ∧
      R*(@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' a : Boundary D) (Quotient.mk' b : Boundary D) ≤
        (8*Real.exp (visualExponent δ * (4*(8*δ+6):ℕ)))*
          ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' a' : Boundary D) (Quotient.mk' b' : Boundary D) *
            max R ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' r : Boundary D) (Quotient.mk' a : Boundary D)) * max R ((@dist (Boundary D) (visualMetricSpace D hδ).toDist) (Quotient.mk' r : Boundary D) (Quotient.mk' b : Boundary D)))
    constructor
    · have h := (hlo.trans hh.1).trans (mul_le_mul_of_nonneg_left (hc a b).2
        (mul_nonneg (Real.exp_pos _).le hR))
      exact h.trans_eq (by ring)
    · have h := (mul_le_mul_of_nonneg_left (hc a b).1 hR).trans hh.2
      exact (h.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)).trans_eq (by ring)
end CannonRelease
namespace CannonGraph
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {o : V}
lemma product2_replace_one (hG : G.Connected) {δ : ℕ} (hδ : Thin G δ)
    (o v a b : V) (hab : 2*G.dist o v < product2 (G := G) o a b) :
    product2 (G := G) o v a ≤ product2 (G := G) o v b + (8*δ+6) ∧
    product2 (G := G) o v b ≤ product2 (G := G) o v a + (8*δ+6) := by
  have h₁ := product2_hyperbolic hG hδ o v a b
  have h₂ := product2_hyperbolic hG hδ o v b a
  rw [product2_comm (o := o) (x := b) (y := a)] at h₂
  have h₃ := product2_le_twice_left hG o v a
  have h₄ := product2_le_twice_left hG o v b
  constructor <;> omega
lemma product2_complement (hG : G.Connected) (o v a : V) :
    product2 (G := G) v o a + product2 (G := G) o v a = 2*G.dist o v := by
  have h₁ := product2_add_dist hG v o a
  have h₂ := product2_add_dist hG o v a
  rw [SimpleGraph.dist_comm (u := v) (v := o)] at h₁
  omega
lemma vertex_close_to_ray (hG : G.Connected) {δ : ℕ} (hδ : Thin G δ)
    (s : CannonVisual.Ray G o) (v : V) (n C : ℕ)
    (hn : G.dist o v ≤ n)
    (hprod : 2*G.dist o v ≤ product2 (G := G) o v (s.val n) + C) :
    G.dist v (s.val (G.dist o v)) ≤ 2*C+4*δ+2 := by
  let w := G.dist o v
  have hs (i : ℕ) : G.dist o (s.val i) = i := by
    simpa only [s.property.1,Nat.dist_zero_left] using s.property.2 0 i
  by_cases hw : w ≤ C+δ+1
  · have h := @Connected.dist_triangle _ G v o (s.val w) hG
    rw [SimpleGraph.dist_comm (u := v) (v := o),hs] at h
    change G.dist v (s.val w) ≤ _
    dsimp [w] at *
    omega
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist o v
  let q : G.Walk o (s.val n) := (raySegment s.val s.property.2 n).copy s.property.1 rfl
  have hq : q.length = G.dist o (s.val n) := by simp only [q,Walk.length_copy,raySegment_length,hs]
  let m := w-(C+δ+1)
  have hm : m ≤ p.length := by dsimp [m,w]; omega
  have hm' : m ≤ q.length := by rw [hq,hs]; dsimp [m,w]; omega
  have had := product2_add_dist hG o v (s.val n)
  have hclose := fellow_travel_below_product hG hδ p q hp hq hm hm' (by dsimp [m,w] at *; omega)
  have hpm := getVert_end_dist hG p hp hm
  have hqm : q.getVert m = s.val m := by
    simp only [q,Walk.getVert_copy,raySegment_getVert s.val s.property.2 (show m ≤ n by dsimp [m,w]; omega)]
  rw [hqm] at hclose
  have h₁ := @Connected.dist_triangle _ G v (p.getVert m) (s.val m) hG
  have h₂ := @Connected.dist_triangle _ G v (s.val m) (s.val w) hG
  rw [SimpleGraph.dist_comm (u := v) (v := p.getVert m)] at h₁
  rw [s.property.2,Nat.dist_eq_sub_of_le (show m ≤ w by dsimp [m]; omega)] at h₂
  change G.dist v (s.val w) ≤ _
  dsimp [m,w] at *
  omega
end CannonGraph
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
include hδ in
theorem coarse_prefix_of_distinct_rays (r s : BasedRay D)
    (hrs : ¬ (raySetoid D).r r s) :
    ∃ B : ℕ, ∀ v : G, ∃ t : BasedRay D,
      D.graph.dist v (t.val (D.graph.dist 1 v)) ≤ B := by
  obtain ⟨C,hC⟩ := product2_ray_bounded D hδ hrs
  refine ⟨2*(C+2*(8*δ+6))+4*δ+2,?_⟩
  intro v
  let r' := translateRay D ⟨δ,hδ⟩ v r
  let s' := translateRay D ⟨δ,hδ⟩ v s
  have he := (translated_mixed_product_large D hδ v r (2*D.graph.dist 1 v)).and
    ((translated_mixed_product_large D hδ v s (2*D.graph.dist 1 v)).and
      (Filter.eventually_ge_atTop (D.graph.dist 1 v)))
  obtain ⟨n,hr,hs,hn⟩ := he.exists
  have hrb := product2_replace_one D.connected hδ 1 v (v*r.val n) (r'.val n) hr
  have hsb := product2_replace_one D.connected hδ 1 v (v*s.val n) (s'.val n) hs
  have hmin := product2_hyperbolic D.connected hδ v (v*r.val n) 1 (v*s.val n)
  have hp₁ := product2_complement D.connected 1 v (v*r.val n)
  have hp₂ := product2_complement D.connected 1 v (v*s.val n)
  have heq : product2 (G := D.graph) v (v*r.val n) (v*s.val n) =
      product2 (G := D.graph) 1 (r.val n) (s.val n) := by
    simpa only [mul_one] using product2_mul D v 1 (r.val n) (s.val n)
  have hb := hC n
  dsimp only [CayleyData.graph] at *
  rw [heq,product2_comm (o := v) (x := v*r.val n) (y := 1)] at hmin
  have hposs : 2*(SimpleGraph.mulCayley ↑D.generators).dist 1 v ≤
      product2 (G := D.graph) 1 v (r'.val n) + (C+2*(8*δ+6)) ∨
      2*(SimpleGraph.mulCayley ↑D.generators).dist 1 v ≤
      product2 (G := D.graph) 1 v (s'.val n) + (C+2*(8*δ+6)) := by
    dsimp only [CayleyData.graph]
    omega
  rcases hposs with hr' | hs'
  · exact ⟨r',vertex_close_to_ray D.connected hδ r' v n (C+2*(8*δ+6)) hn hr'⟩
  · exact ⟨s',vertex_close_to_ray D.connected hδ s' v n (C+2*(8*δ+6)) hn hs'⟩
end CannonRelease
namespace CannonVisual
lemma visualScale_eq_pow (δ k : ℕ) :
    visualScale δ k = (Real.exp (-(2*visualExponent δ)))^k := by
  rw [← Real.exp_nat_mul]
  unfold visualScale
  congr 1
  push_cast
  ring
lemma visualScale_near (δ : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ k : ℕ, r ≤ visualScale δ k ∧
      visualScale δ k ≤ Real.exp (2*visualExponent δ)*r := by
  have he := visualExponent_pos δ
  have hq : Real.exp (-(2*visualExponent δ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  obtain ⟨k,hk₁,hk₂⟩ := exists_nat_pow_near_of_lt_one hr hr₁ (Real.exp_pos _) hq
  refine ⟨k,by simpa [visualScale_eq_pow] using hk₂,?_⟩
  rw [pow_succ] at hk₁
  have h := mul_lt_mul_of_pos_right hk₁ (Real.exp_pos (2*visualExponent δ))
  have hex : Real.exp (-(2*visualExponent δ))*Real.exp (2*visualExponent δ) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [mul_assoc,hex,mul_one] at h
  simpa only [visualScale_eq_pow,mul_comm] using h.le
lemma visualScale_tendsto_zero (δ : ℕ) :
    Filter.Tendsto (visualScale δ) Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun k => visualScale δ k) Filter.atTop (nhds 0)
  simpa only [visualScale_eq_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.exp_pos (-(2*visualExponent δ))).le
    (show Real.exp (-(2*visualExponent δ)) < 1 by
      rw [Real.exp_lt_one_iff]; have := visualExponent_pos δ; linarith)
end CannonVisual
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


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryDist ===
section
section
section
section
section
section
section
noncomputable section
noncomputable section
open Set Topology
noncomputable section
namespace CannonReal
lemma expansion_separation {R r s t q L A B C : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hq : 1 ≤ q) (hL : 0 < L)
    (hrR : r ≤ R) (hRq : R ≤ q*r) (hrs : r ≤ s) (hrt : r ≤ t)
    (htri : s ≤ r+t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h₁ : R*r ≤ L*(A*R*max R r))
    (h₂ : R*s ≤ L*(B*R*max R s))
    (h₃ : R*t ≤ L*(C*max R r*max R s)) :
    1/(2*L*q) ≤ A ∧ 1/(2*L*q) ≤ B ∧ 1/(2*L*q) ≤ C := by
  have hq₀ : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hs : 0 < s := hr.trans_le hrs
  have ht : 0 < t := hr.trans_le hrt
  have hm : max R s ≤ q*s := max_le (hRq.trans (mul_le_mul_of_nonneg_left hrs hq₀.le))
    (by nlinarith)
  rw [max_eq_left hrR] at h₁ h₃
  have ha : r ≤ L*A*R := by nlinarith [hR]
  have ha' : r ≤ L*A*(q*r) := ha.trans (mul_le_mul_of_nonneg_left hRq (mul_nonneg hL.le hA))
  have hb : s ≤ L*B*max R s := by nlinarith [hR]
  have hb' : s ≤ L*B*(q*s) := hb.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg hL.le hB))
  have hc : t ≤ L*C*max R s := by nlinarith [hR]
  have hc' : t ≤ L*C*(q*s) := hc.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg hL.le hC))
  have hst : s ≤ 2*t := by linarith
  have hc'' : t ≤ L*C*(q*(2*t)) := hc'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hst hq₀.le) (mul_nonneg hL.le hC))
  have hden : 0 < 2*L*q := by positivity
  refine ⟨(div_le_iff₀ hden).2 ?_,(div_le_iff₀ hden).2 ?_,(div_le_iff₀ hden).2 ?_⟩
  · have : 1 ≤ L*A*q := by nlinarith
    nlinarith
  · have : 1 ≤ L*B*q := by nlinarith
    nlinarith
  · have : 1 ≤ 2*L*C*q := by nlinarith
    nlinarith
end CannonReal
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
public noncomputable abbrev boundaryDist : Boundary D → Boundary D → ℝ :=
  @dist _ (visualMetricSpace D hδ).toDist
lemma boundaryDist_le_one (x y : Boundary D) : boundaryDist D hδ x y ≤ 1 := by
  induction x,y using Quotient.inductionOn₂ with | h r s =>
    dsimp only [boundaryDist, Quotient.mk', CayleyData.graph, Thin] at *
    apply (visualMetric_comparison D hδ r s).1.trans
    have hh := preDist_le_decay (visualExponent δ) r s 0
    have hh' : (preDist (visualExponent δ) r s : ℝ) ≤ (decay (visualExponent δ) r s 0 : ℝ) := by exact_mod_cast hh
    apply hh'.trans_eq
    simp [decay,product2,r.property.1,s.property.1]
    rfl
lemma normalize_closest (x y z : Boundary D) (hxy : x ≠ y)
    (hmin₁ : boundaryDist D hδ x y ≤ boundaryDist D hδ x z)
    (hmin₂ : boundaryDist D hδ x y ≤ boundaryDist D hδ y z) :
    ∃ g : G,
      let e := 1/(2*(8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ)))*Real.exp (2*visualExponent δ))
      e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g x) (boundaryTranslate D ⟨δ,hδ⟩ g y) ∧
      e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g x) (boundaryTranslate D ⟨δ,hδ⟩ g z) ∧
      e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g y) (boundaryTranslate D ⟨δ,hδ⟩ g z) := by
  let _ := visualMetricSpace D hδ
  have hr : 0 < boundaryDist D hδ x y := dist_pos.mpr hxy
  obtain ⟨k,hk₁,hk₂⟩ := visualScale_near δ hr (boundaryDist_le_one D hδ x y)
  obtain ⟨r,hrx⟩ := Quotient.exists_rep x
  subst x
  let g := (r.val k)⁻¹
  refine ⟨g,?_⟩
  have he₁ := (visual_expansion_ray D hδ r k (Quotient.mk' r) y).2
  have he₂ := (visual_expansion_ray D hδ r k (Quotient.mk' r) z).2
  have he₃ := (visual_expansion_ray D hδ r k y z).2
  have hself : boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' r) = 0 := dist_self _
  change visualScale δ k * boundaryDist D hδ (Quotient.mk' r) y ≤
    (8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ)))*
      (boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g (Quotient.mk' r))
        (boundaryTranslate D ⟨δ,hδ⟩ g y) * max (visualScale δ k)
        (boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' r)) *
        max (visualScale δ k) (boundaryDist D hδ (Quotient.mk' r) y)) at he₁
  change visualScale δ k * boundaryDist D hδ (Quotient.mk' r) z ≤
    (8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ)))*
      (boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g (Quotient.mk' r))
        (boundaryTranslate D ⟨δ,hδ⟩ g z) * max (visualScale δ k)
        (boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' r)) *
        max (visualScale δ k) (boundaryDist D hδ (Quotient.mk' r) z)) at he₂
  rw [hself,max_eq_left (visualScale_pos δ k).le] at he₁ he₂
  exact CannonReal.expansion_separation (visualScale_pos δ k) hr
    (by rw [Real.one_le_exp_iff]; have := visualExponent_pos δ; linarith)
    (by positivity) hk₁ hk₂ hmin₁ hmin₂ (dist_triangle _ _ _)
    dist_nonneg dist_nonneg dist_nonneg he₁ he₂ he₃
end CannonRelease
namespace CannonMetric
variable {X : Type*} [MetricSpace X]
lemma two_far_from_center (p x y z : X) {e : ℝ}
    (hxy : e ≤ dist x y) (hxz : e ≤ dist x z) (hyz : e ≤ dist y z) :
    (e/2 ≤ dist p x ∧ e/2 ≤ dist p y) ∨
    (e/2 ≤ dist p x ∧ e/2 ≤ dist p z) ∨
    (e/2 ≤ dist p y ∧ e/2 ≤ dist p z) := by
  have h₁ := dist_triangle_left x y p
  have h₂ := dist_triangle_left x z p
  have h₃ := dist_triangle_left y z p
  by_cases hx : e/2 ≤ dist p x
  · by_cases hy : e/2 ≤ dist p y
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr (Or.inl ⟨hx,by linarith⟩)
  · exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
end CannonMetric
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
lemma expansion_contraction (r : BasedRay D) (k : ℕ) (y z : Boundary D)
    {e : ℝ} (he : 0 ≤ e)
    (hy : e ≤ boundaryDist D hδ (Quotient.mk' r) y)
    (hz : e ≤ boundaryDist D hδ (Quotient.mk' r) z) :
    boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ (r.val k)⁻¹ y)
        (boundaryTranslate D ⟨δ,hδ⟩ (r.val k)⁻¹ z) * (e*e) ≤
      (2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ)))*visualScale δ k := by
  let _ := visualMetricSpace D hδ
  have h := (visual_expansion_ray D hδ r k y z).1
  have h₁ := mul_le_mul (hy.trans (le_max_right (visualScale δ k) _)) (hz.trans (le_max_right (visualScale δ k) _))
    he ((visualScale_pos δ k).le.trans (le_max_left _ _))
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ (r.val k)⁻¹ y)
      (boundaryTranslate D ⟨δ,hδ⟩ (r.val k)⁻¹ z) from dist_nonneg)
  have h₃ := mul_le_mul_of_nonneg_left (boundaryDist_le_one D hδ y z)
    (show 0 ≤ (2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ)))*visualScale δ k from
      mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (visualScale_pos δ k).le)
  rw [mul_one] at h₃
  exact h₂.trans (by simpa only [mul_assoc] using h.trans h₃)
lemma bounded_translate_lipschitz {B : ℕ} {g : G} (hg : D.graph.dist 1 g ≤ B)
    (x y : Boundary D) :
    boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g x) (boundaryTranslate D ⟨δ,hδ⟩ g y) ≤
      (2*Real.exp (visualExponent δ*(2*(3*B+4*δ):ℕ)))*boundaryDist D hδ x y := by
  let _ := visualMetricSpace D hδ
  apply (boundaryTranslate_lipschitz_bound D hδ g x y).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (visualExponent_pos δ).le
  exact_mod_cast (show 2*(3*D.graph.dist 1 g+4*δ) ≤ 2*(3*B+4*δ) by omega)
include hδ in
lemma proper_triple_word_bound (r s : BasedRay D) (hrs : ¬ (raySetoid D).r r s)
    {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ g : G, ∀ x y z : Boundary D,
      e ≤ boundaryDist D hδ x y → e ≤ boundaryDist D hδ x z → e ≤ boundaryDist D hδ y z →
      e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g x) (boundaryTranslate D ⟨δ,hδ⟩ g y) →
      e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g x) (boundaryTranslate D ⟨δ,hδ⟩ g z) →
      e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g y) (boundaryTranslate D ⟨δ,hδ⟩ g z) →
      D.graph.dist 1 g⁻¹ ≤ N := by
  let _ := visualMetricSpace D hδ
  obtain ⟨B,hB⟩ := coarse_prefix_of_distinct_rays D hδ r s hrs
  let M := 2*Real.exp (visualExponent δ*(2*(3*B+4*δ):ℕ))
  let U := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
  have hM : 0 < M := by positivity
  have hU : 0 < U := by positivity
  have hlim := (visualScale_tendsto_zero δ).const_mul (M*U)
  have hpos : 0 < e*(e/2*(e/2)) := by positivity
  have hsmall : ∀ᶠ k in atTop, M*U*visualScale δ k < e*(e/2*(e/2)) := by
    exact (tendsto_order.1 (by simpa only [mul_zero] using hlim)).2 _ hpos
  obtain ⟨N,hN⟩ := eventually_atTop.1 hsmall
  refine ⟨N,?_⟩
  intro g x y z hxy hxz hyz hgxy hgxz hgyz
  let k := D.graph.dist 1 g⁻¹
  obtain ⟨t,ht⟩ := hB g⁻¹
  let a := g*t.val k
  have ha : D.graph.dist 1 a ≤ B := by
    have hh := D.dist_mul_left g g⁻¹ (t.val k)
    rw [mul_inv_cancel] at hh
    exact hh.symm ▸ ht
  have hfac : a*(t.val k)⁻¹ = g := by simp only [a,mul_assoc,mul_inv_cancel,mul_one]
  have hpair (u v : Boundary D)
      (hu : e/2 ≤ boundaryDist D hδ (Quotient.mk' t) u)
      (hv : e/2 ≤ boundaryDist D hδ (Quotient.mk' t) v)
      (hguv : e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g u)
        (boundaryTranslate D ⟨δ,hδ⟩ g v)) : k ≤ N := by
    have hc := expansion_contraction D hδ t k u v (by positivity) hu hv
    have hl := bounded_translate_lipschitz D hδ ha
      (boundaryTranslate D ⟨δ,hδ⟩ (t.val k)⁻¹ u) (boundaryTranslate D ⟨δ,hδ⟩ (t.val k)⁻¹ v)
    rw [← boundaryTranslate_mul D ⟨δ,hδ⟩ a (t.val k)⁻¹ u,
      ← boundaryTranslate_mul D ⟨δ,hδ⟩ a (t.val k)⁻¹ v,hfac] at hl
    have hh := mul_le_mul_of_nonneg_right (hguv.trans hl)
      (show 0 ≤ e/2*(e/2) by positivity)
    have hh' := mul_le_mul_of_nonneg_left hc hM.le
    have hh'' : e*(e/2*(e/2)) ≤ M*U*visualScale δ k := by
      calc
        e*(e/2*(e/2)) ≤ M*(boundaryDist D hδ
          (boundaryTranslate D ⟨δ,hδ⟩ (t.val k)⁻¹ u)
          (boundaryTranslate D ⟨δ,hδ⟩ (t.val k)⁻¹ v) * (e/2*(e/2))) := by
            simpa only [M,mul_assoc] using hh
        _ ≤ M*(U*visualScale δ k) := hh'
        _ = M*U*visualScale δ k := (mul_assoc _ _ _).symm
    by_contra hn
    exact (not_lt_of_ge hh'') (hN k (by omega))
  rcases @CannonMetric.two_far_from_center (Boundary D) (visualMetricSpace D hδ) (Quotient.mk' t : Boundary D) x y z e hxy hxz hyz with
    ⟨hx,hy⟩ | ⟨hx,hz⟩ | ⟨hy,hz⟩
  · exact hpair x y hx hy hgxy
  · exact hpair x z hx hz hgxz
  · exact hpair y z hy hz hgyz
end CannonRelease
noncomputable section
open Set Metric Topology
namespace CannonPaths
variable {X : Type*} [MetricSpace X]
lemma joined_avoid_buffer {p u v : X} {r : ℝ}
    (h : JoinedIn {z | r < dist p z} u v) :
    ∃ s > r, JoinedIn {z | s < dist p z} u v := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set unitInterval).Nonempty)
    (continuous_const.dist h.somePath.continuous).continuousOn
  have hh : r < dist p (h.somePath t) := h.somePath_mem t
  refine ⟨(r+dist p (h.somePath t))/2,by linarith,h.somePath,fun a => ?_⟩
  have ha := ht (Set.mem_univ a)
  dsimp at ha ⊢
  linarith
variable [LocallyPathConnectedSpace X]
lemma isOpen_joined_avoid (r : ℝ) :
    IsOpen {t : X × X × X | JoinedIn {z | r < dist t.1 z} t.2.1 t.2.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨p,u,v⟩ h
  obtain ⟨s,hrs,hs⟩ := joined_avoid_buffer h
  let V := {z : X | s < dist p z}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_const.dist continuous_id)
  have hu : u ∈ pathComponentIn V u := mem_pathComponentIn_self hs.source_mem
  have hv : v ∈ pathComponentIn V v := mem_pathComponentIn_self hs.target_mem
  refine Filter.mem_of_superset (prod_mem_nhds (ball_mem_nhds p (sub_pos.mpr hrs))
    (prod_mem_nhds ((hV.pathComponentIn u).mem_nhds hu) ((hV.pathComponentIn v).mem_nhds hv))) ?_
  rintro ⟨p',u',v'⟩ ⟨hp',hu',hv'⟩
  have hj : JoinedIn V u' v' := hu'.symm.trans (hs.trans hv')
  apply hj.mono
  intro z hz
  have ht := dist_triangle p p' z
  have hp : dist p p' < s-r := by simpa only [mem_ball,dist_comm] using hp'
  dsimp [V] at hz ⊢
  linarith
theorem uniform_avoidance [CompactSpace X]
    (hpuncture : ∀ p : X, IsPathConnected ({p}ᶜ : Set X)) {e : ℝ} (he : 0 < e) :
    ∃ r > 0, ∀ p u v : X, e ≤ dist p u → e ≤ dist p v →
      JoinedIn {z | r < dist p z} u v := by
  classical
  let K : Set (X × X × X) := {t | e ≤ dist t.1 t.2.1 ∧ e ≤ dist t.1 t.2.2}
  have hK : IsCompact K := (IsClosed.inter
    (isClosed_le continuous_const (continuous_fst.dist (continuous_fst.comp continuous_snd)))
    (isClosed_le continuous_const (continuous_fst.dist (continuous_snd.comp continuous_snd)))).isCompact
  let V : {r : ℝ // 0 < r} → Set (X × X × X) := fun r =>
    {t | JoinedIn {z | r.val < dist t.1 z} t.2.1 t.2.2}
  have hcover : K ⊆ ⋃ r, V r := by
    rintro ⟨p,u,v⟩ ⟨hu,hv⟩
    have hpu : u ∈ ({p}ᶜ : Set X) := by
      simp only [mem_compl_iff,mem_singleton_iff]
      intro h; subst u; simp at hu; linarith
    have hpv : v ∈ ({p}ᶜ : Set X) := by
      simp only [mem_compl_iff,mem_singleton_iff]
      intro h; subst v; simp at hv; linarith
    have hj := (hpuncture p).joinedIn u hpu v hpv
    have hj' : JoinedIn {z | 0 < dist p z} u v := hj.mono (by
      intro z hz
      exact dist_pos.mpr (Ne.symm hz))
    obtain ⟨r,hr,hh⟩ := joined_avoid_buffer hj'
    exact mem_iUnion.mpr ⟨⟨r,hr⟩,hh⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V (fun r => isOpen_joined_avoid r.val) hcover
  let a : ℝ := ∏ t ∈ s, min 1 t.val
  have ha : 0 < a := Finset.prod_pos (fun t _ => lt_min (by norm_num) t.property)
  refine ⟨a,ha,fun p u v hu hv => ?_⟩
  obtain ⟨b,hb⟩ := mem_iUnion.mp (hs (show (p,u,v) ∈ K from ⟨hu,hv⟩))
  obtain ⟨hb,hh⟩ := mem_iUnion.mp hb
  have hab : a ≤ b.val := by
    have h1 : a ≤ min 1 b.val := by
      dsimp only [a]
      rw [← Finset.mul_prod_erase s (fun t => min 1 t.val) hb]
      exact mul_le_of_le_one_right (le_min zero_le_one b.property.le)
        (Finset.prod_le_one (fun t _ => le_min zero_le_one t.property.le) (fun t _ => min_le_left _ _))
    exact h1.trans (min_le_right _ _)
  exact hh.mono (fun z hz => lt_of_le_of_lt hab hz)
end CannonPaths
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


-- === MOD: OAI.Geometry.Cannon.Conformal.SphereTwo ===
section
section
section
section
section
section
section
noncomputable section
noncomputable section
open Set Topology
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonPaths
public abbrev SphereTwo := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
lemma sphere_locallyPathConnected : LocallyPathConnectedSpace SphereTwo := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) SphereTwo
lemma sphere_punctured_pathConnected (p : SphereTwo) :
    IsPathConnected ({p}ᶜ : Set SphereTwo) := by
  have hc := (isOpenEmbedding_stereographic_symm (norm_eq_of_mem_sphere p)).continuous
  have hh := isPathConnected_range hc
  have he : Set.range (stereographic (norm_eq_of_mem_sphere p)).symm = {p}ᶜ :=
    range_stereographic_symm (norm_eq_of_mem_sphere p) p.property
  rw [← he]
  exact hh
lemma sphere_pathConnected : PathConnectedSpace SphereTwo := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank]
  simp
end CannonPaths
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


-- === MOD: OAI.Geometry.Cannon.Boundary.ImageAwayPuncture ===
section
section
section
section
section
section
section
noncomputable section
noncomputable section
open Set Topology
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonPaths
open Set Metric
variable {X : Type*} [MetricSpace X]
lemma image_away_from_puncture {x y q : X} {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hy : dist x y ≤ R) (hq : 2*R ≤ dist x q) (f : X → X)
    (h : R*dist y q ≤ L*(dist (f y) (f q)*max R (dist x y)*max R (dist x q))) :
    1/(2*L) ≤ dist (f y) (f q) := by
  have hRq : R ≤ dist x q := by linarith
  rw [max_eq_left hy,max_eq_right hRq] at h
  have hh : dist y q ≤ L*dist (f y) (f q)*dist x q := by
    apply (mul_le_mul_iff_right₀ hR).mp
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  have ht := dist_triangle x y q
  have hdq : 0 < dist x q := lt_of_lt_of_le hR hRq
  apply (div_le_iff₀ (by positivity : 0 < 2*L)).mpr
  have hh' : dist x q ≤ (dist (f y) (f q)*(2*L))*dist x q := by nlinarith
  exact (mul_le_mul_iff_left₀ hdq).mp (by simpa only [one_mul] using hh')
lemma preimage_near_center {x y q : X} {R C e d : ℝ}
    (hR : 0 < R) (hC : 0 < C) (he : 0 < e) (hd : 0 < d)
    (hq : d ≤ dist x q) (hdiam : dist y q ≤ 1) (f : X → X)
    (hfar : e < dist (f y) (f q))
    (h : dist (f y) (f q)*max R (dist x y)*max R (dist x q) ≤ C*R*dist y q) :
    dist x y < (C/(e*d)+1)*R := by
  have hxy := dist_nonneg (x := x) (y := y)
  have hRq : 0 ≤ max R (dist x q) := hR.le.trans (le_max_left _ _)
  have hRy : 0 ≤ max R (dist x y) := hR.le.trans (le_max_left _ _)
  have h1 : e*dist x y*d ≤ dist (f y) (f q)*max R (dist x y)*max R (dist x q) :=
    mul_le_mul (mul_le_mul hfar.le (le_max_right _ _) hxy (dist_nonneg))
      (hq.trans (le_max_right _ _)) hd.le (mul_nonneg dist_nonneg hRy)
  have h2 : e*dist x y*d ≤ C*R := h1.trans (h.trans (mul_le_of_le_one_right (mul_nonneg hC.le hR.le) hdiam))
  have h3 : dist x y ≤ C/(e*d)*R := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos he hd)).mpr
    nlinarith
  nlinarith
end CannonPaths
namespace CannonRelease
open CannonGraph CannonVisual CannonPaths Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
theorem boundary_controlled_paths (φ : Boundary D ≃ₜ SphereTwo) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (x u v : Boundary D) (s : ℝ), 0 < s →
      boundaryDist D hδ x u ≤ s → boundaryDist D hδ x v ≤ s →
      JoinedIn {z | boundaryDist D hδ x z < L*s} u v := by
  let _ := visualMetricSpace D hδ
  let _ : LocallyPathConnectedSpace SphereTwo := CannonPaths.sphere_locallyPathConnected
  let _ : PathConnectedSpace SphereTwo := CannonPaths.sphere_pathConnected
  let _ : LocallyPathConnectedSpace (Boundary D) := φ.symm.isQuotientMap.locallyPathConnectedSpace
  let _ : PathConnectedSpace (Boundary D) := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  have hpuncture (p : Boundary D) : IsPathConnected ({p}ᶜ : Set (Boundary D)) := by
    have hh := (CannonPaths.sphere_punctured_pathConnected (φ p)).image φ.symm.continuous
    convert hh using 1
    ext z
    constructor
    · intro hz
      refine ⟨φ z,?_,φ.symm_apply_apply z⟩
      exact fun h => hz (φ.injective h)
    · rintro ⟨w,hw,hwz⟩ heq
      apply hw
      apply φ.symm.injective
      change z = p at heq
      simpa only [φ.symm_apply_apply] using hwz.trans heq
  let p : SphereTwo := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ),by simp⟩
  let a := φ.symm p
  let b := φ.symm (-p)
  have hab : a ≠ b := fun h => (ne_neg_of_mem_unit_sphere ℝ p) (φ.symm.injective h)
  let d := dist a b/2
  have hd : 0 < d := half_pos (dist_pos.mpr hab)
  have hfar (x : Boundary D) : ∃ q : Boundary D, d ≤ dist x q := by
    by_cases h : d ≤ dist x a
    · exact ⟨a,h⟩
    · refine ⟨b,?_⟩
      have hh := dist_triangle a x b
      rw [dist_comm a x] at hh
      dsimp [d] at *
      linarith
  let C := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
  let B := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  let A := Real.exp (2*visualExponent δ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := Real.exp_pos _
  obtain ⟨e,he,hpaths⟩ := CannonPaths.uniform_avoidance hpuncture
    (show 0 < 1/(2*B) by positivity)
  let t := min 1 (d/(2*A))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hd (by positivity))
  let F := (C/(e*d)+1)*A
  have hF : 0 < F := mul_pos (by positivity) hA
  let L := F+1/t+1
  have hL : 1 ≤ L := by
    have : 0 < 1/t := one_div_pos.mpr ht
    dsimp [L]
    linarith
  refine ⟨L,hL,fun x u v s hs hu hv => ?_⟩
  by_cases hsmall : s ≤ t
  · obtain ⟨k,hk,hk'⟩ := visualScale_near δ hs (hsmall.trans (min_le_left _ _))
    obtain ⟨r,hr⟩ := Quotient.exists_rep x
    subst x
    obtain ⟨q,hq⟩ := hfar (Quotient.mk' r)
    let f := boundaryHomeomorph D ⟨δ,hδ⟩ (r.val k)⁻¹
    have hp : 2*visualScale δ k ≤ boundaryDist D hδ (Quotient.mk' r) q := by
      have hh : 2*A*s ≤ d := by
        have hh := (le_div_iff₀ (by positivity : 0 < 2*A)).mp (hsmall.trans (min_le_right _ _))
        nlinarith
      have hh' : visualScale δ k ≤ A*s := hk'
      nlinarith
    have hu' : 1/(2*B) ≤ dist (f u) (f q) := image_away_from_puncture (X := Boundary D)
      (visualScale_pos δ k) hB (hu.trans hk) hp f (visual_expansion_ray D hδ r k u q).2
    have hv' : 1/(2*B) ≤ dist (f v) (f q) := image_away_from_puncture (X := Boundary D)
      (visualScale_pos δ k) hB (hv.trans hk) hp f (visual_expansion_ray D hδ r k v q).2
    have hj := hpaths (f q) (f u) (f v) (by simpa only [dist_comm] using hu')
      (by simpa only [dist_comm] using hv')
    have hm := hj.map f.symm.continuous
    simp only [f.symm_apply_apply] at hm
    apply hm.mono
    rintro z ⟨w,hw,rfl⟩
    have hz : boundaryDist D hδ (Quotient.mk' r) (f.symm w) < (C/(e*d)+1)*visualScale δ k := by
      apply preimage_near_center (X := Boundary D) (visualScale_pos δ k) hC he hd hq
        (boundaryDist_le_one D hδ _ _) f _ (visual_expansion_ray D hδ r k (f.symm w) q).1
      change e < dist (f q) w at hw
      simpa only [f.apply_symm_apply,dist_comm] using hw
    have hc : 0 ≤ C/(e*d)+1 := by positivity
    have hf : F ≤ L := by
      have : 0 < 1/t := one_div_pos.mpr ht
      dsimp [L]; linarith
    calc
      _ < (C/(e*d)+1)*visualScale δ k := hz
      _ ≤ (C/(e*d)+1)*(A*s) := mul_le_mul_of_nonneg_left hk' hc
      _ = F*s := by dsimp [F]; ring
      _ ≤ L*s := mul_le_mul_of_nonneg_right hf hs.le
  · have hts : t < s := lt_of_not_ge hsmall
    have hbig : 1 < L*s := by
      have hst : 1 < s/t := (lt_div_iff₀ ht).mpr (by simpa using hts)
      have hh : s/t ≤ L*s := by
        have hle : 1/t ≤ L := by dsimp [L]; linarith
        simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right hle hs.le
      exact hst.trans_le hh
    exact (joinedIn_univ.mpr (PathConnectedSpace.joined u v)).mono (fun z _ =>
      (boundaryDist_le_one D hδ x z).trans_lt hbig)
end CannonRelease
namespace CannonPaths
open Set Metric
lemma expansion_endpoint_clearance {R B A s d q : ℝ}
    (hR : 0<R) (hB : 0<B) (hA : 1 ≤ A) (hs : 0<s) (hq : 0 ≤ q)
    (hsd : s ≤ d) (hRA : R ≤ A*s)
    (hexp : R*d ≤ B*(q*R*max R d)) : 1/(B*A) ≤ q := by
  have hd : 0<d := hs.trans_le hsd
  have hAp : 0<A := zero_lt_one.trans_le hA
  have hmax : max R d ≤ A*d := max_le
    (hRA.trans (mul_le_mul_of_nonneg_left hsd hAp.le)) (by nlinarith)
  have hc : d ≤ B*q*max R d := by
    apply (mul_le_mul_iff_left₀ hR).mp
    nlinarith [hexp]
  have hm := mul_le_mul_of_nonneg_left hmax (mul_nonneg hB.le hq)
  have hh : 1 ≤ B*A*q := by nlinarith [hc,hm]
  apply (div_le_iff₀ (mul_pos hB hAp)).mpr
  nlinarith
lemma expansion_preimage_clearance {R C s d q e : ℝ}
    (hR : 0<R) (hC : 0<C) (hs : 0<s) (hsR : s ≤ R)
    (he : 0<e) (heq : e<q)
    (hexp : q*R*max R d ≤ C*R*d) : (e/C)*s<d := by
  have hq : 0<q := he.trans heq
  have hc : q*max R d ≤ C*d := by
    apply (mul_le_mul_iff_right₀ hR).mp
    nlinarith [hexp]
  have hm := mul_le_mul_of_nonneg_left (le_max_left R d) hq.le
  have heq' := mul_lt_mul_of_pos_right heq hs
  have hsR' := mul_le_mul_of_nonneg_left hsR hq.le
  have ht : e*s<C*d := by linarith
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ hC).mpr (by nlinarith)
end CannonPaths
namespace CannonRelease
open CannonGraph CannonVisual CannonPaths Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
theorem boundary_outside_paths (φ : Boundary D ≃ₜ SphereTwo) :
    ∃ c : ℝ, 0<c ∧ c ≤ 1 ∧ ∀ (x u v : Boundary D) (s : ℝ), 0<s →
      s ≤ boundaryDist D hδ x u → s ≤ boundaryDist D hδ x v →
      JoinedIn {z | c*s < boundaryDist D hδ x z} u v := by
  let _ := visualMetricSpace D hδ
  let _ : LocallyPathConnectedSpace SphereTwo := CannonPaths.sphere_locallyPathConnected
  let _ : LocallyPathConnectedSpace (Boundary D) := φ.symm.isQuotientMap.locallyPathConnectedSpace
  have hpuncture (p : Boundary D) : IsPathConnected ({p}ᶜ : Set (Boundary D)) := by
    have hh := (CannonPaths.sphere_punctured_pathConnected (φ p)).image φ.symm.continuous
    convert hh using 1
    ext z
    constructor
    · intro hz
      refine ⟨φ z,?_,φ.symm_apply_apply z⟩
      exact fun h => hz (φ.injective h)
    · rintro ⟨w,hw,hwz⟩ heq
      apply hw
      apply φ.symm.injective
      change z=p at heq
      simpa only [φ.symm_apply_apply] using hwz.trans heq
  let C := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
  let B := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  let A := Real.exp (2*visualExponent δ)
  have hC : 0<C := by dsimp [C]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hA : 1 ≤ A := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (visualExponent_pos δ).le)
  have hAp : 0<A := zero_lt_one.trans_le hA
  obtain ⟨e,he,hpaths⟩ := CannonPaths.uniform_avoidance hpuncture
    (show 0<1/(B*A) by positivity)
  let c := min 1 (e/C)
  have hc : 0<c := lt_min zero_lt_one (div_pos he hC)
  refine ⟨c,hc,min_le_left _ _,?_⟩
  intro x u v s hs hu hv
  have hsone : s ≤ 1 := hu.trans (boundaryDist_le_one D hδ x u)
  obtain ⟨k,hk,hk'⟩ := visualScale_near δ hs hsone
  obtain ⟨r,hr⟩ := Quotient.exists_rep x
  subst x
  let f := boundaryHomeomorph D ⟨δ,hδ⟩ (r.val k)⁻¹
  have hself : boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' r) = 0 := dist_self _
  have hund (y : Boundary D) (hy : s ≤ boundaryDist D hδ (Quotient.mk' r : Boundary D) y) :
      1/(B*A) ≤ (boundaryDist D hδ) (f (Quotient.mk' r : Boundary D)) (f y) := by
    apply expansion_endpoint_clearance (visualScale_pos δ k) hB hA hs dist_nonneg hy hk'
    have h := (visual_expansion_ray D hδ r k (Quotient.mk' r : Boundary D) y).2
    change visualScale δ k*(boundaryDist D hδ) (Quotient.mk' r : Boundary D) y ≤ B*((boundaryDist D hδ) (f (Quotient.mk' r : Boundary D)) (f y)*
      max (visualScale δ k) ((boundaryDist D hδ) (Quotient.mk' r : Boundary D) (Quotient.mk' r : Boundary D))*
      max (visualScale δ k) ((boundaryDist D hδ) (Quotient.mk' r : Boundary D) y)) at h
    simpa only [hself,max_eq_left (visualScale_pos δ k).le] using h
  have hj := hpaths (f (Quotient.mk' r : Boundary D)) (f u) (f v) (hund u hu) (hund v hv)
  have hm := hj.map f.symm.continuous
  simp only [f.symm_apply_apply] at hm
  apply hm.mono
  rintro z ⟨w,hw,rfl⟩
  have h := (visual_expansion_ray D hδ r k (Quotient.mk' r : Boundary D) (f.symm w)).1
  change (boundaryDist D hδ) (f (Quotient.mk' r : Boundary D)) (f (f.symm w))*
    max (visualScale δ k) ((boundaryDist D hδ) (Quotient.mk' r : Boundary D) (Quotient.mk' r : Boundary D))*
    max (visualScale δ k) ((boundaryDist D hδ) (Quotient.mk' r : Boundary D) (f.symm w)) ≤
    C*visualScale δ k*(boundaryDist D hδ) (Quotient.mk' r : Boundary D) (f.symm w) at h
  simp only [f.apply_symm_apply,hself,max_eq_left (visualScale_pos δ k).le] at h
  have hclear := expansion_preimage_clearance (visualScale_pos δ k) hC hs hk he hw h
  exact (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (e/C)) hs.le).trans_lt hclear
end CannonRelease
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


-- === MOD: OAI.Geometry.Cannon.Boundary.ExpansionGlobalUpper ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
namespace CannonPaths
lemma expansion_global_upper {R C d q a b : ℝ} (hR : 0<R) (hq : 0≤q)
    (hexp : q*max R a*max R b≤C*R*d) : q*R≤C*d := by
  have hh : q*R*R≤C*R*d := by
    calc
      q*R*R ≤ q*max R a*max R b := by gcongr <;> exact le_max_left ..
      _ ≤ C*R*d := hexp
  apply (mul_le_mul_iff_right₀ hR).mp
  nlinarith
end CannonPaths
namespace CannonRelease
open CannonGraph CannonVisual CannonPaths Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance expansionGlobalUpperSetoid : Setoid (BasedRay D) := raySetoid D
theorem boundary_uniform_expanding_homeomorphs :
    let _ := visualMetricSpace D hδ
    ∃ C η : ℝ, 0<C ∧ 0<η ∧ ∀ (x : Boundary D) (s : ℝ), 0<s → s≤1 →
      ∃ f : Boundary D ≃ₜ Boundary D,
        (∀ y z, dist (f y) (f z)*s≤C*dist y z) ∧
        (∀ y, s≤dist x y → η≤dist (f x) (f y)) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  let C := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
  let B := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  let A := Real.exp (2*visualExponent δ)
  have hC : 0<C := by dsimp [C]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hA : 1≤A := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (visualExponent_pos δ).le)
  have hAp : 0<A := zero_lt_one.trans_le hA
  refine ⟨C,1/(B*A),hC,by positivity,?_⟩
  intro x s hs hs₁
  obtain ⟨k,hk,hk'⟩ := visualScale_near δ hs hs₁
  obtain ⟨r,hr⟩ := Quotient.exists_rep x
  subst x
  let f := boundaryHomeomorph D ⟨δ,hδ⟩ (r.val k)⁻¹
  refine ⟨f,?_,?_⟩
  · intro y z
    have h := expansion_global_upper (visualScale_pos δ k) dist_nonneg
      (visual_expansion_ray D hδ r k y z).1
    change dist (f y) (f z)*visualScale δ k≤C*dist y z at h
    exact (mul_le_mul_of_nonneg_left hk dist_nonneg).trans h
  · intro y hy
    have h := (visual_expansion_ray D hδ r k (Quotient.mk' r) y).2
    change visualScale δ k*boundaryDist D hδ (Quotient.mk' r) y ≤
      B*(boundaryDist D hδ (f (Quotient.mk' r)) (f y)*
        max (visualScale δ k) (boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' r)) *
        max (visualScale δ k) (boundaryDist D hδ (Quotient.mk' r) y)) at h
    have hself : boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' r)=0 := dist_self _
    rw [hself,max_eq_left (visualScale_pos δ k).le] at h
    exact expansion_endpoint_clearance (visualScale_pos δ k) hB hA hs dist_nonneg hy hk' h
end CannonRelease
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Plane ===
section
section
section
section
section
section
section
noncomputable section
namespace CannonRegularDisk
open Metric
open Set Metric Topology
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
public abbrev RoundSphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
section Topological
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
public def IsRegularDisk (U : Set X) : Prop :=
  ∃ (e : Plane → X), IsOpenEmbedding e ∧ ∃ (q : Plane) (r : ℝ),
    0<r ∧ U=e '' ball q r
lemma IsRegularDisk.isOpen {U : Set X} (hU : IsRegularDisk U) : IsOpen U := by
  obtain ⟨e,he,q,r,hr,rfl⟩ := hU
  exact he.isOpenMap _ isOpen_ball
lemma IsRegularDisk.image {U : Set X} (hU : IsRegularDisk U) (f : X ≃ₜ Y) :
    IsRegularDisk (f '' U) := by
  obtain ⟨e,he,q,r,hr,rfl⟩ := hU
  exact ⟨f ∘ e,f.isOpenEmbedding.comp he,q,r,hr,by rw [image_comp]⟩
lemma IsRegularDisk.preimage {U : Set Y} (hU : IsRegularDisk U) (f : X ≃ₜ Y) :
    IsRegularDisk (f ⁻¹' U) := by
  simpa only [Homeomorph.image_symm] using hU.image f.symm
end Topological
section Metric
variable {X : Type*} [MetricSpace X]
theorem IsRegularDisk.closed_certificate {U : Set X} (hU : IsRegularDisk U) :
    IsCompact (closure U) ∧ ∃ (e : Plane → X), IsOpenEmbedding e ∧
      ∃ (q : Plane) (r : ℝ), 0<r ∧ U=e '' ball q r ∧
        closure U=e '' closedBall q r ∧ frontier U=e '' sphere q r := by
  obtain ⟨e,he,q,r,hr,rfl⟩ := hU
  have hc : closure (e '' ball q r)=e '' closedBall q r := by
    refine le_antisymm ?_ ?_
    · apply closure_minimal (image_mono ball_subset_closedBall)
      exact ((isCompact_closedBall q r).image he.continuous).isClosed
    · rw [←closure_ball q hr.ne']
      exact image_closure_subset_closure_image he.continuous
  have hf : frontier (e '' ball q r)=e '' sphere q r := by
    rw [frontier,interior_eq_iff_isOpen.mpr (he.isOpenMap _ isOpen_ball),hc,
      ←image_sdiff he.injective]
    congr 1
    ext z
    simp only [mem_sdiff,mem_closedBall,mem_ball,not_lt,mem_sphere]
    exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩
  exact ⟨hc ▸ (isCompact_closedBall q r).image he.continuous,e,he,q,r,hr,rfl,hc,hf⟩
lemma small_regular_disk (φ : X ≃ₜ RoundSphere) (x : X) {η : ℝ} (hη : 0<η) :
    ∃ U : Set X, IsRegularDisk U ∧ x ∈ U ∧ closure U ⊆ ball x η := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let h := stereographic' 2 (-φ x)
  have ht : h.target=univ := stereographic'_target _
  have hx : φ x ∈ h.source := by
    rw [show h.source={-φ x}ᶜ from stereographic'_source _]
    exact ne_neg_of_mem_unit_sphere ℝ (φ x)
  let e : Plane → X := φ.symm ∘ h.symm
  have he : IsOpenEmbedding e := φ.symm.isOpenEmbedding.comp (h.symm.isOpenEmbedding ht)
  let q := h (φ x)
  have heq : e q=x := by
    dsimp [e,q]
    rw [h.left_inv hx,φ.symm_apply_apply]
  have hn : e ⁻¹' ball x η ∈ 𝓝 q := by
    apply he.continuous.continuousAt.preimage_mem_nhds
    rw [heq]
    exact ball_mem_nhds x hη
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  let U := e '' ball q (r/2)
  have hU : IsRegularDisk U := ⟨e,he,q,r/2,half_pos hr,rfl⟩
  refine ⟨U,hU,⟨q,mem_ball_self (half_pos hr),heq⟩,?_⟩
  have hc : closure U ⊆ e '' closedBall q (r/2) := by
    apply closure_minimal (image_mono ball_subset_closedBall)
    exact ((isCompact_closedBall q (r/2)).image he.continuous).isClosed
  rintro y hy
  obtain ⟨z,hz,rfl⟩ := hc hy
  exact hsub (hz.trans_lt (half_lt_self hr))
theorem uniform_regular_disk_neighborhoods [CompactSpace X] (φ : X ≃ₜ RoundSphere)
    {η : ℝ} (hη : 0<η) :
    ∃ e : ℝ, 0<e ∧ ∀ x : X, ∃ U : Set X,
      IsRegularDisk U ∧ ball x e ⊆ U ∧ closure U ⊆ ball x η := by
  choose U hU hmem hsmall using fun x => small_regular_disk φ x (half_pos hη)
  have hcover : (univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,hmem x⟩
  obtain ⟨e,he,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x => (hU x).isOpen) hcover
  refine ⟨e,he,fun x => ?_⟩
  obtain ⟨p,hp⟩ := hLeb x (mem_univ x)
  have hxp : dist x p < η/2 := hsmall p (subset_closure (hp (mem_ball_self he)))
  refine ⟨U p,hU p,hp,?_⟩
  intro y hy
  have hyp := hsmall p hy
  have htri := dist_triangle y p x
  rw [dist_comm p x] at htri
  change dist y x<η
  change dist y p<η/2 at hyp
  linarith
end Metric
end CannonRegularDisk
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.SpherePuncturedChart ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
namespace CannonPolygonal
open CannonRegularDisk
variable {X : Type*} [TopologicalSpace X]
theorem sphere_punctured_chart
    (φ : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p : X) :
    ∃ e : Plane → X, IsOpenEmbedding e ∧ range e={p}ᶜ := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let h := stereographic' 2 (φ p)
  have ht : h.target=univ := stereographic'_target _
  have hs : h.source={φ p}ᶜ := stereographic'_source _
  let e : Plane → X := φ.symm ∘ h.symm
  have he : IsOpenEmbedding e := φ.symm.isOpenEmbedding.comp (h.symm.isOpenEmbedding ht)
  refine ⟨e,he,?_⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change φ.symm (h.symm z)≠p
    intro hh
    have hz : h.symm z∈h.source := h.map_target (by rw [ht]; trivial)
    rw [hs] at hz
    apply hz
    have hh' := congrArg φ hh
    simpa only [φ.apply_symm_apply,mem_singleton_iff] using hh'
  · intro hx
    have hxp : φ x∈h.source := by
      rw [hs]
      exact fun hh => hx (mem_singleton_iff.mpr (φ.injective (mem_singleton_iff.mp hh)))
    refine ⟨h (φ x),?_⟩
    dsimp only [e,Function.comp_apply]
    rw [h.left_inv hxp,φ.symm_apply_apply]
end CannonPolygonal
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.HomeoPlane ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
namespace CannonRegularDisk
open Metric
universe u v
variable {X : Type u} [TopologicalSpace X]
lemma IsRegularDisk.homeo_plane {U : Set X} (hU : IsRegularDisk U) : Nonempty (U ≃ₜ Plane) := by
  obtain ⟨e,he,q,r,hr,rfl⟩ := hU
  let b : Plane ≃ₜ ball q r := Homeomorph.unitBall.trans
    (OpenPartialHomeomorph.unitBallBall q r hr).toHomeomorphSourceTarget
  exact ⟨(b.trans (he.isEmbedding.homeomorphImage (ball q r))).symm⟩
lemma IsRegularDisk.tietzeExtension {U : Set X} (hU : IsRegularDisk U) :
    TietzeExtension.{v} U := by
  let : TietzeExtension.{v} Plane := TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ))
  obtain ⟨e⟩ := hU.homeo_plane
  exact TietzeExtension.of_homeo e
theorem IsRegularDisk.extend {Y : Type v} [TopologicalSpace Y] [NormalSpace Y]
    {U : Set X} (hU : IsRegularDisk U) {S : Set Y} (hS : IsClosed S)
    (f : C(S,X)) (hf : ∀ y, f y∈U) :
    ∃ F : C(Y,X), (∀ y, F y∈U) ∧ F.restrict S=f := by
  let : TietzeExtension.{v} U := hU.tietzeExtension
  exact f.exists_forall_mem_restrict_eq hS hf
end CannonRegularDisk
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FiniteSupport ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
namespace CannonEmbeddedArc
namespace Arc
variable {X : Type*} [TopologicalSpace X]
lemma trans_injective {x y z : X} (a : Path x y) (b : Path y z)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hmeet : ∀ s t, a s=b t → s=1 ∧ t=0) : Function.Injective (a.trans b) := by
  intro s t he
  rw [Path.trans_apply,Path.trans_apply] at he
  split_ifs at he with hs ht ht
  · have h := congrArg Subtype.val (ha he)
    apply Subtype.ext
    dsimp at h
    linarith
  · obtain ⟨h₁,h₂⟩ := hmeet _ _ he
    have h₁' := congrArg Subtype.val h₁
    have h₂' := congrArg Subtype.val h₂
    apply Subtype.ext
    dsimp at h₁' h₂'
    linarith
  · obtain ⟨h₁,h₂⟩ := hmeet _ _ he.symm
    have h₁' := congrArg Subtype.val h₁
    have h₂' := congrArg Subtype.val h₂
    apply Subtype.ext
    dsimp at h₁' h₂'
    linarith
  · have h := congrArg Subtype.val (hb he)
    apply Subtype.ext
    dsimp at h
    linarith
theorem extend_arc [T2Space X] (a b : Arc X) (hab : a 1=b 0)
    (hy : b 1∉range a) :
    ∃ c : Arc X, c 0=a 0 ∧ c 1=b 1 ∧ range c⊆range a∪range b := by
  have hc : IsCompact (b ⁻¹' range a) :=
    (a.compact_range.isClosed.preimage b.continuous).isCompact
  have hn : (b ⁻¹' range a).Nonempty := ⟨0,⟨1,hab⟩⟩
  obtain ⟨v,hv⟩ := hc.exists_isGreatest hn
  obtain ⟨u,hu⟩ := hv.1
  have hv₁ : v≠1 := fun h => hy (h ▸ hv.1)
  let d := b.subarc v 1 hv₁
  have hd₀ : d 0=a u := (subarc_zero ..).trans hu.symm
  have hd₁ : d 1=b 1 := subarc_one ..
  have hds : range d⊆range b := subarc_range_subset ..
  have hmeet : ∀ s t, a s=d t → s=u ∧ t=0 := by
    intro s t he
    have hin : Icc.convexComb v 1 t∈b ⁻¹' range a := ⟨s,he⟩
    have hle := hv.2 hin
    have hvlt : (v:ℝ)<1 := lt_of_le_of_ne v.property.2 (fun h => hv₁ (Subtype.ext h))
    have hle' : (1-(t:ℝ))*(v:ℝ)+(t:ℝ)*1≤v := by
      change (1-(t:ℝ))*(v:ℝ)+(t:ℝ)*1≤v at hle
      exact hle
    have ht : t=0 := by
      apply Subtype.ext
      dsimp
      nlinarith [t.property.1]
    refine ⟨?_,ht⟩
    apply a.injective
    simpa only [ht,hd₀] using he
  by_cases hu₀ : u=0
  · refine ⟨d,by simpa only [hu₀] using hd₀,hd₁,hds.trans subset_union_right⟩
  · let c := a.subarc 0 u (Ne.symm hu₀)
    let p : Path (a 0) (a u) := ⟨c.map,subarc_zero ..,subarc_one ..⟩
    let q : Path (a u) (b 1) := ⟨d.map,hd₀,hd₁⟩
    have hpq : ∀ s t, p s=q t → s=1 ∧ t=0 := by
      intro s t he
      obtain ⟨hs,ht⟩ := hmeet (Icc.convexComb 0 u s) t he
      refine ⟨?_,ht⟩
      have huc : (u:ℝ)≠0 := fun h => hu₀ (Subtype.ext h)
      have hh := congrArg Subtype.val hs
      simp only [Icc.coe_convexComb] at hh
      apply Subtype.ext
      dsimp at hh ⊢
      have heq : ((s:ℝ)-1)*(u:ℝ)=0 := by nlinarith [hh]
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right huc)
    refine ⟨⟨(p.trans q).toContinuousMap,trans_injective p q c.injective d.injective hpq⟩,
      (p.trans q).source,(p.trans q).target,?_⟩
    change range (p.trans q)⊆range a∪range b
    rw [Path.trans_range]
    exact union_subset_union (subarc_range_subset a 0 u (Ne.symm hu₀)) hds
end Arc
end CannonEmbeddedArc
namespace CannonPolygonal
open CannonEmbeddedArc CannonEmbeddedArc.Arc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def FiniteSupport (S : Set E) : Prop :=
  ∃ P : Finset (E×E), S⊆⋃ p∈P, segment ℝ p.1 p.2
lemma FiniteSupport.mono {S T : Set E} (hT : FiniteSupport T) (hST : S⊆T) :
    FiniteSupport S := by
  obtain ⟨P,hP⟩ := hT
  exact ⟨P,hST.trans hP⟩
lemma FiniteSupport.segment (x y : E) : FiniteSupport (segment ℝ x y) := by
  classical
  exact ⟨{(x,y)},by simp⟩
lemma FiniteSupport.union {S T : Set E} (hS : FiniteSupport S) (hT : FiniteSupport T) :
    FiniteSupport (S∪T) := by
  classical
  obtain ⟨P,hP⟩ := hS
  obtain ⟨Q,hQ⟩ := hT
  refine ⟨P∪Q,?_⟩
  intro x hx
  rcases hx with hx|hx
  · obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hP hx)
    exact mem_iUnion₂.mpr ⟨p,Finset.mem_union_left Q hp,hx⟩
  · obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hQ hx)
    exact mem_iUnion₂.mpr ⟨p,Finset.mem_union_right P hp,hx⟩
public def PolyJoined (U : Set E) : E → E → Prop :=
  Relation.ReflTransGen (fun x y => segment ℝ x y⊆U)
lemma polyJoined_of_open_preconnected {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y : E} (hx : x∈U) (hy : y∈U) : PolyJoined U x y := by
  let V := {z | z∈U ∧ PolyJoined U x z}
  let W := {z | z∈U ∧ ¬PolyJoined U x z}
  have hstep (z : E) (hz : z∈U) :
      ∃ ε : ℝ, 0<ε ∧ ∀ w∈ball z ε, segment ℝ z w⊆U := by
    obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU z hz
    exact ⟨ε,hε,fun w hw => ((convex_ball z ε).segment_subset (mem_ball_self hε) hw).trans hεU⟩
  have hV : IsOpen V := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨ε,hε,hs⟩ := hstep z hz.1
    refine ⟨ε,hε,fun w hw => ⟨(hs w hw) (right_mem_segment ..),hz.2.tail (hs w hw)⟩⟩
  have hW : IsOpen W := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨ε,hε,hs⟩ := hstep z hz.1
    refine ⟨ε,hε,fun w hw => ⟨(hs w hw) (right_mem_segment ..),?_⟩⟩
    intro hj
    apply hz.2 (hj.tail ?_)
    simpa only [segment_symm] using hs w hw
  have hs : U⊆V∪W := by intro z hz; by_cases hj : PolyJoined U x z <;> simp_all [V,W]
  have hd : Disjoint V W := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact hz'.2 hz.2
  have hv : x∈U∩V := ⟨hx,hx,.refl⟩
  exact (hc.subset_left_of_subset_union hV hW hd hs ⟨x,hv⟩ hy).2
theorem polyJoined_arc {U : Set E} {x y : E} (h : PolyJoined U x y) (hne : x≠y) :
    ∃ a : Arc E, a 0=x ∧ a 1=y ∧ range a⊆U ∧ FiniteSupport (range a) := by
  have hh : x=y ∨ ∃ a : Arc E, a 0=x ∧ a 1=y ∧ range a⊆U ∧ FiniteSupport (range a) := by
    clear hne
    induction h with
    | refl => exact Or.inl rfl
    | @tail y z _ hyz ih =>
      by_cases hxz : x=z
      · exact Or.inl hxz
      · apply Or.inr
        rcases ih with rfl|⟨a,ha₀,ha₁,haU,haS⟩
        · let b : Arc E := ⟨(Path.segment x z).toContinuousMap,Path.segment_injective_of_ne hxz⟩
          refine ⟨b,(Path.segment x z).source,(Path.segment x z).target,?_,?_⟩
          · change range (Path.segment x z)⊆U
            rwa [Path.range_segment]
          · change FiniteSupport (range (Path.segment x z))
            rw [Path.range_segment]
            exact FiniteSupport.segment x z
        · by_cases hz : z∈range a
          · obtain ⟨t,ht⟩ := hz
            have ht₀ : (0:I)≠t := fun h => hxz (ha₀.symm.trans ((congrArg a h).trans ht))
            refine ⟨a.subarc 0 t ht₀,(subarc_zero ..).trans ha₀,(subarc_one ..).trans ht,
              (subarc_range_subset ..).trans haU,haS.mono (subarc_range_subset ..)⟩
          · have hyz' : y≠z := fun h => hz ⟨1,ha₁.trans h⟩
            let b : Arc E := ⟨(Path.segment y z).toContinuousMap,Path.segment_injective_of_ne hyz'⟩
            have hb₀ : b 0=y := (Path.segment y z).source
            have hb₁ : b 1=z := (Path.segment y z).target
            have hbR : range b=segment ℝ y z := Path.range_segment y z
            obtain ⟨c,hc₀,hc₁,hcs⟩ := extend_arc a b (ha₁.trans hb₀.symm) (by simpa only [hb₁] using hz)
            refine ⟨c,hc₀.trans ha₀,hc₁.trans hb₁,hcs.trans (union_subset haU ?_),
              (haS.union ?_).mono hcs⟩
            · rwa [hbR]
            · rw [hbR]
              exact FiniteSupport.segment y z
  exact hh.resolve_left hne
theorem open_preconnected_arc {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y : E} (hx : x∈U) (hy : y∈U) (hne : x≠y) :
    ∃ a : Arc E, a 0=x ∧ a 1=y ∧ range a⊆U ∧ FiniteSupport (range a) :=
  polyJoined_arc (polyJoined_of_open_preconnected hU hc hx hy) hne
end CannonPolygonal
namespace CannonRegularDisk
variable {X : Type*} [TopologicalSpace X]
lemma IsRegularDisk.isPathConnected {U : Set X} (hU : IsRegularDisk U) : IsPathConnected U := by
  obtain ⟨h⟩ := hU.homeo_plane
  let _ : PathConnectedSpace U := h.symm.surjective.pathConnectedSpace h.symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
lemma IsRegularDisk.punctured_pathConnected [T1Space X] {U : Set X}
    (hU : IsRegularDisk U) (p : X) : IsPathConnected (U\{p}) := by
  by_cases hp : p∈U
  · obtain ⟨h⟩ := hU.homeo_plane
    let q : U := ⟨p,hp⟩
    have hc := isPathConnected_compl_singleton_of_one_lt_rank (E:=Plane)
      (by rw [←Module.finrank_eq_rank]; simp) (h q)
    have hi := hc.image (continuous_subtype_val.comp h.symm.continuous)
    have heq : (fun z : Plane => (h.symm z).val) '' {h q}ᶜ=U\{p} := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        refine ⟨(h.symm z).property,?_⟩
        intro he
        have he' : h.symm z=q := Subtype.ext (mem_singleton_iff.mp he)
        have hh := congrArg h he'
        exact hz (by simpa using hh)
      · rintro ⟨hx,hxp⟩
        refine ⟨h ⟨x,hx⟩,?_,by simp⟩
        intro he
        apply hxp
        have hh := h.injective (mem_singleton_iff.mp he)
        exact mem_singleton_iff.mpr (congrArg Subtype.val hh)
    change IsPathConnected ((fun z : Plane => (h.symm z).val) '' {h q}ᶜ) at hi
    rwa [heq] at hi
  · have heq : U\{p}=U := by
      ext x
      simp only [mem_sdiff,mem_singleton_iff]
      exact ⟨And.left,fun hx => ⟨hx,fun h => hp (h ▸ hx)⟩⟩
    rw [heq]
    exact hU.isPathConnected
end CannonRegularDisk
namespace CannonPolygonal
open CannonEmbeddedArc CannonEmbeddedArc.Arc CannonRegularDisk
variable {X : Type*} [TopologicalSpace X] [T1Space X]
theorem regular_disk_chart_arc (e : Plane → X) (he : IsOpenEmbedding e)
    (p : X) (hrange : range e={p}ᶜ) {U : Set X} (hU : IsRegularDisk U)
    {x y : X} (hx : x∈U) (hy : y∈U) (hxp : x≠p) (hyp : y≠p) (hxy : x≠y) :
    ∃ a : Arc X, a 0=x ∧ a 1=y ∧ range a⊆U ∧
      ∃ P : Finset (Plane×Plane), range a⊆e '' (⋃ q∈P, segment ℝ q.1 q.2) := by
  let V := U\{p}
  have hV : IsOpen V := hU.isOpen.sdiff isClosed_singleton
  have hVc : IsPathConnected V := hU.punctured_pathConnected p
  have hVs : V⊆range e := by intro z hz; rw [hrange]; exact hz.2
  have hc : IsPreconnected (e ⁻¹' V) :=
    hVc.isConnected.isPreconnected.preimage_of_isOpenMap he.injective he.isOpenMap hVs
  obtain ⟨u,hu⟩ := hVs ⟨hx,by simpa using hxp⟩
  obtain ⟨v,hv⟩ := hVs ⟨hy,by simpa using hyp⟩
  have huv : u≠v := fun h => hxy (hu.symm.trans ((congrArg e h).trans hv))
  obtain ⟨b,hb₀,hb₁,hbV,P,hP⟩ := open_preconnected_arc (hV.preimage he.continuous) hc
    (show u∈e ⁻¹' V from by rw [mem_preimage,hu]; exact ⟨hx,by simpa using hxp⟩)
    (show v∈e ⁻¹' V from by rw [mem_preimage,hv]; exact ⟨hy,by simpa using hyp⟩) huv
  let a : Arc X := ⟨⟨fun t => e (b t),he.continuous.comp b.continuous⟩,he.injective.comp b.injective⟩
  refine ⟨a,(congrArg e hb₀).trans hu,(congrArg e hb₁).trans hv,?_,P,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (hbV (mem_range_self t)).1
  · rintro _ ⟨t,rfl⟩
    exact ⟨b t,hP (mem_range_self t),rfl⟩
end CannonPolygonal
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.NetJoined ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
namespace CannonGraphCore
variable {X : Type*} [MetricSpace X] [PreconnectedSpace X]
theorem net_joined {r : ℝ} (hr : 0<r) (T Q : Set X) (hTQ : T⊆Q)
    (hcover : ∀ x : X, ∃ t∈T, dist x t≤r)
    (hjoin : ∀ x∈T, ∀ y∈T, dist x y<4*r → JoinedIn Q x y)
    {a : X} (ha : a∈T) : ∀ b∈T, JoinedIn Q a b := by
  let U := ⋃ (t : X) (_ : t∈T) (_ : JoinedIn Q a t), ball t (2*r)
  let V := ⋃ (t : X) (_ : t∈T) (_ : ¬JoinedIn Q a t), ball t (2*r)
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hdisj : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro z hzU hzV
    simp only [U,mem_iUnion] at hzU
    obtain ⟨t,ht,hjt,hzt⟩ := hzU
    simp only [V,mem_iUnion] at hzV
    obtain ⟨u,hu,hju,hzu⟩ := hzV
    have hdt : dist z t<2*r := hzt
    have hdu : dist z u<2*r := hzu
    have htu : dist t u<4*r := by
      have hh := dist_triangle t z u
      rw [dist_comm t z] at hh
      linarith
    exact hju (hjt.trans (hjoin t ht u hu htu))
  have hcover' : (univ : Set X)⊆U∪V := by
    intro x _
    obtain ⟨t,ht,hxt⟩ := hcover x
    have hxt' : x∈ball t (2*r) := hxt.trans_lt (by linarith)
    by_cases hj : JoinedIn Q a t
    · exact Or.inl (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨ht,mem_iUnion.mpr ⟨hj,hxt'⟩⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨ht,mem_iUnion.mpr ⟨hj,hxt'⟩⟩⟩)
  have haU : a∈U := mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,
    mem_iUnion.mpr ⟨JoinedIn.refl (hTQ ha),mem_ball_self (by positivity)⟩⟩⟩
  have hall := isPreconnected_univ.subset_left_of_subset_union hU hV hdisj hcover' ⟨a,mem_univ a,haU⟩
  intro b hb
  have hbU := hall (mem_univ b)
  simp only [U,mem_iUnion] at hbU
  obtain ⟨t,ht,hjt,hbt⟩ := hbU
  apply hjt.trans (hjoin t ht b hb ?_)
  have hbt' : dist b t<2*r := hbt
  rw [dist_comm]
  linarith
end CannonGraphCore
namespace CannonGraphCore
variable {X ι : Type*} [TopologicalSpace X]
theorem component_whole_edges (E : ι → C(I,X)) (T : Set X) (a : X)
    (_ha : a∈T)
    (hT : ∀ t∈T, JoinedIn ((⋃ i, range (E i))∪T) a t) :
    let Q := (⋃ i, range (E i))∪T
    let J := {i : ι // E i 0∈pathComponentIn Q a}
    pathComponentIn Q a = (⋃ j : J, range (E j.val))∪T := by
  dsimp only
  let Q := (⋃ i, range (E i))∪T
  let _ : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by norm_num⟩)
  have hed (i : ι) : range (E i)⊆Q := by
    intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨i,hx⟩)
  have hc (i : ι) : IsPathConnected (range (E i)) := isPathConnected_range (E i).continuous
  apply Set.Subset.antisymm
  · intro x hx
    rcases pathComponentIn_subset hx with h|h
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have h₀ : E i 0∈pathComponentIn Q a := hx.trans ((hc i).joinedIn x hi _ (mem_range_self 0) |>.mono (hed i))
      exact Or.inl (mem_iUnion.mpr ⟨⟨i,h₀⟩,hi⟩)
    · exact Or.inr h
  · intro x hx
    rcases hx with h|h
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact i.property.trans ((hc i.val).joinedIn _ (mem_range_self 0) _ hi |>.mono (hed i.val))
    · exact hT x h
theorem path_range_in_component {Q : Set X} {a x y : X} (hax : JoinedIn Q a x)
    (p : Path x y) (hp : range p⊆Q) : range p⊆pathComponentIn Q a := by
  let _ : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by norm_num⟩)
  intro z hz
  have hc : IsPathConnected (range p) := isPathConnected_range p.continuous
  have hx : x∈range p := ⟨0,p.source⟩
  exact hax.trans ((hc.joinedIn x hx z hz).mono hp)
end CannonGraphCore
namespace CannonGraphCore
variable {X ι : Type*} [TopologicalSpace X]
theorem component_retains_edges (E : ι → C(I,X)) {Q : Set X} {a x : X}
    (hEQ : (⋃ i, range (E i))⊆Q) (hx : x∈pathComponentIn Q a)
    (hxE : x∈⋃ i, range (E i)) :
    x∈⋃ j : {i : ι // E i 0∈pathComponentIn Q a}, range (E j.val) := by
  let _ : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by norm_num⟩)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxE
  have h₀ : E i 0∈pathComponentIn Q a := hx.trans
    (((isPathConnected_range (E i).continuous).joinedIn x hi _ (mem_range_self 0)).mono
      (fun z hz => hEQ (mem_iUnion.mpr ⟨i,hz⟩)))
  exact mem_iUnion.mpr ⟨⟨i,h₀⟩,hi⟩
end CannonGraphCore
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.WordBall ===
section
section
section
section
section
section
namespace CannonPaths
lemma expansion_image_small {R C s e d q : ℝ}
    (hR : 0<R) (hC : 0<C) (_hs : 0<s) (hsR : s ≤ R)
    (he : 0<e) (hq : 0≤q) (hd : d<(e/C)*s)
    (hexp : q*R*max R d ≤ C*R*d) : q<e := by
  have hc : q*max R d ≤ C*d := by
    apply (mul_le_mul_iff_right₀ hR).mp
    nlinarith [hexp]
  have hm := mul_le_mul_of_nonneg_left (le_max_left R d) hq
  have hd' : C*d<e*s := by
    rw [div_mul_eq_mul_div] at hd
    have hh := (lt_div_iff₀ hC).mp hd
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hsR he.le
  exact (mul_lt_mul_iff_right₀ hR).mp (by linarith)
end CannonPaths
namespace CannonRelease
open CannonGraph CannonVisual CannonPaths CannonRegularDisk Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
theorem boundary_controlled_regular_disks (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ c : ℝ, 0<c ∧ c≤1 ∧ ∀ (x : Boundary D) (s : ℝ), 0<s → s≤1 →
      ∃ U : Set (Boundary D), IsRegularDisk U ∧ ball x (c*s) ⊆ U ∧ closure U ⊆ ball x s := by
  let _ := visualMetricSpace D hδ
  dsimp only
  let C := 2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ))
  let B := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  let A := Real.exp (2*visualExponent δ)
  have hC : 0<C := by dsimp [C]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hA : 1≤A := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (visualExponent_pos δ).le)
  have hAp : 0<A := zero_lt_one.trans_le hA
  obtain ⟨e,he,hdisks⟩ := uniform_regular_disk_neighborhoods φ
    (show 0<1/(2*(B*A)) by positivity)
  let c := min 1 (e/C)
  have hc : 0<c := lt_min zero_lt_one (div_pos he hC)
  refine ⟨c,hc,min_le_left _ _,?_⟩
  intro x s hs hsone
  obtain ⟨k,hk,hk'⟩ := visualScale_near δ hs hsone
  obtain ⟨r,hr⟩ := Quotient.exists_rep x
  subst x
  let f := boundaryHomeomorph D ⟨δ,hδ⟩ (r.val k)⁻¹
  obtain ⟨V,hV,hinner,houter⟩ := hdisks (f (Quotient.mk' r : Boundary D))
  have hcomm (z w : Boundary D) : boundaryDist D hδ z w = boundaryDist D hδ w z := dist_comm z w
  have hself : boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' r)=0 := dist_self _
  refine ⟨f ⁻¹' V,hV.preimage f,?_,?_⟩
  · intro y hy
    apply hinner
    have hy' : boundaryDist D hδ (Quotient.mk' r) y < c*s := by
      change boundaryDist D hδ y (Quotient.mk' r) < c*s at hy
      exact (hcomm (Quotient.mk' r) y).trans_lt hy
    have hy'' : boundaryDist D hδ (Quotient.mk' r) y < (e/C)*s :=
      hy'.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le)
    have hh := (visual_expansion_ray D hδ r k (Quotient.mk' r) y).1
    change boundaryDist D hδ (f (Quotient.mk' r)) (f y)*
      max (visualScale δ k) (boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' r))*
      max (visualScale δ k) (boundaryDist D hδ (Quotient.mk' r) y) ≤
      C*visualScale δ k*boundaryDist D hδ (Quotient.mk' r) y at hh
    rw [hself,max_eq_left (visualScale_pos δ k).le] at hh
    have hsmall := expansion_image_small (visualScale_pos δ k) hC hs hk he dist_nonneg hy'' hh
    change boundaryDist D hδ (f y) (f (Quotient.mk' r)) < e
    rwa [hcomm]
  · intro y hy
    have hy' : f y ∈ closure V := by rwa [←f.preimage_closure] at hy
    have him : boundaryDist D hδ (f (Quotient.mk' r)) (f y)<1/(2*(B*A)) := by
      have hh := houter hy'
      change boundaryDist D hδ (f y) (f (Quotient.mk' r)) < 1/(2*(B*A)) at hh
      rwa [hcomm] at hh
    have hd : boundaryDist D hδ (Quotient.mk' r) y<s := by
      by_contra hn
      have hh := (visual_expansion_ray D hδ r k (Quotient.mk' r) y).2
      change visualScale δ k*boundaryDist D hδ (Quotient.mk' r) y ≤
        B*(boundaryDist D hδ (f (Quotient.mk' r)) (f y)*
        max (visualScale δ k) (boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' r))*
        max (visualScale δ k) (boundaryDist D hδ (Quotient.mk' r) y)) at hh
      rw [hself,max_eq_left (visualScale_pos δ k).le] at hh
      have hfar := expansion_endpoint_clearance (visualScale_pos δ k) hB hA hs
        dist_nonneg (le_of_not_gt hn) hk' hh
      have hhalf : 1/(2*(B*A))<1/(B*A) := by
        apply one_div_lt_one_div_of_lt (mul_pos hB hAp)
        nlinarith [mul_pos hB hAp]
      exact (hfar.trans_lt him).not_ge hhalf.le
    change boundaryDist D hδ y (Quotient.mk' r) < s
    exact (hcomm y (Quotient.mk' r)).trans_lt hd
end CannonRelease
end
section
noncomputable section
noncomputable section
open Set Topology
noncomputable section
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G)
variable (hthin : D.ThinTriangles)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open Set Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) (hthin : D.ThinTriangles)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
open scoped NNReal
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
end CannonRelease
namespace CannonMetric
open Set Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]
lemma compact_packing_bound {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ s : Finset X, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → e ≤ dist x y) → s.card ≤ N := by
  classical
  obtain ⟨t,_,ht,hcover⟩ := (isCompact_univ : IsCompact (univ : Set X)).finite_cover_balls (show 0 < e/3 by positivity)
  let T := ht.toFinset
  have hT (x : X) : ∃ y ∈ T, dist x y < e/3 := by
    have := hcover (mem_univ x)
    obtain ⟨y,hy⟩ := mem_iUnion.mp this
    obtain ⟨hyt,hxy⟩ := mem_iUnion.mp hy
    exact ⟨y,ht.mem_toFinset.mpr hyt,hxy⟩
  choose f hf hf' using hT
  refine ⟨T.card,fun s hs => ?_⟩
  let F : ↥s → ↥T := fun x => ⟨f x,hf x⟩
  have hinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    by_contra hn
    have h := dist_triangle x.val (f x.val) y.val
    have hh : f x.val = f y.val := congrArg Subtype.val hxy
    rw [hh,dist_comm (f y.val) y.val] at h
    have h₁ := hf' x.val
    have h₂ := hf' y.val
    rw [hh] at h₁
    have h₃ := hs x.val x.property y.val y.property hn
    linarith
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hinj
end CannonMetric
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
lemma finite_triple_translates (r s : BasedRay D) (hrs : ¬ (raySetoid D).r r s)
    {e : ℝ} (he : 0 < e) :
    {g : G | ∃ x y z : Boundary D,
      e ≤ boundaryDist D hδ x y ∧ e ≤ boundaryDist D hδ x z ∧ e ≤ boundaryDist D hδ y z ∧
      e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g x) (boundaryTranslate D ⟨δ,hδ⟩ g y) ∧
      e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g x) (boundaryTranslate D ⟨δ,hδ⟩ g z) ∧
      e ≤ boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ g y) (boundaryTranslate D ⟨δ,hδ⟩ g z)}.Finite := by
  obtain ⟨N,hN⟩ := proper_triple_word_bound D hδ r s hrs he
  have hfin := finite_graph_ball D.connected (finite_cayley_neighbors D.generators) 1 N
  apply (hfin.preimage (f := fun g : G => g⁻¹) inv_injective.injOn).subset
  rintro g ⟨x,y,z,hxy,hxz,hyz,hgxy,hgxz,hgyz⟩
  exact hN g x y z hxy hxz hyz hgxy hgxz hgyz
lemma visual_ball_expansion (r : BasedRay D) (k : ℕ) (y z : Boundary D)
    (hy : boundaryDist D hδ (Quotient.mk' r) y ≤ visualScale δ k)
    (hz : boundaryDist D hδ (Quotient.mk' r) z ≤ visualScale δ k) :
    let E := boundaryDist D hδ (boundaryTranslate D ⟨δ,hδ⟩ (r.val k)⁻¹ y)
      (boundaryTranslate D ⟨δ,hδ⟩ (r.val k)⁻¹ z)
    E*visualScale δ k ≤ (2*Real.exp (visualExponent δ*(2*(8*δ+6):ℕ)))*boundaryDist D hδ y z ∧
      boundaryDist D hδ y z ≤ (8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ)))*E*visualScale δ k := by
  have hh := visual_expansion_ray D hδ r k y z
  change _ ∧ _ at hh
  change _ ∧ _
  have hR := visualScale_pos δ k
  rw [max_eq_left hy,max_eq_left hz] at hh
  constructor
  · apply (mul_le_mul_iff_left₀ hR).mp
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hh.1
  · apply (mul_le_mul_iff_right₀ hR).mp
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hh.2
end CannonRelease
namespace CannonRelease
open CannonGraph CannonVisual Filter Topology Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
theorem relative_packing_bound {q : ℝ} (hq : 0 < q) :
    ∃ N : ℕ, ∀ (x : Boundary D) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ s : Finset (Boundary D),
      (∀ y ∈ s, boundaryDist D hδ x y ≤ r) →
      (∀ y ∈ s, ∀ z ∈ s, y ≠ z → q*r ≤ boundaryDist D hδ y z) → s.card ≤ N := by
  classical
  let _ := visualMetricSpace D hδ
  let L := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  let A := Real.exp (2*visualExponent δ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hA : 0 < A := Real.exp_pos _
  have he : 0 < q/(L*A) := div_pos hq (mul_pos hL hA)
  obtain ⟨N,hN⟩ := CannonMetric.compact_packing_bound (X := Boundary D) he
  refine ⟨N,fun x t ht ht₁ s hs hsep => ?_⟩
  obtain ⟨k,hk,hk'⟩ := visualScale_near δ ht ht₁
  obtain ⟨r,hr⟩ := Quotient.exists_rep x
  subst x
  let f := boundaryTranslate D ⟨δ,hδ⟩ (r.val k)⁻¹
  have hinj : Function.Injective f := (boundaryHomeomorph D ⟨δ,hδ⟩ (r.val k)⁻¹).injective
  have himage := hN (s.image f) (by
    intro y hy z hz hyz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    have huv : u ≠ v := fun heq => hyz (congrArg f heq)
    have hh := (visual_ball_expansion D hδ r k u v ((hs u hu).trans hk) ((hs v hv).trans hk)).2
    change boundaryDist D hδ u v ≤ L*boundaryDist D hδ (f u) (f v)*visualScale δ k at hh
    have hn : 0 ≤ boundaryDist D hδ (f u) (f v) := dist_nonneg
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hk' (mul_nonneg hL.le hn))
    have hh'' := hsep u hu v hv huv
    have hc : q ≤ L*boundaryDist D hδ (f u) (f v)*A := by
      apply (mul_le_mul_iff_left₀ ht).mp
      calc
        q*t ≤ boundaryDist D hδ u v := hh''
        _ ≤ L*boundaryDist D hδ (f u) (f v)*(A*t) := hh'
        _ = L*boundaryDist D hδ (f u) (f v)*A*t := by ring
    apply (div_le_iff₀ (mul_pos hL hA)).mpr
    nlinarith)
  rwa [Finset.card_image_of_injective s hinj] at himage
end CannonRelease
namespace CannonGraph
open SimpleGraph
variable {M : Type*} [Group M]
public noncomputable def wordBall (S : Finset M) : ℕ → Finset M := by
  classical
  exact fun n => Nat.rec {1} (fun _ t => t.biUnion (fun x => (insert 1 S).image (x*·))) n
lemma one_mem_wordBall (S : Finset M) (n : ℕ) : 1 ∈ wordBall S n := by
  classical
  induction n with
  | zero => simp [wordBall]
  | succ n ih =>
    simp only [wordBall] at *
    exact Finset.mem_biUnion.mpr ⟨1,ih,Finset.mem_image.mpr ⟨1,Finset.mem_insert_self _ _,one_mul 1⟩⟩
lemma wordBall_step (S : Finset M) {x y : M} {n : ℕ} (hx : x ∈ wordBall S n)
    (hy : y = 1 ∨ y ∈ S) : x*y ∈ wordBall S (n+1) := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨x,hx,Finset.mem_image.mpr ⟨y,?_,rfl⟩⟩
  exact (Finset.mem_insert).mpr hy
lemma walk_end_mem_wordBall (S : Finset M) (hs : ∀ x ∈ S, x⁻¹ ∈ S)
    {x : M} (p : (mulCayley (S : Set M)).Walk 1 x) {n : ℕ} (hp : p.length ≤ n) :
    x ∈ wordBall S n := by
  classical
  induction n generalizing x with
  | zero =>
    have he := Walk.eq_of_length_eq_zero (p := p) (show p.length = 0 by omega)
    rw [← he]
    exact one_mem_wordBall S 0
  | succ n ih =>
    by_cases hz : p.length = 0
    · have he := Walk.eq_of_length_eq_zero hz
      rw [← he]
      exact one_mem_wordBall S (n+1)
    · have hp' : p.dropLast.length ≤ n := by rw [Walk.length_dropLast]; omega
      have hprev := ih p.dropLast hp'
      have hadj := p.adj_penultimate (by simpa only [← Walk.length_eq_zero_iff] using hz)
      obtain ⟨_,g,hg,he⟩ := (mulCayley_adj' (S : Set M) p.penultimate x).mp hadj
      rcases he with he | he
      · rw [← he]
        exact wordBall_step S hprev (Or.inr hg)
      · have he' : x = p.penultimate*g⁻¹ := by rw [he]; simp
        rw [he']
        exact wordBall_step S hprev (Or.inr (hs g hg))
lemma wordBall_card (S : Finset M) (n : ℕ) : (wordBall S n).card ≤ (S.card+1)^n := by
  classical
  induction n with
  | zero => simp [wordBall]
  | succ n ih =>
    calc
      _ ≤ ∑ x ∈ wordBall S n, ((insert 1 S).image (x*·)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ wordBall S n, (S.card+1) := Finset.sum_le_sum (fun x _ =>
        (Finset.card_image_le).trans (Finset.card_insert_le _ _))
      _ = (wordBall S n).card*(S.card+1) := by simp
      _ ≤ (S.card+1)^n*(S.card+1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm
end CannonGraph
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
lemma boundaryDist_le_of_prefix (r s : BasedRay D) {n : ℕ} (h : r.val n = s.val n) :
    boundaryDist D hδ (Quotient.mk' r) (Quotient.mk' s) ≤ visualScale δ n := by
  apply (visualMetric_comparison D hδ r s).1.trans
  have hh : (preDist (visualExponent δ) r s : ℝ) ≤ (decay (visualExponent δ) r s n : ℝ) :=
    preDist_le_decay _ _ _ _
  apply hh.trans_eq
  rw [decay_of_agree _ r s h]
  unfold visualScale
  congr 1
  push_cast
  ring
lemma global_prefix_packing (n : ℕ) (s : Finset (Boundary D))
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → visualScale δ n < boundaryDist D hδ x y) :
    s.card ≤ (D.generators.card+1)^n := by
  classical
  choose r hr using (fun x : Boundary D => Quotient.exists_rep x)
  have hword (x : Boundary D) : (r x).val n ∈ wordBall D.generators n := by
    obtain ⟨p,hp⟩ := D.connected.exists_walk_length_eq_dist 1 ((r x).val n)
    apply walk_end_mem_wordBall D.generators D.symmetric p
    rw [hp]
    change D.graph.dist 1 ((r x).val n) ≤ n
    have hd := (r x).property.2 0 n
    dsimp only [CayleyData.graph] at hd ⊢
    simpa only [(r x).property.1,Nat.dist_zero_left] using hd.le
  let F : ↥s → ↥(wordBall D.generators n) := fun x => ⟨(r x.val).val n,hword x.val⟩
  have hinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    by_contra hn
    have hh := boundaryDist_le_of_prefix D hδ (r x.val) (r y.val) (congrArg Subtype.val hxy)
    dsimp only [Quotient.mk',CayleyData.graph,Thin] at hh
    rw [hr x.val,hr y.val] at hh
    exact not_lt_of_ge hh (hs x.val x.property y.val y.property hn)
  have hcard := Fintype.card_le_of_injective F hinj
  rw [Fintype.card_coe,Fintype.card_coe] at hcard
  exact hcard.trans (wordBall_card D.generators n)
end CannonRelease
namespace CannonReal
lemma power_counting_bound {A B : ℝ} (hA : 1 < A) (hB : 1 ≤ B) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      ∃ n : ℕ, (A⁻¹)^n < x ∧ B^n ≤ B*(1/x)^Q := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt B hA
  let Q := m+2
  have hApos : 0 < A := zero_lt_one.trans hA
  have hBQ : B ≤ A^Q := hm.le.trans (pow_le_pow_right₀ hA.le (by dsimp [Q]; omega))
  refine ⟨Q,by dsimp [Q]; omega,fun x hx hx₁ => ?_⟩
  obtain ⟨k,hk,hy⟩ := exists_nat_pow_near_of_lt_one hx hx₁ (inv_pos.mpr hApos)
    ((inv_lt_one₀ hApos).mpr hA)
  refine ⟨k+1,hk,?_⟩
  have hAk : 0 < A^k := pow_pos hApos k
  have hAx : A^k ≤ 1/x := by
    apply (le_div_iff₀ hx).mpr
    have hh := mul_le_mul_of_nonneg_right hy hAk.le
    rw [inv_pow,inv_mul_cancel₀ hAk.ne'] at hh
    simpa only [mul_comm] using hh
  have hpow : B^k ≤ (1/x)^Q := calc
    _ ≤ (A^Q)^k := pow_le_pow_left₀ (zero_le_one.trans hB) hBQ k
    _ = (A^k)^Q := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ (1/x)^Q := pow_le_pow_left₀ hAk.le hAx Q
  rw [pow_succ]
  calc
    B^k*B ≤ (1/x)^Q*B := mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hB)
    _ = _ := mul_comm _ _
end CannonReal
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
lemma global_polynomial_packing :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ s : Finset (Boundary D),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → e ≤ boundaryDist D hδ x y) →
      (s.card : ℝ) ≤ (D.generators.card+1)*(1/e)^Q := by
  let A := Real.exp (2*visualExponent δ)
  have hA : 1 < A := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (visualExponent_pos δ))
  obtain ⟨Q,hQ,hbound⟩ := CannonReal.power_counting_bound hA
    (show (1:ℝ) ≤ (D.generators.card:ℝ)+1 by have h : (0:ℝ) ≤ D.generators.card := Nat.cast_nonneg _; linarith)
  refine ⟨Q,hQ,fun e he he₁ s hs => ?_⟩
  obtain ⟨n,hn,hBn⟩ := hbound e he he₁
  have hn' : visualScale δ n < e := by
    rw [visualScale_eq_pow]
    have hex : Real.exp (-(2*visualExponent δ)) = A⁻¹ := Real.exp_neg _
    rwa [hex]
  have hh := global_prefix_packing D hδ n s (fun x hx y hy hxy => hn'.trans_le (hs x hx y hy hxy))
  have hh' : (s.card:ℝ) ≤ (D.generators.card+1:ℝ)^n := by exact_mod_cast hh
  exact hh'.trans hBn
end CannonRelease
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.IncidentEdges ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
namespace CannonEmbeddedArc
open Set Metric unitInterval
open scoped BigOperators
namespace Arc
variable {X : Type*} [MetricSpace X]
theorem repair_local {ι : Type*} [Fintype ι] (E : ι → Arc X)
    (hE : Pairwise (fun e f => Compatible (E e) (E f))) (a : Arc X)
    {B : ℝ} (hB : 0≤B) (hdiam : ∀ e, diam (range (E e))≤B) :
    ∃ b : Arc X, b 0=a 0 ∧ b 1=a 1 ∧
      (∀ e, OrdConnected (b ⁻¹' range (E e))) ∧
      (∀ x∈range b, x∈range a ∨ ∃ e, x∈range (E e)) ∧
      (∀ x∈range b, ∃ y∈range a, dist x y≤B) ∧
      (∀ e, (range b ∩ range (E e)).Nonempty → (range a ∩ range (E e)).Nonempty) ∧
      diam (range b)≤diam (range a)+2*B := by
  classical
  let S := Finset.univ.filter (fun e => (range a ∩ range (E e)).Nonempty)
  obtain ⟨b,h₀,h₁,hconn,hsupp,hcross,_⟩ := repair_finite E S (fun e _ f _ hef => hE hef) a
  have hnew (e : ι) (he : (range b ∩ range (E e)).Nonempty) :
      (range a ∩ range (E e)).Nonempty := by
    by_cases heS : e∈S
    · exact (Finset.mem_filter.mp heS).2
    · have hcomp : ∀ f∈S, Compatible (E f) (E e) := by
        intro f hf
        exact hE (fun h => heS (h ▸ hf))
      exact he.mono (hcross (E e) hcomp)
  have hnear : ∀ x∈range b, ∃ y∈range a, dist x y≤B := by
    intro x hx
    rcases hsupp x hx with hxa|⟨e,he,hxe,y,hya,hye⟩
    · exact ⟨x,hxa,by simpa using hB⟩
    · exact ⟨y,hya,(Metric.dist_le_diam_of_mem (E e).compact_range.isBounded hxe hye).trans
        (hdiam e)⟩
  refine ⟨b,h₀,h₁,?_,?_,hnear,hnew,?_⟩
  · intro e
    by_cases he : e∈S
    · exact hconn e he
    · have hempty : b ⁻¹' range (E e)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e,
          hnew e ⟨b t,mem_range_self t,ht⟩⟩)
      rw [hempty]
      exact ordConnected_empty
  · intro x hx
    rcases hsupp x hx with h|⟨e,_,he,_⟩
    · exact Or.inl h
    · exact Or.inr ⟨e,he⟩
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    obtain ⟨x₀,hx₀,hxx₀⟩ := hnear x hx
    obtain ⟨y₀,hy₀,hyy₀⟩ := hnear y hy
    have hxy₀ := Metric.dist_le_diam_of_mem a.compact_range.isBounded hx₀ hy₀
    have htri := dist_triangle4 x x₀ y₀ y
    rw [dist_comm y₀ y] at htri
    linarith
public noncomputable def incidentEdges {ι : Type*} [Fintype ι] (E : ι → Arc X) (a : Arc X) : Finset ι := by
  classical
  exact Finset.univ.filter (fun e => (range a ∩ range (E e)).Nonempty)
lemma original_incidence_count {ι : Type*} [Fintype ι] (E : ι → Arc X) (a : Arc X)
    {B : ℝ} (hB : 0<B) (ha : diam (range a)≤B) (M : ℕ)
    (hcount : ∀ x, intersectionCount E (ball x (2*B))≤M) :
    (incidentEdges E a).card≤M := by
  classical
  have hsub : (Finset.univ.filter (fun e => (range a ∩ range (E e)).Nonempty)) ⊆
      Finset.univ.filter (fun e => (range (E e) ∩ ball (a 0) (2*B)).Nonempty) := by
    intro e he
    obtain ⟨x,hxa,hxe⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e,x,hxe,?_⟩
    exact ((Metric.dist_le_diam_of_mem a.compact_range.isBounded hxa (mem_range_self 0)).trans ha).trans_lt
      (by linarith)
  have hc := hcount (a 0)
  rw [intersectionCount_eq_card] at hc
  exact (Finset.card_le_card hsub).trans hc
lemma breakpoints_local {ι : Type*} [Fintype ι] (E : ι → Arc X) (a b : Arc X) (M : ℕ)
    (hM : (incidentEdges E a).card≤M)
    (hconn : ∀ e, OrdConnected (b ⁻¹' range (E e)))
    (hnew : ∀ e, (range b ∩ range (E e)).Nonempty → (range a ∩ range (E e)).Nonempty) :
    ∃ P : Finset I, 0∈P ∧ 1∈P ∧ P.card≤2*M+2 ∧
      ∀ e, (b ⁻¹' range (E e))=∅ ∨ ∃ u∈P, ∃ v∈P, u≤v ∧ b ⁻¹' range (E e)=Icc u v := by
  classical
  let S := Finset.univ.filter (fun e => (range a ∩ range (E e)).Nonempty)
  obtain ⟨P,h₀,h₁,hcard,hP⟩ := finite_breakpoints E S b (fun e _ => hconn e)
  refine ⟨P,h₀,h₁,hcard.trans (by dsimp [S,incidentEdges] at *; omega),?_⟩
  intro e
  by_cases he : e∈S
  · exact hP e he
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e,hnew e ⟨b t,mem_range_self t,ht⟩⟩)
lemma simultaneous_old_breakpoints {ι κ : Type*} (E : ι → Arc X) (A : κ → Arc X)
    (P : κ → Finset I) (p : ℕ) (hP : ∀ i, (P i).card≤p)
    (hunique : ∀ e i j, (range (A i) ∩ range (E e)).Nonempty →
      (range (A j) ∩ range (E e)).Nonempty → i=j) :
    ∃ Q : ι → Finset I, (∀ e, 0∈Q e ∧ 1∈Q e ∧ (Q e).card≤p+2) ∧
      (∀ i e t, E e t∈A i '' (P i : Set I) → t∈Q e) := by
  classical
  have hex (e : ι) : ∃ Q : Finset I, 0∈Q ∧ 1∈Q ∧ Q.card≤p+2 ∧
      ∀ i t, E e t∈A i '' (P i : Set I) → t∈Q := by
    by_cases hmeet : ∃ i, (range (A i) ∩ range (E e)).Nonempty
    · obtain ⟨i,hi⟩ := hmeet
      obtain ⟨Q,h₀,h₁,hcard,hmark⟩ := old_breakpoints (A i) (E e) (P i)
      refine ⟨Q,h₀,h₁,hcard.trans (Nat.add_le_add_right (hP i) 2),?_⟩
      intro j t ht
      have hji : j=i := hunique e j i ⟨E e t,image_subset_range _ _ ht,mem_range_self t⟩ hi
      subst j
      exact hmark t ht
    · refine ⟨{0,1},by simp,by simp,by simp,?_⟩
      intro i t ht
      exact (hmeet ⟨i,E e t,image_subset_range _ _ ht,mem_range_self t⟩).elim
  choose Q hQ using hex
  exact ⟨Q,fun e => ⟨(hQ e).1,(hQ e).2.1,(hQ e).2.2.1⟩,fun i e => (hQ e).2.2.2 i⟩
lemma count_ball_le_one {κ : Type*} [Fintype κ] (A : κ → Arc X) {B : ℝ}
    (hsep : ∀ i j, i≠j → ∀ x∈range (A i), ∀ y∈range (A j), 4*B<dist x y)
    (x : X) : intersectionCount A (ball x (2*B))≤1 := by
  classical
  rw [intersectionCount_eq_card]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  obtain ⟨y,hy,hry⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨z,hz,hrz⟩ := (Finset.mem_filter.mp hj).2
  have hfar := hsep i j hne y hy z hz
  have ht := dist_triangle y x z
  rw [dist_comm x z] at ht
  change dist y x<2*B at hry
  change dist z x<2*B at hrz
  linarith
lemma intersectionCount_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → Arc X) (e : κ ≃ ι) (S : Set X) :
    intersectionCount (E ∘ e) S=intersectionCount E S := by
  classical
  exact e.sum_comp (fun i => if (range (E i) ∩ S).Nonempty then (1:ℕ) else 0)
lemma support_reindex {ι κ : Type*} (E : ι → Arc X) (e : κ ≃ ι) :
    (⋃ j, range ((E ∘ e) j))=⋃ i, range (E i) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e j,hj⟩
  · rintro ⟨i,hi⟩
    exact ⟨e.symm i,by simpa using hi⟩
lemma vertex_reindex {ι κ : Type*} (E : ι → Arc X) (e : κ ≃ ι) (x : X) :
    Vertex (E ∘ e) x ↔ Vertex E x := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e j,hj⟩
  · rintro ⟨i,hi⟩
    exact ⟨e.symm i,by simpa using hi⟩
public def stageBound (M : ℕ) : ℕ := M*(2*M+4)^2+(2*M+2)^2
theorem separated_stage {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → Arc X) (A : κ → Arc X) {B : ℝ} (hB : 0<B) (M : ℕ)
    (hE : Pairwise (fun e f => Compatible (E e) (E f)))
    (hEd : ∀ e, diam (range (E e))≤B) (hAd : ∀ i, diam (range (A i))≤B)
    (hcount : ∀ x, intersectionCount E (ball x (2*B))≤M)
    (hsep : ∀ i j, i≠j → ∀ x∈range (A i), ∀ y∈range (A j), 4*B<dist x y) :
    ∃ n : ℕ, ∃ F : Fin n → Arc X,
      Pairwise (fun e f => Compatible (F e) (F f)) ∧
      (⋃ e, range (E e)) ⊆ (⋃ j, range (F j)) ∧
      (∀ x, Vertex E x → Vertex F x) ∧
      (∀ i, Vertex F (A i 0) ∧ Vertex F (A i 1)) ∧
      (∀ i, ∃ b : Arc X, b 0=A i 0 ∧ b 1=A i 1 ∧
        range b ⊆ (⋃ j, range (F j)) ∧ diam (range b)≤3*B) ∧
      (∀ j, diam (range (F j))≤B) ∧
      (∀ x, intersectionCount F (ball x (2*B))≤ stageBound M) ∧
      (⋃ j, range (F j)) ⊆ (⋃ e, range (E e)) ∪ (⋃ i, range (A i)) := by
  classical
  choose A' h₀ h₁ hconn hsupp hnear hnew hdiam using
    fun i => repair_local E hE (A i) hB.le hEd
  have hsep' (i j : κ) (hij : i≠j) :
      ∀ x∈range (A' i), ∀ y∈range (A' j), B<dist x y := by
    apply separated_of_near (A i) (A j) (A' i) (A' j) (hnear i) (hnear j)
    intro x hx y hy
    have hh := hsep i j hij x hx y hy
    linarith
  have hdisj : Pairwise (fun i j => Disjoint (range (A' i)) (range (A' j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hh := hsep' i j hij x hi x hj
    simp only [dist_self] at hh
    linarith
  have hunique (e : ι) (i j : κ) (hi : (range (A' i) ∩ range (E e)).Nonempty)
      (hj : (range (A' j) ∩ range (E e)).Nonempty) : i=j := by
    by_contra hij
    exact meets_at_most_one (A' i) (A' j) (E e) (hsep' i j hij) (hEd e) ⟨hi,hj⟩
  choose P hP₀ hP₁ hPcard hinterval using fun i => breakpoints_local E (A i) (A' i) M
    (original_incidence_count E (A i) hB (hAd i) M hcount) (hconn i) (hnew i)
  obtain ⟨Q,hQ,hmark⟩ := simultaneous_old_breakpoints E A' P (2*M+2) hPcard hunique
  have hQcard (e : ι) : (Q e).card≤2*M+4 := by have h := (hQ e).2.2; omega
  let R := RefinementIndex E A' P Q
  let F₀ : R → Arc X := refinementArc E A' P Q
  have hcomp : Pairwise (fun e f => Compatible (F₀ e) (F₀ f)) :=
    refinement_compatible E A' P Q hE hdisj hinterval hmark
  have hsource (i : κ) (z : segments (P i)) (hz : FreeSegment E A' P i z) :
      range (subdivArc (A' i) (P i) z) ⊆ range (A i) :=
    free_segment_original E (A i) (A' i) (P i) z (hinterval i) hz (hsupp i)
  have hcover : (⋃ e, range (E e)) ∪ (⋃ i, range (A' i))=⋃ j, range (F₀ j) :=
    refinement_cover E A' P Q hP₀ hP₁ (fun e => (hQ e).1) (fun e => (hQ e).2.1)
  have hdF (j : R) : diam (range (F₀ j))≤B := by
    rcases j with ⟨e,z⟩|⟨i,z⟩
    · exact (Metric.diam_mono (subdivArc_range_subset (E e) (Q e) z)
        (E e).compact_range.isBounded).trans (hEd e)
    · exact (Metric.diam_mono (hsource i z.val z.property)
        (A i).compact_range.isBounded).trans (hAd i)
  have hcF (x : X) : intersectionCount F₀ (ball x (2*B))≤ stageBound M := by
    have hc := refinement_local_count E A' A P Q hsource (2*M+2) (2*M+4) hPcard hQcard (ball x (2*B))
    have hm := hcount x
    have ha := count_ball_le_one A hsep x
    have ha' : intersectionCount A (ball x (2*B))*(2*M+2)^2 ≤ (2*M+2)^2 := by
      calc
        _ ≤ 1*(2*M+2)^2 := Nat.mul_le_mul_right _ ha
        _ = _ := one_mul _
    exact hc.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hm) ha')
  let e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let F : Fin (Fintype.card R) → Arc X := F₀ ∘ e
  have hsF : (⋃ j, range (F j))=⋃ j, range (F₀ j) := support_reindex F₀ e
  refine ⟨Fintype.card R,F,fun i j hij => hcomp (fun h => hij (e.injective h)),?_,?_,?_,?_,
    fun j => hdF (e j),?_,?_⟩
  · rw [hsF,← hcover]
    exact subset_union_left
  · intro x hx
    rw [vertex_reindex]
    obtain ⟨j,hj⟩ := hx
    rcases hj with hj|hj
    · rw [← hj]
      exact refinement_old_mark_vertex E A' P Q (fun e => (hQ e).1) (fun e => (hQ e).2.1)
        j (hQ j).1
    · rw [← hj]
      exact refinement_old_mark_vertex E A' P Q (fun e => (hQ e).1) (fun e => (hQ e).2.1)
        j (hQ j).2.1
  · intro i
    rw [vertex_reindex,vertex_reindex,← h₀ i,← h₁ i]
    exact ⟨refinement_new_mark_vertex E A' P Q hmark hP₀ hP₁
      (fun e => (hQ e).1) (fun e => (hQ e).2.1) i (hP₀ i),
      refinement_new_mark_vertex E A' P Q hmark hP₀ hP₁
      (fun e => (hQ e).1) (fun e => (hQ e).2.1) i (hP₁ i)⟩
  · intro i
    refine ⟨A' i,h₀ i,h₁ i,?_,?_⟩
    · rw [hsF,← hcover]
      exact (subset_iUnion (fun i => range (A' i)) i).trans subset_union_right
    · exact (hdiam i).trans (by linarith [hAd i])
  · intro x
    rw [intersectionCount_reindex]
    exact hcF x
  · rw [hsF]
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rcases j with ⟨j,z⟩|⟨i,z⟩
    · exact Or.inl (mem_iUnion_of_mem j (subdivArc_range_subset (E j) (Q j) z hj))
    · exact Or.inr (mem_iUnion_of_mem i (hsource i z.val z.property hj))
end Arc
end CannonEmbeddedArc
namespace CannonEmbeddedArc
namespace Arc
open Set Metric
variable {X : Type*} [MetricSpace X]
public def colorBound : ℕ → ℕ
  | 0 => 0
  | n+1 => stageBound (colorBound n)
theorem colored_stages {κ : Type*} [Fintype κ] (A : κ → Arc X) (color : κ → ℕ)
    {B : ℝ} (hB : 0<B) (hAd : ∀ i, diam (range (A i))≤B)
    (hsep : ∀ i j, i≠j → color i=color j →
      ∀ x∈range (A i), ∀ y∈range (A j), 4*B<dist x y) (N : ℕ) :
    ∃ n : ℕ, ∃ F : Fin n → Arc X,
      Pairwise (fun e f => Compatible (F e) (F f)) ∧
      (∀ i, color i<N → Vertex F (A i 0) ∧ Vertex F (A i 1)) ∧
      (∀ i, color i<N → ∃ b : Arc X, b 0=A i 0 ∧ b 1=A i 1 ∧
        range b ⊆ (⋃ j, range (F j)) ∧ diam (range b)≤3*B) ∧
      (∀ j, diam (range (F j))≤B) ∧
      (∀ x, intersectionCount F (ball x (2*B))≤ colorBound N) ∧
      (⋃ j, range (F j)) ⊆ (⋃ i, range (A i)) := by
  classical
  induction N with
  | zero =>
    refine ⟨0,Fin.elim0,?_,?_,?_,?_,?_,?_⟩
    · intro i; exact i.elim0
    · intro i hi; omega
    · intro i hi; omega
    · intro i; exact i.elim0
    · intro x; simp [intersectionCount,colorBound]
    · simp
  | succ N ih =>
    obtain ⟨k,E,hEc,hEv,hEj,hEd,hEt,hEs⟩ := ih
    let K := {i : κ // color i=N}
    let A₀ : K → Arc X := fun i => A i.val
    have hsep₀ (i j : K) (hne : i≠j) :
        ∀ x∈range (A₀ i), ∀ y∈range (A₀ j), 4*B<dist x y :=
      hsep i.val j.val (fun h => hne (Subtype.ext h)) (i.property.trans j.property.symm)
    obtain ⟨n,F,hFc,hFE,hFv,hFa,hFj,hFd,hFt,hFs⟩ :=
      separated_stage E A₀ hB (colorBound N) hEc hEd (fun i => hAd i.val) hEt hsep₀
    refine ⟨n,F,hFc,?_,?_,hFd,hFt,?_⟩
    · intro i hi
      by_cases h : color i<N
      · exact ⟨hFv _ (hEv i h).1,hFv _ (hEv i h).2⟩
      · exact hFa ⟨i,by omega⟩
    · intro i hi
      by_cases h : color i<N
      · obtain ⟨b,h₀,h₁,hs,hd⟩ := hEj i h
        exact ⟨b,h₀,h₁,hs.trans hFE,hd⟩
      · exact hFj ⟨i,by omega⟩
    · apply hFs.trans
      apply union_subset hEs
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion_of_mem i.val hi
theorem colored_arc_graph {κ : Type*} [Fintype κ] (A : κ → Arc X) (N : ℕ)
    (color : κ → Fin N) {B : ℝ} (hB : 0<B) (hAd : ∀ i, diam (range (A i))≤B)
    (hsep : ∀ i j, i≠j → color i=color j →
      ∀ x∈range (A i), ∀ y∈range (A j), 4*B<dist x y) :
    ∃ n : ℕ, ∃ F : Fin n → Arc X,
      Pairwise (fun e f => Compatible (F e) (F f)) ∧
      (∀ i, Vertex F (A i 0) ∧ Vertex F (A i 1)) ∧
      (∀ i, ∃ b : Arc X, b 0=A i 0 ∧ b 1=A i 1 ∧
        range b ⊆ (⋃ j, range (F j)) ∧ diam (range b)≤3*B) ∧
      (∀ j, diam (range (F j))≤B) ∧
      (∀ x, intersectionCount F (ball x (2*B))≤ colorBound N) ∧
      (⋃ j, range (F j)) ⊆ (⋃ i, range (A i)) := by
  obtain ⟨n,F,hc,hv,hj,hd,ht,hs⟩ := colored_stages A (fun i => (color i).val) hB hAd
    (fun i j hij hc => hsep i j hij (Fin.ext hc)) N
  exact ⟨n,F,hc,fun i => hv i (color i).isLt,fun i => hj i (color i).isLt,hd,ht,hs⟩
end Arc
end CannonEmbeddedArc
namespace CannonRegularDisk
open Metric
open Set CannonEmbeddedArc
variable {X : Type*} [TopologicalSpace X]
theorem IsRegularDisk.exists_arc {U : Set X} (hU : IsRegularDisk U)
    {x y : X} (hx : x∈U) (hy : y∈U) (hxy : x≠y) :
    ∃ a : Arc X, a 0=x ∧ a 1=y ∧ range a ⊆ U := by
  obtain ⟨e,he,q,r,hr,rfl⟩ := hU
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have huv : u≠v := fun h => hxy (congrArg e h)
  refine ⟨Arc.mappedSegment e he.continuous he.injective u v huv,by simp,by simp,?_⟩
  exact Arc.mappedSegment_range e he.continuous he.injective u v huv (convex_ball q r) hu hv
end CannonRegularDisk
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.BoundaryControlledEmbeddedArcs ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
namespace CannonRelease
open Set Metric CannonGraph CannonRegularDisk CannonEmbeddedArc
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_controlled_embedded_arcs (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ L r₀ : ℝ, 1≤L ∧ 0<r₀ ∧ ∀ r : ℝ, 0<r → r≤r₀ →
      ∀ x y : Boundary D, x≠y → dist x y<2*r →
        ∃ a : Arc (Boundary D), a 0=x ∧ a 1=y ∧
          range a ⊆ ball x (L*r) ∧ Metric.diam (range a) ≤ L*r := by
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨c,hc,hc₁,hdisks⟩ := boundary_controlled_regular_disks D hδ φ
  refine ⟨4/c,c/2,(one_le_div hc).mpr (by linarith),half_pos hc,?_⟩
  intro r hr hrc x y hxy hd
  let s := 2*r/c
  have hs : 0<s := div_pos (by positivity) hc
  have hs₁ : s≤1 := (div_le_one hc).mpr (by linarith)
  have hcs : c*s=2*r := by dsimp [s]; field_simp
  obtain ⟨U,hU,hinner,houter⟩ := hdisks x s hs hs₁
  have hxU : x∈U := hinner (mem_ball_self (mul_pos hc hs))
  have hyU : y∈U := hinner (by simpa only [mem_ball,dist_comm,hcs] using hd)
  obtain ⟨a,ha₀,ha₁,haU⟩ := hU.exists_arc hxU hyU hxy
  have harange : range a ⊆ ball x s := haU.trans (subset_closure.trans houter)
  have heq : 2*s=(4/c)*r := by dsimp [s]; ring
  refine ⟨a,ha₀,ha₁,harange.trans (ball_subset_ball ?_),?_⟩
  · rw [←heq]
    linarith
  · rw [←heq]
    exact Metric.diam_le_of_subset_closedBall hs.le (harange.trans ball_subset_closedBall)
end CannonRelease
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.PolynomialPacking ===
section
section
section
section
section
section
noncomputable section
noncomputable section
open Set Topology
noncomputable section
namespace CannonRelease
open CannonGraph CannonVisual Set
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
local instance : Setoid (BasedRay D) := raySetoid D
lemma relative_polynomial_packing :
    ∃ (Q : ℕ) (C : ℝ), 2 ≤ Q ∧ 0 < C ∧
      ∀ (x : Boundary D) (r s : ℝ), 0 < s → s ≤ r → r ≤ 1 →
      ∀ t : Finset (Boundary D),
      (∀ y ∈ t, boundaryDist D hδ x y ≤ r) →
      (∀ y ∈ t, ∀ z ∈ t, y ≠ z → s ≤ boundaryDist D hδ y z) →
      (t.card : ℝ) ≤ C*(r/s)^Q := by
  classical
  let _ := visualMetricSpace D hδ
  let L := 8*Real.exp (visualExponent δ*(4*(8*δ+6):ℕ))
  let A := Real.exp (2*visualExponent δ)
  have hL : 1 ≤ L := by
    have : 1 ≤ Real.exp (visualExponent δ*(4*(8*δ+6):ℕ)) :=
      Real.one_le_exp (mul_nonneg (visualExponent_pos δ).le (Nat.cast_nonneg _))
    dsimp [L]; linarith
  have hA : 1 ≤ A := Real.one_le_exp (mul_nonneg (by norm_num) (visualExponent_pos δ).le)
  have hLA : 1 ≤ L*A := by nlinarith
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hApos : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨Q,hQ,hbound⟩ := global_polynomial_packing D hδ
  let B : ℝ := D.generators.card+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨Q,B*(L*A)^Q,hQ,mul_pos hB (pow_pos (mul_pos hLpos hApos) Q),?_⟩
  intro x r s hs hsr hr t ht hsep
  have hrpos : 0 < r := hs.trans_le hsr
  let e := s/(r*(L*A))
  have he : 0 < e := div_pos hs (mul_pos hrpos (mul_pos hLpos hApos))
  have he₁ : e ≤ 1 := (div_le_one (by positivity)).mpr
    (hsr.trans (le_mul_of_one_le_right hrpos.le hLA))
  obtain ⟨k,hk,hk'⟩ := visualScale_near δ hrpos hr
  obtain ⟨r₀,hr₀⟩ := Quotient.exists_rep x
  subst x
  let f := boundaryTranslate D ⟨δ,hδ⟩ (r₀.val k)⁻¹
  have hinj : Function.Injective f := (boundaryHomeomorph D ⟨δ,hδ⟩ (r₀.val k)⁻¹).injective
  have himage := hbound e he he₁ (t.image f) (by
    intro y hy z hz hyz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    have huv : u ≠ v := fun heq => hyz (congrArg f heq)
    have hh := (visual_ball_expansion D hδ r₀ k u v ((ht u hu).trans hk) ((ht v hv).trans hk)).2
    change boundaryDist D hδ u v ≤ L*boundaryDist D hδ (f u) (f v)*visualScale δ k at hh
    have hn : 0 ≤ boundaryDist D hδ (f u) (f v) := dist_nonneg
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hk' (mul_nonneg hLpos.le hn))
    apply (div_le_iff₀ (mul_pos hrpos (mul_pos hLpos hApos))).mpr
    calc
      s ≤ boundaryDist D hδ u v := hsep u hu v hv huv
      _ ≤ L*boundaryDist D hδ (f u) (f v)*(A*r) := hh'
      _ = boundaryDist D hδ (f u) (f v)*(r*(L*A)) := by ring)
  rw [Finset.card_image_of_injective t hinj] at himage
  convert himage using 1
  dsimp [e,B]
  rw [one_div_div]
  have hh : r*(L*A)/s = (L*A)*(r/s) := by ring
  rw [hh,mul_pow]
  ring
end CannonRelease
end
end
end
end
section
section
noncomputable section
open Set Metric
namespace CannonPacking
variable {X : Type*} [MetricSpace X]
public def PolynomialPacking (Q : ℕ) (C : ℝ) : Prop :=
  ∀ (x : X) (r s : ℝ), 0 < s → s ≤ r → r ≤ 1 →
    ∀ t : Finset X, (∀ y ∈ t, dist x y ≤ r) →
      (∀ y ∈ t, ∀ z ∈ t, y ≠ z → s ≤ dist y z) →
      (t.card : ℝ) ≤ C*(r/s)^Q
lemma indexed_packing {ι : Type*} (Q : ℕ) (C : ℝ)
    (hp : PolynomialPacking (X := X) Q C) (q : ι → X) (S : Finset ι)
    (x : X) (r s : ℝ) (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 1)
    (hball : ∀ i ∈ S, dist x (q i) ≤ r)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≤ dist (q i) (q j)) :
    (S.card : ℝ) ≤ C*(r/s)^Q := by
  classical
  have hinj : Set.InjOn q (S : Set ι) := by
    intro i hi j hj heq
    by_contra hne
    have hh := hsep i hi j hj hne
    rw [heq, dist_self] at hh
    exact (not_le_of_gt hs) hh
  have hh := hp x r s hs hsr hr (S.image q) (by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact hball i hi) (by
    intro y hy z hz hyz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact hsep i hi j hj (fun heq => hyz (congrArg q heq)))
  rwa [Finset.card_image_of_injOn hinj] at hh
theorem exists_overlap_bound (Q : ℕ) (C A b : ℝ)
    (hp : PolynomialPacking (X := X) Q C) (_hC : 0 ≤ C)
    (hA : 0 < A) (hb : 0 < b) :
    ∃ B : ℕ, ∀ {ι : Type*} (q : ι → X) (S : Finset ι) (x : X) (r : ℝ),
      0 < r → max A b*r ≤ 1 →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → b*r ≤ dist (q i) (q j)) →
      (S.filter (fun i => dist x (q i) ≤ A*r)).card ≤ B := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_ge (C*(max A b/b)^Q)
  refine ⟨B, ?_⟩
  intro ι q S x r hr hscale hsep
  have hAb : 0 < max A b := hA.trans_le (le_max_left ..)
  have hh := indexed_packing Q C hp q (S.filter (fun i => dist x (q i) ≤ A*r))
    x (max A b*r) (b*r) (mul_pos hb hr)
    (mul_le_mul_of_nonneg_right (le_max_right ..) hr.le) hscale (by
      intro i hi
      exact (Finset.mem_filter.mp hi).2 |>.trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) hr.le)) (by
      intro i hi j hj hij
      exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
  have heq : max A b*r/(b*r) = max A b/b := by field_simp
  rw [heq] at hh
  exact_mod_cast hh.trans hB
end CannonPacking
end
end
section
noncomputable section
open Set Metric
open scoped NNReal ENNReal
namespace CannonNet
variable {X : Type*} [MetricSpace X]
theorem exists_finite_separated_net (A : Set X) (hA : TotallyBounded A)
    (r : ℝ) (hr : 0 < r) :
    ∃ T : Finset X, (↑T : Set X) ⊆ A ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y) ∧
      (∀ x ∈ A, ∃ y ∈ T, dist x y ≤ r) := by
  classical
  let ε : ℝ≥0 := ⟨r,hr.le⟩
  have hε : ε / 2 ≠ 0 := div_ne_zero (by
    intro he
    exact hr.ne' (congrArg (fun x : ℝ≥0 => (x : ℝ)) he)) (by norm_num)
  obtain ⟨C,_,hCf,hcover⟩ := Metric.exists_finite_isCover_of_totallyBounded hε hA
  have hfinite : Metric.packingNumber ε A ≠ ⊤ := by
    apply ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hCf)
    calc
      Metric.packingNumber ε A = Metric.packingNumber (2*(ε/2)) A := by congr 1; ring
      _ ≤ Metric.externalCoveringNumber (ε/2) A :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ C.encard := hcover.externalCoveringNumber_le_encard
  let T := Metric.maximalSeparatedSet ε A
  have hTA : T ⊆ A := Metric.maximalSeparatedSet_subset
  have hTf : T.Finite := Set.encard_ne_top_iff.mp (by
    change (Metric.maximalSeparatedSet ε A).encard ≠ ⊤
    rwa [Metric.encard_maximalSeparatedSet hfinite])
  have hsep : Metric.IsSeparated ε T := Metric.isSeparated_maximalSeparatedSet
  have htcover : Metric.IsCover ε A T := Metric.isCover_maximalSeparatedSet hfinite
  have hrr : (ε : ℝ≥0∞) = ENNReal.ofReal r := ENNReal.coe_nnreal_eq ε
  refine ⟨hTf.toFinset,?_,?_,?_⟩
  · simpa using hTA
  · intro x hx y hy hxy
    have hh := hsep (by simpa using hx) (by simpa using hy) hxy
    rw [hrr, edist_dist] at hh
    exact le_of_not_gt (fun hh' => (not_lt_of_ge (ENNReal.ofReal_le_ofReal hh'.le)) hh)
  · intro x hx
    obtain ⟨y,hy,hd⟩ := htcover hx
    refine ⟨y,by simpa using hy,?_⟩
    change edist x y ≤ (ε : ℝ≥0∞) at hd
    rw [hrr, edist_dist] at hd
    exact (ENNReal.ofReal_le_ofReal_iff hr.le).mp hd
theorem exists_compact_net [CompactSpace X] (r : ℝ) (hr : 0 < r) :
    ∃ T : Finset X,
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y) ∧
      (∀ x : X, ∃ y ∈ T, dist x y ≤ r) ∧
      (∀ x : X, ∃ y ∈ T, x ∈ Metric.ball y (2*r)) := by
  obtain ⟨T,_,hsep,hcover⟩ := exists_finite_separated_net (univ : Set X) isCompact_univ.totallyBounded r hr
  refine ⟨T,hsep,fun x => hcover x (mem_univ x),?_⟩
  intro x
  obtain ⟨y,hy,hd⟩ := hcover x (mem_univ x)
  exact ⟨y,hy,show dist x y < 2*r by linarith⟩
end CannonNet
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.ControlledDiskCover ===
section
section
section
section
section
section
namespace CannonRegularDisk
open Metric
open Set Metric Finset
variable {X : Type*} [MetricSpace X] [CompactSpace X]
open scoped Classical
theorem controlled_disk_cover {Q : ℕ} {C c : ℝ}
    (hpack : CannonPacking.PolynomialPacking (X:=X) Q C)
    (hc : 0<c) (hc1 : c≤1)
    (hdisks : ∀ (x : X) (s : ℝ), 0<s → s≤1 →
      ∃ U : Set X, IsRegularDisk U ∧ ball x (c*s) ⊆ U ∧ closure U ⊆ ball x s) :
    ∃ B : ℕ, ∀ s : ℝ, 0<s → s≤1/2 →
      ∃ (T : Finset X) (U : T → Set X),
        (∀ i j : T, i≠j → (c/2)*s≤dist i.val j.val) ∧
        (∀ i, IsRegularDisk (U i) ∧ ball i.val (c*s) ⊆ U i ∧ closure (U i) ⊆ ball i.val s) ∧
        (∀ x : X, ∃ i, x ∈ U i) ∧
        (∀ i, ((Finset.univ : Finset T).filter (fun j => (closure (U i) ∩ closure (U j)).Nonempty)).card≤B) ∧
        ∀ x : X, ((Finset.univ : Finset T).filter (fun i => x ∈ closure (U i))).card≤B := by
  classical
  obtain ⟨B,hB⟩ := exists_nat_ge (C*(4/c)^Q)
  refine ⟨B,?_⟩
  intro s hs hs1
  have hcs : 0<(c/2)*s := mul_pos (half_pos hc) hs
  obtain ⟨T,hsep,hnet,_⟩ := CannonNet.exists_compact_net (X:=X) ((c/2)*s) hcs
  choose U hU hinner houter using fun i : T => hdisks i.val s hs (by linarith)
  have hsep' (i j : T) (hij : i≠j) : (c/2)*s≤dist i.val j.val :=
    hsep i.val i.property j.val j.property (fun h => hij (Subtype.ext h))
  have hcover (x : X) : ∃ i : T, x ∈ U i := by
    obtain ⟨p,hp,hd⟩ := hnet x
    refine ⟨⟨p,hp⟩,hinner ⟨p,hp⟩ ?_⟩
    change dist x p<c*s
    have hhalf : (c/2)*s<c*s := by nlinarith [mul_pos hc hs]
    exact hd.trans_lt hhalf
  have hdegree (i : T) :
      ((Finset.univ : Finset T).filter (fun j => (closure (U i) ∩ closure (U j)).Nonempty)).card≤B := by
    let S : Finset T := Finset.univ.filter (fun j => (closure (U i) ∩ closure (U j)).Nonempty)
    have hh := CannonPacking.indexed_packing Q C hpack (fun i : T => i.val) S i.val
      (2*s) ((c/2)*s) hcs (by nlinarith) (by linarith) (by
        intro j hj
        obtain ⟨z,hzi,hzj⟩ := (Finset.mem_filter.mp hj).2
        have hi := houter i hzi
        have hj := houter j hzj
        change dist z i.val<s at hi
        change dist z j.val<s at hj
        have ht := dist_triangle i.val z j.val
        rw [dist_comm i.val z] at ht
        linarith) (fun i _ j _ hij => hsep' i j hij)
    have heq : (2*s)/((c/2)*s)=4/c := by field_simp; ring
    rw [heq] at hh
    exact_mod_cast hh.trans hB
  refine ⟨T,U,hsep',fun i => ⟨hU i,hinner i,houter i⟩,hcover,hdegree,?_⟩
  intro x
  obtain ⟨i,hi⟩ := hcover x
  apply (Finset.card_le_card ?_).trans (hdegree i)
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,subset_closure hi,(Finset.mem_filter.mp hj).2⟩
end CannonRegularDisk
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryControlledDiskCover ===
section
section
section
section
section
namespace CannonRelease
open CannonGraph CannonVisual CannonRegularDisk Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
open scoped Classical
theorem boundary_controlled_disk_cover (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ c : ℝ, 0<c ∧ c≤1 ∧ ∃ B : ℕ, ∀ s : ℝ, 0<s → s≤1/2 →
      ∃ (T : Finset (Boundary D)) (U : T → Set (Boundary D)),
        (∀ i j : T, i≠j → (c/2)*s≤dist i.val j.val) ∧
        (∀ i, IsRegularDisk (U i) ∧ ball i.val (c*s) ⊆ U i ∧ closure (U i) ⊆ ball i.val s) ∧
        (∀ x : Boundary D, ∃ i, x ∈ U i) ∧
        (∀ i, ((Finset.univ : Finset T).filter (fun j => (closure (U i) ∩ closure (U j)).Nonempty)).card≤B) ∧
        ∀ x : Boundary D, ((Finset.univ : Finset T).filter (fun i => x ∈ closure (U i))).card≤B := by
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨c,hc,hc1,hdisks⟩ := boundary_controlled_regular_disks D hδ φ
  obtain ⟨Q,C,_,_,hpack⟩ := relative_polynomial_packing D hδ
  exact ⟨c,hc,hc1,controlled_disk_cover hpack hc hc1 hdisks⟩
end CannonRelease
end
section
noncomputable section
namespace CannonDiskColoring
open Set Finset
open scoped Classical
lemma finite_relation_coloring {I : Type*} [Fintype I]
    (R : I → I → Prop) (hsym : ∀ ⦃left right⦄, R left right → R right left) {B : ℕ}
    (hdegree : ∀ i, ((Finset.univ : Finset I).filter (R i)).card ≤ B) :
    ∃ color : I → Fin (B+1), ∀ i j, i≠j → R i j → color i≠color j := by
  classical
  suffices ∀ S : Finset I, ∃ color : I → Fin (B+1),
      ∀ i∈S, ∀ j∈S, i≠j → R i j → color i≠color j by
    obtain ⟨color,h⟩ := this Finset.univ
    exact ⟨color,fun i j => h i (mem_univ _) j (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc⟩ := ih
    let N := S.filter (R a)
    have hN : N.card ≤ B := (Finset.card_le_card (by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2⟩)).trans (hdegree a)
    have hn : (N.image c).card < Fintype.card (Fin (B+1)) := by
      have hh := (card_image_le (s:=N) (f:=c)).trans hN
      simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hh
    obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (t:=Finset.univ) (by simpa only [card_univ] using hn)
    let d := Function.update c a v
    refine ⟨d,?_⟩
    intro i hi j hj hij hR
    by_cases hia : i=a
    · subst i
      have hja : j≠a := Ne.symm hij
      have hjS : j∈S := (Finset.mem_insert.mp hj).resolve_left hja
      have hcv : c j≠v := by
        intro h
        apply hv
        rw [←h]
        exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hjS,hR⟩)
      simpa only [d,Function.update_self,Function.update_of_ne hja] using hcv.symm
    · have hiS : i∈S := (Finset.mem_insert.mp hi).resolve_left hia
      by_cases hja : j=a
      · subst j
        have hcv : c i≠v := by
          intro h
          apply hv
          rw [←h]
          exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hiS,hsym hR⟩)
        simpa only [d,Function.update_self,Function.update_of_ne hia] using hcv
      · have hjS : j∈S := (Finset.mem_insert.mp hj).resolve_left hja
        simpa only [d,Function.update_of_ne hia,Function.update_of_ne hja] using hc i hiS j hjS hij hR
theorem bounded_intersection_coloring {I X : Type*} [Fintype I]
    (K : I → Set X) {B : ℕ}
    (hdegree : ∀ i, ((Finset.univ : Finset I).filter
      (fun j => (K i ∩ K j).Nonempty)).card ≤ B) :
    ∃ color : I → Fin (B+1), ∀ i j, i≠j → color i=color j → Disjoint (K i) (K j) := by
  classical
  obtain ⟨c,hc⟩ := finite_relation_coloring (fun i j => (K i ∩ K j).Nonempty)
    (fun _ _ h => by simpa only [Set.inter_comm] using h) hdegree
  refine ⟨c,?_⟩
  intro i j hij he
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hc i j hij ⟨x,hx⟩ he
end CannonDiskColoring
end
end
namespace CannonRelease
open CannonGraph CannonVisual CannonRegularDisk Set Metric
universe v
variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
open scoped Classical
theorem boundary_disjoint_disk_stages (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ c : ℝ, 0<c ∧ c ≤ 1 ∧ ∃ B : ℕ, ∀ s : ℝ, 0<s → s ≤ 1/2 →
      ∃ (T : Finset (Boundary D)) (U : T → Set (Boundary D)) (color : T → Fin B),
        (∀ i j : T, i≠j → (c/2)*s ≤ dist i.val j.val) ∧
        (∀ i, IsRegularDisk (U i) ∧ ball i.val (c*s) ⊆ U i ∧ closure (U i) ⊆ ball i.val s) ∧
        (∀ x : Boundary D, ∃ i, x∈U i) ∧
        ∀ i j : T, i≠j → color i=color j → Disjoint (closure (U i)) (closure (U j)) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨c,hc,hc1,B,hB⟩ := boundary_controlled_disk_cover D hδ φ
  refine ⟨c,hc,hc1,B+1,?_⟩
  intro s hs hs1
  obtain ⟨T,U,hsep,hdisks,hcover,hdegree,_⟩ := hB s hs hs1
  obtain ⟨color,hcolor⟩ := CannonDiskColoring.bounded_intersection_coloring
    (fun i : T => closure (U i)) hdegree
  exact ⟨T,U,color,hsep,hdisks,hcover,hcolor⟩
end CannonRelease
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.SeparatedArcColoring ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
namespace CannonEmbeddedArc
namespace Arc
open Set Metric
variable {X : Type*} [MetricSpace X]
theorem separated_arc_coloring {T κ : Type*} [Fintype T] [Fintype κ]
    (q : T → X) (src tgt : κ → T) (hpair : Function.Injective (fun i => (src i,tgt i)))
    (A : κ → Arc X) (h₀ : ∀ i, A i 0=q (src i)) (h₁ : ∀ i, A i 1=q (tgt i))
    {B : ℝ} (hB : 0<B) (hd : ∀ i, diam (range (A i))≤B) (K : ℕ)
    (hlocal : ∀ x, ((Finset.univ : Finset T).filter (fun t => dist x (q t)≤7*B)).card≤K) :
    ∃ color : κ → Fin (K^2+1), ∀ i j, i≠j → color i=color j →
      ∀ x∈range (A i), ∀ y∈range (A j), 4*B<dist x y := by
  classical
  let R : κ → κ → Prop := fun i j => dist (q (src i)) (q (src j))≤6*B
  have hcount (i : κ) : ((Finset.univ : Finset κ).filter (R i)).card≤K^2 := by
    let S := (Finset.univ : Finset T).filter (fun t => dist (q (src i)) (q t)≤7*B)
    have hmaps : Set.MapsTo (fun j => (src j,tgt j))
        (↑((Finset.univ : Finset κ).filter (R i)) : Set κ) (↑(S×ˢS) : Set (T×T)) := by
      intro j hj
      have hh := (Finset.mem_filter.mp hj).2
      have hst : dist (q (src j)) (q (tgt j))≤B := by
        rw [← h₀ j,← h₁ j]
        exact (Metric.dist_le_diam_of_mem (A j).compact_range.isBounded
          (mem_range_self 0) (mem_range_self 1)).trans (hd j)
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      · dsimp [R] at hh
        linarith
      · have ht := dist_triangle (q (src i)) (q (src j)) (q (tgt j))
        dsimp [R] at hh
        linarith
    calc
      _ ≤ (S×ˢS).card := Finset.card_le_card_of_injOn _ hmaps hpair.injOn
      _ = S.card^2 := by simp [pow_two]
      _ ≤ K^2 := Nat.pow_le_pow_left (hlocal (q (src i))) 2
  obtain ⟨color,hc⟩ := CannonDiskColoring.finite_relation_coloring R
    (fun i j h => by simpa only [R,dist_comm] using h) hcount
  refine ⟨color,?_⟩
  intro i j hij hcij x hx y hy
  have hfar : 6*B<dist (q (src i)) (q (src j)) := lt_of_not_ge (fun h => hc i j hij h hcij)
  have hxi : dist (q (src i)) x≤B := by
    rw [← h₀ i]
    exact (Metric.dist_le_diam_of_mem (A i).compact_range.isBounded (mem_range_self 0) hx).trans (hd i)
  have hyj : dist y (q (src j))≤B := by
    rw [← h₀ j]
    exact (Metric.dist_le_diam_of_mem (A j).compact_range.isBounded hy (mem_range_self 0)).trans (hd j)
  have ht := dist_triangle4 (q (src i)) x y (q (src j))
  linarith
theorem net_arc_graph (Q : ℕ) (C L : ℝ)
    (hp : CannonPacking.PolynomialPacking (X:=X) Q C) (hC : 0≤C) (hL : 1≤L) :
    ∃ K : ℕ, ∀ (r : ℝ), 0<r → 7*L*r≤1 → ∀ T : Finset X,
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      (∀ x∈T, ∀ y∈T, x≠y → dist x y<4*r →
        ∃ a : Arc X, a 0=x ∧ a 1=y ∧ diam (range a)≤L*r) →
      ∃ n : ℕ, ∃ F : Fin n → Arc X,
        Pairwise (fun e f => Compatible (F e) (F f)) ∧
        (∀ x∈T, ∀ y∈T, x≠y → dist x y<4*r →
           Vertex F x ∧ Vertex F y ∧ ∃ b : Arc X, b 0=x ∧ b 1=y ∧
             range b ⊆ (⋃ j, range (F j)) ∧ diam (range b)≤3*L*r) ∧
        (∀ j, diam (range (F j))≤L*r) ∧
        (∀ x, intersectionCount F (ball x (2*L*r))≤K) := by
  classical
  have hLpos : 0<L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨K,hK⟩ := CannonPacking.exists_overlap_bound Q C (7*L) 1 hp hC (by positivity) zero_lt_one
  refine ⟨colorBound (K^2+1),?_⟩
  intro r hr hs T hsep harc
  let P := {p : T×T // p.1≠p.2 ∧ dist p.1.val p.2.val<4*r}
  have hAP (p : P) : ∃ a : Arc X, a 0=p.val.1.val ∧ a 1=p.val.2.val ∧ diam (range a)≤L*r :=
    harc p.val.1.val p.val.1.property p.val.2.val p.val.2.property
      (fun h => p.property.1 (Subtype.ext h)) p.property.2
  choose A h₀ h₁ hd using hAP
  have hlocal (x : X) : ((Finset.univ : Finset T).filter
      (fun t => dist x t.val≤7*(L*r))).card≤K := by
    have hscale : max (7*L) 1*r≤1 := by rw [max_eq_left (by linarith : (1:ℝ)≤7*L)]; exact hs
    have hsep' : ∀ i∈(Finset.univ : Finset T), ∀ j∈(Finset.univ : Finset T),
        i≠j → 1*r≤dist i.val j.val := by
      intro i _ j _ hij
      simpa only [one_mul] using (hsep i.val i.property j.val j.property
        (fun h => hij (Subtype.ext h)))
    simpa only [mul_assoc] using hK (fun t : T => t.val) Finset.univ x r hr hscale hsep'
  obtain ⟨color,hcolor⟩ := separated_arc_coloring (fun t : T => t.val)
    (fun p : P => p.val.1) (fun p : P => p.val.2)
    (fun i j h => Subtype.ext h) A h₀ h₁ (mul_pos hLpos hr) hd K hlocal
  obtain ⟨n,F,hFc,hFv,hFj,hFd,hFt,_⟩ := colored_arc_graph A (K^2+1) color (mul_pos hLpos hr) hd hcolor
  refine ⟨n,F,hFc,?_,hFd,?_⟩
  · intro x hx y hy hxy hnear
    let p : P := ⟨(⟨x,hx⟩,⟨y,hy⟩),fun h => hxy (congrArg Subtype.val h),hnear⟩
    have hv := hFv p
    obtain ⟨b,hb₀,hb₁,hbs,hbd⟩ := hFj p
    refine ⟨?_,?_,b,?_,?_,hbs,?_⟩
    · simpa only [h₀,p] using hv.1
    · simpa only [h₁,p] using hv.2
    · exact hb₀.trans (h₀ p)
    · exact hb₁.trans (h₁ p)
    · simpa only [mul_assoc] using hbd
  · simpa only [mul_assoc] using hFt
end Arc
end CannonEmbeddedArc
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryUniformEmbeddedGraph ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
namespace CannonRelease
open Set Metric CannonGraph CannonPacking CannonEmbeddedArc CannonEmbeddedArc.Arc
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_embedded_graph (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ L r₀ : ℝ, 1≤L ∧ 0<r₀ ∧ ∃ K : ℕ, ∀ r : ℝ, 0<r → r≤r₀ →
      ∀ T : Finset (Boundary D),
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      ∃ n : ℕ, ∃ F : Fin n → Arc (Boundary D),
        Pairwise (fun e f => Compatible (F e) (F f)) ∧
        (∀ x∈T, ∀ y∈T, x≠y → dist x y<4*r →
           Vertex F x ∧ Vertex F y ∧ ∃ b : Arc (Boundary D), b 0=x ∧ b 1=y ∧
             range b ⊆ (⋃ j, range (F j)) ∧ diam (range b)≤3*L*r) ∧
        (∀ j, diam (range (F j))≤L*r) ∧
        (∀ x, intersectionCount F (ball x (2*L*r))≤K) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨L,s₀,hL,hs₀,harc⟩ := boundary_controlled_embedded_arcs D hδ φ
  obtain ⟨Q,C,_,hC,hp⟩ := relative_polynomial_packing D hδ
  have hLpos : 0<L := zero_lt_one.trans_le hL
  obtain ⟨K,hK⟩ := net_arc_graph Q C (2*L) hp hC.le (by linarith)
  refine ⟨2*L,min (s₀/2) (1/(14*L)),by linarith,
    lt_min (half_pos hs₀) (by positivity),K,?_⟩
  intro r hr hrs T hsep
  have hrs₀ : 2*r ≤ s₀ := by have := hrs.trans (min_le_left ..); linarith
  have hscale : 7*(2*L)*r≤1 := by
    have h := hrs.trans (min_le_right ..)
    have hh := (le_div_iff₀ (by positivity : 0<14*L)).mp h
    nlinarith
  apply hK r hr hscale T hsep
  intro x hx y hy hxy hnear
  obtain ⟨a,h₀,h₁,_,hd⟩ := harc (2*r) (by positivity) hrs₀ x y hxy (by linarith)
  exact ⟨a,h₀,h₁,hd.trans_eq (by ring)⟩
end CannonRelease
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Topology.Glue ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
namespace CannonClosedGluing
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {κ : Type*} [Finite κ]
public def glue (S : κ → Set X) (hS : ∀ i, IsClosed (S i)) (hcover : ⋃ i, S i=univ)
    (f : ∀ i, C(S i,Y))
    (heq : ∀ i j x (hi : x∈S i) (hj : x∈S j), f i ⟨x,hi⟩=f j ⟨x,hj⟩) : C(X,Y) :=
  ⟨Set.liftCover S (fun i => f i) heq hcover,
    (locallyFinite_of_finite S).continuous hcover hS (fun i => by
      rw [continuousOn_iff_continuous_domRestrict]
      simpa +unfoldPartialApp only [Set.domRestrict,Set.liftCover_coe] using (f i).continuous)⟩
@[simp] lemma glue_apply (S : κ → Set X) (hS : ∀ i, IsClosed (S i)) (hcover : ⋃ i, S i=univ)
    (f : ∀ i, C(S i,Y))
    (heq : ∀ i j x (hi : x∈S i) (hj : x∈S j), f i ⟨x,hi⟩=f j ⟨x,hj⟩)
    (i : κ) (x : S i) : glue S hS hcover f heq x = f i x :=
  by
    change Set.liftCover S (fun i => f i) heq hcover x=f i x
    exact Set.liftCover_coe x
end CannonClosedGluing
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.SquareSide ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
namespace CannonRegularDisk
open Metric
open unitInterval
variable {X : Type*} [TopologicalSpace X]
public def squareSide : Fin 4 → Set (I×I) :=
  ![{z | z.1=0},{z | z.1=1},{z | z.2=0},{z | z.2=1}]
public def squareBoundary : Set (I×I) := ⋃ i, squareSide i
lemma squareSide_closed (i : Fin 4) : IsClosed (squareSide i) := by
  fin_cases i <;> dsimp [squareSide] <;> exact isClosed_eq (by fun_prop) continuous_const
lemma squareBoundary_closed : IsClosed squareBoundary :=
  isClosed_iUnion_of_finite squareSide_closed
lemma mem_squareBoundary (z : I×I) :
    z∈squareBoundary ↔ z.1=0 ∨ z.1=1 ∨ z.2=0 ∨ z.2=1 := by
  simp [squareBoundary,squareSide,Fin.exists_fin_succ]
theorem square_boundary_map (a b c d : C(I,X))
    (h₀₀ : a 0=c 0) (h₀₁ : a 1=d 0) (h₁₀ : b 0=c 1) (h₁₁ : b 1=d 1) :
    ∃ f : C(squareBoundary,X),
      (∀ t, f ⟨(0,t),mem_squareBoundary _ |>.mpr (Or.inl rfl)⟩=a t) ∧
      (∀ t, f ⟨(1,t),mem_squareBoundary _ |>.mpr (Or.inr (Or.inl rfl))⟩=b t) ∧
      (∀ s, f ⟨(s,0),mem_squareBoundary _ |>.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩=c s) ∧
      (∀ s, f ⟨(s,1),mem_squareBoundary _ |>.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩=d s) := by
  classical
  let S (i : Fin 4) : Set squareBoundary := Subtype.val ⁻¹' squareSide i
  have hS (i : Fin 4) : IsClosed (S i) := (squareSide_closed i).preimage continuous_subtype_val
  have hc : ⋃ i, S i=univ := by
    ext z
    simp only [mem_iUnion,mem_univ,iff_true]
    exact (mem_iUnion.mp z.property : ∃ i, z.val∈squareSide i)
  let g : Fin 4 → C(I×I,X) :=
    ![a.comp ⟨Prod.snd,continuous_snd⟩,b.comp ⟨Prod.snd,continuous_snd⟩,
      c.comp ⟨Prod.fst,continuous_fst⟩,d.comp ⟨Prod.fst,continuous_fst⟩]
  let f (i : Fin 4) : C(S i,X) :=
    (g i).comp ⟨fun z => z.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
  have heq (i j : Fin 4) (z : squareBoundary) (hi : z∈S i) (hj : z∈S j) :
      f i ⟨z,hi⟩=f j ⟨z,hj⟩ := by
    fin_cases i <;> fin_cases j <;>
      simp only [S,squareSide,Matrix.cons_val_zero,Matrix.cons_val_one,
        Fin.isValue,Fin.reduceFinMk,mem_preimage,mem_ofPred_eq] at hi hj <;>
      simp [f,g,hi,hj] <;> simp_all
  let F := CannonClosedGluing.glue S hS hc f heq
  have hF (i : Fin 4) (z : squareBoundary) (hz : z∈S i) : F z=g i z.val := by
    exact CannonClosedGluing.glue_apply S hS hc f heq i ⟨z,hz⟩
  refine ⟨F,fun t => hF 0 _ rfl,fun t => hF 1 _ rfl,
    fun s => hF 2 _ rfl,fun s => hF 3 _ rfl⟩
theorem IsRegularDisk.fill_square {U : Set X} (hU : IsRegularDisk U)
    (a b c d : C(I,X))
    (h₀₀ : a 0=c 0) (h₀₁ : a 1=d 0) (h₁₀ : b 0=c 1) (h₁₁ : b 1=d 1)
    (ha : range a⊆U) (hb : range b⊆U) (hc : range c⊆U) (hd : range d⊆U) :
    ∃ F : C(I×I,X), (∀ z, F z∈U) ∧
      (∀ t, F (0,t)=a t) ∧ (∀ t, F (1,t)=b t) ∧
      (∀ s, F (s,0)=c s) ∧ (∀ s, F (s,1)=d s) := by
  obtain ⟨f,hfa,hfb,hfc,hfd⟩ := square_boundary_map a b c d h₀₀ h₀₁ h₁₀ h₁₁
  have hf (z : squareBoundary) : f z∈U := by
    have hz (v : I×I) (hv : v∈squareBoundary) (h : z.val=v) : z=⟨v,hv⟩ := Subtype.ext h
    rcases (mem_squareBoundary z.val).mp z.property with h|h|h|h
    · have he := hz (0,z.val.2) (by simp [mem_squareBoundary]) (Prod.ext h rfl)
      rw [he,hfa]; exact ha (mem_range_self _)
    · have he := hz (1,z.val.2) (by simp [mem_squareBoundary]) (Prod.ext h rfl)
      rw [he,hfb]; exact hb (mem_range_self _)
    · have he := hz (z.val.1,0) (by simp [mem_squareBoundary]) (Prod.ext rfl h)
      rw [he,hfc]; exact hc (mem_range_self _)
    · have he := hz (z.val.1,1) (by simp [mem_squareBoundary]) (Prod.ext rfl h)
      rw [he,hfd]; exact hd (mem_range_self _)
  obtain ⟨F,hFU,hF⟩ := hU.extend squareBoundary_closed f hf
  have hFe (z : squareBoundary) : F z.val=f z := congrArg (fun f : C(squareBoundary,X) => f z) hF
  exact ⟨F,hFU,fun t => (hFe _).trans (hfa t),fun t => (hFe _).trans (hfb t),
    fun s => (hFe _).trans (hfc s),fun s => (hFe _).trans (hfd s)⟩
end CannonRegularDisk
namespace CannonGrid
open Set Metric Topology unitInterval
variable {X : Type*} [TopologicalSpace X]
public def point (n : ℕ) (hn : 0<n) (i : Fin (n+1)) : I :=
  ⟨(i:ℝ)/n,div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
public def strip (n : ℕ) (i : Fin n) : Set (I×I) :=
  {z | (i:ℝ)≤n*(z.2:ℝ) ∧ n*(z.2:ℝ)≤(i:ℝ)+1}
lemma strip_closed (n : ℕ) (i : Fin n) : IsClosed (strip n i) := by
  change IsClosed ({z : I×I | (i:ℝ)≤n*(z.2:ℝ)} ∩ {z : I×I | n*(z.2:ℝ)≤(i:ℝ)+1})
  exact (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)
lemma strip_cover (n : ℕ) (hn : 0<n) : ⋃ i, strip n i=univ := by
  ext z
  simp only [mem_iUnion,mem_univ,iff_true]
  have ht : 0≤(n:ℝ)*(z.2:ℝ) := mul_nonneg (Nat.cast_nonneg _) z.2.property.1
  let i := min ⌊(n:ℝ)*(z.2:ℝ)⌋₊ (n-1)
  have hi : i<n := (min_le_right ..).trans_lt (by omega)
  refine ⟨⟨i,hi⟩,?_,?_⟩
  · exact (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le ht)
  · by_cases h : ⌊(n:ℝ)*(z.2:ℝ)⌋₊≤n-1
    · simpa [i,min_eq_left h] using (Nat.lt_floor_add_one ((n:ℝ)*(z.2:ℝ))).le
    · have hin : i=n-1 := min_eq_right (le_of_not_ge h)
      have hn' : ((n-1:ℕ):ℝ)+1=n := by norm_cast; omega
      change (n:ℝ)*(z.2:ℝ)≤(i:ℝ)+1
      rw [hin,hn']
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) z.2.property.2
public def coordinate (n : ℕ) (i : Fin n) : C(strip n i,I) :=
  ⟨fun z => ⟨n*(z.val.2:ℝ)-(i:ℝ),by
      have h := z.property
      exact ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩⟩,by fun_prop⟩
public def patch (n : ℕ) (i : Fin n) (F : C(I×I,X)) : C(strip n i,X) :=
  F.comp ⟨fun z => (z.val.1,coordinate n i z),by fun_prop⟩
lemma strip_overlap {n : ℕ} {i j : Fin n} (hij : i<j) {z : I×I}
    (hi : z∈strip n i) (hj : z∈strip n j) :
    (i:ℕ)+1=(j:ℕ) ∧ (n:ℝ)*(z.2:ℝ)=(j:ℝ) := by
  have hij' : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast hij
  have heq : (i:ℝ)+1=(j:ℝ) := le_antisymm hij' (hj.1.trans hi.2)
  constructor
  · exact_mod_cast heq
  · exact le_antisymm (hi.2.trans heq.le) hj.1
lemma patch_agree (n : ℕ) (F : Fin n → C(I×I,X))
    (hF : ∀ i j : Fin n, (i:ℕ)+1=(j:ℕ) → ∀ s, F i (s,1)=F j (s,0)) :
    ∀ i j z (hi : z∈strip n i) (hj : z∈strip n j),
      patch n i (F i) ⟨z,hi⟩=patch n j (F j) ⟨z,hj⟩ := by
  intro i j z hi hj
  rcases lt_trichotomy i j with hij|rfl|hji
  · obtain ⟨hij',hz⟩ := strip_overlap hij hi hj
    have hci : coordinate n i ⟨z,hi⟩=1 := by
      apply Subtype.ext
      change (n:ℝ)*(z.2:ℝ)-(i:ℝ)=1
      rw [hz]; have hcast : (i:ℝ)+1=(j:ℝ) := by exact_mod_cast hij'
      linarith
    have hcj : coordinate n j ⟨z,hj⟩=0 := by
      apply Subtype.ext; change (n:ℝ)*(z.2:ℝ)-(j:ℝ)=0; rw [hz,sub_self]
    simpa only [patch,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hci,hcj] using hF i j hij' z.1
  · rfl
  · obtain ⟨hji',hz⟩ := strip_overlap hji hj hi
    have hcj : coordinate n j ⟨z,hj⟩=1 := by
      apply Subtype.ext
      change (n:ℝ)*(z.2:ℝ)-(j:ℝ)=1
      rw [hz]; have hcast : (j:ℝ)+1=(i:ℝ) := by exact_mod_cast hji'
      linarith
    have hci : coordinate n i ⟨z,hi⟩=0 := by
      apply Subtype.ext; change (n:ℝ)*(z.2:ℝ)-(i:ℝ)=0; rw [hz,sub_self]
    simpa only [patch,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hci,hcj] using (hF j i hji' z.1).symm
public def glue (n : ℕ) (hn : 0<n) (F : Fin n → C(I×I,X))
    (hF : ∀ i j : Fin n, (i:ℕ)+1=(j:ℕ) → ∀ s, F i (s,1)=F j (s,0)) : C(I×I,X) :=
  CannonClosedGluing.glue (strip n) (strip_closed n) (strip_cover n hn)
    (fun i => patch n i (F i)) (patch_agree n F hF)
lemma glue_apply (n : ℕ) (hn : 0<n) (F : Fin n → C(I×I,X))
    (hF : ∀ i j : Fin n, (i:ℕ)+1=(j:ℕ) → ∀ s, F i (s,1)=F j (s,0))
    (i : Fin n) (z : I×I) (hz : z∈strip n i) :
    glue n hn F hF z=F i (z.1,coordinate n i ⟨z,hz⟩) := by
  exact CannonClosedGluing.glue_apply (strip n) (strip_closed n) (strip_cover n hn)
    (fun i => patch n i (F i)) (patch_agree n F hF) i ⟨z,hz⟩
public def parameter (n : ℕ) (hn : 0<n) (i : Fin n) : C(I,I) :=
  ⟨fun t => ⟨((i:ℝ)+(t:ℝ))/n,div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (Nat.cast_nonneg _),
      (div_le_one (by exact_mod_cast hn)).mpr (by
        have hi : (i:ℝ)+1≤n := by exact_mod_cast i.isLt
        linarith [t.property.2])⟩,by fun_prop⟩
lemma parameter_coordinate (n : ℕ) (hn : 0<n) (i : Fin n) (z : strip n i) :
    parameter n hn i (coordinate n i z)=z.val.2 := by
  apply Subtype.ext
  change ((i:ℝ)+((n:ℝ)*(z.val.2:ℝ)-(i:ℝ)))/n=(z.val.2:ℝ)
  field_simp
  ring
@[simp] lemma parameter_zero (n : ℕ) (hn : 0<n) (i : Fin n) :
    parameter n hn i 0=point n hn i.castSucc := by ext; simp [parameter,point]
@[simp] lemma parameter_one (n : ℕ) (hn : 0<n) (i : Fin n) :
    parameter n hn i 1=point n hn i.succ := by ext; simp [parameter,point]
end CannonGrid
namespace CannonGrid
open Set Metric Topology unitInterval
variable {X : Type*} [MetricSpace X]
lemma subdivision_fine (f : C(I,X)) {r : ℝ} (hr : 0<r) :
    ∃ n : ℕ, ∃ hn : 0<n, ∀ (i : Fin n) (t : I),
      dist (f (parameter n hn i t)) (f (point n hn i.castSucc))<r := by
  have hu : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp hu r hr
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  let n := N+1
  have hn : 0<n := Nat.succ_pos N
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  refine ⟨n,hn,fun i t => hclose ?_⟩
  change |((i:ℝ)+(t:ℝ))/n-(i:ℝ)/n|<δ
  rw [← sub_div,add_sub_cancel_left,abs_of_nonneg (div_nonneg t.property.1 hnR.le)]
  exact ((div_le_div_iff_of_pos_right hnR).mpr t.property.2).trans_lt (by simpa [n] using hN)
end CannonGrid
namespace CannonGrid
open Set Metric Topology unitInterval
variable {X : Type*} [TopologicalSpace X]
@[simp] lemma point_zero (n : ℕ) (hn : 0<n) : point n hn 0=0 := by ext; simp [point]
@[simp] lemma point_last (n : ℕ) (hn : 0<n) : point n hn (Fin.last n)=1 := by
  ext; simp [point,ne_of_gt hn]
lemma glue_zero_right (n : ℕ) (hn : 0<n) (F : Fin n → C(I×I,X))
    (hF : ∀ i j : Fin n, (i:ℕ)+1=(j:ℕ) → ∀ s, F i (s,1)=F j (s,0)) (s : I) :
    glue n hn F hF (s,0)=F ⟨0,hn⟩ (s,0) := by
  have hz : (s,0)∈strip n ⟨0,hn⟩ := by simp [strip]
  rw [glue_apply n hn F hF ⟨0,hn⟩ (s,0) hz]
  congr 1
  apply Prod.ext
  · rfl
  apply Subtype.ext
  simp [coordinate]
lemma glue_one_right (n : ℕ) (hn : 0<n) (F : Fin n → C(I×I,X))
    (hF : ∀ i j : Fin n, (i:ℕ)+1=(j:ℕ) → ∀ s, F i (s,1)=F j (s,0)) (s : I) :
    glue n hn F hF (s,1)=F ⟨n-1,by omega⟩ (s,1) := by
  have hn' : ((n-1:ℕ):ℝ)+1=n := by norm_cast; omega
  have hz : (s,1)∈strip n ⟨n-1,by omega⟩ := by
    change ((n-1:ℕ):ℝ)≤n*(1:ℝ) ∧ n*(1:ℝ)≤((n-1:ℕ):ℝ)+1
    constructor <;> linarith
  rw [glue_apply n hn F hF ⟨n-1,by omega⟩ (s,1) hz]
  congr 1
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change (n:ℝ)*1-((n-1:ℕ):ℝ)=1
  linarith
lemma glue_bottom (n : ℕ) (hn : 0<n) (F : Fin n → C(I×I,X))
    (hF : ∀ i j : Fin n, (i:ℕ)+1=(j:ℕ) → ∀ s, F i (s,1)=F j (s,0))
    (f : C(I,X)) (hf : ∀ i t, F i (0,t)=f (parameter n hn i t)) (t : I) :
    glue n hn F hF (0,t)=f t := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((strip_cover n hn).symm.subset (mem_univ (0,t)))
  rw [glue_apply n hn F hF i (0,t) hi,hf,parameter_coordinate]
end CannonGrid
namespace CannonLoopApproximation
open Set Metric Topology unitInterval CannonRegularDisk CannonGrid
variable {X : Type*} [MetricSpace X]
theorem loop_approximation {r L C : ℝ} (hr : 0<r) (hL : 1≤L) (_hC : 0<C)
    (T S : Set X)
    (hcover : ∀ x : X, ∃ v∈T, dist x v≤r)
    (hconnect : ∀ x y : X, dist x y≤r →
      ∃ p : Path x y, ∀ t, dist (p t) x≤L*r)
    (hjoin : ∀ x∈T, ∀ y∈T, dist x y<4*r →
      ∃ p : Path x y, range p⊆S ∧ ∀ t, dist (p t) x≤3*L*r)
    (hdisks : ∀ x : X, ∃ U : Set X, IsRegularDisk U ∧
      ball x ((3*L+2)*r)⊆U ∧ U⊆ball x (C*r))
    (f : C(I,X)) (hf : f 0=f 1) :
    ∃ H : C(I×I,X), (∀ t, H (0,t)=f t) ∧
      (∀ t, H (1,t)∈S) ∧ (∀ s, H (s,0)=H (s,1)) ∧
      (∀ s s' t, dist (H (s,t)) (H (s',t))<2*C*r) := by
  classical
  choose v hvT hvd using hcover
  choose c hcd using fun x => hconnect x (v x) (hvd x)
  obtain ⟨n,hn,hnfine⟩ := subdivision_fine f hr
  let p (i : Fin (n+1)) := f (point n hn i)
  have hstep (i : Fin n) : dist (p i.succ) (p i.castSucc)<r := by
    simpa only [parameter_one] using hnfine i 1
  have hvstep (i : Fin n) : dist (v (p i.castSucc)) (v (p i.succ))<4*r := by
    have h := dist_triangle4 (v (p i.castSucc)) (p i.castSucc) (p i.succ) (v (p i.succ))
    have h₀ := hvd (p i.castSucc)
    have h₁ := hvd (p i.succ)
    rw [dist_comm (v (p i.castSucc)) (p i.castSucc),dist_comm (p i.castSucc) (p i.succ)] at h
    linarith [hstep i]
  choose b hbS hbd using fun i : Fin n =>
    hjoin _ (hvT (p i.castSucc)) _ (hvT (p i.succ)) (hvstep i)
  choose U hU hUin hUout using fun i : Fin n => hdisks (p i.castSucc)
  have haU (i : Fin n) : range (f.comp (parameter n hn i))⊆U i := by
    rintro _ ⟨t,rfl⟩
    apply hUin i
    change dist (f (parameter n hn i t)) (p i.castSucc)<(3*L+2)*r
    nlinarith [hnfine i t]
  have hbU (i : Fin n) : range (b i)⊆U i := by
    rintro _ ⟨t,rfl⟩
    apply hUin i
    change dist (b i t) (p i.castSucc)<(3*L+2)*r
    have h := dist_triangle (b i t) (v (p i.castSucc)) (p i.castSucc)
    rw [dist_comm (v (p i.castSucc)) (p i.castSucc)] at h
    nlinarith [hbd i t,hvd (p i.castSucc)]
  have hcU (i : Fin n) : range (c (p i.castSucc))⊆U i := by
    rintro _ ⟨t,rfl⟩
    apply hUin i
    change dist (c (p i.castSucc) t) (p i.castSucc)<(3*L+2)*r
    nlinarith [hcd (p i.castSucc) t]
  have hdU (i : Fin n) : range (c (p i.succ))⊆U i := by
    rintro _ ⟨t,rfl⟩
    apply hUin i
    change dist (c (p i.succ) t) (p i.castSucc)<(3*L+2)*r
    have h := dist_triangle (c (p i.succ) t) (p i.succ) (p i.castSucc)
    nlinarith [hcd (p i.succ) t,hstep i]
  have hfill (i : Fin n) : ∃ F : C(I×I,X), (∀ z, F z∈U i) ∧
      (∀ t, F (0,t)=f (parameter n hn i t)) ∧
      (∀ t, F (1,t)=b i t) ∧
      (∀ s, F (s,0)=c (p i.castSucc) s) ∧ (∀ s, F (s,1)=c (p i.succ) s) := by
    exact (hU i).fill_square (f.comp (parameter n hn i)) (b i).toContinuousMap
      (c (p i.castSucc)).toContinuousMap (c (p i.succ)).toContinuousMap
      (by simp [p]) (by simp [p]) (by simp) (by simp) (haU i) (hbU i) (hcU i) (hdU i)
  choose F hFU hFa hFb hFc hFd using hfill
  have hFF (i j : Fin n) (hij : (i:ℕ)+1=(j:ℕ)) (s : I) : F i (s,1)=F j (s,0) := by
    rw [hFd,hFc]
    have heq : i.succ=j.castSucc := Fin.ext hij
    rw [heq]
  let H := glue n hn F hFF
  refine ⟨H,glue_bottom n hn F hFF f hFa,?_,?_,?_⟩
  · intro t
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((strip_cover n hn).symm.subset (mem_univ (1,t)))
    rw [show H (1,t)=_ from glue_apply n hn F hFF i (1,t) hi,hFb]
    exact hbS i (mem_range_self _)
  · intro s
    rw [show H (s,0)=_ from glue_zero_right n hn F hFF s,
      show H (s,1)=_ from glue_one_right n hn F hFF s,hFc,hFd]
    have hlast : (⟨n-1,by omega⟩ : Fin n).succ=Fin.last n := Fin.ext (by simp; omega)
    have hzero : (⟨0,hn⟩ : Fin n).castSucc=0 := rfl
    have hp : p (⟨0,hn⟩ : Fin n).castSucc=p (⟨n-1,by omega⟩ : Fin n).succ := by
      simp only [hlast,hzero,p,point_zero,point_last,hf]
    exact congrArg (fun x => c x s) hp
  · intro s s' t
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((strip_cover n hn).symm.subset (mem_univ (s,t)))
    have hi' : (s',t)∈strip n i := hi
    rw [show H (s,t)=_ from glue_apply n hn F hFF i (s,t) hi,
      show H (s',t)=_ from glue_apply n hn F hFF i (s',t) hi']
    have h₀ := hUout i (hFU i (s,coordinate n i ⟨(s,t),hi⟩))
    have h₁ := hUout i (hFU i (s',coordinate n i ⟨(s',t),hi'⟩))
    have h := dist_triangle (F i (s,coordinate n i ⟨(s,t),hi⟩)) (p i.castSucc)
      (F i (s',coordinate n i ⟨(s',t),hi'⟩))
    rw [dist_comm (p i.castSucc)] at h
    change dist _ _<C*r at h₀ h₁
    linarith
end CannonLoopApproximation
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonRegularDisk CannonEmbeddedArc CannonEmbeddedArc.Arc
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_loop_graph (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ A B r₀ : ℝ, 1≤A ∧ 0<B ∧ 0<r₀ ∧ ∃ K : ℕ,
      ∀ r : ℝ, 0<r → r≤r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      (∀ x : Boundary D, ∃ y∈T, dist x y≤r) →
      ∃ n : ℕ, ∃ F : Fin n → Arc (Boundary D),
        Pairwise (fun e f => Compatible (F e) (F f)) ∧
        (∀ j, diam (range (F j))≤A*r) ∧
        (∀ x, intersectionCount F (ball x (2*A*r))≤K) ∧
        (∀ (f : C(I,Boundary D)), f 0=f 1 →
          ∃ H : C(I×I,Boundary D), (∀ t, H (0,t)=f t) ∧
            (∀ t, H (1,t)∈(⋃ j, range (F j))∪(T:Set (Boundary D))) ∧
            (∀ s, H (s,0)=H (s,1)) ∧
            (∀ s s' t, dist (H (s,t)) (H (s',t))<B*r)) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨A,rG,hA,hrG,K,hgraph⟩ := boundary_uniform_embedded_graph D hδ φ
  obtain ⟨L,rA,hL,hrA,harc⟩ := boundary_controlled_embedded_arcs D hδ φ
  obtain ⟨c,hc,_,hdisks⟩ := boundary_controlled_regular_disks D hδ φ
  let M := max A L
  have hM : 1≤M := hA.trans (le_max_left ..)
  have hMp : 0<3*M+2 := by linarith
  let C := (3*M+2)/c
  have hC : 0<C := div_pos hMp hc
  refine ⟨A,2*C,min rG (min rA (c/(3*M+2))),hA,by positivity,
    lt_min hrG (lt_min hrA (div_pos hc hMp)),K,?_⟩
  intro r hr hrs T hsep hcover
  obtain ⟨n,F,hFc,hFj,hFd,hFt⟩ := hgraph r hr (hrs.trans (min_le_left ..)) T hsep
  refine ⟨n,F,hFc,hFd,hFt,?_⟩
  intro f hf
  have hcon (x y : Boundary D) (hd : dist x y≤r) :
      ∃ p : Path x y, ∀ t, dist (p t) x≤M*r := by
    by_cases heq : x=y
    · subst y
      exact ⟨Path.refl x,fun t => by simp; positivity⟩
    · obtain ⟨a,ha₀,ha₁,hs,_⟩ := harc r hr
        (hrs.trans ((min_le_right ..).trans (min_le_left ..))) x y heq (by linarith)
      refine ⟨⟨a.map,ha₀,ha₁⟩,fun t => ?_⟩
      have h := hs (mem_range_self t)
      change dist (a t) x<L*r at h
      exact h.le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr.le)
  have hj (x : Boundary D) (hx : x∈(T:Set (Boundary D)))
      (y : Boundary D) (hy : y∈(T:Set (Boundary D))) (hd : dist x y<4*r) :
      ∃ p : Path x y, range p⊆(⋃ j, range (F j))∪(T:Set (Boundary D)) ∧
        ∀ t, dist (p t) x≤3*M*r := by
    by_cases heq : x=y
    · subst y
      refine ⟨Path.refl x,?_,fun t => by simp; positivity⟩
      rintro z ⟨t,rfl⟩
      exact Or.inr hx
    · obtain ⟨_,_,b,hb₀,hb₁,hbs,hbd⟩ := hFj x hx y hy heq hd
      refine ⟨⟨b.map,hb₀,hb₁⟩,hbs.trans subset_union_left,fun t => ?_⟩
      have h := dist_le_diam_of_mem b.compact_range.isBounded (mem_range_self t) (mem_range_self 0)
      rw [hb₀] at h
      exact h.trans (hbd.trans (by nlinarith [le_max_left A L]))
  have hds (x : Boundary D) : ∃ U : Set (Boundary D), IsRegularDisk U ∧
      ball x ((3*M+2)*r)⊆U ∧ U⊆ball x (C*r) := by
    have hs₁ : C*r≤1 := by
      have hh := hrs.trans ((min_le_right ..).trans (min_le_right ..))
      have hh' := (le_div_iff₀ hMp).mp hh
      dsimp only [C]
      rw [div_mul_eq_mul_div]
      apply (div_le_one hc).mpr
      nlinarith [hh']
    obtain ⟨U,hU,hin,hout⟩ := hdisks x (C*r) (mul_pos hC hr) hs₁
    have heq : c*(C*r)=(3*M+2)*r := by dsimp [C]; field_simp
    exact ⟨U,hU,by simpa only [heq] using hin,subset_closure.trans hout⟩
  simpa only [mul_assoc] using CannonLoopApproximation.loop_approximation hr hM hC
    (T:Set (Boundary D)) ((⋃ j, range (F j))∪(T:Set (Boundary D)))
    hcover hcon hj hds f hf
end CannonRelease
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.IntersectionCountEmbedding ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
namespace CannonEmbeddedArc.Arc
variable {X : Type*} [TopologicalSpace X]
lemma intersectionCount_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → Arc X) (e : κ ↪ ι) (S : Set X) :
    intersectionCount (E ∘ e) S ≤ intersectionCount E S := by
  classical
  simp only [intersectionCount_eq_card]
  apply Finset.card_le_card_of_injOn e
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact e.injective h
end CannonEmbeddedArc.Arc
namespace CannonEmbeddedArc.Arc
variable {X : Type*} [MetricSpace X]
theorem connected_core [PreconnectedSpace X] [Nonempty X]
    {r : ℝ} (hr : 0<r) {n : ℕ} (F : Fin n → Arc X) (T : Set X)
    (hcover : ∀ x : X, ∃ t∈T, dist x t≤r)
    (hjoin : ∀ x∈T, ∀ y∈T, dist x y<4*r → JoinedIn ((⋃ i, range (F i))∪T) x y) :
    ∃ m : ℕ, ∃ e : Fin m ↪ Fin n,
      IsPathConnected ((⋃ j, range (F (e j)))∪T) ∧
      (∀ x∈T, ∀ y : X, ∀ p : Path x y,
        range p⊆(⋃ i, range (F i)) → range p⊆(⋃ j, range (F (e j)))) := by
  classical
  obtain ⟨a,ha,_⟩ := hcover (Classical.choice (inferInstance : Nonempty X))
  let Q := (⋃ i, range (F i))∪T
  have haQ : a∈Q := Or.inr ha
  have hT := CannonGraphCore.net_joined hr T Q subset_union_right hcover hjoin ha
  let J := {i : Fin n // F i 0∈pathComponentIn Q a}
  let eqv := (Fintype.equivFin J).symm
  let e : Fin (Fintype.card J) ↪ Fin n := ⟨fun j => (eqv j).val,
    Subtype.val_injective.comp eqv.injective⟩
  have hs : (⋃ j, range (F (e j)))=⋃ j : J, range (F j.val) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨eqv j,hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨eqv.symm j,by simpa only [e,Function.Embedding.coeFn_mk,eqv.apply_symm_apply] using hj⟩
  have hcore : pathComponentIn Q a=(⋃ j, range (F (e j)))∪T := by
    rw [hs]
    exact CannonGraphCore.component_whole_edges (fun i => (F i).map) T a ha hT
  refine ⟨Fintype.card J,e,?_,?_⟩
  · rw [←hcore]
    exact isPathConnected_pathComponentIn haQ
  · intro x hx y p hp z hz
    have hzP := CannonGraphCore.path_range_in_component (hT x hx) p (hp.trans subset_union_left) hz
    rw [hs]
    exact CannonGraphCore.component_retains_edges (fun i => (F i).map) subset_union_left hzP (hp hz)
end CannonEmbeddedArc.Arc
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonRegularDisk CannonEmbeddedArc CannonEmbeddedArc.Arc
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_connected_loop_graph (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ A B r₀ : ℝ, 1≤A ∧ 0<B ∧ 0<r₀ ∧ ∃ K : ℕ,
      ∀ r : ℝ, 0<r → r≤r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      (∀ x : Boundary D, ∃ y∈T, dist x y≤r) →
      ∃ n : ℕ, ∃ F : Fin n → Arc (Boundary D),
        Pairwise (fun e f => Compatible (F e) (F f)) ∧
        (∀ j, diam (range (F j))≤A*r) ∧
        (∀ x, intersectionCount F (ball x (2*A*r))≤K) ∧
        IsPathConnected ((⋃ j, range (F j))∪(T:Set (Boundary D))) ∧
        (∀ (f : C(I,Boundary D)), f 0=f 1 →
          ∃ H : C(I×I,Boundary D), (∀ t, H (0,t)=f t) ∧
            (∀ t, H (1,t)∈(⋃ j, range (F j))∪(T:Set (Boundary D))) ∧
            (∀ s, H (s,0)=H (s,1)) ∧
            (∀ s s' t, dist (H (s,t)) (H (s',t))<B*r)) := by
  let _ := visualMetricSpace D hδ
  let _ : PathConnectedSpace SphereTwo := CannonPaths.sphere_pathConnected
  let _ : PathConnectedSpace (Boundary D) := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  dsimp only
  obtain ⟨A,rG,hA,hrG,K,hgraph⟩ := boundary_uniform_embedded_graph D hδ φ
  obtain ⟨L,rA,hL,hrA,harc⟩ := boundary_controlled_embedded_arcs D hδ φ
  obtain ⟨c,hc,_,hdisks⟩ := boundary_controlled_regular_disks D hδ φ
  let M := max A L
  have hM : 1≤M := hA.trans (le_max_left ..)
  have hMp : 0<3*M+2 := by linarith
  let C := (3*M+2)/c
  have hC : 0<C := div_pos hMp hc
  refine ⟨A,2*C,min rG (min rA (c/(3*M+2))),hA,by positivity,
    lt_min hrG (lt_min hrA (div_pos hc hMp)),K,?_⟩
  intro r hr hrs T hsep hcover
  obtain ⟨n₀,F₀,hFc₀,hFj₀,hFd₀,hFt₀⟩ := hgraph r hr (hrs.trans (min_le_left ..)) T hsep
  have hjoin₀ (x : Boundary D) (hx : x∈(T:Set (Boundary D)))
      (y : Boundary D) (hy : y∈(T:Set (Boundary D))) (hd : dist x y<4*r) :
      JoinedIn ((⋃ j, range (F₀ j))∪(T:Set (Boundary D))) x y := by
    by_cases heq : x=y
    · subst y
      exact JoinedIn.refl (Or.inr hx)
    · obtain ⟨_,_,b,hb₀,hb₁,hbs,_⟩ := hFj₀ x hx y hy heq hd
      exact ⟨⟨b.map,hb₀,hb₁⟩,fun t => Or.inl (hbs (mem_range_self t))⟩
  obtain ⟨n,e,hconn,hretain⟩ := connected_core hr F₀ (T:Set (Boundary D)) hcover hjoin₀
  let F := F₀ ∘ e
  have hFc : Pairwise (fun i j => Compatible (F i) (F j)) := fun i j hij =>
    hFc₀ (fun h => hij (e.injective h))
  have hFd (j : Fin n) : diam (range (F j))≤A*r := hFd₀ (e j)
  have hFt (x : Boundary D) : intersectionCount F (ball x (2*A*r))≤K :=
    (intersectionCount_embedding F₀ e _).trans (hFt₀ x)
  have hFj (x : Boundary D) (hx : x∈T) (y : Boundary D) (hy : y∈T)
      (hne : x≠y) (hd : dist x y<4*r) :
      ∃ b : Arc (Boundary D), b 0=x ∧ b 1=y ∧
        range b⊆(⋃ j, range (F j)) ∧ diam (range b)≤3*A*r := by
    obtain ⟨_,_,b,hb₀,hb₁,hbs,hbd⟩ := hFj₀ x hx y hy hne hd
    exact ⟨b,hb₀,hb₁,hretain x hx y ⟨b.map,hb₀,hb₁⟩ hbs,hbd⟩
  refine ⟨n,F,hFc,hFd,hFt,hconn,?_⟩
  intro f hf
  have hcon (x y : Boundary D) (hd : dist x y≤r) :
      ∃ p : Path x y, ∀ t, dist (p t) x≤M*r := by
    by_cases heq : x=y
    · subst y
      exact ⟨Path.refl x,fun t => by simp; positivity⟩
    · obtain ⟨a,ha₀,ha₁,hs,_⟩ := harc r hr
        (hrs.trans ((min_le_right ..).trans (min_le_left ..))) x y heq (by linarith)
      refine ⟨⟨a.map,ha₀,ha₁⟩,fun t => ?_⟩
      have h := hs (mem_range_self t)
      change dist (a t) x<L*r at h
      exact h.le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr.le)
  have hj (x : Boundary D) (hx : x∈(T:Set (Boundary D)))
      (y : Boundary D) (hy : y∈(T:Set (Boundary D))) (hd : dist x y<4*r) :
      ∃ p : Path x y, range p⊆(⋃ j, range (F j))∪(T:Set (Boundary D)) ∧
        ∀ t, dist (p t) x≤3*M*r := by
    by_cases heq : x=y
    · subst y
      refine ⟨Path.refl x,?_,fun t => by simp; positivity⟩
      rintro z ⟨t,rfl⟩
      exact Or.inr hx
    · obtain ⟨b,hb₀,hb₁,hbs,hbd⟩ := hFj x hx y hy heq hd
      refine ⟨⟨b.map,hb₀,hb₁⟩,hbs.trans subset_union_left,fun t => ?_⟩
      have h := dist_le_diam_of_mem b.compact_range.isBounded (mem_range_self t) (mem_range_self 0)
      rw [hb₀] at h
      exact h.trans (hbd.trans (by nlinarith [le_max_left A L]))
  have hds (x : Boundary D) : ∃ U : Set (Boundary D), IsRegularDisk U ∧
      ball x ((3*M+2)*r)⊆U ∧ U⊆ball x (C*r) := by
    have hs₁ : C*r≤1 := by
      have hh := hrs.trans ((min_le_right ..).trans (min_le_right ..))
      have hh' := (le_div_iff₀ hMp).mp hh
      dsimp only [C]
      rw [div_mul_eq_mul_div]
      apply (div_le_one hc).mpr
      nlinarith [hh']
    obtain ⟨U,hU,hin,hout⟩ := hdisks x (C*r) (mul_pos hC hr) hs₁
    have heq : c*(C*r)=(3*M+2)*r := by dsimp [C]; field_simp
    exact ⟨U,hU,by simpa only [heq] using hin,subset_closure.trans hout⟩
  simpa only [mul_assoc] using CannonLoopApproximation.loop_approximation hr hM hC
    (T:Set (Boundary D)) ((⋃ j, range (F j))∪(T:Set (Boundary D)))
    hcover hcon hj hds f hf
end CannonRelease
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.Lift ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
namespace CannonWinding
public def lift (f : C(I,Circle)) : C(I,ℝ) :=
  Circle.isCoveringMap_exp.liftPath f (Complex.arg (f 0)) (Circle.exp_arg (f 0)).symm
lemma lift_exp (f : C(I,Circle)) (t : I) : Circle.exp (lift f t)=f t :=
  congr_fun (Circle.isCoveringMap_exp.liftPath_lifts f _ _) t
public def turn (f : C(I,Circle)) : ℝ := lift f 1-lift f 0
lemma turn_eq_of_lift (f : C(I,Circle)) (g : C(I,ℝ))
    (hg : ∀ t, Circle.exp (g t)=f t) : turn f=g 1-g 0 := by
  have hconst : ∀ t t', g t-lift f t=g t'-lift f t' := by
    apply Circle.isCoveringMap_exp.const_of_comp (g.continuous.sub (lift f).continuous)
    intro t t'
    change Circle.exp (g t-lift f t)=Circle.exp (g t'-lift f t')
    simp only [Circle.exp_sub,hg,lift_exp,div_self']
  have h := hconst 1 0
  dsimp only [turn]
  linarith
lemma turn_const (z : Circle) : turn (.const I z)=0 := by
  rw [turn_eq_of_lift (.const I z) (.const I (Complex.arg z)) (fun _ => Circle.exp_arg z)]
  simp
lemma turn_homotopy (H : C(I×I,Circle)) (hH : ∀ s, H (s,0)=H (s,1)) :
    turn (H.comp ⟨fun t => (0,t),by fun_prop⟩)=
      turn (H.comp ⟨fun t => (1,t),by fun_prop⟩) := by
  let f := H.comp (⟨fun t => (0,t),by fun_prop⟩ : C(I,I×I))
  let g := lift f
  have h₀ (t : I) : H (0,t)=Circle.exp (g t) := (lift_exp f t).symm
  let L := Circle.isCoveringMap_exp.liftHomotopy H g h₀
  have hL (s t : I) : Circle.exp (L (s,t))=H (s,t) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H g h₀) (s,t)
  have heq : ∀ s s', L (s,1)-L (s,0)=L (s',1)-L (s',0) := by
    apply Circle.isCoveringMap_exp.const_of_comp (by fun_prop)
    intro s s'
    simp only [Circle.exp_sub,hL,←hH,div_self']
  rw [turn_eq_of_lift (H.comp ⟨fun t => (0,t),by fun_prop⟩) (L.comp ⟨fun t => (0,t),by fun_prop⟩) (fun t => hL 0 t),
    turn_eq_of_lift (H.comp ⟨fun t => (1,t),by fun_prop⟩) (L.comp ⟨fun t => (1,t),by fun_prop⟩) (fun t => hL 1 t)]
  exact heq 0 1
lemma turn_integer (f : C(I,Circle)) (hf : f 0=f 1) :
    ∃ n : ℤ, turn f=n*(2*Real.pi) := by
  apply Circle.exp_eq_one.mp
  simp only [turn,Circle.exp_sub,lift_exp,←hf,div_self']
lemma turn_standard_loop :
    turn (Circle.exp.comp ⟨fun t : I => 2*Real.pi*(t:ℝ),by fun_prop⟩)=2*Real.pi := by
  rw [turn_eq_of_lift _ ⟨fun t : I => 2*Real.pi*(t:ℝ),by fun_prop⟩ (fun _ => rfl)]
  simp
end CannonWinding
namespace CannonWinding
variable {A : Type*} [TopologicalSpace A]
public def direction (f : C(A,ℂ)) (hf : ∀ x, f x≠0) : C(A,Circle) := by
  let v (x : A) : Circle := ⟨f x/(‖f x‖:ℂ),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hf x))]⟩
  refine ⟨v,?_⟩
  apply Continuous.subtype_mk
  exact f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm)
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf x)))
@[simp] lemma direction_coe (f : C(A,ℂ)) (hf : ∀ x, f x≠0) (x : A) :
    (direction f hf x:ℂ)=f x/(‖f x‖:ℂ) := rfl
lemma direction_congr (f g : C(A,ℂ)) (hf : ∀ x, f x≠0) (hg : ∀ x, g x≠0)
    (heq : ∀ x, f x=g x) : direction f hf=direction g hg := by
  ext x
  simp only [direction_coe,heq]
public def winding (f : C(I,ℂ)) (z : ℂ) (hz : z∉range f) : ℝ :=
  turn (direction (f-.const I z) (fun t ht => hz ⟨t,sub_eq_zero.mp ht⟩))
lemma winding_homotopy (H : C(I×I,ℂ)) (hclosed : ∀ s, H (s,0)=H (s,1))
    (z : ℂ) (hz : z∉range H) :
    winding (H.comp ⟨fun t => (0,t),by fun_prop⟩) z
      (fun h => hz <| by rcases h with ⟨t,ht⟩; exact ⟨(0,t),ht⟩)=
    winding (H.comp ⟨fun t => (1,t),by fun_prop⟩) z
      (fun h => hz <| by rcases h with ⟨t,ht⟩; exact ⟨(1,t),ht⟩) := by
  let K := direction (H-.const (I×I) z) (fun p hp => hz ⟨p,sub_eq_zero.mp hp⟩)
  have hc (s : I) : K (s,0)=K (s,1) := by
    apply Circle.ext
    simp only [K,direction_coe,ContinuousMap.sub_apply,ContinuousMap.const_apply,hclosed]
  exact turn_homotopy K hc
lemma winding_moving_point (f : C(I,ℂ)) (hf : f 0=f 1) (p : C(I,ℂ))
    (hp : ∀ s, p s∉range f) : winding f (p 0) (hp 0)=winding f (p 1) (hp 1) := by
  let H : C(I×I,ℂ) := ⟨fun z => f z.2-p z.1,by fun_prop⟩
  have hH (z : I×I) : H z≠0 := fun h => hp z.1 ⟨z.2,sub_eq_zero.mp h⟩
  let K := direction H hH
  have hc (s : I) : K (s,0)=K (s,1) := by
    apply Circle.ext
    simp only [K,direction_coe,H,ContinuousMap.coe_mk,hf]
  exact turn_homotopy K hc
lemma winding_const (a z : ℂ) (hz : z∉range (ContinuousMap.const I a)) :
    winding (.const I a) z hz=0 := by
  let k := direction (ContinuousMap.const I a-.const I z)
    (fun t ht => hz ⟨t,sub_eq_zero.mp ht⟩)
  change turn k=0
  have hk : k=.const I (k 0) := by ext t; rfl
  rw [hk,turn_const]
end CannonWinding
namespace CannonWinding
open Metric
lemma winding_eq_of_homotopy (f g : C(I,ℂ)) (z : ℂ) (hf : z∉range f) (hg : z∉range g)
    (H : C(I×I,ℂ)) (hclosed : ∀ s, H (s,0)=H (s,1))
    (h₀ : ∀ t, H (0,t)=f t) (h₁ : ∀ t, H (1,t)=g t) (hz : z∉range H) :
    winding f z hf=winding g z hg := by
  have h₀' : H.comp ⟨fun t => (0,t),by fun_prop⟩=f := ContinuousMap.ext h₀
  have h₁' : H.comp ⟨fun t => (1,t),by fun_prop⟩=g := ContinuousMap.ext h₁
  simpa only [h₀',h₁'] using winding_homotopy H hclosed z hz
theorem winding_locally_constant (f : C(I,ℂ)) (hf : f 0=f 1) :
    IsLocallyConstant (fun z : ↥((range f)ᶜ) => winding f z.val z.property) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro z
  have ho : IsOpen ((range f)ᶜ) := (isCompact_range f.continuous).isClosed.isOpen_compl
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds z.property)
  refine ⟨Subtype.val ⁻¹' ball z.val ε,isOpen_ball.preimage continuous_subtype_val,
    mem_ball_self hε,?_⟩
  intro w hw
  have hp (s : I) : Path.segment z.val w.val s∉range f := by
    apply hball
    apply (convex_ball z.val ε).segment_subset (mem_ball_self hε) hw
    rw [←Path.range_segment]
    exact mem_range_self s
  have heq := winding_moving_point f hf (Path.segment z.val w.val).toContinuousMap hp
  change winding f (Path.segment z.val w.val 0) _ =
    winding f (Path.segment z.val w.val 1) _ at heq
  simpa only [Path.source,Path.target] using heq.symm
lemma winding_convex_zero (f : C(I,ℂ)) (hf : f 0=f 1) {S : Set ℂ}
    (hS : Convex ℝ S) (hfrange : range f⊆S) {z : ℂ} (hzS : z∉S) :
    winding f z (fun hz => hzS (hfrange hz))=0 := by
  let a := f 0
  let H : C(I×I,ℂ) := ⟨fun w => (1-(w.1:ℝ)) • f w.2+(w.1:ℝ) • a,by fun_prop⟩
  have hH (w : I×I) : H w∈S := by
    exact hS (hfrange (mem_range_self w.2)) (hfrange (mem_range_self 0))
      (sub_nonneg.mpr w.1.property.2) w.1.property.1 (by ring)
  have hclosed (s : I) : H (s,0)=H (s,1) := by simp only [H,ContinuousMap.coe_mk,hf]
  have h₀ (t : I) : H (0,t)=f t := by simp [H]
  have h₁ (t : I) : H (1,t)=a := by simp [H]
  have hz : z∉range H := by rintro ⟨w,rfl⟩; exact hzS (hH w)
  have hza : z∉range (ContinuousMap.const I a) := by
    rintro ⟨t,ht⟩
    exact hzS (ht ▸ hfrange (mem_range_self 0))
  rw [winding_eq_of_homotopy f (.const I a) z _ hza H hclosed h₀ h₁ hz]
  exact winding_const a z hza
public def roundLoop (a : ℂ) (R : ℝ) : C(I,ℂ) :=
  ⟨fun t => a+(R:ℂ)*(Circle.exp (2*Real.pi*(t:ℝ)):ℂ),by fun_prop⟩
lemma roundLoop_closed (a : ℂ) (R : ℝ) : roundLoop a R 0=roundLoop a R 1 := by
  simp [roundLoop]
lemma roundLoop_dist (a : ℂ) {R : ℝ} (hR : 0≤R) (t : I) : dist (roundLoop a R t) a=R := by
  simp only [dist_eq_norm,roundLoop,ContinuousMap.coe_mk,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR,Circle.norm_coe,mul_one]
lemma center_not_roundLoop (a : ℂ) {R : ℝ} (hR : 0<R) : a∉range (roundLoop a R) := by
  rintro ⟨t,ht⟩
  have h := roundLoop_dist a hR.le t
  rw [ht,dist_self] at h
  exact hR.ne' h.symm
lemma winding_roundLoop_center (a : ℂ) {R : ℝ} (hR : 0<R) :
    winding (roundLoop a R) a (center_not_roundLoop a hR)=2*Real.pi := by
  have heq : direction (roundLoop a R-.const I a)
      (fun t ht => center_not_roundLoop a hR ⟨t,sub_eq_zero.mp ht⟩)=
      Circle.exp.comp ⟨fun t : I => 2*Real.pi*(t:ℝ),by fun_prop⟩ := by
    ext t
    simp only [direction_coe,ContinuousMap.sub_apply,ContinuousMap.const_apply,
      roundLoop,ContinuousMap.coe_mk,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,Circle.norm_coe,mul_one,
      ContinuousMap.comp_apply]
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
  simp only [winding,heq,turn_standard_loop]
lemma winding_roundLoop_inside (a z : ℂ) {R : ℝ} (hR : 0<R) (hz : dist z a<R) :
    ∃ h : z∉range (roundLoop a R), winding (roundLoop a R) z h=2*Real.pi := by
  have hp (s : I) : Path.segment a z s∉range (roundLoop a R) := by
    have hs : Path.segment a z s∈ball a R := by
      apply (convex_ball a R).segment_subset (mem_ball_self hR) hz
      rw [←Path.range_segment]; exact mem_range_self s
    rintro ⟨t,ht⟩
    have hd := roundLoop_dist a hR.le t
    rw [ht] at hd
    exact hs.not_ge hd.ge
  have hz' : z∉range (roundLoop a R) := by simpa only [Path.target] using hp 1
  refine ⟨hz',?_⟩
  have heq := winding_moving_point (roundLoop a R) (roundLoop_closed a R)
    (Path.segment a z).toContinuousMap hp
  change winding (roundLoop a R) (Path.segment a z 0) _ =
    winding (roundLoop a R) (Path.segment a z 1) _ at heq
  have heq' : winding (roundLoop a R) a (center_not_roundLoop a hR)=
      winding (roundLoop a R) z hz' := by simpa only [Path.source,Path.target] using heq
  rw [←heq',winding_roundLoop_center a hR]
end CannonWinding
namespace CannonWinding
open Metric
lemma winding_stable_near (f g : C(I,ℂ)) (hf : f 0=f 1) (hg : g 0=g 1)
    (z : ℂ) (hz : z∉range f) (hnear : ∀ t, dist (g t) (f t)<dist (f t) z) :
    ∃ hg' : z∉range g, winding f z hz=winding g z hg' := by
  let H : C(I×I,ℂ) := ⟨fun w => (1-(w.1:ℝ)) • f w.2+(w.1:ℝ) • g w.2,by fun_prop⟩
  have hdist (s t : I) : dist (H (s,t)) (f t)≤dist (g t) (f t) := by
    have heq : H (s,t)-f t=(s:ℝ) • (g t-f t) := by
      dsimp only [H,ContinuousMap.coe_mk]; module
    rw [dist_eq_norm,heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
    rw [dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg (g t-f t)) s.property.2
  have hH : z∉range H := by
    rintro ⟨⟨s,t⟩,heq⟩
    have h := (hdist s t).trans_lt (hnear t)
    rw [heq,dist_comm z (f t)] at h
    exact h.false
  have h₀ (t : I) : H (0,t)=f t := by simp [H]
  have h₁ (t : I) : H (1,t)=g t := by simp [H]
  have hg' : z∉range g := by
    rintro ⟨t,ht⟩
    exact hH ⟨(1,t),(h₁ t).trans ht⟩
  refine ⟨hg',winding_eq_of_homotopy f g z hz hg' H ?_ h₀ h₁ hH⟩
  intro s
  simp only [H,ContinuousMap.coe_mk,hf,hg]
public def index (f : C(I,ℂ)) (z : ℂ) : ℝ := by
  classical
  exact if hz : z∉range f then winding f z hz else 0
lemma index_eq (f : C(I,ℂ)) {z : ℂ} (hz : z∉range f) : index f z=winding f z hz := by
  simp only [index,dif_pos hz]
lemma index_eventually_eq (f : C(I,ℂ)) (hf : f 0=f 1) {z : ℂ} (hz : z∉range f) :
    ∀ᶠ w in 𝓝 z, index f w=index f z := by
  have ho : IsOpen ((range f)ᶜ) := (isCompact_range f.continuous).isClosed.isOpen_compl
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  filter_upwards [Metric.ball_mem_nhds z hε] with w hw
  have hw' : w∉range f := hball hw
  rw [index_eq f hw',index_eq f hz]
  have hp (s : I) : Path.segment z w s∉range f := by
    apply hball
    apply (convex_ball z ε).segment_subset (mem_ball_self hε) hw
    rw [←Path.range_segment]; exact mem_range_self s
  have heq := winding_moving_point f hf (Path.segment z w).toContinuousMap hp
  change winding f (Path.segment z w 0) _ = winding f (Path.segment z w 1) _ at heq
  simpa only [Path.source,Path.target] using heq.symm
lemma index_zero_outside_closedBall (f : C(I,ℂ)) (hf : f 0=f 1)
    (a : ℂ) (R : ℝ) (hbound : ∀ t, dist (f t) a≤R) {z : ℂ} (hz : R<dist z a) :
    index f z=0 := by
  have hfr : range f⊆closedBall a R := by rintro _ ⟨t,rfl⟩; exact hbound t
  have hzS : z∉closedBall a R := not_le.mpr hz
  have hz' : z∉range f := fun h => hzS (hfr h)
  rw [index_eq f hz']
  exact winding_convex_zero f hf (convex_closedBall a R) hfr hzS
lemma index_near_roundLoop (a : ℂ) {R : ℝ} (hR : 0<R) (g : C(I,ℂ))
    (hg : g 0=g 1) (hnear : ∀ t, dist (g t) (roundLoop a (R/2) t)<R/4)
    {z : ℂ} (hz : dist z a<R/4) : index g z=2*Real.pi := by
  obtain ⟨hzf,hwind⟩ := winding_roundLoop_inside a z (half_pos hR) (by linarith)
  have hclose (t : I) : dist (g t) (roundLoop a (R/2) t)<dist (roundLoop a (R/2) t) z := by
    have htri := dist_triangle (roundLoop a (R/2) t) z a
    rw [roundLoop_dist a (half_pos hR).le] at htri
    linarith [hnear t]
  obtain ⟨hzg,heq⟩ := winding_stable_near (roundLoop a (R/2)) g
    (roundLoop_closed a (R/2)) hg z hzf hclose
  rw [index_eq g hzg,←heq,hwind]
end CannonWinding
namespace CannonWinding
open Metric
variable {X : Type*} [TopologicalSpace X] [T2Space X]
public def chartIndex (e : ℂ → X) (he : IsOpenEmbedding e) (f : C(I,ℂ)) (x : X) : ℝ := by
  classical
  exact if x∈range e then index f ((he.toOpenPartialHomeomorph e).symm x) else 0
omit [T2Space X] in
lemma chartIndex_apply (e : ℂ → X) (he : IsOpenEmbedding e) (f : C(I,ℂ)) (z : ℂ) :
    chartIndex e he f (e z)=index f z := by
  simp only [chartIndex,if_pos (mem_range_self z),he.toOpenPartialHomeomorph_left_inv]
omit [T2Space X] in
lemma chartIndex_zero_off_disk (e : ℂ → X) (he : IsOpenEmbedding e)
    (f : C(I,ℂ)) (hf : f 0=f 1) (a : ℂ) (R : ℝ)
    (hbound : ∀ t, dist (f t) a≤R) {x : X} (hx : x∉e '' closedBall a R) :
    chartIndex e he f x=0 := by
  classical
  by_cases hxe : x∈range e
  · obtain ⟨z,rfl⟩ := hxe
    rw [chartIndex_apply]
    apply index_zero_outside_closedBall f hf a R hbound
    apply lt_of_not_ge
    intro hz
    exact hx ⟨z,hz,rfl⟩
  · simp only [chartIndex,if_neg hxe]
lemma chartIndex_eventually_eq (e : ℂ → X) (he : IsOpenEmbedding e)
    (f : C(I,ℂ)) (hf : f 0=f 1) (a : ℂ) (R : ℝ)
    (hbound : ∀ t, dist (f t) a≤R) {x : X} (hx : x∉range (e ∘ f)) :
    ∀ᶠ y in 𝓝 x, chartIndex e he f y=chartIndex e he f x := by
  classical
  by_cases hxe : x∈range e
  · let h := he.toOpenPartialHomeomorph e
    have hinv : e (h.symm x)=x := he.toOpenPartialHomeomorph_right_inv e hxe
    have hz : h.symm x∉range f := by
      rintro ⟨t,ht⟩
      exact hx ⟨t,by change e (f t)=x; rw [ht,hinv]⟩
    have hc : ContinuousAt h.symm x := h.symm.continuousAt (by
      simpa only [OpenPartialHomeomorph.symm_source,h,IsOpenEmbedding.toOpenPartialHomeomorph_target] using hxe)
    have hv := hc.eventually (index_eventually_eq f hf hz)
    filter_upwards [hv,he.isOpen_range.mem_nhds hxe] with y hy hye
    simpa only [chartIndex,if_pos hye,if_pos hxe] using hy
  · have hxK : x∉e '' closedBall a R := fun hk => hxe (image_subset_range _ _ hk)
    have hc : IsClosed (e '' closedBall a R) :=
      ((isCompact_closedBall a R).image he.continuous).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds hxK] with y hy
    rw [chartIndex_zero_off_disk e he f hf a R hbound hy,
      chartIndex_zero_off_disk e he f hf a R hbound hxK]
theorem chartIndex_eq_on_preconnected (e : ℂ → X) (he : IsOpenEmbedding e)
    (f : C(I,ℂ)) (hf : f 0=f 1) (a : ℂ) (R : ℝ)
    (hbound : ∀ t, dist (f t) a≤R) {S : Set X} (hS : IsPreconnected S)
    (havoid : S⊆(range (e ∘ f))ᶜ) {x y : X} (hx : x∈S) (hy : y∈S) :
    chartIndex e he f x=chartIndex e he f y := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hc : IsLocallyConstant (fun z : S => chartIndex e he f z.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    exact continuous_subtype_val.continuousAt.eventually
      (chartIndex_eventually_eq e he f hf a R hbound (havoid z.property))
  exact hc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
theorem near_roundLoop_separates (e : ℂ → X) (he : IsOpenEmbedding e)
    (a : ℂ) {R : ℝ} (hR : 0<R) (g : C(I,ℂ)) (hg : g 0=g 1)
    (hnear : ∀ t, dist (g t) (roundLoop a (R/2) t)<R/4)
    {S : Set X} (hS : IsPreconnected S) (havoid : S⊆(range (e ∘ g))ᶜ)
    {z : ℂ} (hz : dist z a<R/4) (hzS : e z∈S) : S⊆e '' closedBall a R := by
  have hbound (t : I) : dist (g t) a≤R := by
    have h := dist_triangle (g t) (roundLoop a (R/2) t) a
    rw [roundLoop_dist a (half_pos hR).le] at h
    linarith [hnear t]
  intro y hy
  by_contra hyK
  have heq := chartIndex_eq_on_preconnected e he g hg a R hbound hS havoid hzS hy
  rw [chartIndex_apply,index_near_roundLoop a hR g hg hnear hz,
    chartIndex_zero_off_disk e he g hg a R hbound hyK] at heq
  have := Real.pi_pos
  linarith
end CannonWinding
namespace CannonWinding
open Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]
lemma chart_loop_neighborhood (e : ℂ → X) (he : IsOpenEmbedding e)
    (f : C(I,ℂ)) {d : ℝ} (hd : 0<d) :
    ∃ ε : ℝ, 0<ε ∧ ∀ t : I, ∀ y : X, dist y (e (f t))<ε →
      y∈range e ∧ dist ((he.toOpenPartialHomeomorph e).symm y) (f t)<d := by
  let K : Set X := range (e ∘ f)
  have hK : IsCompact K := isCompact_range (he.continuous.comp f.continuous)
  obtain ⟨δ,hδ,hδsub⟩ := hK.exists_cthickening_subset_open he.isOpen_range
    (by rintro _ ⟨t,rfl⟩; exact mem_range_self _)
  let U : Set X := cthickening δ K
  let h := he.toOpenPartialHomeomorph e
  have hc : ContinuousOn h.symm U := by
    apply h.symm.continuousOn.mono
    simpa only [h,OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target] using hδsub
  have hu : UniformContinuousOn h.symm U := (isClosed_cthickening (δ:=δ) (E:=K)).isCompact.uniformContinuousOn_of_continuous hc
  obtain ⟨ε,hε,hεeq⟩ := Metric.uniformContinuousOn_iff.mp hu d hd
  refine ⟨min δ ε,lt_min hδ hε,fun t y hy => ?_⟩
  have ht : e (f t)∈K := mem_range_self t
  have hyU : y∈U := closedBall_subset_cthickening ht δ ((hy.trans_le (min_le_left ..)).le)
  have htU : e (f t)∈U := self_subset_cthickening K ht
  refine ⟨hδsub hyU,?_⟩
  have hh := hεeq y hyU (e (f t)) htU (hy.trans_le (min_le_right ..))
  simpa only [h,he.toOpenPartialHomeomorph_left_inv] using hh
public def complexPlane : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.finTwoArrow.symm.trans (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 2)).toHomeomorph.symm)
omit [CompactSpace X] in
lemma small_complex_chart (φ : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : X) {η : ℝ} (hη : 0<η) :
    ∃ (e : ℂ → X), IsOpenEmbedding e ∧ ∃ (a : ℂ) (R : ℝ),
      e a=x ∧ 0<R ∧ e '' closedBall a R⊆ball x η := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let h := stereographic' 2 (-φ x)
  have ht : h.target=univ := stereographic'_target _
  have hx : φ x∈h.source := by
    rw [show h.source={-φ x}ᶜ from stereographic'_source _]
    exact ne_neg_of_mem_unit_sphere ℝ (φ x)
  let e : ℂ → X := φ.symm ∘ h.symm ∘ complexPlane
  have he : IsOpenEmbedding e :=
    φ.symm.isOpenEmbedding.comp ((h.symm.isOpenEmbedding ht).comp complexPlane.isOpenEmbedding)
  let a := complexPlane.symm (h (φ x))
  have hea : e a=x := by
    dsimp only [e,a,Function.comp_apply]
    rw [complexPlane.apply_symm_apply,h.left_inv hx,φ.symm_apply_apply]
  have hn : e ⁻¹' ball x η∈𝓝 a := by
    apply he.continuous.continuousAt.preimage_mem_nhds
    rw [hea]
    exact ball_mem_nhds x hη
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨e,he,a,r/2,hea,half_pos hr,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hs (hz.trans_lt (half_lt_self hr))
theorem uniform_robust_separating_loops
    (φ : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {η : ℝ} (hη : 0<η) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x : X, ∃ f : C(I,X), f 0=f 1 ∧
      ∀ g : C(I,X), g 0=g 1 → (∀ t, dist (g t) (f t)<ε) →
      ∀ S : Set X, IsPreconnected S → S⊆(range g)ᶜ → x∈S → S⊆ball x η := by
  classical
  choose e he a R hea hR hsmall using fun p : X => small_complex_chart φ p (half_pos hη)
  let U (p : X) := e p '' ball (a p) (R p/4)
  have hU (p : X) : IsOpen (U p) := (he p).isOpenMap _ isOpen_ball
  have hpU (p : X) : p∈U p := ⟨a p,mem_ball_self (div_pos (hR p) (by norm_num)),hea p⟩
  have hcover : (univ : Set X)⊆⋃ p, U p := fun x _ => mem_iUnion.mpr ⟨x,hpU x⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  choose ε hε htolerance using fun p : X =>
    chart_loop_neighborhood (e p) (he p) (roundLoop (a p) (R p/2)) (show 0<R p/4 from div_pos (hR p) (by norm_num))
  obtain ⟨ε₀,hε₀,hε₀T⟩ : ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ p∈T, ε₀≤ε p := by
    clear hT
    induction T using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert p T hp ih =>
      obtain ⟨b,hb,hbT⟩ := ih
      refine ⟨min (ε p) b,lt_min (hε p) hb,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact min_le_left ..
      · exact (min_le_right ..).trans (hbT q hq)
  refine ⟨ε₀,hε₀,fun x => ?_⟩
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  obtain ⟨z,hz,hzx⟩ := hx
  let f : C(I,X) := ⟨fun t => e p (roundLoop (a p) (R p/2) t),
    (he p).continuous.comp (roundLoop (a p) (R p/2)).continuous⟩
  refine ⟨f,by change e p _=e p _; rw [roundLoop_closed],fun g hg hnear S hS havoid hxS => ?_⟩
  have htol (t : I) := htolerance p t (g t) ((hnear t).trans_le (hε₀T p hp))
  let h := (he p).toOpenPartialHomeomorph (e p)
  let g' : C(I,ℂ) := ⟨fun t => h.symm (g t),by
    apply h.symm.continuousOn.comp_continuous g.continuous
    intro t
    simpa only [h,OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target] using (htol t).1⟩
  have hg' : g' 0=g' 1 := by change h.symm (g 0)=h.symm (g 1); rw [hg]
  have hgg (t : I) : e p (g' t)=g t := (he p).toOpenPartialHomeomorph_right_inv _ (htol t).1
  have hbound := near_roundLoop_separates (e p) (he p) (a p) (hR p) g' hg'
    (fun t => (htol t).2) hS (show S⊆(range (e p ∘ g'))ᶜ by
      intro y hy hy'
      obtain ⟨t,ht⟩ := hy'
      exact havoid hy ⟨t,(hgg t).symm.trans ht⟩) hz (hzx.symm ▸ hxS)
  intro y hy
  have hyp := hsmall p (hbound hy)
  have hxp := hsmall p ⟨z,(hz.le.trans (show R p/4≤R p by linarith [hR p])),hzx⟩
  have htri := dist_triangle y p x
  rw [dist_comm p x] at htri
  change dist y p<η/2 at hyp
  change dist x p<η/2 at hxp
  change dist y x<η
  linarith
end CannonWinding
namespace CannonWinding
open Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]
theorem loop_approximation_separates
    (φ : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {C B η : ℝ} (hC : 0<C) (hB : 0<B) (hη : 0<η)
    (hexpand : ∀ x : X, ∀ s : ℝ, 0<s → s≤1 → ∃ f : X ≃ₜ X,
      (∀ y z, dist (f y) (f z)*s≤C*dist y z) ∧
      (∀ y, s≤dist x y → η≤dist (f x) (f y))) :
    ∃ L : ℝ, 1≤L ∧ ∀ r : ℝ, 0<r → r≤1/L → ∀ Q : Set X,
      (∀ f : C(I,X), f 0=f 1 → ∃ g : C(I,X), g 0=g 1 ∧ range g⊆Q ∧
        ∀ t, dist (g t) (f t)<B*r) →
      ∀ S : Set X, IsPreconnected S → S⊆Qᶜ → ∀ x∈S, ∀ y∈S, dist x y<L*r := by
  obtain ⟨ε,hε,htemplate⟩ := uniform_robust_separating_loops φ hη
  let L := 1+C*B/ε
  have hL : 1≤L := by dsimp [L]; linarith [div_pos (mul_pos hC hB) hε]
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hεL : C*B<ε*L := by
    dsimp [L]
    have heq : ε*(1+C*B/ε)=ε+C*B := by field_simp
    rw [heq]
    linarith
  refine ⟨L,hL,fun r hr hrs Q happrox S hS havoid x hx y hy => ?_⟩
  have hs : 0<L*r := mul_pos hLp hr
  have hs₁ : L*r≤1 := by
    have hh := (le_div_iff₀ hLp).mp hrs
    nlinarith
  obtain ⟨f,hfLip,hfFar⟩ := hexpand x (L*r) hs hs₁
  obtain ⟨l,hl,hsep⟩ := htemplate (f x)
  let l₀ : C(I,X) := ⟨fun t => f.symm (l t),by fun_prop⟩
  have hl₀ : l₀ 0=l₀ 1 := by change f.symm (l 0)=f.symm (l 1); rw [hl]
  obtain ⟨g,hg,hgQ,hgclose⟩ := happrox l₀ hl₀
  let g₁ : C(I,X) := ⟨fun t => f (g t),by fun_prop⟩
  have hg₁ : g₁ 0=g₁ 1 := by change f (g 0)=f (g 1); rw [hg]
  have hclose (t : I) : dist (g₁ t) (l t)<ε := by
    have hh := hfLip (g t) (l₀ t)
    have ht : f (l₀ t)=l t := f.apply_symm_apply _
    rw [ht] at hh
    have hgt := mul_lt_mul_of_pos_left (hgclose t) hC
    have hq : dist (g₁ t) (l t)*L<C*B := by
      change dist (f (g t)) (l t)*L<C*B
      nlinarith [hh,hgt]
    nlinarith [hq,hεL]
  have hSf : IsPreconnected (f '' S) := hS.image f f.continuous.continuousOn
  have hSfavoid : f '' S⊆(range g₁)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ ⟨t,ht⟩
    have htz : g t=z := f.injective ht
    exact havoid hz (htz ▸ hgQ (mem_range_self t))
  have hsmall := hsep g₁ hg₁ hclose (f '' S) hSf hSfavoid (mem_image_of_mem f hx)
  have hyclose := hsmall (mem_image_of_mem f hy)
  change dist (f y) (f x)<η at hyclose
  rw [dist_comm] at hyclose
  by_contra hxy
  exact (hfFar y (le_of_not_gt hxy)).not_gt hyclose
end CannonWinding
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.NetArcGraphSet ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
namespace CannonEmbeddedArc.Arc
open Set Metric
variable {X : Type*} [MetricSpace X]
theorem net_arc_graph_in_set (Q : ℕ) (C L : ℝ)
    (hp : CannonPacking.PolynomialPacking (X:=X) Q C) (hC : 0≤C) (hL : 1≤L) :
    ∃ K : ℕ, ∀ (r : ℝ), 0<r → 7*L*r≤1 → ∀ T : Finset X,
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      ∀ S : Set X, (∀ x∈T, ∀ y∈T, x≠y → dist x y<4*r →
        ∃ a : Arc X, a 0=x ∧ a 1=y ∧ diam (range a)≤L*r ∧ range a⊆S) →
      ∃ n : ℕ, ∃ F : Fin n → Arc X,
        Pairwise (fun e f => Compatible (F e) (F f)) ∧
        (∀ x∈T, ∀ y∈T, x≠y → dist x y<4*r →
           Vertex F x ∧ Vertex F y ∧ ∃ b : Arc X, b 0=x ∧ b 1=y ∧
             range b ⊆ (⋃ j, range (F j)) ∧ diam (range b)≤3*L*r) ∧
        (∀ j, diam (range (F j))≤L*r) ∧
        (∀ x, intersectionCount F (ball x (2*L*r))≤K) ∧
        (⋃ j, range (F j))⊆S := by
  classical
  have hLpos : 0<L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨K,hK⟩ := CannonPacking.exists_overlap_bound Q C (7*L) 1 hp hC (by positivity) zero_lt_one
  refine ⟨colorBound (K^2+1),?_⟩
  intro r hr hs T hsep S harc
  let P := {p : T×T // p.1≠p.2 ∧ dist p.1.val p.2.val<4*r}
  have hAP (p : P) : ∃ a : Arc X, a 0=p.val.1.val ∧ a 1=p.val.2.val ∧ diam (range a)≤L*r ∧ range a⊆S :=
    harc p.val.1.val p.val.1.property p.val.2.val p.val.2.property
      (fun h => p.property.1 (Subtype.ext h)) p.property.2
  choose A h₀ h₁ hd hAS using hAP
  have hlocal (x : X) : ((Finset.univ : Finset T).filter
      (fun t => dist x t.val≤7*(L*r))).card≤K := by
    have hscale : max (7*L) 1*r≤1 := by rw [max_eq_left (by linarith : (1:ℝ)≤7*L)]; exact hs
    have hsep' : ∀ i∈(Finset.univ : Finset T), ∀ j∈(Finset.univ : Finset T),
        i≠j → 1*r≤dist i.val j.val := by
      intro i _ j _ hij
      simpa only [one_mul] using (hsep i.val i.property j.val j.property
        (fun h => hij (Subtype.ext h)))
    simpa only [mul_assoc] using hK (fun t : T => t.val) Finset.univ x r hr hscale hsep'
  obtain ⟨color,hcolor⟩ := separated_arc_coloring (fun t : T => t.val)
    (fun p : P => p.val.1) (fun p : P => p.val.2)
    (fun i j h => Subtype.ext h) A h₀ h₁ (mul_pos hLpos hr) hd K hlocal
  obtain ⟨n,F,hFc,hFv,hFj,hFd,hFt,hFs⟩ := colored_arc_graph A (K^2+1) color (mul_pos hLpos hr) hd hcolor
  refine ⟨n,F,hFc,?_,hFd,?_,hFs.trans (iUnion_subset hAS)⟩
  · intro x hx y hy hxy hnear
    let p : P := ⟨(⟨x,hx⟩,⟨y,hy⟩),fun h => hxy (congrArg Subtype.val h),hnear⟩
    have hv := hFv p
    obtain ⟨b,hb₀,hb₁,hbs,hbd⟩ := hFj p
    refine ⟨?_,?_,b,?_,?_,hbs,?_⟩
    · simpa only [h₀,p] using hv.1
    · simpa only [h₁,p] using hv.2
    · exact hb₀.trans (h₀ p)
    · exact hb₁.trans (h₁ p)
    · simpa only [mul_assoc] using hbd
  · simpa only [mul_assoc] using hFt
end CannonEmbeddedArc.Arc
namespace CannonRelease
open Set Metric CannonGraph CannonPacking CannonEmbeddedArc CannonEmbeddedArc.Arc CannonRegularDisk
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_polygonal_graph (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ A r₀ : ℝ, 1≤A ∧ 0<r₀ ∧ ∃ K : ℕ, ∀ r : ℝ, 0<r → r≤r₀ →
      ∀ T : Finset (Boundary D),
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      ∀ p : Boundary D, p∉T →
      ∃ e : Plane → Boundary D, IsOpenEmbedding e ∧ range e={p}ᶜ ∧
      ∃ P : Finset (Plane×Plane), ∃ n : ℕ, ∃ F : Fin n → Arc (Boundary D),
        Pairwise (fun i j => Compatible (F i) (F j)) ∧
        (∀ x∈T, ∀ y∈T, x≠y → dist x y<4*r →
          Vertex F x ∧ Vertex F y ∧ ∃ b : Arc (Boundary D), b 0=x ∧ b 1=y ∧
            range b⊆(⋃ j, range (F j)) ∧ diam (range b)≤3*A*r) ∧
        (∀ j, diam (range (F j))≤A*r) ∧
        (∀ x, intersectionCount F (ball x (2*A*r))≤K) ∧
        ((⋃ j, range (F j))∪(T:Set (Boundary D)))⊆e '' (⋃ q∈P, segment ℝ q.1 q.2) := by
  classical
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨c,hc,hc₁,hdisks⟩ := boundary_controlled_regular_disks D hδ φ
  obtain ⟨Q,C,_,hC,hp⟩ := relative_polynomial_packing D hδ
  let A := 8/c
  have hA : 1≤A := by dsimp [A]; apply (le_div_iff₀ hc).mpr; linarith
  have hAp : 0<A := zero_lt_one.trans_le hA
  obtain ⟨K,hK⟩ := net_arc_graph_in_set Q C A hp hC.le hA
  refine ⟨A,1/(7*A),hA,by positivity,K,?_⟩
  intro r hr hrs T hsep p hpT
  have hscale : 7*A*r≤1 := by
    have h := (le_div_iff₀ (by positivity : 0<7*A)).mp hrs
    nlinarith
  have hs : 4*r/c≤1 := by
    apply (div_le_one hc).mpr
    have hh : A*c=8 := by dsimp [A]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hscale hc.le]
  obtain ⟨e,he,heR⟩ := CannonPolygonal.sphere_punctured_chart φ p
  let J := {q : T×T // q.1≠q.2 ∧ dist q.1.val q.2.val<4*r}
  have hj (j : J) : ∃ a : Arc (Boundary D), a 0=j.val.1.val ∧ a 1=j.val.2.val ∧
      diam (range a)≤A*r ∧ ∃ P : Finset (Plane×Plane),
        range a⊆e '' (⋃ q∈P, segment ℝ q.1 q.2) := by
    let x := j.val.1.val
    let y := j.val.2.val
    obtain ⟨U,hU,hin,hout⟩ := hdisks x (4*r/c) (by positivity) hs
    have heq : c*(4*r/c)=4*r := by field_simp
    have hx : x∈U := hin (by rw [heq]; exact mem_ball_self (by positivity))
    have hy : y∈U := hin (by rw [heq]; change dist y x<4*r; rw [dist_comm]; exact j.property.2)
    have hxp : x≠p := fun h => hpT (h ▸ j.val.1.property)
    have hyp : y≠p := fun h => hpT (h ▸ j.val.2.property)
    have hxy : x≠y := fun h => j.property.1 (Subtype.ext h)
    obtain ⟨a,ha₀,ha₁,has,P,hP⟩ := CannonPolygonal.regular_disk_chart_arc e he p heR hU hx hy hxp hyp hxy
    refine ⟨a,ha₀,ha₁,?_,P,hP⟩
    calc
      diam (range a) ≤ diam (ball x (4*r/c)) := diam_mono (has.trans (subset_closure.trans hout)) (isBounded_ball ..)
      _ ≤ 2*(4*r/c) := diam_ball (by positivity)
      _ = A*r := by dsimp [A]; ring
  choose B hB₀ hB₁ hBd R hBR using hj
  have ht (t : T) : ∃ q : Plane, e q=t.val := by
    have ht' : t.val∈range e := by rw [heR]; exact fun h => hpT ((mem_singleton_iff.mp h) ▸ t.property)
    exact ht'
  choose q hq using ht
  let P := (Finset.univ.biUnion R)∪(Finset.univ.image (fun t : T => (q t,q t)))
  let S := e '' (⋃ z∈P, segment ℝ z.1 z.2)
  have hBS (j : J) : range (B j)⊆S := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hBR j hx
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.mp hz
    refine ⟨z,mem_iUnion₂.mpr ⟨s,?_,hzs⟩,rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hs⟩)
  have hTS : (T:Set (Boundary D))⊆S := by
    intro x hx
    let t : T := ⟨x,hx⟩
    refine ⟨q t,mem_iUnion₂.mpr ⟨(q t,q t),?_,left_mem_segment ..⟩,hq t⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)
  obtain ⟨n,F,hFc,hFj,hFd,hFt,hFS⟩ := hK r hr hscale T hsep S (by
    intro x hx y hy hxy hnear
    let j : J := ⟨(⟨x,hx⟩,⟨y,hy⟩),fun h => hxy (congrArg Subtype.val h),hnear⟩
    exact ⟨B j,hB₀ j,hB₁ j,hBd j,hBS j⟩)
  exact ⟨e,he,heR,P,n,F,hFc,hFj,hFd,hFt,union_subset hFS hTS⟩
end CannonRelease
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonRegularDisk CannonEmbeddedArc CannonEmbeddedArc.Arc
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_connected_polygonal_loop_graph (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ A B r₀ : ℝ, 1≤A ∧ 0<B ∧ 0<r₀ ∧ ∃ K : ℕ,
      ∀ r : ℝ, 0<r → r≤r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      (∀ x : Boundary D, ∃ y∈T, dist x y≤r) →
      ∀ p : Boundary D, p∉T →
      ∃ e : Plane → Boundary D, IsOpenEmbedding e ∧ range e={p}ᶜ ∧
      ∃ P : Finset (Plane×Plane), ∃ n : ℕ, ∃ F : Fin n → Arc (Boundary D),
        Pairwise (fun e f => Compatible (F e) (F f)) ∧
        (∀ j, diam (range (F j))≤A*r) ∧
        (∀ x, intersectionCount F (ball x (2*A*r))≤K) ∧
        IsPathConnected ((⋃ j, range (F j))∪(T:Set (Boundary D))) ∧
        (((⋃ j, range (F j))∪(T:Set (Boundary D)))⊆e '' (⋃ q∈P, segment ℝ q.1 q.2)) ∧
        (∀ (f : C(I,Boundary D)), f 0=f 1 →
          ∃ H : C(I×I,Boundary D), (∀ t, H (0,t)=f t) ∧
            (∀ t, H (1,t)∈(⋃ j, range (F j))∪(T:Set (Boundary D))) ∧
            (∀ s, H (s,0)=H (s,1)) ∧
            (∀ s s' t, dist (H (s,t)) (H (s',t))<B*r)) := by
  let _ := visualMetricSpace D hδ
  let _ : PathConnectedSpace SphereTwo := CannonPaths.sphere_pathConnected
  let _ : PathConnectedSpace (Boundary D) := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  dsimp only
  obtain ⟨A,rG,hA,hrG,K,hgraph⟩ := boundary_uniform_polygonal_graph D hδ φ
  obtain ⟨L,rA,hL,hrA,harc⟩ := boundary_controlled_embedded_arcs D hδ φ
  obtain ⟨c,hc,_,hdisks⟩ := boundary_controlled_regular_disks D hδ φ
  let M := max A L
  have hM : 1≤M := hA.trans (le_max_left ..)
  have hMp : 0<3*M+2 := by linarith
  let C := (3*M+2)/c
  have hC : 0<C := div_pos hMp hc
  refine ⟨A,2*C,min rG (min rA (c/(3*M+2))),hA,by positivity,
    lt_min hrG (lt_min hrA (div_pos hc hMp)),K,?_⟩
  intro r hr hrs T hsep hcover p hpT
  obtain ⟨e₀,he₀,he₀R,P,n₀,F₀,hFc₀,hFj₀,hFd₀,hFt₀,hFS₀⟩ := hgraph r hr (hrs.trans (min_le_left ..)) T hsep p hpT
  have hjoin₀ (x : Boundary D) (hx : x∈(T:Set (Boundary D)))
      (y : Boundary D) (hy : y∈(T:Set (Boundary D))) (hd : dist x y<4*r) :
      JoinedIn ((⋃ j, range (F₀ j))∪(T:Set (Boundary D))) x y := by
    by_cases heq : x=y
    · subst y
      exact JoinedIn.refl (Or.inr hx)
    · obtain ⟨_,_,b,hb₀,hb₁,hbs,_⟩ := hFj₀ x hx y hy heq hd
      exact ⟨⟨b.map,hb₀,hb₁⟩,fun t => Or.inl (hbs (mem_range_self t))⟩
  obtain ⟨n,e,hconn,hretain⟩ := connected_core hr F₀ (T:Set (Boundary D)) hcover hjoin₀
  let F := F₀ ∘ e
  have hFc : Pairwise (fun i j => Compatible (F i) (F j)) := fun i j hij =>
    hFc₀ (fun h => hij (e.injective h))
  have hFd (j : Fin n) : diam (range (F j))≤A*r := hFd₀ (e j)
  have hFt (x : Boundary D) : intersectionCount F (ball x (2*A*r))≤K :=
    (intersectionCount_embedding F₀ e _).trans (hFt₀ x)
  have hFj (x : Boundary D) (hx : x∈T) (y : Boundary D) (hy : y∈T)
      (hne : x≠y) (hd : dist x y<4*r) :
      ∃ b : Arc (Boundary D), b 0=x ∧ b 1=y ∧
        range b⊆(⋃ j, range (F j)) ∧ diam (range b)≤3*A*r := by
    obtain ⟨_,_,b,hb₀,hb₁,hbs,hbd⟩ := hFj₀ x hx y hy hne hd
    exact ⟨b,hb₀,hb₁,hretain x hx y ⟨b.map,hb₀,hb₁⟩ hbs,hbd⟩
  have hFS : ((⋃ j, range (F j))∪(T:Set (Boundary D)))⊆e₀ '' (⋃ q∈P, segment ℝ q.1 q.2) := by
    apply Subset.trans _ hFS₀
    apply union_subset_union_left
    exact iUnion_subset (fun j => (show range (F₀ (e j)) ⊆ ⋃ i, range (F₀ i) from subset_iUnion (fun i => range (F₀ i)) (e j)))
  refine ⟨e₀,he₀,he₀R,P,n,F,hFc,hFd,hFt,hconn,hFS,?_⟩
  intro f hf
  have hcon (x y : Boundary D) (hd : dist x y≤r) :
      ∃ p : Path x y, ∀ t, dist (p t) x≤M*r := by
    by_cases heq : x=y
    · subst y
      exact ⟨Path.refl x,fun t => by simp; positivity⟩
    · obtain ⟨a,ha₀,ha₁,hs,_⟩ := harc r hr
        (hrs.trans ((min_le_right ..).trans (min_le_left ..))) x y heq (by linarith)
      refine ⟨⟨a.map,ha₀,ha₁⟩,fun t => ?_⟩
      have h := hs (mem_range_self t)
      change dist (a t) x<L*r at h
      exact h.le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr.le)
  have hj (x : Boundary D) (hx : x∈(T:Set (Boundary D)))
      (y : Boundary D) (hy : y∈(T:Set (Boundary D))) (hd : dist x y<4*r) :
      ∃ p : Path x y, range p⊆(⋃ j, range (F j))∪(T:Set (Boundary D)) ∧
        ∀ t, dist (p t) x≤3*M*r := by
    by_cases heq : x=y
    · subst y
      refine ⟨Path.refl x,?_,fun t => by simp; positivity⟩
      rintro z ⟨t,rfl⟩
      exact Or.inr hx
    · obtain ⟨b,hb₀,hb₁,hbs,hbd⟩ := hFj x hx y hy heq hd
      refine ⟨⟨b.map,hb₀,hb₁⟩,hbs.trans subset_union_left,fun t => ?_⟩
      have h := dist_le_diam_of_mem b.compact_range.isBounded (mem_range_self t) (mem_range_self 0)
      rw [hb₀] at h
      exact h.trans (hbd.trans (by nlinarith [le_max_left A L]))
  have hds (x : Boundary D) : ∃ U : Set (Boundary D), IsRegularDisk U ∧
      ball x ((3*M+2)*r)⊆U ∧ U⊆ball x (C*r) := by
    have hs₁ : C*r≤1 := by
      have hh := hrs.trans ((min_le_right ..).trans (min_le_right ..))
      have hh' := (le_div_iff₀ hMp).mp hh
      dsimp only [C]
      rw [div_mul_eq_mul_div]
      apply (div_le_one hc).mpr
      nlinarith [hh']
    obtain ⟨U,hU,hin,hout⟩ := hdisks x (C*r) (mul_pos hC hr) hs₁
    have heq : c*(C*r)=(3*M+2)*r := by dsimp [C]; field_simp
    exact ⟨U,hU,by simpa only [heq] using hin,subset_closure.trans hout⟩
  simpa only [mul_assoc] using CannonLoopApproximation.loop_approximation hr hM hC
    (T:Set (Boundary D)) ((⋃ j, range (F j))∪(T:Set (Boundary D)))
    hcover hcon hj hds f hf
end CannonRelease
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonEmbeddedArc CannonEmbeddedArc.Arc CannonRegularDisk
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_connected_polygonal_complement_graph (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ A L r₀ : ℝ, 1≤A ∧ 1≤L ∧ 0<r₀ ∧ ∃ K : ℕ,
      ∀ r : ℝ, 0<r → r≤r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      (∀ x : Boundary D, ∃ y∈T, dist x y≤r) →
      ∀ p : Boundary D, p∉T →
      ∃ e : Plane → Boundary D, IsOpenEmbedding e ∧ range e={p}ᶜ ∧
      ∃ P : Finset (Plane×Plane), ∃ n : ℕ, ∃ F : Fin n → Arc (Boundary D),
        Pairwise (fun e f => Compatible (F e) (F f)) ∧
        (∀ j, diam (range (F j))≤A*r) ∧
        (∀ x, intersectionCount F (ball x (2*A*r))≤K) ∧
        IsPathConnected ((⋃ j, range (F j))∪(T:Set (Boundary D))) ∧
        (((⋃ j, range (F j))∪(T:Set (Boundary D)))⊆e '' (⋃ q∈P, segment ℝ q.1 q.2)) ∧
        (∀ S : Set (Boundary D), IsPreconnected S →
          S⊆((⋃ j, range (F j))∪(T:Set (Boundary D)))ᶜ →
          ∀ x∈S, ∀ y∈S, dist x y<L*r) := by
  let _ := visualMetricSpace D hδ
  dsimp only
  obtain ⟨A,B,rG,hA,hB,hrG,K,hgraph⟩ := boundary_uniform_connected_polygonal_loop_graph D hδ φ
  obtain ⟨C,η,hC,hη,hexpand⟩ := boundary_uniform_expanding_homeomorphs D hδ
  obtain ⟨L,hL,hseparate⟩ := CannonWinding.loop_approximation_separates φ hC hB hη hexpand
  have hLp : 0<L := zero_lt_one.trans_le hL
  refine ⟨A,L,min rG (1/L),hA,hL,lt_min hrG (one_div_pos.mpr hLp),K,?_⟩
  intro r hr hrs T hsep hcover p hpT
  obtain ⟨e,he,heR,P,n,F,hFc,hFd,hFt,hconn,hFS,happrox⟩ := hgraph r hr (hrs.trans (min_le_left ..)) T hsep hcover p hpT
  refine ⟨e,he,heR,P,n,F,hFc,hFd,hFt,hconn,hFS,?_⟩
  apply hseparate r hr (hrs.trans (min_le_right ..))
  intro f hf
  obtain ⟨H,hH₀,hH₁,hHc,hHd⟩ := happrox f hf
  let g : C(I,Boundary D) := ⟨fun t => H (1,t),by fun_prop⟩
  refine ⟨g,hHc 1,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact hH₁ t
  · intro t
    change dist (H (1,t)) (f t)<B*r
    rw [←hH₀ t]
    exact hHd 1 0 t
end CannonRelease
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Boundary.BoundaryLocallyConnected ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
namespace CannonRelease
open Set Metric Topology unitInterval CannonGraph CannonEmbeddedArc CannonEmbeddedArc.Arc CannonRegularDisk
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable (D : CayleyData G) {δ : ℕ} (hδ : Thin D.graph δ)
theorem boundary_uniform_finite_face_graph (φ : Boundary D ≃ₜ SphereTwo) :
    let _ := visualMetricSpace D hδ
    ∃ A L r₀ : ℝ, 1≤A ∧ 1≤L ∧ 0<r₀ ∧ ∃ K : ℕ,
      ∀ r : ℝ, 0<r → r≤r₀ → ∀ T : Finset (Boundary D),
      (∀ x∈T, ∀ y∈T, x≠y → r≤dist x y) →
      (∀ x : Boundary D, ∃ y∈T, dist x y≤r) →
      ∀ p : Boundary D, p∉T →
      ∃ e : Plane → Boundary D, IsOpenEmbedding e ∧ range e={p}ᶜ ∧
      ∃ P : Finset (Plane×Plane), ∃ n : ℕ, ∃ F : Fin n → Arc (Boundary D),
        Pairwise (fun e f => Compatible (F e) (F f)) ∧
        (∀ j, diam (range (F j))≤A*r) ∧
        (∀ x, intersectionCount F (ball x (2*A*r))≤K) ∧
        IsPathConnected ((⋃ j, range (F j))∪(T:Set (Boundary D))) ∧
        (((⋃ j, range (F j))∪(T:Set (Boundary D)))⊆e '' (⋃ q∈P, segment ℝ q.1 q.2)) ∧
        Finite (ConnectedComponents ((((⋃ j, range (F j))∪(T:Set (Boundary D)))ᶜ) : Set (Boundary D))) ∧
        (∀ S : Set (Boundary D), IsPreconnected S →
          S⊆((⋃ j, range (F j))∪(T:Set (Boundary D)))ᶜ →
          ∀ x∈S, ∀ y∈S, dist x y<L*r) := by
  let _ := visualMetricSpace D hδ
  let _ : LocallyPathConnectedSpace SphereTwo := CannonPaths.sphere_locallyPathConnected
  let _ : LocallyConnectedSpace (Boundary D) := φ.locallyConnectedSpace
  let _ : PathConnectedSpace SphereTwo := CannonPaths.sphere_pathConnected
  let _ : PathConnectedSpace (Boundary D) := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  dsimp only
  obtain ⟨A,L,r₀,hA,hL,hr₀,K,hgraph⟩ := boundary_uniform_connected_polygonal_complement_graph D hδ φ
  refine ⟨A,L,r₀,hA,hL,hr₀,K,?_⟩
  intro r hr hrs T hsep hcover p hpT
  obtain ⟨e,he,heR,P,n,F,hFc,hFd,hFt,hconn,hFS,hsmall⟩ := hgraph r hr hrs T hsep hcover p hpT
  refine ⟨e,he,heR,P,n,F,hFc,hFd,hFt,hconn,hFS,?_,hsmall⟩
  have hclosed : IsClosed ((⋃ j, range (F j))∪(T:Set (Boundary D))) :=
    (isClosed_iUnion_of_finite (fun j => (F j).compact_range.isClosed)).union T.finite_toSet.isClosed
  exact CannonFiniteFaces.finite_components_chart_support e he p heR hclosed P hFS
end CannonRelease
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


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.Region ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonFaceIncidence
variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
public def region (V : Set X) (π : V → D) (d : D) : Set X :=
  {x | ∃ h : x∈V, π ⟨x,h⟩=d}
public def incident (V : Set X) (π : V → D) (x : X) : Set D :=
  {d | x∈closure (region V π d)}
omit [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D] in
lemma region_subset (V : Set X) (π : V → D) (d : D) : region V π d⊆V := by
  rintro x ⟨hx,_⟩
  exact hx
lemma region_isOpen {V : Set X} (hV : IsOpen V) {π : V → D} (hπ : Continuous π) (d : D) :
    IsOpen (region V π d) := by
  have he : region V π d=Subtype.val '' (π ⁻¹' {d}) := by
    ext x
    simp only [region,mem_ofPred_eq,mem_image,mem_preimage,mem_singleton_iff]
    constructor
    · rintro ⟨hx,he⟩
      exact ⟨⟨x,hx⟩,he,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
  rw [he]
  exact hV.isOpenMap_subtype_val _ (hπ.isOpen_preimage _ (isOpen_discrete _))
lemma label_on_connected {V S : Set X} {π : V → D} (hπ : Continuous π)
    (hS : IsConnected S) (hSV : S⊆V) : ∃ d : D, S⊆region V π d := by
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.isPreconnected
  obtain ⟨x,hx⟩ := hS.nonempty
  let f : S → D := fun y => π ⟨y.val,hSV y.property⟩
  have hf : Continuous f := hπ.comp (by fun_prop)
  refine ⟨f ⟨x,hx⟩,fun y hy => ⟨hSV hy,?_⟩⟩
  exact (IsLocallyConstant.iff_continuous f).mpr hf |>.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨x,hx⟩
theorem sector_incidence {V W B : Set X} (hW : IsOpen W) (hBW : B⊆W)
    {π : V → D} (hπ : Continuous π) {ι : Type*} [Finite ι]
    (S : ι → Set X) (hS : ∀ i, IsConnected (S i))
    (hcover : W∩V=⋃ i, S i) (hclose : ∀ i, B⊆closure (S i)) :
    ∃ labels : ι → D, (∀ i, S i⊆region V π (labels i)) ∧
      ∀ x∈B, incident V π x=range labels := by
  classical
  have hSV (i : ι) : S i⊆V := by
    intro x hx
    exact (hcover.symm ▸ mem_iUnion_of_mem i hx).2
  choose labels hlabels using fun i => label_on_connected hπ (hS i) (hSV i)
  refine ⟨labels,hlabels,?_⟩
  intro x hx
  ext d
  constructor
  · intro hd
    by_contra hn
    have hnone : W∩region V π d=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hyW,hyR⟩
      have hyWV : y∈W∩V := ⟨hyW,region_subset V π d hyR⟩
      rw [hcover] at hyWV
      obtain ⟨i,hi⟩ := mem_iUnion.mp hyWV
      obtain ⟨hy,he⟩ := hlabels i hi
      obtain ⟨hy',he'⟩ := hyR
      apply hn
      exact ⟨i,he.symm.trans he'⟩
    have hm : (W∩region V π d).Nonempty :=
      (mem_closure_iff_nhds.mp hd) W (hW.mem_nhds (hBW hx))
    rw [hnone] at hm
    exact not_nonempty_empty hm
  · rintro ⟨i,rfl⟩
    exact closure_mono (hlabels i) (hclose i hx)
omit [TopologicalSpace D] [DiscreteTopology D] in
theorem incident_constant_on_preconnected {V A : Set X} {π : V → D}
    (hA : IsPreconnected A)
    (hloc : ∀ x∈A, ∃ W : Set X, IsOpen W ∧ x∈W ∧
      ∀ y∈A∩W, incident V π y=incident V π x) :
    ∀ x∈A, ∀ y∈A, incident V π x=incident V π y := by
  let _ : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA
  let f : A → Set D := fun x => incident V π x.val
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro x
    obtain ⟨W,hW,hxW,heq⟩ := hloc x.val x.property
    filter_upwards [(continuous_subtype_val.isOpen_preimage W hW).mem_nhds hxW] with y hy
    exact heq y.val ⟨y.property,hy⟩
  intro x hx y hy
  exact hf.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
end CannonFaceIncidence
namespace CannonFaceIncidence
open Set Metric Topology
public def openBox (r : ℝ) : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
public def halfBox (r : ℝ) (b : Bool) : Set (ℝ × ℝ) :=
  Ioo (-r) r ×ˢ (if b then Ioo 0 r else Ioo (-r) 0)
lemma openBox_eq_ball (r : ℝ) : openBox r=ball (0,0) r := by
  rw [←ball_prod_same,Real.ball_eq_Ioo]
  simp [openBox]
lemma halfBox_connected {r : ℝ} (hr : 0<r) (b : Bool) : IsConnected (halfBox r b) := by
  cases b
  · exact (isConnected_Ioo (by linarith : -r<r)).prod (isConnected_Ioo (neg_neg_of_pos hr))
  · exact (isConnected_Ioo (by linarith : -r<r)).prod (isConnected_Ioo hr)
lemma halfBox_closure {r : ℝ} (hr : 0<r) {p : ℝ × ℝ}
    (hp : p∈openBox r) (hp₂ : p.2=0) (b : Bool) : p∈closure (halfBox r b) := by
  have hrr : -r<r := by linarith
  cases b <;> simp only [halfBox,Bool.false_eq_true,↓reduceIte,closure_prod_eq]
  · rw [closure_Ioo hrr.ne,closure_Ioo (neg_neg_of_pos hr).ne]
    exact ⟨⟨hp.1.1.le,hp.1.2.le⟩,by rw [hp₂]; exact ⟨(neg_neg_of_pos hr).le,le_rfl⟩⟩
  · rw [closure_Ioo hrr.ne,closure_Ioo hr.ne]
    exact ⟨⟨hp.1.1.le,hp.1.2.le⟩,by rw [hp₂]; exact ⟨le_rfl,hr.le⟩⟩
variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
theorem flat_chart_incidence {V W : Set X} {π : V → D} (hπ : Continuous π)
    (H : (ℝ × ℝ) ≃ₜ X) (hW : IsOpen W) (h₀ : H (0,0)∈W)
    (hflat : ∀ z∈W, z∈V ↔ (H.symm z).2≠0) :
    ∃ U : Set X, IsOpen U ∧ H (0,0)∈U ∧ U⊆W ∧
      ∃ labels : Bool → D, ∀ x∈U∩Vᶜ, incident V π x=range labels := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    ((hW.preimage H.continuous).mem_nhds h₀)
  let C := openBox r
  let U := H '' C
  have hCU : C⊆H ⁻¹' W := by rw [show C=openBox r from rfl,openBox_eq_ball]; exact hball
  have hUW : U⊆W := by rintro _ ⟨p,hp,rfl⟩; exact hCU hp
  have hU : IsOpen U := H.isOpenMap C (by rw [show C=openBox r from rfl,openBox_eq_ball]; exact isOpen_ball)
  have h₀U : H (0,0)∈U := ⟨(0,0),by rw [show C=openBox r from rfl,openBox_eq_ball]; exact mem_ball_self hr,rfl⟩
  let S : Bool → Set X := fun b => H '' halfBox r b
  have hSc (b : Bool) : IsConnected (S b) :=
    (halfBox_connected hr b).image H H.continuous.continuousOn
  have hcover : U∩V=⋃ b, S b := by
    ext x
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hpV⟩
      have hp₂ : p.2≠0 := by simpa using (hflat (H p) (hCU hp)).mp hpV
      rcases lt_or_gt_of_ne hp₂ with hl|hr'
      · exact mem_iUnion.mpr ⟨false,⟨p,⟨hp.1,hp.2.1,hl⟩,rfl⟩⟩
      · exact mem_iUnion.mpr ⟨true,⟨p,⟨hp.1,hr',hp.2.2⟩,rfl⟩⟩
    · intro hx
      obtain ⟨b,p,hp,rfl⟩ := mem_iUnion.mp hx
      have hpC : p∈C := by
        cases b
        · exact ⟨hp.1,hp.2.1,hp.2.2.trans hr⟩
        · exact ⟨hp.1,(neg_neg_of_pos hr).trans hp.2.1,hp.2.2⟩
      refine ⟨⟨p,hpC,rfl⟩,(hflat (H p) (hCU hpC)).mpr ?_⟩
      simp only [H.symm_apply_apply]
      cases b
      · exact hp.2.2.ne
      · exact hp.2.1.ne'
  have hclose (b : Bool) : U∩Vᶜ⊆closure (S b) := by
    rintro x ⟨⟨p,hp,hpx⟩,hxV⟩
    subst x
    have hp₂ : p.2=0 := by
      by_contra h
      apply hxV
      apply (hflat (H p) (hCU hp)).mpr
      simpa using h
    rw [show S b=H '' halfBox r b from rfl,←H.image_closure]
    exact ⟨p,halfBox_closure hr hp hp₂ b,rfl⟩
  obtain ⟨labels,_,hlabels⟩ := sector_incidence hU inter_subset_left hπ S hSc hcover hclose
  exact ⟨U,hU,h₀U,hUW,labels,hlabels⟩
end CannonFaceIncidence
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


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.ChartLabel ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonFaceIncidence
open Set Topology
variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
variable {Y : Type*} [TopologicalSpace Y]
public def chartLabel (e : Y → X) {V : Set X} (π : V → D) : (e ⁻¹' V) → D :=
  fun x => π ⟨e x.val,x.property⟩
omit [DiscreteTopology D] in
lemma chartLabel_continuous (e : Y → X) (he : Continuous e) {V : Set X}
    {π : V → D} (hπ : Continuous π) : Continuous (chartLabel e π) :=
  hπ.comp ((he.comp continuous_subtype_val).subtype_mk _)
omit [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace Y] in
lemma region_chartLabel (e : Y → X) {V : Set X} (π : V → D) (d : D) :
    region _ (chartLabel e π) d=e ⁻¹' region V π d := by
  ext x
  rfl
omit [TopologicalSpace D] [DiscreteTopology D] in
lemma incident_chartLabel (e : Y → X) (he : IsOpenMap e) (hc : Continuous e)
    {V : Set X} (π : V → D) (x : Y) :
    incident _ (chartLabel e π) x=incident V π (e x) := by
  ext d
  change x∈closure (region _ (chartLabel e π) d) ↔ e x∈closure (region V π d)
  rw [region_chartLabel]
  rw [← he.preimage_closure_eq_closure_preimage hc (region V π d)]
  rfl
omit [TopologicalSpace Y] in
lemma chartLabel_surjective (e : Y → X) (he : DenseRange e) {V : Set X}
    (hV : IsOpen V) {π : V → D} (hπ : Continuous π) (hsur : Function.Surjective π) :
    Function.Surjective (chartLabel e π) := by
  intro d
  obtain ⟨x,hx⟩ := hsur d
  obtain ⟨y,hy,hyd⟩ := he.exists_mem_open (region_isOpen hV hπ d) ⟨x.val,x.property,hx⟩
  exact ⟨⟨y,hy⟩,hyd⟩
end CannonFaceIncidence
namespace CannonFaceIncidence
open Set Topology
variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace D] [DiscreteTopology D]
public def labelPull (e : Y → X) {V : Set X} {W : Set Y} (hW : W=e ⁻¹' V)
    (π : V → D) : W → D := chartLabel e π ∘ (Homeomorph.setCongr hW)
omit [DiscreteTopology D] in
lemma labelPull_continuous (e : Y → X) (he : Continuous e)
    {V : Set X} {W : Set Y} (hW : W=e ⁻¹' V) {π : V → D} (hπ : Continuous π) :
    Continuous (labelPull e hW π) :=
  (chartLabel_continuous e he hπ).comp (Homeomorph.setCongr hW).continuous
omit [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D] in
lemma region_labelPull (e : Y → X) {V : Set X} {W : Set Y} (hW : W=e ⁻¹' V)
    (π : V → D) (d : D) : region W (labelPull e hW π) d=e ⁻¹' region V π d := by
  subst W
  exact region_chartLabel e π d
omit [TopologicalSpace D] [DiscreteTopology D] in
lemma incident_labelPull (e : Y → X) (he : IsOpenMap e) (hc : Continuous e)
    {V : Set X} {W : Set Y} (hW : W=e ⁻¹' V) (π : V → D) (x : Y) :
    incident W (labelPull e hW π) x=incident V π (e x) := by
  ext d
  change x∈closure (region W (labelPull e hW π) d) ↔ e x∈closure (region V π d)
  rw [region_labelPull, ← he.preimage_closure_eq_closure_preimage hc (region V π d)]
  rfl
lemma labelPull_surjective (e : Y → X) (he : DenseRange e)
    {V : Set X} {W : Set Y} (hW : W=e ⁻¹' V) (hV : IsOpen V)
    {π : V → D} (hπ : Continuous π) (hsur : Function.Surjective π) :
    Function.Surjective (labelPull e hW π) :=
  (chartLabel_surjective e he hV hπ hsur).comp (Homeomorph.setCongr hW).surjective
end CannonFaceIncidence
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


-- === MOD: OAI.Geometry.Cannon.Energy.PuncturedBallConnected ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonPlanarNeighborhood
theorem punctured_ball_connected (x : ℂ) {r : ℝ} (hr : 0<r) :
    IsConnected (ball x r\{x}) := by
  let e := OpenPartialHomeomorph.univBall x r
  have hc : IsConnected ({(0:ℂ)}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
  have he : e '' ({(0:ℂ)}ᶜ : Set ℂ)=ball x r\{x} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzS : z∈e.source := by simp [e]
      refine ⟨?_,?_⟩
      · simpa [e,OpenPartialHomeomorph.univBall_target x hr] using e.map_source hzS
      · intro hy
        have hz0 : z=0 := by
          calc
            z=e.symm (e z) := (e.left_inv hzS).symm
            _=0 := by simpa [e] using congrArg e.symm (mem_singleton_iff.mp hy)
        exact hz (mem_singleton_iff.mpr hz0)
    · rintro ⟨hy,hyx⟩
      have hyT : y∈e.target := by simpa [e,OpenPartialHomeomorph.univBall_target x hr] using hy
      refine ⟨e.symm y,?_,e.right_inv hyT⟩
      intro hz
      have hz0 : e.symm y=0 := mem_singleton_iff.mp hz
      apply hyx
      apply mem_singleton_iff.mpr
      calc
        y=e (e.symm y) := (e.right_inv hyT).symm
        _=x := by rw [hz0]; simp [e]
  rw [←he]
  exact hc.image e (OpenPartialHomeomorph.continuous_univBall x r).continuousOn
theorem isolated_frontier_forces_punctured_ball {R : Set ℂ} (hR : IsOpen R)
    {x : ℂ} {r : ℝ} (hr : 0<r) (hx : x∈closure R) (hxR : x∉R)
    (hbound : closure R∩(ball x r\{x})⊆R) : ball x r\{x}⊆R := by
  let U := ball x r\{x}
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    (punctured_ball_connected x hr).isPreconnected
  let S : Set U := Subtype.val ⁻¹' R
  have hS : IsClopen S := by
    constructor
    · have he : S=Subtype.val ⁻¹' closure R := by
        ext z
        exact ⟨fun hz => subset_closure hz,fun hz => hbound ⟨hz,z.property⟩⟩
      rw [he]
      exact isClosed_closure.preimage continuous_subtype_val
    · exact hR.preimage continuous_subtype_val
  obtain ⟨y,hyB,hyR⟩ := (mem_closure_iff_nhds.mp hx) _ (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hyx : y≠x := fun h => hxR (h ▸ hyR)
  have hn : S.Nonempty := ⟨⟨y,hyB,hyx⟩,hyR⟩
  have he := hS.eq_univ hn
  intro z hz
  exact (show (⟨z,hz⟩ : U)∈S from he.symm ▸ mem_univ _)
end CannonPlanarNeighborhood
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


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.ClosureRegionInside ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonFaceIncidence
variable {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]
lemma closure_region_inside {V : Set X} (hV : IsOpen V) {π : V → D}
    (hπ : Continuous π) {d : D} {x : X} (hx : x∈closure (region V π d))
    (hxV : x∈V) : x∈region V π d := by
  let d₀ := π ⟨x,hxV⟩
  have hR := region_isOpen hV hπ d₀
  have hxR : x∈region V π d₀ := ⟨hxV,rfl⟩
  obtain ⟨y,⟨hyV,hyd₀⟩,⟨hyV',hyd⟩⟩ :=
    (mem_closure_iff_nhds.mp hx) _ (hR.mem_nhds hxR)
  exact ⟨hxV,hyd₀.symm.trans hyd⟩
theorem region_boundary_hits {K T : Set X} (hK : IsClosed K) (hT : IsClosed T)
    (hTK : T⊆K) (hconn : IsPreconnected Tᶜ) (hne : (K\T).Nonempty)
    {π : (Kᶜ : Set X) → D} (hπ : Continuous π) (d : D)
    (hd : (region Kᶜ π d).Nonempty) :
    ∃ x∈K, x∉T ∧ d∈incident Kᶜ π x := by
  by_contra hn
  have hbound : closure (region Kᶜ π d)⊆region Kᶜ π d∪T := by
    intro x hx
    by_cases hxK : x∈K
    · right
      by_contra hxT
      exact hn ⟨x,hxK,hxT,hx⟩
    · exact Or.inl (closure_region_inside hK.isOpen_compl hπ hx hxK)
  have hclosed : IsClosed (region Kᶜ π d∪T) := by
    apply isClosed_of_closure_subset
    rw [closure_union,hT.closure_eq]
    exact union_subset hbound subset_union_right
  let _ : PreconnectedSpace (Tᶜ : Set X) := isPreconnected_iff_preconnectedSpace.mp hconn
  let C : Set (Tᶜ : Set X) := Subtype.val ⁻¹' region Kᶜ π d
  have hC : IsClopen C := by
    constructor
    · have he : C=Subtype.val ⁻¹' (region Kᶜ π d∪T) := by
        ext x
        simp only [C,mem_preimage,mem_union]
        exact or_iff_left x.property |>.symm
      rw [he]
      exact hclosed.preimage continuous_subtype_val
    · exact (region_isOpen hK.isOpen_compl hπ d).preimage continuous_subtype_val
  obtain ⟨x,hx⟩ := hd
  have hxT : x∉T := fun hxT => (region_subset Kᶜ π d hx) (hTK hxT)
  have hCe : C=univ := hC.eq_univ ⟨⟨x,hxT⟩,hx⟩
  obtain ⟨y,hyK,hyT⟩ := hne
  have hyC : (⟨y,hyT⟩ : (Tᶜ : Set X))∈C := hCe.symm ▸ mem_univ _
  exact (region_subset Kᶜ π d hyC) hyK
end CannonFaceIncidence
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


-- === MOD: OAI.Geometry.Cannon.PlanarGraphs.GraphShear ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
namespace CannonPlanarCorner
public def graphShear (f : C(ℝ,ℝ)) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1,p.2+f p.1)
  invFun p := (p.1,p.2-f p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
@[simp] lemma graphShear_apply (f : C(ℝ,ℝ)) (x y : ℝ) :
    graphShear f (x,y)=(x,y+f x) := rfl
public def bendHeight (m n : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => m*x+(n-m)*max x 0,by fun_prop⟩
lemma bendHeight_nonpos (m n : ℝ) {x : ℝ} (hx : x≤0) :
    bendHeight m n x=m*x := by simp [bendHeight,max_eq_right hx]
lemma bendHeight_nonneg (m n : ℝ) {x : ℝ} (hx : 0≤x) :
    bendHeight m n x=n*x := by simp [bendHeight,max_eq_left hx]; ring
lemma complex_real_inner (u v : ℂ) : inner ℝ u v=(star u*v).re := by
  simp [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  ring
theorem separating_multiplier {u v : ℂ} (h : ¬SameRay ℝ u v) :
    ∃ c : ℂ, c≠0 ∧ (c*u).re<0 ∧ 0<(c*v).re := by
  have hu : u≠0 := fun he => h (he ▸ SameRay.zero_left v)
  have hv : v≠0 := fun he => h (he ▸ SameRay.zero_right u)
  have hnu : 0<‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0<‖v‖ := norm_pos_iff.mpr hv
  have hlt : inner ℝ u v<‖u‖*‖v‖ := by
    apply inner_lt_norm_mul_iff_real.mpr
    intro he
    exact h (sameRay_iff_norm_smul_eq.mpr he.symm)
  let w := ‖v‖⁻¹ • v-‖u‖⁻¹ • u
  have hwu : inner ℝ w u<0 := by
    simp only [w,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    rw [real_inner_comm u v]
    have hh := (div_lt_iff₀ hnv).mpr hlt
    rw [div_eq_mul_inv,mul_comm] at hh
    have he : ‖u‖⁻¹*‖u‖^2=‖u‖ := by field_simp
    rw [he]
    exact sub_neg.mpr hh
  have hwv : 0 < inner ℝ w v := by
    simp only [w,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have hh : ‖u‖⁻¹*inner ℝ u v<‖v‖ := by
      rw [mul_comm,←div_eq_mul_inv]
      exact (div_lt_iff₀ hnu).mpr (by simpa only [mul_comm] using hlt)
    have he : ‖v‖⁻¹*‖v‖^2=‖v‖ := by field_simp
    rw [he]
    exact sub_pos.mpr hh
  refine ⟨star w,?_,?_,?_⟩
  · intro hz
    have hw : w=0 := star_eq_zero.mp hz
    simp [hw] at hwu
  · simpa only [complex_real_inner] using hwu
  · simpa only [complex_real_inner] using hwv
public def ray (u : ℂ) : Set ℂ := {z | ∃ t : ℝ, 0≤t ∧ z=t•u}
public def horizontal : Set (ℝ × ℝ) := {p | p.2=0}
theorem flattened_bend {u v : ℂ} (hu : u.re<0) (hv : 0<v.re) :
    let H := (graphShear (bendHeight (u.im/u.re) (v.im/v.re))).trans
      Complex.equivRealProdCLM.toHomeomorph.symm
    H '' horizontal=ray u∪ray v := by
  dsimp only
  let f := bendHeight (u.im/u.re) (v.im/v.re)
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,hy,rfl⟩
    change y=0 at hy
    subst y
    by_cases hx : x≤0
    · left
      refine ⟨x/u.re,div_nonneg_of_nonpos hx hu.le,?_⟩
      apply Complex.ext
      · simp [graphShear,hu.ne]
      · simp [graphShear,bendHeight_nonpos _ _ hx]
        ring
    · right
      have hx' : 0≤x := le_of_not_ge hx
      refine ⟨x/v.re,div_nonneg hx' hv.le,?_⟩
      apply Complex.ext
      · simp [graphShear,hv.ne']
      · simp [graphShear,bendHeight_nonneg _ _ hx']
        ring
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · refine ⟨(t*u.re,0),rfl,?_⟩
      have hx : t*u.re≤0 := mul_nonpos_of_nonneg_of_nonpos ht hu.le
      apply Complex.ext
      · simp [graphShear]
      · simp [graphShear,bendHeight_nonpos _ _ hx]
        field_simp [hu.ne]
    · refine ⟨(t*v.re,0),rfl,?_⟩
      have hx : 0≤t*v.re := mul_nonneg ht hv.le
      apply Complex.ext
      · simp [graphShear]
      · simp [graphShear,bendHeight_nonneg _ _ hx]
        field_simp [hv.ne']
theorem straighten_corner {u v : ℂ} (h : ¬SameRay ℝ u v) :
    ∃ H : (ℝ × ℝ) ≃ₜ ℂ, H (0,0)=0 ∧ H '' horizontal=ray u∪ray v := by
  obtain ⟨c,hc,hu,hv⟩ := separating_multiplier h
  let L : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ c hc
  let H₀ := (graphShear (bendHeight ((c*u).im/(c*u).re) ((c*v).im/(c*v).re))).trans
    Complex.equivRealProdCLM.toHomeomorph.symm
  have hH₀ : H₀ '' horizontal=ray (c*u)∪ray (c*v) := flattened_bend hu hv
  have hL (w : ℂ) : L '' ray w=ray (c*w) := by
    ext z
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨t,ht,by simp [L,mul_left_comm]⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t•w,⟨t,ht,rfl⟩,by simp [L,mul_left_comm]⟩
  refine ⟨H₀.trans L.symm,?_,?_⟩
  · have hzero : H₀ (0,0)=0 := by
      apply Complex.ext <;> simp [H₀,graphShear,bendHeight]
    simp only [Homeomorph.trans_apply,hzero]
    apply L.injective
    simp [L]
  · change (L.symm ∘ H₀) '' horizontal=ray u∪ray v
    rw [Set.image_comp]
    rw [hH₀,←hL u,←hL v,←image_union,Set.image_image]
    simp
end CannonPlanarCorner
namespace CannonPlanarCorner
lemma local_ray_segment {x u z : ℂ} {r : ℝ} (hru : r≤‖u‖) (hz : z∈ball x r) :
    (∃ s : ℝ, 0 ≤ s ∧ z = x+s•u) ↔ z∈segment ℝ x (x+u) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨s,hs,rfl⟩
    have hd : s*‖u‖<r := by
      simpa [dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] using hz
    have hu : 0<‖u‖ := by
      have : 0<r := (norm_nonneg (s•u)).trans_lt (by simpa [dist_eq_norm] using hz)
      exact this.trans_le hru
    have hs₁ : s≤1 := by nlinarith
    exact ⟨s,⟨hs,hs₁⟩,by simp⟩
  · rintro ⟨s,hs,he⟩
    exact ⟨s,hs.1,by simpa using he.symm⟩
end CannonPlanarCorner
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


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.TameGraphFlatChart ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
namespace CannonEmbeddedArc.Arc
open Set unitInterval CannonPlanarCorner
theorem tame_graph_flat_chart {ι : Type*} [Finite ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i) ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    (i : ι) {t : I} (ht₀ : 0<t) (ht₁ : t<1) :
    ∃ (H : (ℝ × ℝ) ≃ₜ ℂ) (W : Set ℂ), IsOpen W ∧ F i t∈W ∧
      H (0,0)=F i t ∧ ∀ z∈W,
        (z∈⋃ j, range (F j) ↔ z∈H '' horizontal) := by
  obtain ⟨p,q,hpt,htq,hleft,hright,hcorner⟩ := tame_interior_corner Q (F i) (hQ i) ht₀ ht₁
  obtain ⟨W,hW,htW,hiso⟩ := isolate_edge_interior F hF i hpt htq
  let x := F i t
  let u := F i p-x
  let v := F i q-x
  have hu : u≠0 := sub_ne_zero.mpr ((F i).injective.ne hpt.ne)
  have hv : v≠0 := sub_ne_zero.mpr ((F i).injective.ne htq.ne.symm)
  let r := min ‖u‖ ‖v‖
  have hr : 0<r := lt_min (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  obtain ⟨H₀,hH₀,hHr⟩ := straighten_corner hcorner
  let H := H₀.trans (Homeomorph.addLeft x)
  refine ⟨H,W∩ball x r,hW.inter isOpen_ball,⟨htW,mem_ball_self hr⟩,?_,?_⟩
  · simp [H,hH₀,x]
  · intro z hz
    rw [hiso z hz.1]
    have he : Icc p q=Icc p t∪Icc t q := by
      ext s
      constructor
      · intro hs
        rcases le_total s t with hst|hts
        · exact Or.inl ⟨hs.1,hst⟩
        · exact Or.inr ⟨hts,hs.2⟩
      · rintro (hs|hs)
        · exact ⟨hs.1,hs.2.trans htq.le⟩
        · exact ⟨hpt.le.trans hs.1,hs.2⟩
    rw [he,image_union,hleft,hright]
    have hHimage : H '' horizontal=(fun w : ℂ => x+w) '' (ray u∪ray v) := by
      change ((fun w : ℂ => x+w) ∘ H₀) '' horizontal=_
      rw [image_comp,hHr]
    rw [hHimage,image_union,mem_union,mem_union]
    have hxU : x+u=F i p := by dsimp [u,x]; abel
    have hxV : x+v=F i q := by dsimp [v,x]; abel
    have hmem (w : ℂ) : z∈(fun b : ℂ => x+b) '' ray w ↔
        ∃ s : ℝ, 0 ≤ s ∧ z = x+s•w := by
      constructor
      · rintro ⟨b,⟨s,hs,hb⟩,hbe⟩
        exact ⟨s,hs,by rw [hb] at hbe; exact hbe.symm⟩
      · rintro ⟨s,hs,rfl⟩
        exact ⟨s•w,⟨s,hs,rfl⟩,rfl⟩
    rw [hmem u,hmem v,local_ray_segment (min_le_left _ _) hz.2,
      local_ray_segment (min_le_right _ _) hz.2,hxU,hxV]
    rw [segment_symm (𝕜:=ℝ) (x:=F i p) (y:=x)]
end CannonEmbeddedArc.Arc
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


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.TameEdgeIncidenceLocal ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonEmbeddedArc.Arc
open Set unitInterval CannonPlanarCorner CannonFaceIncidence
variable {ι D : Type*} [Finite ι] [TopologicalSpace D] [DiscreteTopology D]
lemma tame_edge_incidence_local (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i) ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    {π : ((⋃ j, range (F j))ᶜ : Set ℂ) → D} (hπ : Continuous π)
    (i : ι) {t : I} (ht₀ : 0<t) (ht₁ : t<1) :
    ∃ U : Set ℂ, IsOpen U ∧ F i t∈U ∧
      ∃ labels : Bool → D, ∀ x∈U∩(⋃ j, range (F j)),
        incident _ π x=range labels := by
  obtain ⟨H,W,hW,htW,h₀,hflat⟩ := tame_graph_flat_chart F hF Q hQ i ht₀ ht₁
  have he (z : ℂ) : z∈H '' horizontal ↔ (H.symm z).2=0 := by
    rw [H.image_eq_preimage_symm]
    rfl
  obtain ⟨U,hU,h₀U,_,labels,hlabels⟩ := flat_chart_incidence hπ H hW (h₀.symm ▸ htW)
    (fun z hz => by exact not_congr ((hflat z hz).trans (he z)))
  exact ⟨U,hU,h₀ ▸ h₀U,labels,by simpa only [compl_compl] using hlabels⟩
theorem tame_edge_incident_labels (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i) ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    {π : ((⋃ j, range (F j))ᶜ : Set ℂ) → D} (hπ : Continuous π) (i : ι) :
    ∃ labels : Bool → D, ∀ t : I, 0<t → t<1 →
      incident _ π (F i t)=range labels := by
  let A := F i '' Ioo (0:I) 1
  have hA : IsPreconnected A :=
    (isPreconnected_Ioo).image (F i) (F i).continuous.continuousOn
  have hloc : ∀ x∈A, ∃ U : Set ℂ, IsOpen U ∧ x∈U ∧
      ∀ y∈A∩U, incident _ π y=incident _ π x := by
    rintro x ⟨t,ht,rfl⟩
    obtain ⟨U,hU,htU,labels,hlabels⟩ := tame_edge_incidence_local F hF Q hQ hπ i ht.1 ht.2
    refine ⟨U,hU,htU,?_⟩
    rintro y ⟨⟨s,hs,hsy⟩,hyU⟩
    have hsyG : y∈⋃ j, range (F j) := mem_iUnion.mpr ⟨i,⟨s,hsy⟩⟩
    exact (hlabels y ⟨hyU,hsyG⟩).trans
      (hlabels (F i t) ⟨htU,mem_iUnion.mpr ⟨i,mem_range_self t⟩⟩).symm
  let t₀ : I := ⟨1/2,by constructor <;> norm_num⟩
  have ht₀ : 0<t₀ ∧ t₀<1 := by
    change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1
    norm_num
  obtain ⟨U,hU,htU,labels,hlabels⟩ := tame_edge_incidence_local F hF Q hQ hπ i ht₀.1 ht₀.2
  refine ⟨labels,fun t ht₁ ht₂ => ?_⟩
  exact (incident_constant_on_preconnected hA hloc (F i t) ⟨t,⟨ht₁,ht₂⟩,rfl⟩
    (F i t₀) ⟨t₀,ht₀,rfl⟩).trans
    (hlabels (F i t₀) ⟨htU,mem_iUnion.mpr ⟨i,mem_range_self t₀⟩⟩)
end CannonEmbeddedArc.Arc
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


-- === MOD: OAI.Geometry.Cannon.PlaneTopology.FiniteVertexSet ===
section
section
section
section
noncomputable section
open Set unitInterval Topology
noncomputable section
noncomputable section
noncomputable section
open Set Topology unitInterval
noncomputable section
open Set Metric Topology unitInterval
noncomputable section
open Set Metric Topology
noncomputable section
noncomputable section
open Set unitInterval
noncomputable section
noncomputable section
open Set Metric Topology
noncomputable section
open Set Metric Topology
namespace CannonEmbeddedArc.Arc
open Set unitInterval CannonFaceIncidence
variable {ι D : Type*} [Finite ι] [TopologicalSpace D] [DiscreteTopology D]
lemma finite_vertex_set (F : ι → Arc ℂ) : {x | Vertex F x}.Finite := by
  have he : {x | Vertex F x}=range (fun i => F i 0)∪range (fun i => F i 1) := by
    ext x
    simp only [mem_ofPred_eq,Vertex,mem_union,mem_range]
    aesop
  rw [he]
  exact (finite_range _).union (finite_range _)
omit [Finite ι] in
lemma interior_not_vertex (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j))) (i : ι)
    {t : I} (ht₀ : 0<t) (ht₁ : t<1) : ¬Vertex F (F i t) := by
  rintro ⟨j,hj⟩
  by_cases hij : i=j
  · subst j
    rcases hj with h|h
    · exact ht₀.ne' ((F i).injective h).symm
    · exact ht₁.ne ((F i).injective h).symm
  · rcases hj with h|h
    · rcases ((hF hij).1 t 0 h.symm).1 with h|h
      · exact ht₀.ne' h
      · exact ht₁.ne h
    · rcases ((hF hij).1 t 1 h.symm).1 with h|h
      · exact ht₀.ne' h
      · exact ht₁.ne h
theorem tame_face_hits_edge [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    {π : ((⋃ j, range (F j))ᶜ : Set ℂ) → D} (hπ : Continuous π)
    (d : D) (hd : (region _ π d).Nonempty) :
    ∃ (i : ι) (t : I), 0<t ∧ t<1 ∧ d∈incident _ π (F i t) := by
  let K : Set ℂ := ⋃ j, range (F j)
  let T : Set ℂ := {x | Vertex F x}
  have hTK : T⊆K := by
    rintro x ⟨i,hi⟩
    apply mem_iUnion.mpr
    rcases hi with h|h
    · exact ⟨i,⟨0,h⟩⟩
    · exact ⟨i,⟨1,h⟩⟩
  have hconn : IsPreconnected Tᶜ := by
    apply (Set.Countable.isPathConnected_compl_of_one_lt_rank (E:=ℂ) ?_
      (finite_vertex_set F).countable).isConnected.isPreconnected
    rw [Complex.rank_real_complex]
    norm_num
  have hne : (K\T).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    let t : I := ⟨1/2,by constructor <;> norm_num⟩
    refine ⟨F i t,mem_iUnion.mpr ⟨i,mem_range_self t⟩,interior_not_vertex F hF i ?_ ?_⟩
    · change (0:ℝ)<1/2
      norm_num
    · change (1/2:ℝ)<1
      norm_num
  obtain ⟨x,hxK,hxT,hxd⟩ := region_boundary_hits
    (show IsClosed K from isClosed_iUnion_of_finite (fun i => (F i).compact_range.isClosed))
    (finite_vertex_set F).isClosed hTK hconn hne hπ d hd
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hxK
  have ht₀ : t≠0 := by
    intro h
    apply hxT
    exact ⟨i,Or.inl (congrArg (F i) h.symm)⟩
  have ht₁ : t≠1 := by
    intro h
    apply hxT
    exact ⟨i,Or.inr (congrArg (F i) h.symm)⟩
  exact ⟨i,t,lt_of_le_of_ne (show (0:I)≤t from t.property.1) ht₀.symm,
    lt_of_le_of_ne (show t≤(1:I) from t.property.2) ht₁,hxd⟩
theorem tame_face_labels_surjection [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i) ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    {π : ((⋃ j, range (F j))ᶜ : Set ℂ) → D} (hπ : Continuous π)
    (hsur : Function.Surjective π) :
    ∃ f : ι × Bool → D, Function.Surjective f := by
  choose labels hlabels using tame_edge_incident_labels F hF Q hQ hπ
  refine ⟨fun p => labels p.1 p.2,?_⟩
  intro d
  obtain ⟨z,hz⟩ := hsur d
  obtain ⟨i,t,ht₀,ht₁,hd⟩ := tame_face_hits_edge F hF hπ d ⟨z.val,z.property,hz⟩
  rw [hlabels i t ht₀ ht₁] at hd
  obtain ⟨b,hb⟩ := hd
  exact ⟨(i,b),hb⟩
theorem tame_face_labels_card [Nonempty ι] (F : ι → Arc ℂ)
    (hF : Pairwise (fun i j => Compatible (F i) (F j)))
    (Q : Finset (ℂ × ℂ)) (hQ : ∀ i, range (F i) ⊆ ⋃ q ∈ Q, segment ℝ q.1 q.2)
    {π : ((⋃ j, range (F j))ᶜ : Set ℂ) → D} (hπ : Continuous π)
    (hsur : Function.Surjective π) : Nat.card D≤2*Nat.card ι := by
  obtain ⟨f,hf⟩ := tame_face_labels_surjection F hF Q hQ hπ hsur
  have h := Nat.card_le_card_of_surjective f hf
  simpa [Nat.card_prod,Nat.card_eq_fintype_card,mul_comm] using h
end CannonEmbeddedArc.Arc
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


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m23 : Prop := Measurable OAI.CannonBeltrami.cauchySymbol
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m23
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → OAI.CD_SM.m23 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
