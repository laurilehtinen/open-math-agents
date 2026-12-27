import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Reflection.AnalyticReflectionData ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer CannonBeltrami
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public structure AnalyticReflectionData {I : Type*} [Finite I] (C : FiniteJordanConfiguration I) where
  comparison : ℂ ≃ₜ ℂ
  center : I → ℂ
  radius : I → ℝ
  radius_pos : ∀i,0<radius i
  comparison_smooth : ContDiff ℝ ∞ (comparison : ℂ → ℂ)
  comparison_inverse_smooth : ContDiff ℝ ∞ (comparison.symm : ℂ → ℂ)
  cap_image : ∀i,comparison '' closure (jordanInterior (C.hole i))=closedBall (center i) (radius i)
  baseCoefficient : ℂ → ℂ
  bound : ℝ
  bound_nonneg : 0≤bound
  bound_lt_one : bound<1
  base_bound : ∀z,‖baseCoefficient z‖≤bound
  base_equation : ∀z,partialBar comparison.symm z=baseCoefficient z*partialZ comparison.symm z
  extension : Sphere → ℂ
  extension_measurable : Measurable extension
  extension_bound : ∀p,‖extension p‖≤bound
  extension_base : EqOn extension (sphereCoefficient 0 baseCoefficient) (comparison.onePointCongr '' C.region)
  extension_invariant : ∀i p,extension p=roundReflectionCoefficient (center i) p
    (extension (roundDiskReflection (center i) (radius i) (radius_pos i) p))
  density : PlaneL2
  supportRadius : ℝ
  extension_zero : ∀z : ℂ,supportRadius≤‖z‖ → extension (z : Sphere)=0
  approximation : PrincipalSmoothApproximation density bound supportRadius
  limitData : PrincipalMapLimit approximation
  density_equation : ∀ᵐz ∂volume,density z=extension (z : Sphere)*(1+beurling density z)
  coefficient_tendsto : ∀ᵐz ∂volume,Tendsto (fun n => approximation.coefficient n z)
    atTop (𝓝 (extension (z : Sphere)))
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
public def principal (D : AnalyticReflectionData C) : ℂ ≃ₜ ℂ := D.limitData.map
lemma principal_decay (D : AnalyticReflectionData C) :
    Tendsto (fun z => D.principal z-z) (Bornology.cobounded ℂ) (𝓝 0) := D.limitData.principal
lemma principal_weak (D : AnalyticReflectionData C) (v : ℂ) (φ : SchwartzMap ℂ ℂ)
    (hs : HasCompactSupport (φ : ℂ → ℂ)) :
    (∫z,D.principal z*fderiv ℝ (φ : ℂ → ℂ) z v)=
      -(∫z,(v+principalDirectionalCorrection D.density v z)*φ z) := D.limitData.weak v φ hs
end AnalyticReflectionData
lemma exists_analytic_reflection_data {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (ha : ∀i,IsAnalyticJordanCap (C.hole i)) :
    Nonempty (AnalyticReflectionData C) := by
  obtain ⟨P,c,r,μ,k,S,hPs,hPis,hr,hcap,hμs,hk,hk1,hS,hb,hz,he⟩ :=
    exists_finite_analytic_rounding_coefficient C ha
  have hd := rounding_round_disks_disjoint C P c r hcap
  obtain ⟨E,T,g,S,L,hEm,hEz,hEb,hEf,hEinv,hg,hc⟩ := exists_round_invariant_principal_approximation_with_coefficient
    c r hr hd μ hμs.continuous.measurable hk hk1 hb hz
  refine ⟨{
    comparison := P
    center := c
    radius := r
    radius_pos := hr
    comparison_smooth := hPs
    comparison_inverse_smooth := hPis
    cap_image := hcap
    baseCoefficient := μ
    bound := k
    bound_nonneg := hk
    bound_lt_one := hk1
    base_bound := hb
    base_equation := he
    extension := E
    extension_measurable := hEm
    extension_bound := hEb
    extension_base := ?_
    extension_invariant := hEinv
    density := g
    supportRadius := T
    extension_zero := hEz
    approximation := S
    limitData := L
    density_equation := hg
    coefficient_tendsto := hc }⟩
  rwa [rounding_spherical_exterior_image C P c r hcap]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SmoothReflectionConjugacy ===
section
open Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma partials_conjugate {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    partialZ (fun w => star (f w)) z=star (partialBar f z) ∧
    partialBar (fun w => star (f w)) z=star (partialZ f z) := by
  have hd := ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun w => star (f w)) z=_ at hd
  simp only [partialZ,partialBar,hd,ContinuousLinearMap.comp_apply]
  change (star (fderiv ℝ f z 1)-Complex.I*star (fderiv ℝ f z Complex.I))/2=_ ∧
    (star (fderiv ℝ f z 1)+Complex.I*star (fderiv ℝ f z Complex.I))/2=_
  simp only [map_div₀,map_add,map_sub,map_mul,Complex.star_def,Complex.conj_I,map_ofNat]
  constructor <;> ring
lemma smooth_reflection_conjugate_error (F : ℂ ≃ₜ ℂ)
    (hF : Differentiable ℝ (F : ℂ → ℂ)) (hFi : Differentiable ℝ (F.symm : ℂ → ℂ))
    (μ : ℂ → ℂ) (he : ∀w,partialBar F w=μ w*partialZ F w)
    {R : ℂ → ℂ} {z : ℂ} (hR : DifferentiableAt ℝ R z) (hRz : partialZ R z=0) :
    partialBar (fun w => star (F (R (F.symm w)))) (F z)=
      star (partialZ F (R z)) *
        (partialBar R z*star (μ (R z))-μ z*star (partialBar R z)) *
        star (partialZ F.symm (F z)) := by
  have hn := smooth_homeomorph_partialZ_ne_zero F hF hFi μ he
  have hi := inverse_partialBar F hF hFi μ he hn (F z)
  have hFR := (hF (R z)).comp z hR
  have hH := (Complex.conjCLE.differentiableAt.comp z hFR)
  have hH' : DifferentiableAt ℝ (fun w => star (F (R w))) (F.symm (F z)) := by
    rw [F.symm_apply_apply]
    exact hH
  have hc := (partials_comp hH' (hFi (F z))).2
  change partialBar ((fun w => star (F (R w))) ∘ F.symm) (F z)=_ at hc
  simp only [F.symm_apply_apply] at hi hc
  have hstar := partials_conjugate hFR
  have hcomp := partials_comp (hF (R z)) hR
  simp only [Function.comp_def] at hstar hcomp hc
  rw [hstar.1,hstar.2,hcomp.1,hcomp.2] at hc
  simp only [hRz,mul_zero,star_zero,zero_add,add_zero,he,hi] at hc
  rw [hc]
  simp only [star_mul,star_star]
  ring
lemma smooth_reflection_conjugate_phase_error (F : ℂ ≃ₜ ℂ)
    (hF : Differentiable ℝ (F : ℂ → ℂ)) (hFi : Differentiable ℝ (F.symm : ℂ → ℂ))
    (μ : ℂ → ℂ) (he : ∀w,partialBar F w=μ w*partialZ F w)
    {R : ℂ → ℂ} {z : ℂ} (hR : DifferentiableAt ℝ R z) (hRz : partialZ R z=0)
    (s : ℂ) (hs : partialBar R z=s*star (partialBar R z)) :
    partialBar (fun w => star (F (R (F.symm w)))) (F z)=
      star (partialZ F (R z))*star (partialBar R z)*
        (s*star (μ (R z))-μ z)*star (partialZ F.symm (F z)) := by
  rw [smooth_reflection_conjugate_error F hF hFi μ he hR hRz]
  conv_lhs => enter [1,2,1,1]; rw [hs]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.RoundReflectionDifferential ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
public def roundReflectionPlane (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  c+(r:ℂ)^2/(star (z-c))
lemma roundReflectionPlane_ne_center (c : ℂ) {r : ℝ} (hr : r≠0) {z : ℂ} (hz : z≠c) :
    roundReflectionPlane c r z≠c := by
  have hr' : (r:ℂ)≠0 := by exact_mod_cast hr
  intro hh
  have hh' : (r:ℂ)^2/star (z-c)=0 := by
    exact add_left_cancel (hh.trans (add_zero c).symm)
  exact (div_ne_zero (pow_ne_zero 2 hr') (star_ne_zero.mpr (sub_ne_zero.mpr hz))) hh'
lemma roundReflectionPlane_involutive (c : ℂ) {r : ℝ} (hr : r≠0) :
    Involutive (roundReflectionPlane c r) := by
  intro z
  by_cases hz : z=c
  · simp [roundReflectionPlane,hz]
  · have hr' : (r:ℂ)≠0 := by exact_mod_cast hr
    simp only [roundReflectionPlane,add_sub_cancel_left,map_div₀,map_pow,
      Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    field_simp [sub_ne_zero.mpr hz,hr']
    ring
lemma roundReflectionPlane_differentiable {c z : ℂ} {r : ℝ} (hz : z≠c) :
    DifferentiableAt ℝ (roundReflectionPlane c r) z := by
  have hhol : DifferentiableAt ℂ (fun w : ℂ => star c + (r:ℂ)^2 / (w - c)) z :=
    (((differentiableAt_id.sub_const c).inv (sub_ne_zero.mpr hz)).const_mul ((r:ℂ)^2)).const_add (star c)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [div_eq_mul_inv])
  have hc : DifferentiableAt ℝ (fun w : ℂ => star (star c + (r:ℂ)^2 / (w - c))) z :=
    Complex.conjCLE.differentiableAt.comp z (hhol.restrictScalars ℝ)
  have heq : (fun w : ℂ => star (star c + (r:ℂ)^2 / (w - c))) = roundReflectionPlane c r := by
    funext w; simp [roundReflectionPlane]
  rwa [heq] at hc
lemma partialZ_eq_deriv_of_complex {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    partialZ f z=deriv f z := by
  have hh := fderiv_wirtinger f z 1
  rw [partialBar_zero_of_differentiableAt hf,mul_one,zero_mul,add_zero] at hh
  rw [hf.fderiv_restrictScalars ℝ] at hh
  exact hh.symm
lemma roundReflectionPlane_partials {c z : ℂ} {r : ℝ} (hz : z≠c) :
    partialZ (roundReflectionPlane c r) z=0 ∧
      partialBar (roundReflectionPlane c r) z= -(r:ℂ)^2/(star (z-c))^2 := by
  let f : ℂ → ℂ := fun w => star c+(r:ℂ)^2/(w-c)
  have hd : HasDerivAt f (-(r:ℂ)^2/(z-c)^2) z := by
    have hh := ((((hasDerivAt_id z).sub_const c).inv (sub_ne_zero.mpr hz)).const_mul ((r:ℂ)^2)).const_add (star c)
    have hfun : (fun x => star c + (r:ℂ)^2 * (fun x => id x - c)⁻¹ x) = f := by
      funext w; dsimp [f]; ring
    have hval : (r:ℂ)^2 * (-1 / (id z - c)^2) = -(r:ℂ)^2 / (z - c)^2 := by
      simp only [id_eq]; ring
    rw [hfun, hval] at hh
    exact hh
  have he : roundReflectionPlane c r=fun w => star (f w) := by
    funext w
    simp [roundReflectionPlane,f]
  rw [he]
  have hh := partials_conjugate (hd.differentiableAt.restrictScalars ℝ)
  rw [partialBar_zero_of_differentiableAt hd.differentiableAt,
    partialZ_eq_deriv_of_complex hd.differentiableAt,hd.deriv] at hh
  simpa only [star_zero,map_neg,map_div₀,map_pow,Complex.star_def,Complex.conj_ofReal] using hh
lemma roundReflectionPlane_phase {c z : ℂ} {r : ℝ} (hz : z≠c) :
    partialBar (roundReflectionPlane c r) z=
      circleReflectionPhase c z*star (partialBar (roundReflectionPlane c r) z) := by
  rw [(roundReflectionPlane_partials hz).2]
  simp only [circleReflectionPhase,if_neg hz,map_neg,map_div₀,map_pow,
    Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
  field_simp [sub_ne_zero.mpr hz]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SmoothBeltramiCancellation ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma smooth_beltrami_pullback_cancellation (P : ℂ ≃ₜ ℂ)
    (hP : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hPi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    (μ : ℂ → ℂ) (he : ∀z,partialBar P.symm z=μ z*partialZ P.symm z)
    {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (P z)) :
    partialBar (f ∘ P) z=
      (partialBar f (P z)-μ (P z)*partialZ f (P z))*star (partialZ P z) := by
  have hd := hP.differentiable (by simp)
  have hdi := hPi.differentiable (by simp)
  have hn := smooth_homeomorph_partialZ_ne_zero P.symm hdi hd μ he
  have hi := inverse_partialBar P.symm hdi hd μ he hn z
  change partialBar P z= -μ (P z)*star (partialZ P z) at hi
  rw [(partials_comp hf (hd z)).2,hi]
  ring
lemma smooth_beltrami_pullback_cancellation_bound (P : ℂ ≃ₜ ℂ)
    (hP : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hPi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    (μ : ℂ → ℂ) (he : ∀z,partialBar P.symm z=μ z*partialZ P.symm z)
    {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (P z)) :
    ‖partialBar (f ∘ P) z‖=
      ‖partialBar f (P z)-μ (P z)*partialZ f (P z)‖*‖partialZ P z‖ := by
  rw [smooth_beltrami_pullback_cancellation P hP hPi μ he hf,norm_mul,norm_star]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothWeightedL2Pullback ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma differentiable_homeomorph_quasiMeasurePreserving (P : ℂ ≃ₜ ℂ)
    (hPi : Differentiable ℝ (P.symm : ℂ → ℂ)) :
    Measure.QuasiMeasurePreserving P volume volume := by
  refine ⟨P.continuous.measurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  rw [Measure.map_apply P.continuous.measurable hs]
  have heq : P.symm '' s=P ⁻¹' s := by simpa using P.symm.image_eq_preimage_symm s
  rw [←heq]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hPi.differentiableOn hs0
lemma smooth_weighted_L2_pullback (P : ℂ ≃ₜ ℂ)
    (hP : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hPi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    {K : ℝ} (_hK : 0≤K)
    (hD : ∀z,‖fderiv ℝ (P : ℂ → ℂ) z‖^2≤K*|(fderiv ℝ (P : ℂ → ℂ) z).det|)
    {e : ℂ → ℂ} (he : MemLp e 2 volume) {A : Set ℂ} (hA : MeasurableSet A) :
    MemLp (fun z => e (P z)*star (partialZ P z)) 2 (volume.restrict A) ∧
      (∫z in A,‖e (P z)*star (partialZ P z)‖^2)≤K*(∫z in P '' A,‖e z‖^2) := by
  let q := fun z => e (P z)*star (partialZ P z)
  have hm : AEStronglyMeasurable q volume :=
    (he.aestronglyMeasurable.comp_quasiMeasurePreserving
      (differentiable_homeomorph_quasiMeasurePreserving P (hPi.differentiable (by simp)))).mul
      ((Complex.continuous_conj.comp (contDiff_partials hP).1.continuous).aestronglyMeasurable)
  have hf (z : ℂ) (_hz : z∈A) : HasFDerivWithinAt (P : ℂ → ℂ)
      (fderiv ℝ (P : ℂ → ℂ) z) A z :=
    (hP.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hei : IntegrableOn (fun z => ‖e z‖^2) (P '' A) :=
    (he.integrable_norm_pow (p := 2) (by norm_num)).integrableOn
  have hw : IntegrableOn (fun z => |(fderiv ℝ (P : ℂ → ℂ) z).det| *‖e (P z)‖^2) A := by
    simpa only [smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hA hf
        P.injective.injOn (fun z => ‖e z‖^2)).mp hei
  have hb (z : ℂ) : ‖q z‖^2≤K*(|(fderiv ℝ (P : ℂ → ℂ) z).det| *‖e (P z)‖^2) := by
    have hz : ‖partialZ P z‖^2≤K*|(fderiv ℝ (P : ℂ → ℂ) z).det| :=
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (partialZ_norm_le P z)).trans (hD z)
    dsimp [q]
    rw [norm_mul,Complex.norm_conj,mul_pow]
    calc
      _ ≤ ‖e (P z)‖^2*(K*|(fderiv ℝ (P : ℂ → ℂ) z).det|) :=
        mul_le_mul_of_nonneg_left hz (sq_nonneg _)
      _ = _ := by ring
  have hqi : IntegrableOn (fun z => ‖q z‖^2) A := by
    apply (hw.const_mul K).mono' (hm.restrict.norm.pow 2)
    filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.restrict).mpr hqi,?_⟩
  calc
    _ ≤ ∫z in A,K*(|(fderiv ℝ (P : ℂ → ℂ) z).det| *‖e (P z)‖^2) :=
      integral_mono_ae hqi (hw.const_mul K) (.of_forall hb)
    _ = K*(∫z in P '' A,‖e z‖^2) := by
      rw [integral_const_mul]
      congr 1
      symm
      simpa only [smul_eq_mul] using
        integral_image_eq_integral_abs_det_fderiv_smul volume hA hf P.injective.injOn (fun z => ‖e z‖^2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.RoundReflectionMeasure ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma roundReflectionPlane_measurable (c : ℂ) (r : ℝ) :
    Measurable (roundReflectionPlane c r) :=
  measurable_const.add (measurable_const.div
    (Complex.continuous_conj.measurable.comp (measurable_id.sub_const c)))
lemma roundReflectionPlane_quasiMeasurePreserving (c : ℂ) {r : ℝ} (hr : r≠0) :
    Measure.QuasiMeasurePreserving (roundReflectionPlane c r) volume volume := by
  let R := roundReflectionPlane c r
  have hR := roundReflectionPlane_involutive c hr
  refine ⟨roundReflectionPlane_measurable c r,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  rw [Measure.map_apply (roundReflectionPlane_measurable c r) hs]
  have heq : R ⁻¹' s=R '' s := by
    ext z
    constructor
    · intro hz
      exact ⟨R z,hz,hR z⟩
    · rintro ⟨w,hw,rfl⟩
      change roundReflectionPlane c r (roundReflectionPlane c r w)∈s
      rw [hR w]
      exact hw
  change volume (R ⁻¹' s)=0
  rw [heq]
  have hz : volume (s \ {c})=0 := measure_mono_null sdiff_subset hs0
  have hi : volume (R '' (s \ {c}))=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z hz => (roundReflectionPlane_differentiable
        (show z≠c from fun h => hz.2 (by simp [h]))).differentiableWithinAt) hz
  apply measure_mono_null (show R '' s⊆R '' (s \ {c}) ∪ {c} from ?_)
    (measure_union_null hi (measure_singleton c))
  rintro z ⟨w,hw,rfl⟩
  by_cases hwc : w=c
  · right
    simp [R,roundReflectionPlane,hwc]
  · exact Or.inl ⟨w,⟨hw,by simpa using hwc⟩,rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.PrincipalReflectionDefect ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
public def reflectionDefect (D : AnalyticReflectionData C) (i : I) (n : ℕ) (z : ℂ) : ℂ :=
  circleReflectionPhase (D.center i) z *
    star (D.approximation.coefficient (D.limitData.index n)
      (roundReflectionPlane (D.center i) (D.radius i) z)) -
    D.approximation.coefficient (D.limitData.index n) z
lemma reflectionDefect_measurable (D : AnalyticReflectionData C) (i : I) (n : ℕ) :
    Measurable (D.reflectionDefect i n) :=
  ((circleReflectionPhase_measurable (D.center i)).mul
    (Complex.continuous_conj.measurable.comp
      ((D.approximation.coefficient _).continuous.measurable.comp
        (roundReflectionPlane_measurable _ _)))).sub
    (D.approximation.coefficient _).continuous.measurable
lemma reflectionDefect_bound (D : AnalyticReflectionData C) (i : I) (n : ℕ) (z : ℂ) :
    ‖D.reflectionDefect i n z‖≤2*D.bound := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_star,circleReflectionPhase_norm,one_mul]
  linarith [D.approximation.coefficient_bound (D.limitData.index n) z,
    D.approximation.coefficient_bound (D.limitData.index n)
      (roundReflectionPlane (D.center i) (D.radius i) z)]
lemma reflectionDefect_tendsto (D : AnalyticReflectionData C) (i : I) :
    ∀ᵐz ∂volume,Tendsto (fun n => D.reflectionDefect i n z) atTop (𝓝 0) := by
  have hR := roundReflectionPlane_quasiMeasurePreserving (D.center i) (D.radius_pos i).ne'
  filter_upwards [D.coefficient_tendsto,hR.ae D.coefficient_tendsto,volume.ae_ne (D.center i)]
    with z hz hRz hzc
  have he := D.extension_invariant i (z : Sphere)
  rw [roundDiskReflection_coe (D.center i) (D.radius_pos i) hzc] at he
  change D.extension (z : Sphere)=circleReflectionPhase (D.center i) z*
    star (D.extension (roundReflectionPlane (D.center i) (D.radius i) z : Sphere)) at he
  have ht := ((hRz.comp D.limitData.index_strict.tendsto_atTop).star.const_mul
    (circleReflectionPhase (D.center i) z)).sub
    (hz.comp D.limitData.index_strict.tendsto_atTop)
  simpa only [reflectionDefect,Function.comp_def,←he,sub_self] using ht
public def reflectedApproximation (D : AnalyticReflectionData C) (i : I) (n : ℕ) (z : ℂ) : ℂ :=
  star (D.approximation.map (D.limitData.index n)
    (roundReflectionPlane (D.center i) (D.radius i)
      ((D.approximation.map (D.limitData.index n)).symm z)))
lemma reflectedApproximation_error (D : AnalyticReflectionData C) (i : I) (n : ℕ)
    {z : ℂ} (hz : z≠D.center i) :
    partialBar (D.reflectedApproximation i n) (D.approximation.map (D.limitData.index n) z)=
      star (partialZ (D.approximation.map (D.limitData.index n))
        (roundReflectionPlane (D.center i) (D.radius i) z))*
      star (partialBar (roundReflectionPlane (D.center i) (D.radius i)) z)*
      D.reflectionDefect i n z*
      star (partialZ (D.approximation.map (D.limitData.index n)).symm
        (D.approximation.map (D.limitData.index n) z)) := by
  exact smooth_reflection_conjugate_phase_error _
    ((D.approximation.smooth _).differentiable (by simp))
    ((D.approximation.inverse_smooth _).differentiable (by simp))
    _ (D.approximation.equation _) (roundReflectionPlane_differentiable hz)
    (roundReflectionPlane_partials hz).1 _ (roundReflectionPlane_phase hz)
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectedApproximationLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami FiniteTransfer
lemma locallyUniform_joint_tendsto {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hl : TendstoLocallyUniformly f g atTop) (hg : Continuous g) (z : ℂ) :
    Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (g z)) :=
  (hg.continuousAt.tendsto.comp tendsto_snd).congr_uniformity
    (tendstoLocallyUniformly_iff_forall_tendsto.mp hl z)
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
public def reflectedLimit (D : AnalyticReflectionData C) (i : I) (z : ℂ) : ℂ :=
  star (D.principal (roundReflectionPlane (D.center i) (D.radius i) (D.principal.symm z)))
lemma reflectedLimit_continuousAt (D : AnalyticReflectionData C) (i : I) {z : ℂ}
    (hz : z≠D.principal (D.center i)) : ContinuousAt (D.reflectedLimit i) z := by
  have hi : D.principal.symm z≠D.center i := by
    intro h
    apply hz
    rw [←h,D.principal.apply_symm_apply]
  exact Complex.continuous_conj.continuousAt.comp (D.principal.continuous.continuousAt.comp
    ((roundReflectionPlane_differentiable hi).continuousAt.comp D.principal.symm.continuous.continuousAt))
lemma reflectedApproximation_tendsto (D : AnalyticReflectionData C) (i : I) :
    TendstoLocallyUniformlyOn (D.reflectedApproximation i) (D.reflectedLimit i) atTop
      ({D.principal (D.center i)}ᶜ) := by
  have hf := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp D.limitData.forward
  have hi := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp D.limitData.inverse
  apply (isOpen_compl_singleton.tendstoLocallyUniformlyOn_iff_forall_tendsto).mpr
  intro z hz
  have hz' : z≠D.principal (D.center i) := hz
  have hzi : D.principal.symm z≠D.center i := by
    intro h
    apply hz'
    rw [←h,D.principal.apply_symm_apply]
  have h₁ := locallyUniform_joint_tendsto hi D.principal.symm.continuous z
  have h₂ := (roundReflectionPlane_differentiable (r:=D.radius i) hzi).continuousAt.tendsto.comp h₁
  have h₃ := (locallyUniform_joint_tendsto hf D.principal.continuous
    (roundReflectionPlane (D.center i) (D.radius i) (D.principal.symm z))).comp
      (tendsto_fst.prodMk h₂)
  have h₄ := Complex.continuous_conj.continuousAt.tendsto.comp h₃
  have h₀ : Tendsto (fun p : ℕ × ℂ => D.reflectedLimit i p.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (D.reflectedLimit i z)) := (D.reflectedLimit_continuousAt i hz').tendsto.comp tendsto_snd
  exact (h₀.prodMk_nhds h₄).mono_right (nhds_le_uniformity _)
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.VariableWeightedPullback ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma exists_strong_variable_weighted_pullback (P : ℕ → ℂ ≃ₜ ℂ)
    (hP : ∀n,ContDiff ℝ ∞ (P n : ℂ → ℂ))
    (hPi : ∀n,ContDiff ℝ ∞ ((P n).symm : ℂ → ℂ))
    {K : ℝ} (hK : 0≤K)
    (hD : ∀n z,‖fderiv ℝ (P n : ℂ → ℂ) z‖^2≤K*|(fderiv ℝ (P n : ℂ → ℂ) z).det|)
    (e : ℕ → PlaneL2) (he : Tendsto e atTop (𝓝 0)) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧
      ∀n,∀ᵐz ∂volume,q n z=e n (P n z)*star (partialZ (P n) z) := by
  let f (n : ℕ) (z : ℂ) := e n (P n z)*star (partialZ (P n) z)
  have hh (n : ℕ) := smooth_weighted_L2_pullback (P n) (hP n) (hPi n) hK (hD n) (Lp.memLp (e n)) MeasurableSet.univ
  have hf (n : ℕ) : MemLp (f n) 2 volume := by simpa only [Measure.restrict_univ] using (hh n).1
  let q (n : ℕ) := (hf n).toLp (f n)
  have hb (n : ℕ) : ‖q n‖≤(K+1)*‖e n‖ := by
    have hi := (hh n).2
    have hq : (∫z,‖f n z‖^2)=‖q n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hf n).coeFn_toLp] with z hz
      rw [hz,real_inner_self_eq_norm_sq]
    have heq : (∫z,‖e n z‖^2)=‖e n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (.of_forall fun z => (real_inner_self_eq_norm_sq (e n z)).symm)
    have his : ‖q n‖^2≤K*‖e n‖^2 := by
      change (∫z in Set.univ,‖f n z‖^2)≤K*(∫z in P n '' Set.univ,‖e n z‖^2) at hi
      simpa only [image_univ,(P n).surjective.range_eq,Measure.restrict_univ,hq,heq] using hi
    have hk : K≤(K+1)^2 := by nlinarith [sq_nonneg K]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
    rw [mul_pow]
    exact his.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  refine ⟨q,?_,fun n => (hf n).coeFn_toLp⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [norm_zero,mul_zero] using (he.norm.const_mul (K+1))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectionWeightedL2 ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
public def roundReflectionWeight (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  -(r:ℂ)^2/(star (z-c))^2
lemma roundReflectionWeight_measurable (c : ℂ) (r : ℝ) :
    Measurable (roundReflectionWeight c r) :=
  measurable_const.div ((Complex.continuous_conj.measurable.comp (measurable_id.sub_const c)).pow_const 2)
lemma roundReflection_abs_det {c z : ℂ} {r : ℝ} (hz : z≠c) :
    |(fderiv ℝ (roundReflectionPlane c r) z).det|=‖roundReflectionWeight c r z‖^2 := by
  rw [realCLM_det_wirtinger _ _ _ (fderiv_wirtinger _ z),
    (roundReflectionPlane_partials hz).1,(roundReflectionPlane_partials hz).2]
  simp [roundReflectionWeight]
lemma roundReflectionWeighted_memLp (c : ℂ) {r : ℝ} (hr : r≠0)
    {e : ℂ → ℂ} (he : MemLp e 2 volume) :
    MemLp (fun z => e (roundReflectionPlane c r z)*star (roundReflectionWeight c r z)) 2 volume ∧
      (∫z,‖e (roundReflectionPlane c r z)*star (roundReflectionWeight c r z)‖^2)=∫z,‖e z‖^2 := by
  let R := roundReflectionPlane c r
  let A := ({c} : Set ℂ)ᶜ
  have ha : MeasurableSet A := (measurableSet_singleton c).compl
  have ha0 : volume.restrict A=volume :=
    Measure.restrict_eq_self_of_ae_mem (by simpa [A] using volume.ae_ne c)
  have hR := roundReflectionPlane_involutive c hr
  have himage : R '' A=A := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact roundReflectionPlane_ne_center c hr hw
    · intro hz
      exact ⟨R z,roundReflectionPlane_ne_center c hr hz,hR z⟩
  have hd (z : ℂ) (hz : z∈A) : HasFDerivWithinAt R (fderiv ℝ R z) A z :=
    (roundReflectionPlane_differentiable hz).hasFDerivAt.hasFDerivWithinAt
  have hi : IntegrableOn (fun z => ‖e z‖^2) (R '' A) :=
    (he.integrable_norm_pow (p:=2) (by norm_num)).integrableOn
  have hj := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ha hd
    hR.injective.injOn (fun z => ‖e z‖^2)).mp hi
  let q := fun z => e (R z)*star (roundReflectionWeight c r z)
  have heq : (fun z => |(fderiv ℝ R z).det| • ‖e (R z)‖^2) =ᵐ[volume.restrict A]
      fun z => ‖q z‖^2 := by
    filter_upwards [ae_restrict_mem ha] with z hz
    rw [roundReflection_abs_det hz]
    simp only [q,norm_mul,norm_star,mul_pow,smul_eq_mul,mul_comm]
  have hqi : Integrable (fun z => ‖q z‖^2) volume := by
    have hh := hj.congr heq
    rwa [ha0] at hh
  have hm : AEStronglyMeasurable q volume :=
    (he.aestronglyMeasurable.comp_quasiMeasurePreserving
      (roundReflectionPlane_quasiMeasurePreserving c hr)).mul
      (Complex.continuous_conj.measurable.comp (roundReflectionWeight_measurable c r)).aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hqi,?_⟩
  have hh := integral_image_eq_integral_abs_det_fderiv_smul volume ha hd
    hR.injective.injOn (fun z => ‖e z‖^2)
  rw [himage,ha0] at hh
  rw [←integral_congr_ae (by simpa only [ha0] using heq)]
  exact hh.symm
lemma exists_strong_reflection_pullback (c : ℂ) {r : ℝ} (hr : r≠0)
    (e : ℕ → PlaneL2) (he : Tendsto e atTop (𝓝 0)) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧ ∀n,∀ᵐz ∂volume,
      q n z=e n (roundReflectionPlane c r z)*star (roundReflectionWeight c r z) := by
  let f (n : ℕ) (z : ℂ) := e n (roundReflectionPlane c r z)*star (roundReflectionWeight c r z)
  have hf (n : ℕ) := roundReflectionWeighted_memLp c hr (Lp.memLp (e n))
  let q (n : ℕ) := (hf n).1.toLp (f n)
  have hnorm (n : ℕ) : ‖q n‖=‖e n‖ := by
    have hq : (∫z,‖f n z‖^2)=‖q n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hf n).1.coeFn_toLp] with z hz
      rw [hz,real_inner_self_eq_norm_sq]
    have heq : (∫z,‖e n z‖^2)=‖e n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (.of_forall fun z => (real_inner_self_eq_norm_sq (e n z)).symm)
    have hh := (hf n).2
    change (∫z,‖f n z‖^2)=_ at hh
    rw [hq,heq] at hh
    nlinarith [norm_nonneg (q n),norm_nonneg (e n)]
  refine ⟨q,?_,fun n => (hf n).1.coeFn_toLp⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,hnorm]
  simpa only [norm_zero] using he.norm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalLocalizedDerivativeError ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma PrincipalMapLimit.exists_localized_derivative_error
    {g : PlaneL2} {k R : ℝ} {S : PrincipalSmoothApproximation g k R} (L : PrincipalMapLimit S)
    {A : Set ℂ} (hA : MeasurableSet A) (hfin : volume A ≠ ∞)
    (δ : ℕ → ℂ → ℂ) (hδ : ∀n,AEStronglyMeasurable (δ n) volume)
    {B : ℝ} (hB : 0≤B) (hb : ∀n,∀ᵐz ∂volume,‖δ n z‖≤B)
    (ht : ∀ᵐz ∂volume,Tendsto (fun n => δ n z) atTop (𝓝 0)) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧ ∀n,∀ᵐz ∂volume,
      q n z=A.indicator (fun w => δ n w*partialZ (S.map (L.index n)) w) z := by
  let χ : ℂ → ℂ := A.indicator (fun _ => 1)
  have hχ : AEStronglyMeasurable χ volume := aestronglyMeasurable_const.indicator hA
  have hbχ : ∀ᵐz ∂volume,‖χ z‖≤(1:ℝ) := by
    filter_upwards [] with z
    by_cases hz : z∈A <;> simp [χ,hz]
  let M := multiplier χ hχ zero_le_one hbχ
  let b := indicatorConstLp 2 hA hfin (1:ℂ)
  let f (n : ℕ) := b+M (beurling ((S.density (L.index n)).toLp 2 (μ:=volume)))
  have hf : Tendsto f atTop (𝓝 (b+M (beurling g))) :=
    tendsto_const_nhds.add (M.continuous.tendsto _ |>.comp
      (beurling.continuous.tendsto _ |>.comp (S.strong_density.comp L.index_strict.tendsto_atTop)))
  let q (n : ℕ) := multiplier (δ n) (hδ n) hB (hb n) (f n)
  have hq : Tendsto q atTop (𝓝 0) := by
    have hh := multiplier_variable_convergence δ (fun _ => 0) hδ aestronglyMeasurable_zero hB hb
      (.of_forall fun _ => by simpa using hB) ht f (b+M (beurling g)) hf
    have hz : multiplier (fun _ : ℂ => (0:ℂ)) aestronglyMeasurable_zero hB
        (.of_forall fun _ => by simpa using hB) (b+M (beurling g))=0 := by
      apply Lp.ext
      filter_upwards [multiplier_ae (fun _ : ℂ => (0:ℂ)) aestronglyMeasurable_zero hB
        (.of_forall fun _ => by simpa using hB) (b+M (beurling g)),Lp.coeFn_zero ℂ 2 volume] with z hz h0
      rw [hz,h0,Pi.zero_apply,zero_mul]
    simpa only [hz] using hh
  refine ⟨q,hq,?_⟩
  intro n
  filter_upwards [multiplier_ae (δ n) (hδ n) hB (hb n) (f n),Lp.coeFn_add b (M (beurling
      ((S.density (L.index n)).toLp 2 (μ:=volume)))),
    indicatorConstLp_coeFn (p:=2) (hs:=hA) (hμs:=hfin) (c:=(1:ℂ)),
    multiplier_ae χ hχ zero_le_one hbχ (beurling ((S.density (L.index n)).toLp 2 (μ:=volume))),
    (schwartz_smoothL2 (S.density (L.index n))).beurling.representative_ae] with z hqz hfz hcz hMz hBz
  simp only [Pi.add_apply] at hfz
  change q n z=_
  rw [hqz,hfz,hcz,hMz]
  change δ n z*(A.indicator (fun _ => (1:ℂ)) z+χ z*_) = _
  by_cases hz : z∈A
  · simp only [χ,indicator_of_mem hz,one_mul]
    rw [hBz]
    exact congrArg (fun v : ℂ => δ n z*v) (S.partials (L.index n) z).2.symm
  · simp [χ,hz]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.PrincipalReflectionSourceError ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami FiniteTransfer
lemma planeL2_norm_star (f : PlaneL2) : ‖star f‖=‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  exact (eLpNorm_congr_ae (Lp.coeFn_star f)).trans eLpNorm_star
lemma planeL2_star_tendsto_zero {f : ℕ → PlaneL2} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => star (f n)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,planeL2_norm_star]
  simpa only [norm_zero] using h.norm
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma reflection_source_error (D : AnalyticReflectionData C) (i : I)
    {A : Set ℂ} (hA : MeasurableSet A) (hfin : volume A≠∞) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧ ∀n,∀ᵐz ∂volume,
      roundReflectionPlane (D.center i) (D.radius i) z∈A →
      q n z=star (partialZ (D.approximation.map (D.limitData.index n))
        (roundReflectionPlane (D.center i) (D.radius i) z))*
        star (roundReflectionWeight (D.center i) (D.radius i) z)*D.reflectionDefect i n z := by
  let R := roundReflectionPlane (D.center i) (D.radius i)
  have hR := roundReflectionPlane_quasiMeasurePreserving (D.center i) (D.radius_pos i).ne'
  let δ (n : ℕ) (z : ℂ) := star (D.reflectionDefect i n (R z))
  have hm (n : ℕ) : AEStronglyMeasurable (δ n) volume :=
    (Complex.continuous_conj.measurable.comp ((D.reflectionDefect_measurable i n).comp
      (roundReflectionPlane_measurable _ _))).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐz ∂volume,‖δ n z‖≤2*D.bound := by
    filter_upwards [] with z
    simpa only [δ,norm_star] using D.reflectionDefect_bound i n (R z)
  have ht : ∀ᵐz ∂volume,Tendsto (fun n => δ n z) atTop (𝓝 0) := by
    filter_upwards [hR.ae (D.reflectionDefect_tendsto i)] with z hz
    simpa only [star_zero] using hz.star
  obtain ⟨e,he,her⟩ := D.limitData.exists_localized_derivative_error hA hfin δ hm
    (mul_nonneg zero_le_two D.bound_nonneg) hb ht
  obtain ⟨q,hq,hqr⟩ := exists_strong_reflection_pullback (D.center i) (D.radius_pos i).ne'
    (fun n => star (e n)) (planeL2_star_tendsto_zero he)
  refine ⟨q,hq,?_⟩
  intro n
  filter_upwards [hqr n,hR.ae (Lp.coeFn_star (e n)),hR.ae (her n)] with z hqz hsz hez hzA
  rw [hqz,hsz]
  simp only [Pi.star_apply] at *
  rw [hez,indicator_of_mem hzA,star_mul]
  dsimp only [δ,R]
  rw [roundReflectionPlane_involutive (D.center i) (D.radius_pos i).ne' z,star_star]
  ring
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.PrincipalReflectionTargetError ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma inverse_compact_away_pole (D : AnalyticReflectionData C) (i : I)
    {T : Set ℂ} (hT : IsCompact T) (hpole : D.principal (D.center i)∉T) :
    ∃K : Set ℂ,IsCompact K ∧ D.center i∉K ∧
      ∀ᶠn in atTop,MapsTo (D.approximation.map (D.limitData.index n)).symm T K := by
  have hsub : D.principal.symm '' T⊆({D.center i} : Set ℂ)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ heq
    apply hpole
    have hh : z=D.principal (D.center i) := by
      calc
        z=D.principal (D.principal.symm z) := (D.principal.apply_symm_apply z).symm
        _=D.principal (D.center i) := congrArg D.principal heq
    exact hh ▸ hz
  obtain ⟨V,hV,hTV,hVc,hK⟩ := exists_open_between_and_isCompact_closure
    (hT.image D.principal.symm.continuous) isOpen_compl_singleton hsub
  refine ⟨closure V,hK,fun h => hVc h rfl,?_⟩
  have ht := eventually_mapsTo_of_compact_convergence D.limitData.inverse hT hV
    (fun z hz => hTV (mem_image_of_mem _ hz))
  exact ht.mono fun n hn z hz => subset_closure (hn hz)
lemma reflection_target_error (D : AnalyticReflectionData C) (i : I)
    {T : Set ℂ} (hT : IsCompact T) (hpole : D.principal (D.center i)∉T) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧
      ∀ᶠn in atTop,∀ᵐz ∂volume,z∈T → partialBar (D.reflectedApproximation i n) z=q n z := by
  obtain ⟨K,hK,hc,hretain⟩ := D.inverse_compact_away_pole i hT hpole
  let R := roundReflectionPlane (D.center i) (D.radius i)
  have hRK : IsCompact (R '' K) := hK.image_of_continuousOn
    (fun z hz => (roundReflectionPlane_differentiable (show z≠D.center i from fun h => hc (h ▸ hz))).continuousAt.continuousWithinAt)
  obtain ⟨e,he,her⟩ := D.reflection_source_error i hRK.measurableSet hRK.measure_lt_top.ne
  let P (n : ℕ) := (D.approximation.map (D.limitData.index n)).symm
  let B := (1+D.bound)/(1-D.bound)
  have hB : 0≤B := div_nonneg (by linarith [D.bound_nonneg]) (by linarith [D.bound_lt_one])
  have hdist (n : ℕ) := (smooth_beltrami_two_sided_distortion
    (D.approximation.map (D.limitData.index n)) (D.approximation.smooth _)
    (D.approximation.inverse_smooth _) (D.approximation.coefficient _)
    D.bound_nonneg D.bound_lt_one (D.approximation.coefficient_bound _)
    (D.approximation.equation _)).2
  obtain ⟨q,hq,hqr⟩ := exists_strong_variable_weighted_pullback P
    (fun n => D.approximation.inverse_smooth _) (fun n => D.approximation.smooth _) hB hdist e he
  refine ⟨q,hq,?_⟩
  filter_upwards [hretain] with n hn
  have hP := differentiable_homeomorph_quasiMeasurePreserving (P n)
    ((D.approximation.smooth _).differentiable (by simp))
  filter_upwards [hqr n,hP.ae (her n)] with z hqz hez hzT
  have hzK := hn hzT
  have hzc : P n z≠D.center i := fun h => hc (h ▸ hzK)
  have hRz : R (P n z)∈R '' K := mem_image_of_mem _ hzK
  have herr := D.reflectedApproximation_error i n hzc
  have hw := (roundReflectionPlane_partials (r:=D.radius i) hzc).2
  change partialBar (D.reflectedApproximation i n)
      (D.approximation.map (D.limitData.index n) (P n z))=_ at herr
  simp only [P,Homeomorph.apply_symm_apply] at herr
  rw [hqz,hez hRz]
  rw [herr]
  change star (partialZ (D.approximation.map (D.limitData.index n)) (R (P n z)))*
      star (partialBar R (P n z))*D.reflectionDefect i n (P n z)*star (partialZ (P n) z)=_
  change partialBar R (P n z)=roundReflectionWeight (D.center i) (D.radius i) (P n z) at hw
  rw [hw]
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SmoothReflectedApproximation ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami FiniteTransfer
lemma roundReflectionPlane_contDiffAt {c z : ℂ} {r : ℝ} (hz : z≠c) :
    ContDiffAt ℝ ∞ (roundReflectionPlane c r) z := by
  have hs : ContDiffAt ℝ ∞ (fun w : ℂ => w-c) z :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun w : ℂ => (star (w-c))⁻¹) z := by
    have h := (Complex.conjCLE.contDiff.contDiffAt.comp z hs).inv
      (by simpa only [Function.comp_def, Complex.conjCLE_apply, Complex.star_def] using
        star_ne_zero.mpr (sub_ne_zero.mpr hz))
    have : ∀ (a b : NormedAddCommGroup ℂ)
        (na : @NormedSpace ℝ ℂ _ a.toSeminormedAddCommGroup)
        (nb : @NormedSpace ℝ ℂ _ b.toSeminormedAddCommGroup),
        a = b → (∀ (r : ℝ) (x : ℂ), na.smul r x = nb.smul r x) →
        @ContDiffAt ℝ _ ℂ _ _ ℂ a na ∞ (⇑Complex.conjCLE ∘ fun w => w - c)⁻¹ z →
        @ContDiffAt ℝ _ ℂ _ _ ℂ b nb ∞ (fun w => (star (w - c))⁻¹) z := by
      intro a b na nb hab hsm hcd; subst hab
      have hm : na.toModule = nb.toModule := Module.ext (funext fun r => funext fun x => hsm r x)
      have : na = nb := by cases na; cases nb; congr
      subst this; exact hcd
    exact this _ _ _ _ rfl (fun _ _ => rfl) h
  have hm : ContDiffAt ℝ ∞ (fun w : ℂ => (r:ℂ)^2*(star (w-c))⁻¹) z :=
    contDiffAt_const.mul hi
  convert contDiffAt_const.add hm using 1; rfl
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma reflectedApproximation_contDiffAt (D : AnalyticReflectionData C) (i : I) (n : ℕ) {z : ℂ}
    (hz : (D.approximation.map (D.limitData.index n)).symm z≠D.center i) :
    ContDiffAt ℝ ∞ (D.reflectedApproximation i n) z := by
  have hh := (D.approximation.smooth (D.limitData.index n)).contDiffAt.comp z
    ((roundReflectionPlane_contDiffAt (r:=D.radius i) hz).comp z
      (D.approximation.inverse_smooth (D.limitData.index n)).contDiffAt)
  convert Complex.conjCLE.contDiff.contDiffAt.comp z hh using 1; rfl
lemma eventually_reflectedApproximation_contDiffOn (D : AnalyticReflectionData C) (i : I)
    {T : Set ℂ} (hT : IsCompact T) (hpole : D.principal (D.center i)∉T) :
    ∀ᶠn in atTop,ContDiffOn ℝ 1 (D.reflectedApproximation i n) T := by
  obtain ⟨K,hK,hc,ht⟩ := D.inverse_compact_away_pole i hT hpole
  filter_upwards [ht] with n hn z hz
  exact (D.reflectedApproximation_contDiffAt i n (fun h => hc (h ▸ hn hz))).of_le
    (by simp) |>.contDiffWithinAt
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ComplexRectangleLimit ===
section
open Set Function Filter MeasureTheory Complex
open scoped Topology Interval
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
public def complexRectangleFlux (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫x : ℝ in z.re..w.re,f (x+z.im*I))-(∫x : ℝ in z.re..w.re,f (x+w.im*I))+
    I*(∫y : ℝ in z.im..w.im,f (w.re+y*I))-I*(∫y : ℝ in z.im..w.im,f (z.re+y*I))
lemma locally_uniform_curve_integral {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀n,Continuous (f n)) (hl : TendstoLocallyUniformly f g atTop)
    (γ : ℝ → ℂ) (hγ : Continuous γ) (a b : ℝ) :
    Tendsto (fun n => ∫t in a..b,f n (γ t)) atTop (𝓝 (∫t in a..b,g (γ t))) := by
  have ht := tendstoLocallyUniformly_iff_forall_isCompact.mp hl
    (γ '' uIcc a b) (isCompact_uIcc.image hγ)
  have hc : TendstoUniformlyOn (fun n t => f n (γ t)) (fun t => g (γ t)) atTop (uIcc a b) :=
    (ht.comp γ).mono (fun t ht => mem_image_of_mem γ ht)
  exact hc.tendsto_intervalIntegral_of_continuousOn (.of_forall fun n => (hf n |>.comp hγ).continuousOn)
lemma complexRectangleFlux_tendsto {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀n,Continuous (f n)) (hl : TendstoLocallyUniformly f g atTop) (z w : ℂ) :
    Tendsto (fun n => complexRectangleFlux (f n) z w) atTop (𝓝 (complexRectangleFlux g z w)) := by
  have h₁ := locally_uniform_curve_integral hf hl (fun x => x+z.im*I) (by fun_prop) z.re w.re
  have h₂ := locally_uniform_curve_integral hf hl (fun x => x+w.im*I) (by fun_prop) z.re w.re
  have h₃ := locally_uniform_curve_integral hf hl (fun y => w.re+y*I) (by fun_prop) z.im w.im
  have h₄ := locally_uniform_curve_integral hf hl (fun y => z.re+y*I) (by fun_prop) z.im w.im
  exact ((h₁.sub h₂).add (h₃.const_mul I)).sub (h₄.const_mul I)
lemma complexRectangleFlux_eq_bar_integral {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (z w : ℂ) :
    complexRectangleFlux f z w=(2*I)*(∫x : ℝ in z.re..w.re,
      ∫y : ℝ in z.im..w.im,partialBar f (x+y*I)) := by
  have hi : IntegrableOn (fun p => I • fderiv ℝ f p 1-fderiv ℝ f p I)
      (uIcc z.re w.re ×ℂ uIcc z.im w.im) :=
    (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).const_smul I |>.sub
      ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)).continuousOn.integrableOn_compact
        (isCompact_uIcc.reProdIm isCompact_uIcc)
  have he := integral_boundary_rect_of_differentiableOn_real f z w
    (hf.differentiable (by norm_num)).differentiableOn hi
  have hid (p : ℂ) : I • fderiv ℝ f p 1-fderiv ℝ f p I=(2*I)*partialBar f p := by
    simp only [smul_eq_mul,partialBar]
    ring_nf
    simp [I_sq]
    ring
  change complexRectangleFlux f z w=_ at he
  rw [he]
  simp_rw [hid,intervalIntegral.integral_const_mul]
lemma differentiableOn_of_vanishing_rectangle_errors {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀n,ContDiff ℝ 1 (f n))
    (hl : TendstoLocallyUniformly f g atTop)
    (he : ∀z w,Rectangle z w⊆U →
      Tendsto (fun n => ∫x : ℝ in z.re..w.re,
        ∫y : ℝ in z.im..w.im,partialBar (f n) (x+y*I)) atTop (𝓝 0)) :
    DifferentiableOn ℂ g U := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_,(hl.continuous (.of_forall fun n => (hf n).continuous)).continuousOn⟩
  intro z w hzw
  have hz : complexRectangleFlux g z w=0 := by
    apply tendsto_nhds_unique (complexRectangleFlux_tendsto (fun n => (hf n).continuous) hl z w)
    have ht := (he z w hzw).const_mul (2*I)
    simpa only [complexRectangleFlux_eq_bar_integral (hf _),mul_zero] using ht
  rw [←add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  exact hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RectangularL2 ===
section
open Set Function Filter MeasureTheory Complex
open scoped Topology Interval ENNReal
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma tendsto_complex_setIntegral_L2 {q : ℕ → PlaneL2}
    (hq : Tendsto q atTop (𝓝 0)) {A : Set ℂ} (hA : MeasurableSet A)
    (hfin : volume A ≠ ∞) :
    Tendsto (fun n => ∫z in A,q n z) atTop (𝓝 0) := by
  have h := tendsto_const_nhds.inner (𝕜 := ℂ) hq
    (x := indicatorConstLp 2 hA hfin (1 : ℂ))
  simpa only [L2.inner_indicatorConstLp_one,inner_zero_right] using h
lemma doubleSetIntegral_eq_complex_integral {q : ℂ → ℂ} (a b c d : ℝ)
    (hq : IntegrableOn q (Ioc a b ×ℂ Ioc c d)) :
    (∫x in Ioc a b,∫y in Ioc c d,q (x+y*I))=
      ∫z in Ioc a b ×ℂ Ioc c d,q z := by
  let e := Complex.measurableEquivRealProd.symm
  have he := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hpre : e ⁻¹' (Ioc a b ×ℂ Ioc c d)=Ioc a b ×ˢ Ioc c d := by
    ext p
    rfl
  have hi := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hq
  rw [hpre] at hi
  rw [←he.setIntegral_preimage_emb e.measurableEmbedding q, hpre,Measure.volume_eq_prod,←Measure.prod_restrict]
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at hi
  have hprod := integral_prod (q ∘ e) hi
  simp only [Function.comp_apply] at hprod
  rw [hprod]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  exact Complex.re_add_im (e (x,y))
lemma tendsto_doubleSetIntegral_L2 {q : ℕ → PlaneL2}
    (hq : Tendsto q atTop (𝓝 0)) (a b c d : ℝ) :
    Tendsto (fun n => ∫x in Ioc a b,∫y in Ioc c d,q n (x+y*I)) atTop (𝓝 0) := by
  have hm : MeasurableSet (Ioc a b ×ℂ Ioc c d) :=
    (measurableSet_Ioc.preimage Complex.continuous_re.measurable).inter
      (measurableSet_Ioc.preimage Complex.continuous_im.measurable)
  have hf : volume (Ioc a b ×ℂ Ioc c d) ≠ ∞ := by
    apply ne_of_lt
    exact (measure_mono (show Ioc a b ×ℂ Ioc c d⊆Icc a b ×ℂ Icc c d from
      fun z hz => ⟨⟨hz.1.1.le,hz.1.2⟩,⟨hz.2.1.le,hz.2.2⟩⟩)).trans_lt
        (isCompact_Icc.reProdIm isCompact_Icc).measure_lt_top
  have hi (n : ℕ) := integrableOn_Lp_of_measure_ne_top (q n) (by norm_num) hf
  simpa only [doubleSetIntegral_eq_complex_integral a b c d (hi _)] using
    tendsto_complex_setIntegral_L2 hq hm hf
lemma tendsto_doubleIntervalIntegral_L2 {q : ℕ → PlaneL2}
    (hq : Tendsto q atTop (𝓝 0)) (a b c d : ℝ) :
    Tendsto (fun n => ∫x in a..b,∫y in c..d,q n (x+y*I)) atTop (𝓝 0) := by
  by_cases hab : a≤b <;> by_cases hcd : c≤d
  · simpa only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd] using
      tendsto_doubleSetIntegral_L2 hq a b c d
  · simpa only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_ge (le_of_not_ge hcd),
      integral_neg,neg_zero] using (tendsto_doubleSetIntegral_L2 hq a b d c).neg
  · simpa only [intervalIntegral.integral_of_ge (le_of_not_ge hab),intervalIntegral.integral_of_le hcd,
      neg_zero] using (tendsto_doubleSetIntegral_L2 hq b a c d).neg
  · simpa only [intervalIntegral.integral_of_ge (le_of_not_ge hab),
      intervalIntegral.integral_of_ge (le_of_not_ge hcd),integral_neg,neg_neg] using
      tendsto_doubleSetIntegral_L2 hq b a d c
lemma doubleIntervalIntegral_congr_ae {f g : ℂ → ℂ} (z w : ℂ)
    (h : ∀ᵐp ∂volume,p∈Rectangle z w → f p=g p) :
    (∫x in z.re..w.re,∫y in z.im..w.im,f (x+y*I))=
      ∫x in z.re..w.re,∫y in z.im..w.im,g (x+y*I) := by
  have he := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hp := MeasureTheory.Measure.ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae h)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hp] with x hx hxI
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hx] with y hy hyI
  have heq : Complex.measurableEquivRealProd.symm (x,y)=(x:ℂ)+y*I := by
    exact (Complex.re_add_im _).symm
  rw [←heq]
  apply hy
  change x∈uIcc z.re w.re ∧ y∈uIcc z.im w.im
  exact ⟨uIoc_subset_uIcc hxI,uIoc_subset_uIcc hyI⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ComplexRectangleLocalLimit ===
section
open Set Function Filter MeasureTheory Complex
open scoped Topology Interval
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma locally_uniform_curve_integral_on {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ᶠn in atTop,ContinuousOn (f n) U)
    (hl : TendstoLocallyUniformlyOn f g atTop U) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (a b : ℝ) (hsub : MapsTo γ (uIcc a b) U) :
    Tendsto (fun n => ∫t in a..b,f n (γ t)) atTop (𝓝 (∫t in a..b,g (γ t))) := by
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hl
    (γ '' uIcc a b) (image_subset_iff.mpr hsub) (isCompact_uIcc.image hγ)
  have hc : TendstoUniformlyOn (fun n t => f n (γ t)) (fun t => g (γ t)) atTop (uIcc a b) :=
    (ht.comp γ).mono (fun t ht => mem_image_of_mem γ ht)
  exact hc.tendsto_intervalIntegral_of_continuousOn
    (hf.mono fun n hn => hn.comp hγ.continuousOn hsub)
lemma complexRectangleFlux_tendsto_on {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ᶠn in atTop,ContinuousOn (f n) U)
    (hl : TendstoLocallyUniformlyOn f g atTop U) (z w : ℂ) (hzw : Rectangle z w⊆U) :
    Tendsto (fun n => complexRectangleFlux (f n) z w) atTop (𝓝 (complexRectangleFlux g z w)) := by
  have h₁ := locally_uniform_curve_integral_on hU hf hl (fun x => x+z.im*I)
    (by fun_prop) z.re w.re (fun x hx => hzw (by change _ ∈ _ ∧ _ ∈ _; simpa using And.intro hx (left_mem_uIcc : z.im∈uIcc z.im w.im)))
  have h₂ := locally_uniform_curve_integral_on hU hf hl (fun x => x+w.im*I)
    (by fun_prop) z.re w.re (fun x hx => hzw (by change _ ∈ _ ∧ _ ∈ _; simpa using And.intro hx (right_mem_uIcc : w.im∈uIcc z.im w.im)))
  have h₃ := locally_uniform_curve_integral_on hU hf hl (fun y => w.re+y*I)
    (by fun_prop) z.im w.im (fun y hy => hzw (by change _ ∈ _ ∧ _ ∈ _; simpa using And.intro (right_mem_uIcc : w.re∈uIcc z.re w.re) hy))
  have h₄ := locally_uniform_curve_integral_on hU hf hl (fun y => z.re+y*I)
    (by fun_prop) z.im w.im (fun y hy => hzw (by change _ ∈ _ ∧ _ ∈ _; simpa using And.intro (left_mem_uIcc : z.re∈uIcc z.re w.re) hy))
  exact ((h₁.sub h₂).add (h₃.const_mul I)).sub (h₄.const_mul I)
lemma complexRectangleFlux_eq_bar_integral_on {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f U) (z w : ℂ) (hzw : Rectangle z w⊆U) :
    complexRectangleFlux f z w=(2*I)*(∫x : ℝ in z.re..w.re,
      ∫y : ℝ in z.im..w.im,partialBar f (x+y*I)) := by
  have hd := hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hi : IntegrableOn (fun p => I • fderiv ℝ f p 1-fderiv ℝ f p I) (Rectangle z w) :=
    ((hd.clm_apply continuousOn_const).const_smul I |>.sub
      (hd.clm_apply continuousOn_const)).mono hzw |>.integrableOn_compact
        (isCompact_uIcc.reProdIm isCompact_uIcc)
  have he := integral_boundary_rect_of_differentiableOn_real f z w
    ((hf.differentiableOn (by norm_num)).mono hzw) hi
  have hid (p : ℂ) : I • fderiv ℝ f p 1-fderiv ℝ f p I=(2*I)*partialBar f p := by
    simp only [smul_eq_mul,partialBar]
    ring_nf
    simp [I_sq]
    ring
  change complexRectangleFlux f z w=_ at he
  rw [he]
  simp_rw [hid,intervalIntegral.integral_const_mul]
lemma differentiableOn_of_local_rectangle_errors {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ᶠn in atTop,ContDiffOn ℝ 1 (f n) U)
    (hl : TendstoLocallyUniformlyOn f g atTop U)
    (he : ∀z w,Rectangle z w⊆U →
      Tendsto (fun n => ∫x : ℝ in z.re..w.re,
        ∫y : ℝ in z.im..w.im,partialBar (f n) (x+y*I)) atTop (𝓝 0)) :
    DifferentiableOn ℂ g U := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_,hl.continuousOn (hf.frequently.mono fun n hn => hn.continuousOn)⟩
  intro z w hzw
  have hz : complexRectangleFlux g z w=0 := by
    apply tendsto_nhds_unique (complexRectangleFlux_tendsto_on hU
      (hf.mono fun n hn => hn.continuousOn) hl z w hzw)
    have ht := (he z w hzw).const_mul (2*I)
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hf] with n hn
    exact (complexRectangleFlux_eq_bar_integral_on hU hn z w hzw).symm
  rw [←add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  exact hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectedLimitHolomorphic ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma reflectedLimit_holomorphic (D : AnalyticReflectionData C) (i : I) :
    DifferentiableOn ℂ (D.reflectedLimit i) ({D.principal (D.center i)}ᶜ) := by
  intro z hz
  obtain ⟨V,hV,hzV,hVU,hK⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact ({z} : Set ℂ)) isOpen_compl_singleton
    (singleton_subset_iff.mpr hz)
  have hpole : D.principal (D.center i)∉closure V := fun h => hVU h rfl
  obtain ⟨q,hq,he⟩ := D.reflection_target_error i hK hpole
  have hs := (D.eventually_reflectedApproximation_contDiffOn i hK hpole).mono
    (fun n hn => hn.mono subset_closure)
  have hl := (D.reflectedApproximation_tendsto i).mono (subset_closure.trans hVU)
  have hh : DifferentiableOn ℂ (D.reflectedLimit i) V := by
    apply differentiableOn_of_local_rectangle_errors hV hs hl
    intro a b hab
    apply (tendsto_doubleIntervalIntegral_L2 hq a.re b.re a.im b.im).congr'
    filter_upwards [he] with n hn
    apply (doubleIntervalIntegral_congr_ae a b ?_).symm
    filter_upwards [hn] with w hw hwR
    exact hw (subset_closure (hab hwR))
  exact (hh.differentiableAt (hV.mem_nhds (hzV (mem_singleton z)))).differentiableWithinAt
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrincipalInversionGerm ===
section
open Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def principalInversionGerm (F : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun w => (F w⁻¹)⁻¹) 0 0
lemma principalInversionGerm_eq (F : ℂ → ℂ) :
    principalInversionGerm F =
      fun w => w / (1 + w * invertedPrincipalRemainder F w) := by
  funext w
  by_cases hw : w = 0
  · subst w
    simp [principalInversionGerm]
  · simp only [principalInversionGerm, invertedPrincipalRemainder,
      Function.update_of_ne hw]
    have he : 1 + w * (F w⁻¹ - w⁻¹) = w * F w⁻¹ := by
      rw [mul_sub, mul_inv_cancel₀ hw]
      ring
    rw [he]
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      _ = (w * w⁻¹) * (F w⁻¹)⁻¹ := by rw [mul_inv_cancel₀ hw, one_mul]
      _ = _ := by ring
lemma principalInversionGerm_analytic_deriv {F : ℂ → ℂ}
    (hF : ∀ᶠ z in Bornology.cobounded ℂ, DifferentiableAt ℂ F z)
    (ht : Tendsto (fun z => F z - z) (Bornology.cobounded ℂ) (𝓝 0)) :
    AnalyticAt ℂ (principalInversionGerm F) 0 ∧
      HasDerivAt (principalInversionGerm F) 1 0 := by
  have hR := invertedPrincipalRemainder_analytic hF ht
  have hden : 1 + (0 : ℂ) * invertedPrincipalRemainder F 0 ≠ 0 := by simp
  rw [principalInversionGerm_eq]
  constructor
  · exact analyticAt_id.div (analyticAt_const.add (analyticAt_id.mul hR)) hden
  · have hd := (hasDerivAt_id (0 : ℂ)).fun_div
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add ((hasDerivAt_id (0 : ℂ)).fun_mul hR.differentiableAt.hasDerivAt)) hden
    simpa only [id_eq, zero_mul, add_zero, mul_one, sub_zero, one_pow, div_one] using hd
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PrincipalSphereCharts ===
section
open Set Filter Function
open scoped Topology ContDiff OnePoint
noncomputable section
namespace CircleDomainRigidity
lemma sphereLocalMap_onePointCongr_infty (F : ℂ ≃ₜ ℂ) :
    sphereLocalMap F.onePointCongr OnePoint.infty = principalInversionGerm F := by
  funext w
  by_cases hw : w = 0
  · subst w
    simp [sphereLocalMap, principalInversionGerm, Homeomorph.onePointCongr_apply,
      chart, chartSymm, sphereInv, finiteCoord]
  · simp only [principalInversionGerm, Function.update_of_ne hw]
    simp only [sphereLocalMap, Homeomorph.onePointCongr_apply, OnePoint.map_infty, OnePoint.map_some, chart_infty_apply,
      chartSymm, ite_true, sphereInv, OnePoint.elim_some, hw, ite_false]
    exact finiteCoord_sphereInv_coe _
lemma analyticAt_inverse_sphereLocalMap_infty
    (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty = OnePoint.infty)
    (ha : AnalyticAt ℂ (sphereLocalMap e OnePoint.infty) 0)
    (hd : deriv (sphereLocalMap e OnePoint.infty) 0 ≠ 0) :
    AnalyticAt ℂ (sphereLocalMap e.symm OnePoint.infty) 0 := by
  have hei : e.symm OnePoint.infty = OnePoint.infty := by
    apply e.injective
    rw [e.apply_symm_apply, he]
  have hzero : sphereLocalMap e OnePoint.infty 0 = 0 := by
    simp [sphereLocalMap, he, chartSymm, sphereInv, finiteCoord]
  have ht : Tendsto (fun z : ℂ => e (chartSymm OnePoint.infty z)) (𝓝 0) (𝓝 (OnePoint.infty : Sphere)) := by
    have hc : ContinuousAt (fun z : ℂ => e (chartSymm OnePoint.infty z)) 0 :=
      e.continuous.continuousAt.comp (continuous_chartSymm OnePoint.infty).continuousAt
    simpa [chartSymm, sphereInv, he] using hc.tendsto
  have hinv : (sphereLocalMap e.symm OnePoint.infty ∘ sphereLocalMap e OnePoint.infty) =ᶠ[𝓝 0] id := by
    filter_upwards [ht.eventually (eventually_chartSymm_chart OnePoint.infty)] with z hz
    change chart (e.symm OnePoint.infty) (e.symm (chartSymm OnePoint.infty
      (chart (e OnePoint.infty) (e (chartSymm OnePoint.infty z))))) = z
    rw [he, hz, e.symm_apply_apply, hei, chart_chartSymm]
  have hcomp : AnalyticAt ℂ (sphereLocalMap e.symm OnePoint.infty ∘ sphereLocalMap e OnePoint.infty) 0 :=
    analyticAt_id.congr hinv.symm
  simpa only [hzero] using (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp hcomp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlaneHomeomorphFromSphere ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def spherePlaneMap (e : Sphere ≃ₜ Sphere) (_he : e OnePoint.infty=OnePoint.infty) (z : ℂ) : ℂ :=
  finiteCoord (e (z : Sphere))
lemma spherePlaneMap_finite (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) (z : ℂ) :
    e (z : Sphere)≠OnePoint.infty := by
  intro h
  exact OnePoint.coe_ne_infty z (e.injective (h.trans he.symm))
lemma coe_spherePlaneMap (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) (z : ℂ) :
    (spherePlaneMap e he z : Sphere)=e (z : Sphere) :=
  CannonMobius.coe_coordinate (spherePlaneMap_finite e he z)
lemma spherePlaneMap_continuous (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) :
    Continuous (spherePlaneMap e he) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (CannonMobius.continuousAt_coordinate (spherePlaneMap_finite e he z)).comp_of_eq
    ((e.continuous.comp OnePoint.continuous_coe).continuousAt) rfl
lemma sphereHomeomorph_symm_infty (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) :
    e.symm OnePoint.infty=OnePoint.infty := by
  apply e.injective
  rw [e.apply_symm_apply,he]
public def spherePlaneHomeomorph (e : Sphere ≃ₜ Sphere) (he : e OnePoint.infty=OnePoint.infty) : ℂ ≃ₜ ℂ where
  toFun := spherePlaneMap e he
  invFun := spherePlaneMap e.symm (sphereHomeomorph_symm_infty e he)
  left_inv := by
    intro z
    apply OnePoint.coe_injective
    rw [coe_spherePlaneMap,coe_spherePlaneMap,e.symm_apply_apply]
  right_inv := by
    intro z
    apply OnePoint.coe_injective
    rw [coe_spherePlaneMap,coe_spherePlaneMap,e.apply_symm_apply]
  continuous_toFun := spherePlaneMap_continuous e he
  continuous_invFun := spherePlaneMap_continuous e.symm _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectedSphereNormalization ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
public def reflectedSphere (D : AnalyticReflectionData C) (i : I) : Sphere ≃ₜ Sphere :=
  D.principal.onePointCongr.symm.trans
    ((roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i)).trans
      (D.principal.onePointCongr.trans Complex.conjCLE.toHomeomorph.onePointCongr))
lemma reflectedSphere_pole (D : AnalyticReflectionData C) (i : I) :
    D.reflectedSphere i (D.principal (D.center i) : Sphere)=OnePoint.infty := by
  change Complex.conjCLE.toHomeomorph.onePointCongr (D.principal.onePointCongr
    (roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i)
      (D.principal.onePointCongr.symm (D.principal (D.center i) : Sphere))))=_
  change Complex.conjCLE.toHomeomorph.onePointCongr (D.principal.onePointCongr
    (roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i)
      (D.principal.symm (D.principal (D.center i)) : Sphere)))=_
  rw [D.principal.symm_apply_apply,roundDiskReflection_center]
  rfl
lemma reflectedSphere_infty (D : AnalyticReflectionData C) (i : I) :
    D.reflectedSphere i OnePoint.infty=(star (D.principal (D.center i)) : ℂ) := by
  change Complex.conjCLE.toHomeomorph.onePointCongr (D.principal.onePointCongr
    (roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i) OnePoint.infty))=_
  rw [roundDiskReflection_infty]
  rfl
lemma reflectedSphere_coe (D : AnalyticReflectionData C) (i : I) {z : ℂ}
    (hz : z≠D.principal (D.center i)) :
    D.reflectedSphere i (z : Sphere)=(D.reflectedLimit i z : Sphere) := by
  have hi : D.principal.symm z≠D.center i := by
    intro h
    exact hz ((D.principal.apply_symm_apply z).symm.trans (congrArg D.principal h))
  change Complex.conjCLE.toHomeomorph.onePointCongr (D.principal.onePointCongr
    (roundDiskReflection (D.center i) (D.radius i) (D.radius_pos i)
      (D.principal.symm z : Sphere)))=_
  rw [roundDiskReflection_coe (D.center i) (D.radius_pos i) hi]
  rfl
public def poleParameter (D : AnalyticReflectionData C) (i : I) : Sphere ≃ₜ Sphere :=
  CannonMobius.inversion.trans (affineSphere 1 (D.principal (D.center i)) one_ne_zero)
lemma poleParameter_infty (D : AnalyticReflectionData C) (i : I) :
    D.poleParameter i OnePoint.infty=(D.principal (D.center i) : Sphere) := by
  change affineSphere 1 _ one_ne_zero (CannonMobius.inversion OnePoint.infty)=_
  rw [show CannonMobius.inversion OnePoint.infty=(0:ℂ) from CannonMobius.inv_infty,affineSphere_coe]
  simp
lemma poleParameter_zero (D : AnalyticReflectionData C) (i : I) :
    D.poleParameter i (0:ℂ)=OnePoint.infty := by
  change affineSphere 1 _ one_ne_zero (CannonMobius.inversion (0:ℂ))=_
  rw [show CannonMobius.inversion (0:ℂ)=OnePoint.infty from CannonMobius.inv_zero]
  rfl
lemma poleParameter_coe (D : AnalyticReflectionData C) (i : I) {z : ℂ} (hz : z≠0) :
    D.poleParameter i (z : Sphere)=(D.principal (D.center i)+z⁻¹ : ℂ) := by
  change affineSphere 1 _ one_ne_zero (CannonMobius.inversion (z : Sphere))=_
  rw [show CannonMobius.inversion (z : Sphere)=(z⁻¹ : ℂ) from CannonMobius.inv_coe hz,
    affineSphere_coe]
  simp [add_comm]
lemma poleNormalized_fixes_infty (D : AnalyticReflectionData C) (i : I) :
    (D.poleParameter i |>.trans (D.reflectedSphere i)) OnePoint.infty=OnePoint.infty := by
  change D.reflectedSphere i (D.poleParameter i OnePoint.infty)=_
  rw [D.poleParameter_infty,D.reflectedSphere_pole]
public def poleNormalized (D : AnalyticReflectionData C) (i : I) : ℂ ≃ₜ ℂ :=
  spherePlaneHomeomorph ((D.poleParameter i).trans (D.reflectedSphere i))
    (D.poleNormalized_fixes_infty i)
lemma poleNormalized_zero (D : AnalyticReflectionData C) (i : I) :
    D.poleNormalized i 0=star (D.principal (D.center i)) := by
  apply OnePoint.coe_injective
  rw [show (D.poleNormalized i 0 : Sphere)=D.reflectedSphere i (D.poleParameter i (0:ℂ)) from
    coe_spherePlaneMap _ (D.poleNormalized_fixes_infty i) 0,D.poleParameter_zero,D.reflectedSphere_infty]
lemma poleNormalized_coe (D : AnalyticReflectionData C) (i : I) {z : ℂ} (hz : z≠0) :
    D.poleNormalized i z=D.reflectedLimit i (D.principal (D.center i)+z⁻¹) := by
  apply OnePoint.coe_injective
  rw [show (D.poleNormalized i z : Sphere)=D.reflectedSphere i (D.poleParameter i (z : Sphere)) from
    coe_spherePlaneMap _ (D.poleNormalized_fixes_infty i) z,D.poleParameter_coe i hz,D.reflectedSphere_coe i]
  exact add_ne_left.mpr (inv_ne_zero hz)
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereLocalMapContinuity ===
section
open Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma continuousAt_sphereLocalMap {f : Sphere → Sphere} {p : Sphere}
    (hf : ContinuousAt f p) :
    ContinuousAt (sphereLocalMap f p) (chart p p) := by
  have hfc : ContinuousAt f (chartSymm p (chart p p)) := by
    rwa [chartSymm_chart_self]
  have hc : ContinuousAt (fun z => chartTransform (f p) (f (chartSymm p z)))
      (chart p p) :=
    (chartTransform (f p)).continuous.continuousAt.comp
      (hfc.comp (continuous_chartSymm p).continuousAt)
  have hn : chartTransform (f p) (f (chartSymm p (chart p p))) ≠ OnePoint.infty := by
    rw [chartSymm_chart_self]
    exact chartTransform_center_ne_infty _
  have hh := (CannonMobius.continuousAt_coordinate hn).comp_of_eq hc rfl
  change ContinuousAt (fun z => chart (f p) (f (chartSymm p z))) (chart p p)
  simp_rw [chart_eq_coordinate_transform]
  simpa only [Function.comp_def, chart_eq_coordinate_transform] using hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereLocalMapInjective ===
section
open Set Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def sphereLocalMapRegion (e : Sphere ≃ₜ Sphere) (p : Sphere) : Set ℂ :=
  {z | chartTransform (e p) (e (chartSymm p z)) ≠ OnePoint.infty}
lemma isOpen_sphereLocalMapRegion (e : Sphere ≃ₜ Sphere) (p : Sphere) :
    IsOpen (sphereLocalMapRegion e p) := by
  exact isOpen_compl_singleton.preimage
    ((chartTransform (e p)).continuous.comp (e.continuous.comp (continuous_chartSymm p)))
lemma center_mem_sphereLocalMapRegion (e : Sphere ≃ₜ Sphere) (p : Sphere) :
    chart p p ∈ sphereLocalMapRegion e p := by
  change chartTransform (e p) (e (chartSymm p (chart p p))) ≠ OnePoint.infty
  rw [chartSymm_chart_self]
  exact chartTransform_center_ne_infty _
lemma sphereLocalMap_injOn (e : Sphere ≃ₜ Sphere) (p : Sphere) :
    InjOn (sphereLocalMap e p) (sphereLocalMapRegion e p) := by
  intro z hz w hw heq
  have hz' := chartSymm_chart_of_ne (e p) (e (chartSymm p z)) hz
  have hw' := chartSymm_chart_of_ne (e p) (e (chartSymm p w)) hw
  have hh := congrArg (chartSymm (e p)) heq
  change chartSymm (e p) (chart (e p) (e (chartSymm p z))) =
    chartSymm (e p) (chart (e p) (e (chartSymm p w))) at hh
  rw [hz', hw'] at hh
  have hc := congrArg (chart p) (e.injective hh)
  simpa only [chart_chartSymm] using hc
lemma sphereLocalMap_deriv_ne_zero (e : Sphere ≃ₜ Sphere) (p : Sphere)
    (ha : AnalyticAt ℂ (sphereLocalMap e p) (chart p p)) :
    deriv (sphereLocalMap e p) (chart p p) ≠ 0 := by
  have hd := Complex.analyticAt_iff_eventually_differentiableAt.mp ha
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp hd
  apply holomorphicInjOn_deriv_ne_zero
    (hVo.inter (isOpen_sphereLocalMapRegion e p))
    (fun z hz => (hV hz.1).differentiableWithinAt)
    ((sphereLocalMap_injOn e p).mono inter_subset_right)
    ⟨hpV, center_mem_sphereLocalMapRegion e p⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ExteriorHomeomorphGerm ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exterior_homeomorph_inversion_analytic (F : ℂ ≃ₜ ℂ)
    (hF : ∀ᶠ z in Bornology.cobounded ℂ, DifferentiableAt ℂ (F : ℂ → ℂ) z) :
    AnalyticAt ℂ (principalInversionGerm F) 0 := by
  have hc := continuousAt_sphereLocalMap
    (f := (F.onePointCongr : Sphere → Sphere)) (p := OnePoint.infty)
    F.onePointCongr.continuous.continuousAt
  rw [sphereLocalMap_onePointCongr_infty, chart_infty_self] at hc
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
  have hn : ∀ᶠ z in Bornology.cobounded ℂ, F z ≠ 0 := by
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [(isCompact_singleton : IsCompact ({F.symm 0} : Set ℂ)).compl_mem_cocompact]
      with z hz
    intro hzero
    apply hz
    exact F.injective (hzero.trans (F.apply_symm_apply 0).symm)
  have hd := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).eventually (hF.and hn)
  filter_upwards [hd, self_mem_nhdsWithin] with w hw hw0
  have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) w := differentiableAt_inv hw0
  have hcomp := (hw.1.comp w hi).inv hw.2
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
  exact Function.update_of_ne hz _ _
lemma exterior_homeomorph_conformalAt_infty (F : ℂ ≃ₜ ℂ)
    (hF : ∀ᶠ z in Bornology.cobounded ℂ, DifferentiableAt ℂ (F : ℂ → ℂ) z) :
    IsConformalAt F.onePointCongr OnePoint.infty := by
  have ha : AnalyticAt ℂ (sphereLocalMap F.onePointCongr OnePoint.infty)
      (chart OnePoint.infty OnePoint.infty) := by
    rw [sphereLocalMap_onePointCongr_infty, chart_infty_self]
    exact exterior_homeomorph_inversion_analytic F hF
  refine ⟨F.onePointCongr.continuous.continuousAt, _,
    sphereLocalMap_deriv_ne_zero F.onePointCongr OnePoint.infty ha, ?_⟩
  change HasDerivAt (sphereLocalMap F.onePointCongr OnePoint.infty)
    (deriv (sphereLocalMap F.onePointCongr OnePoint.infty) (chart OnePoint.infty OnePoint.infty))
    (chart OnePoint.infty OnePoint.infty)
  exact ha.differentiableAt.hasDerivAt
lemma exterior_homeomorph_conformalOn (F : ℂ ≃ₜ ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hF : ∀ z ∉ K, DifferentiableAt ℂ (F : ℂ → ℂ) z) :
    IsConformalOn F.onePointCongr (((↑) : ℂ → Sphere) '' K)ᶜ := by
  have hdiff : DifferentiableOn ℂ (F : ℂ → ℂ) Kᶜ :=
    fun z hz => (hF z hz).differentiableWithinAt
  intro p hp
  cases p using OnePoint.rec with
  | infty =>
    apply exterior_homeomorph_conformalAt_infty F
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [hK.compl_mem_cocompact] with z hz
    exact hF z hz
  | coe z =>
    have hz : z ∉ K := by
      intro hz
      exact hp (mem_image_of_mem _ hz)
    refine ⟨F.onePointCongr.continuous.continuousAt, deriv F z,
      holomorphicHomeomorph_deriv_ne_zero F hK.isClosed.isOpen_compl hdiff hz, ?_⟩
    have heq : sphereLocalMap F.onePointCongr (z : Sphere) = F := by
      funext w
      simp [sphereLocalMap, Homeomorph.onePointCongr_apply, chart, chartSymm, finiteCoord]
    change HasDerivAt (sphereLocalMap F.onePointCongr (z : Sphere)) (deriv F z)
      (chart (z : Sphere) (z : Sphere))
    rw [heq, chart_coe_self]
    exact (hF z hz).hasDerivAt
lemma exterior_homeomorph_principal_normalization (F : ℂ ≃ₜ ℂ)
    (hF : ∀ᶠ z in Bornology.cobounded ℂ, DifferentiableAt ℂ (F : ℂ → ℂ) z) :
    ∃ (a b : ℂ) (ha : a ≠ 0),
      IsPrincipalNormalized (affineSphere a b ha ∘ F.onePointCongr) := by
  rw [Metric.cobounded_eq_cocompact] at hF
  obtain ⟨K, hK, hKF⟩ := Filter.mem_cocompact.mp hF
  have hU : IsOpen ((((↑) : ℂ → Sphere) '' K)ᶜ) :=
    (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hi : OnePoint.infty ∈ ((((↑) : ℂ → Sphere) '' K)ᶜ) := by simp
  exact principal_normalize_at_infty hU (exterior_homeomorph_conformalOn F hK hKF)
    F.onePointCongr.injective.injOn hi rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.EntireHomeomorphAffine ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma entire_homeomorph_affine (F : ℂ ≃ₜ ℂ) (hF : Differentiable ℂ (F : ℂ → ℂ)) :
    ∃a b : ℂ,a≠0 ∧ ∀z,F z=a*z+b := by
  obtain ⟨a,b,ha,hp⟩ := exterior_homeomorph_principal_normalization F (.of_forall hF)
  have ht := principal_remainder_tendsto_zero hp.2
  have he : Tendsto (fun z => a*F z+b-z) (cocompact ℂ) (𝓝 0) := by
    rw [←Metric.cobounded_eq_cocompact]
    simpa only [comp_apply,Homeomorph.onePointCongr_apply,OnePoint.map_some,affineSphere_coe,finiteCoord_coe] using ht
  have hd : Differentiable ℂ (fun z => a*F z+b-z) := by fun_prop
  have hz (z : ℂ) := hd.apply_eq_of_tendsto_cocompact z he
  refine ⟨a⁻¹,-b/a,inv_ne_zero ha,?_⟩
  intro z
  have hh := hz z
  field_simp
  linear_combination hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectedFractionalLinear ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma poleNormalized_differentiableAt_ne_zero (D : AnalyticReflectionData C) (i : I)
    {z : ℂ} (hz : z≠0) : DifferentiableAt ℂ (D.poleNormalized i : ℂ → ℂ) z := by
  have hp : D.principal (D.center i)+z⁻¹ ∈ ({D.principal (D.center i)}ᶜ : Set ℂ) := by
    exact add_ne_left.mpr (inv_ne_zero hz)
  have hd := ((D.reflectedLimit_holomorphic i _ hp).differentiableAt
    (isOpen_compl_singleton.mem_nhds hp)).comp z
      ((differentiableAt_const (D.principal (D.center i))).add (differentiableAt_inv hz))
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact D.poleNormalized_coe i hw
lemma poleNormalized_holomorphic (D : AnalyticReflectionData C) (i : I) :
    Differentiable ℂ (D.poleNormalized i : ℂ → ℂ) := by
  have hzero : AnalyticAt ℂ (D.poleNormalized i : ℂ → ℂ) 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      (D.poleNormalized i).continuous.continuousAt
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact D.poleNormalized_differentiableAt_ne_zero i hz
  intro z
  by_cases hz : z=0
  · subst z
    exact hzero.differentiableAt
  · exact D.poleNormalized_differentiableAt_ne_zero i hz
lemma reflectedLimit_fractional_linear (D : AnalyticReflectionData C) (i : I) :
    ∃A : ℂ,A≠0 ∧ ∀z : ℂ,z≠D.principal (D.center i) →
      D.reflectedLimit i z=star (D.principal (D.center i))+A/(z-D.principal (D.center i)) := by
  obtain ⟨A,b,hA,hf⟩ := entire_homeomorph_affine (D.poleNormalized i)
    (D.poleNormalized_holomorphic i)
  have hb : b=star (D.principal (D.center i)) := by
    have h := hf 0
    simpa only [mul_zero,zero_add,D.poleNormalized_zero i] using h.symm
  refine ⟨A,hA,?_⟩
  intro z hz
  have hw : (z-D.principal (D.center i))⁻¹≠0 := inv_ne_zero (sub_ne_zero.mpr hz)
  have h := D.poleNormalized_coe i hw
  rw [inv_inv,add_sub_cancel] at h
  rw [←h,hf,hb,div_eq_mul_inv,add_comm]
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleFixedEquation ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
lemma fractional_fixed_iff {a A z : ℂ} (hz : z≠a) :
    star a+A/(z-a)=star z ↔ A=((‖z-a‖^2 : ℝ) : ℂ) := by
  have hn : z-a≠0 := sub_ne_zero.mpr hz
  have hm : star (z-a)*(z-a)=((‖z-a‖^2 : ℝ) : ℂ) := by
    simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.conj_mul' (z-a)
  constructor
  · intro h
    have hd : A/(z-a)=star (z-a) := by rw [star_sub]; linear_combination h
    exact ((div_eq_iff hn).mp hd).trans hm
  · intro h
    have hd : A/(z-a)=star (z-a) := (div_eq_iff hn).mpr (h.trans hm.symm)
    rw [hd,star_sub]
    ring
lemma roundReflectionPlane_fixed_iff {c z : ℂ} {r : ℝ} (hr : 0<r) (hz : z≠c) :
    roundReflectionPlane c r z=z ↔ z∈sphere c r := by
  have hn : star (z-c)≠0 := star_ne_zero.mpr (sub_ne_zero.mpr hz)
  have hm : (z-c)*star (z-c)=((‖z-c‖^2 : ℝ) : ℂ) := by
    simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' (z-c)
  rw [roundReflectionPlane,mem_sphere,dist_eq_norm]
  constructor
  · intro h
    have hd : (r:ℂ)^2/star (z-c)=z-c := by linear_combination h
    have hs : (r:ℂ)^2=((‖z-c‖^2 : ℝ) : ℂ) := ((div_eq_iff hn).mp hd).trans hm
    have hs' : r^2=‖z-c‖^2 := by exact_mod_cast hs
    nlinarith [norm_nonneg (z-c)]
  · intro h
    have hd : (r:ℂ)^2/star (z-c)=z-c := by
      apply (div_eq_iff hn).mpr
      rw [hm,h]
      simp
    rw [hd,add_sub_cancel]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectedCircleImages ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma reflectedLimit_fixed_iff (D : AnalyticReflectionData C) (i : I) {z : ℂ}
    (hz : z≠D.principal (D.center i)) :
    D.reflectedLimit i z=star z ↔ D.principal.symm z∈sphere (D.center i) (D.radius i) := by
  have hi : D.principal.symm z≠D.center i := by
    intro h
    exact hz ((D.principal.apply_symm_apply z).symm.trans (congrArg D.principal h))
  rw [←roundReflectionPlane_fixed_iff (D.radius_pos i) hi]
  constructor
  · intro h
    have hh : D.principal (roundReflectionPlane (D.center i) (D.radius i)
        (D.principal.symm z))=z := star_injective h
    exact D.principal.injective (hh.trans (D.principal.apply_symm_apply z).symm)
  · intro h
    change star (D.principal (roundReflectionPlane (D.center i) (D.radius i)
      (D.principal.symm z)))=star z
    rw [h,D.principal.apply_symm_apply]
lemma exists_round_boundary_image (D : AnalyticReflectionData C) (i : I) :
    ∃s : ℝ,0<s ∧ D.principal '' sphere (D.center i) (D.radius i)=
      sphere (D.principal (D.center i)) s := by
  obtain ⟨A,_hA,hform⟩ := D.reflectedLimit_fractional_linear i
  let w : ℂ := D.center i+(D.radius i : ℂ)
  have hw : w∈sphere (D.center i) (D.radius i) := by
    simp only [mem_sphere,dist_eq_norm,w,add_sub_cancel_left,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (D.radius_pos i)]
  have hwc : w≠D.center i := by
    intro h
    have h0 : (D.radius i : ℂ)=0 := add_left_cancel (h.trans (add_zero (D.center i)).symm)
    exact (D.radius_pos i).ne' (Complex.ofReal_eq_zero.mp h0)
  let s : ℝ := ‖D.principal w-D.principal (D.center i)‖
  have hs : 0<s := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun h => hwc (D.principal.injective h)))
  have he : A=((s^2 : ℝ) : ℂ) := by
    apply (fractional_fixed_iff (fun h => hwc (D.principal.injective h))).mp
    rw [←hform _ (fun h => hwc (D.principal.injective h))]
    apply (D.reflectedLimit_fixed_iff i (fun h => hwc (D.principal.injective h))).mpr
    simpa only [D.principal.symm_apply_apply] using hw
  refine ⟨s,hs,?_⟩
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    have huc : u≠D.center i := by
      intro h
      subst u
      have h0 : (0:ℝ)=D.radius i := by simpa only [mem_sphere,dist_self] using hu
      exact (D.radius_pos i).ne' h0.symm
    have hn : D.principal u≠D.principal (D.center i) := fun h => huc (D.principal.injective h)
    have hf := (D.reflectedLimit_fixed_iff i hn).mpr
      (by simpa only [D.principal.symm_apply_apply] using hu)
    rw [hform _ hn] at hf
    have he' := (fractional_fixed_iff hn).mp hf
    have hsq : s^2=‖D.principal u-D.principal (D.center i)‖^2 := by
      exact_mod_cast he.symm.trans he'
    rw [mem_sphere,dist_eq_norm]
    nlinarith [norm_nonneg (D.principal u-D.principal (D.center i))]
  · intro hz
    have hn : z≠D.principal (D.center i) := by
      intro h
      subst z
      have h0 : (0:ℝ)=s := by simpa only [mem_sphere,dist_self] using hz
      linarith
    have hz' : ‖z-D.principal (D.center i)‖=s := by simpa only [mem_sphere,dist_eq_norm] using hz
    have hf : D.reflectedLimit i z=star z := by
      rw [hform _ hn]
      apply (fractional_fixed_iff hn).mpr
      rw [hz',he]
    exact ⟨D.principal.symm z,(D.reflectedLimit_fixed_iff i hn).mp hf,
      D.principal.apply_symm_apply z⟩
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HomeomorphRoundDiskImage ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
lemma homeomorph_image_closedBall_of_sphere (F : ℂ ≃ₜ ℂ) {c a : ℂ} {r s : ℝ}
    (hr : 0<r) (hs : 0<s) (hf : F '' sphere c r=sphere a s) :
    F '' closedBall c r=closedBall a s := by
  have hb : F '' ball c r=ball a s := by
    rw [←roundJordanAt_interior a s hs]
    apply open_eq_jordanInterior_of_frontier _ (F.isOpenMap _ isOpen_ball)
      (((isCompact_closedBall c r).image F.continuous).isBounded.subset
        (image_mono ball_subset_closedBall))
      ((nonempty_ball.mpr hr).image F)
    rw [←F.image_frontier,frontier_ball _ hr.ne',hf,roundJordanAt_interior,
        frontier_ball _ hs.ne']
  rw [←closure_ball c hr.ne',F.image_closure,hb,closure_ball a hs.ne']
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.AnalyticRoundCapImages ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma exists_round_cap_images (D : AnalyticReflectionData C) :
    ∃s : I → ℝ,(∀i,0<s i) ∧ ∀i,
      (D.comparison.trans D.principal) '' closure (jordanInterior (C.hole i))=
        closedBall (D.principal (D.center i)) (s i) := by
  choose s hs he using D.exists_round_boundary_image
  refine ⟨s,hs,?_⟩
  intro i
  change (D.principal ∘ D.comparison) '' closure (jordanInterior (C.hole i))=_
  rw [image_comp,D.cap_image]
  exact homeomorph_image_closedBall_of_sphere D.principal (D.radius_pos i) (hs i) (he i)
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.StrongWeightedPullback ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma exists_strong_weighted_pullback (P : ℂ ≃ₜ ℂ)
    (hP : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hPi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    {K : ℝ} (hK : 0≤K)
    (hD : ∀z,‖fderiv ℝ (P : ℂ → ℂ) z‖^2≤K*|(fderiv ℝ (P : ℂ → ℂ) z).det|)
    (e : ℕ → PlaneL2) (he : Tendsto e atTop (𝓝 0)) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧
      ∀n,∀ᵐz ∂volume,q n z=e n (P z)*star (partialZ P z) := by
  let f (n : ℕ) (z : ℂ) := e n (P z)*star (partialZ P z)
  have hh (n : ℕ) := smooth_weighted_L2_pullback P hP hPi hK hD (Lp.memLp (e n)) MeasurableSet.univ
  have hf (n : ℕ) : MemLp (f n) 2 volume := by simpa only [Measure.restrict_univ] using (hh n).1
  let q (n : ℕ) := (hf n).toLp (f n)
  have hb (n : ℕ) : ‖q n‖≤(K+1)*‖e n‖ := by
    have hi := (hh n).2
    have hq : (∫z,‖f n z‖^2)=‖q n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hf n).coeFn_toLp] with z hz
      rw [hz,real_inner_self_eq_norm_sq]
    have heq : (∫z,‖e n z‖^2)=‖e n‖^2 := by
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (.of_forall fun z => (real_inner_self_eq_norm_sq (e n z)).symm)
    have his : ‖q n‖^2≤K*‖e n‖^2 := by
      change (∫z in Set.univ,‖f n z‖^2)≤K*(∫z in P '' Set.univ,‖e n z‖^2) at hi
      simpa only [image_univ,P.surjective.range_eq,Measure.restrict_univ,hq,heq] using hi
    have hk : K≤(K+1)^2 := by nlinarith [sq_nonneg K]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
    rw [mul_pow]
    exact his.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  refine ⟨q,?_,fun n => (hf n).coeFn_toLp⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [norm_zero,mul_zero] using (he.norm.const_mul (K+1))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.PrincipalBeltramiResidual ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma PrincipalSmoothApproximation.exists_strong_beltrami_residual
    {g : PlaneL2} {k R : ℝ} (S : PrincipalSmoothApproximation g k R)
    (μ : ℂ → ℂ) (hμ : MemLp μ 2 volume) (hk : 0≤k)
    (hb : ∀ᵐz ∂volume,‖μ z‖≤k)
    (he : ∀ᵐz ∂volume,g z=μ z*(1+beurling g z)) :
    ∃e : ℕ → PlaneL2,Tendsto e atTop (𝓝 0) ∧
      ∀n,∀ᵐz ∂volume,e n z=partialBar (S.map n) z-μ z*partialZ (S.map n) z := by
  let M := multiplier μ hμ.aestronglyMeasurable hk hb
  let a (n : ℕ) := (S.density n).toLp 2 (μ:=volume)
  let e (n : ℕ) := a n-M (beurling (a n))-hμ.toLp μ
  have ha : Tendsto a atTop (𝓝 g) := S.strong_density
  have hB : Tendsto (fun n => beurling (a n)) atTop (𝓝 (beurling g)) :=
    (beurling.continuous.tendsto g).comp ha
  have hM : Tendsto (fun n => M (beurling (a n))) atTop (𝓝 (M (beurling g))) :=
    (M.continuous.tendsto (beurling g)).comp hB
  have hzero : g-M (beurling g)-hμ.toLp μ=0 := by
    rw [density_operator_equation hμ hk hb g he,sub_self]
  refine ⟨e,?_,?_⟩
  · simpa only [hzero] using (ha.sub hM).sub_const (hμ.toLp μ)
  · intro n
    filter_upwards [Lp.coeFn_sub (a n-M (beurling (a n))) (hμ.toLp μ),
      Lp.coeFn_sub (a n) (M (beurling (a n))),
      multiplier_ae μ hμ.aestronglyMeasurable hk hb (beurling (a n)),
      (S.density n).coeFn_toLp 2 volume,hμ.coeFn_toLp,
      (schwartz_smoothL2 (S.density n)).beurling.representative_ae] with z he' hs hm hd hmu hB'
    change e n z=_
    change beurling (a n) z=smoothBeurling (S.density n) z at hB'
    change M (beurling (a n)) z=μ z*beurling (a n) z at hm
    change a n z=S.density n z at hd
    simp only [Pi.sub_apply] at he' hs
    dsimp only [e]
    rw [he',hs,hm,hd,hmu,hB',(S.partials n z).1,(S.partials n z).2]
    ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.AnalyticStraighteningResidual ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
public def straighteningApproximation (D : AnalyticReflectionData C) (n : ℕ) : ℂ → ℂ :=
  (D.approximation.map (D.limitData.index n)) ∘ D.comparison
lemma exists_straightening_residual (D : AnalyticReflectionData C) :
    ∃q : ℕ → PlaneL2,Tendsto q atTop (𝓝 0) ∧
      ∀n,∀ᵐ(z : ℂ) ∂volume,(z : Sphere)∈C.region →
        partialBar (D.straighteningApproximation n) z=q n z := by
  let μ := fun z : ℂ => D.extension (z : Sphere)
  have hμ : MemLp μ 2 volume := compact_coefficient_memLp
    ((D.extension_measurable.comp OnePoint.continuous_coe.measurable).aestronglyMeasurable)
    (isCompact_closedBall 0 D.supportRadius) D.bound_nonneg
    (fun z => D.extension_bound (z : Sphere)) (fun z hz => D.extension_zero z
      (le_of_lt (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hz)))
  obtain ⟨e,he,her⟩ := D.approximation.exists_strong_beltrami_residual μ hμ D.bound_nonneg
    (.of_forall fun z => D.extension_bound (z : Sphere)) D.density_equation
  let P := D.comparison
  let K := (1+D.bound)/(1-D.bound)
  have hK : 0≤K := div_nonneg (by linarith [D.bound_nonneg]) (by linarith [D.bound_lt_one])
  have hdist := (smooth_beltrami_two_sided_distortion P.symm D.comparison_inverse_smooth
    D.comparison_smooth D.baseCoefficient D.bound_nonneg D.bound_lt_one D.base_bound D.base_equation).2
  obtain ⟨q,hq,hqr⟩ := exists_strong_weighted_pullback P D.comparison_smooth D.comparison_inverse_smooth
    hK hdist e he
  have hPq := differentiable_homeomorph_quasiMeasurePreserving P
    (D.comparison_inverse_smooth.differentiable (by simp))
  refine ⟨q ∘ D.limitData.index,hq.comp D.limitData.index_strict.tendsto_atTop,?_⟩
  intro n
  let j := D.limitData.index n
  filter_upwards [hqr j,hPq.ae (her j)] with z hqz hez hz
  have hbase : D.extension (P z : Sphere)=D.baseCoefficient (P z) :=
    D.extension_base (mem_image_of_mem D.comparison.onePointCongr hz)
  change partialBar (D.approximation.map j ∘ P) z=q j z
  rw [smooth_beltrami_pullback_cancellation P D.comparison_smooth D.comparison_inverse_smooth
    D.baseCoefficient D.base_equation (D.approximation.smooth j |>.differentiable (by simp) (P z))]
  rw [hqz,hez]
  change (partialBar (D.approximation.map j) (P z)-D.baseCoefficient (P z)*
      partialZ (D.approximation.map j) (P z))*star (partialZ P z)=
    (partialBar (D.approximation.map j) (P z)-D.extension (P z : Sphere)*
      partialZ (D.approximation.map j) (P z))*star (partialZ P z)
  rw [hbase]
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.AnalyticStraighteningHolomorphic ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace AnalyticReflectionData
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I}
lemma straighteningApproximation_tendsto (D : AnalyticReflectionData C) :
    TendstoLocallyUniformly D.straighteningApproximation (D.principal ∘ D.comparison) atTop := by
  have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp D.limitData.forward
  exact h.comp D.comparison D.comparison.continuous
lemma straightening_holomorphic (D : AnalyticReflectionData C) :
    DifferentiableOn ℂ (D.principal ∘ D.comparison) ((↑) ⁻¹' C.region) := by
  obtain ⟨q,hq,he⟩ := D.exists_straightening_residual
  apply differentiableOn_of_vanishing_rectangle_errors
    (C.region_open.preimage OnePoint.continuous_coe)
    (fun n => ((D.approximation.smooth _).comp D.comparison_smooth).of_le (by simp))
    D.straighteningApproximation_tendsto
  intro z w hzw
  have hi := tendsto_doubleIntervalIntegral_L2 hq z.re w.re z.im w.im
  apply hi.congr'
  apply Eventually.of_forall
  intro n
  apply (doubleIntervalIntegral_congr_ae z w ?_).symm
  filter_upwards [he n] with p hp hpR
  exact hp (hzw hpR)
end AnalyticReflectionData
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.AnalyticFiniteUniformization ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exists_analytic_finite_uniformization {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (ha : ∀i,IsAnalyticJordanCap (C.hole i)) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f C.region V := by
  obtain ⟨D⟩ := exists_analytic_reflection_data C ha
  obtain ⟨s,hs,hcaps⟩ := D.exists_round_cap_images
  let H : ℂ ≃ₜ ℂ := D.comparison.trans D.principal
  let V : Set Sphere := H.onePointCongr '' C.region
  let K : Set ℂ := ⋃i,closure (jordanInterior (C.hole i))
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_closure_jordanInterior (C.hole i)
  have hr : C.region=(((↑) : ℂ → Sphere) '' K)ᶜ := by
    change (⋃i,((↑) : ℂ → Sphere) '' closure (jordanInterior (C.hole i)))ᶜ=_
    rw [image_iUnion]
  have hconf : IsConformalOn H.onePointCongr C.region := by
    rw [hr]
    apply exterior_homeomorph_conformalOn H hK
    intro z hz
    have hp : (z : Sphere)∈C.region := by
      rw [hr]
      simpa only [mem_compl_iff,OnePoint.coe_injective.mem_set_image] using hz
    exact (D.straightening_holomorphic z hp).differentiableAt
      ((C.region_open.preimage OnePoint.continuous_coe).mem_nhds hp)
  have hcomp : Vᶜ=⋃i,((↑) : ℂ → Sphere) '' closedBall (D.principal (D.center i)) (s i) := by
    have hh := rounding_spherical_exterior_image C H (fun i => D.principal (D.center i)) s hcaps
    change (H.onePointCongr '' C.region)ᶜ=_
    rw [hh,compl_compl]
  have hdisj := rounding_round_disks_disjoint C H (fun i => D.principal (D.center i)) s hcaps
  have hV : IsCircleDomain V := by
    refine ⟨H.onePointCongr.isOpenMap _ C.region_open,
      C.region_connected.image _ H.onePointCongr.continuous.continuousOn,?_⟩
    intro p hp
    have hp' := hp
    rw [hcomp] at hp'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp'
    right
    rw [hcomp,connectedComponentIn_finite_disjoint_closed
      (fun i => ((↑) : ℂ → Sphere) '' closedBall (D.principal (D.center i)) (s i))
      (fun i => ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed)
      (fun i => (convex_closedBall (D.principal (D.center i)) (s i)).isPreconnected.image _
        OnePoint.continuous_coe.continuousOn) hdisj hi]
    exact isRoundClosedDisk_coe_closedBall _ (hs i)
  exact ⟨V,H.onePointCongr,hV,isConformalEquivalence_of_injOn hconf C.region_open
    H.onePointCongr.injective.injOn⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteJordanUniformization ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer FiniteJordanConfiguration
lemma exists_fin_jordan_uniformization (n : ℕ) (C : FiniteJordanConfiguration (Fin n)) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f C.region V := by
  cases n with
  | zero =>
    have he : C.region=univ := by
      change (⋃i : Fin 0,closedTerminalCap (C.hole i))ᶜ=univ
      simp
    rw [he]
    exact circleDomainModel_univ
  | succ m =>
    obtain ⟨V,f,hV,hf⟩ := exists_analytic_finite_uniformization
      (iterate C (cyclicSchedule m) (m+1)) (cyclic_iterate_analytic C le_rfl)
    exact ⟨V,f ∘ cumulativeMap C (cyclicSchedule m) (m+1),hV,
      (cumulativeMap_conformal C (cyclicSchedule m) (m+1)).trans hf⟩
lemma exists_finite_jordan_uniformization {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f C.region V := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let C' : FiniteJordanConfiguration (Fin (Fintype.card I)) :=
    ⟨fun i => C.hole (e.symm i),fun i j hij => C.disjoint (e.symm.injective.ne hij)⟩
  have hreg : C'.region=C.region := by
    have hu : (⋃i,closedTerminalCap (C'.hole i))=⋃i,closedTerminalCap (C.hole i) := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,hi⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨e.symm i,hi⟩
      · intro hp
        obtain ⟨i,hi⟩ := mem_iUnion.mp hp
        apply mem_iUnion.mpr
        refine ⟨e i,?_⟩
        simpa only [C',e.symm_apply_apply] using hi
    exact congrArg compl hu
  obtain ⟨V,f,hV,hf⟩ := exists_fin_jordan_uniformization (Fintype.card I) C'
  exact ⟨V,f,hV,hreg ▸ hf⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FiniteJordanImageUniformization ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma spherePlaneHomeomorph_onePointCongr (e : Sphere ≃ₜ Sphere)
    (he : e OnePoint.infty=OnePoint.infty) :
    (spherePlaneHomeomorph e he).onePointCongr=e := by
  ext p
  cases p using OnePoint.rec with
  | infty => exact he.symm
  | coe z => exact coe_spherePlaneMap e he z
lemma trans_closed_jordan_image (H P : ℂ ≃ₜ ℂ) :
    closure (jordanInterior (H.trans P))=P '' closure (jordanInterior H) := by
  change closure ((P ∘ H) '' _) = P '' closure (H '' _)
  rw [image_comp,P.image_closure]
lemma exists_finite_jordan_image_uniformization {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (e : Sphere ≃ₜ Sphere) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f (e '' C.region) V := by
  let N : Sphere ≃ₜ Sphere := pointToInfinity (e OnePoint.infty)
  let E : Sphere ≃ₜ Sphere := e.trans N
  have hE : E OnePoint.infty=OnePoint.infty := by
    exact pointToInfinity_apply_self (e OnePoint.infty)
  let P : ℂ ≃ₜ ℂ := spherePlaneHomeomorph E hE
  have hP : P.onePointCongr=E := spherePlaneHomeomorph_onePointCongr E hE
  let C' : FiniteJordanConfiguration I := {
    hole := fun i => (C.hole i).trans P
    disjoint := by
      intro i j hij
      change Disjoint (closure (jordanInterior ((C.hole i).trans P)))
        (closure (jordanInterior ((C.hole j).trans P)))
      rw [trans_closed_jordan_image,trans_closed_jordan_image]
      exact (C.disjoint hij).image P.injective.injOn (subset_univ _) (subset_univ _) }
  have hcap (i : I) : E '' closedTerminalCap (C.hole i)=closedTerminalCap (C'.hole i) := by
    rw [←hP,closedTerminalCap,CannonSphereReflection.onePoint_image]
    change ((↑) : ℂ → Sphere) '' (P '' closure (jordanInterior (C.hole i)))=_
    rw [←trans_closed_jordan_image]
    rfl
  have hreg : C'.region=E '' C.region := by
    change (⋃i,closedTerminalCap (C'.hole i))ᶜ=E '' (⋃i,closedTerminalCap (C.hole i))ᶜ
    rw [E.image_compl,image_iUnion]
    simp_rw [hcap]
  have hreg' : C'.region=N '' (e '' C.region) := by
    rw [hreg,image_image]
    rfl
  obtain ⟨V,f,hV,hf⟩ := exists_finite_jordan_uniformization C'
  rw [hreg'] at hf
  exact ⟨V,f ∘ N,hV,(isConformalEquivalence_pointToInfinity (e OnePoint.infty)
    (e '' C.region)).trans hf⟩
lemma uniformize_constructed_finite_completion_after_homeomorphism
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {W : Set Sphere} (e : Sphere ≃ₜ Sphere)
    (hW : W ⊆ openCompletedRegion H) (he : IsConformalOn e W) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ BijOn f (openCompletedRegion H) V ∧ IsConformalOn f W ∧
        IsConformalEquivalence (f ∘ e.symm) (e '' openCompletedRegion H) V := by
  obtain ⟨V,g,hV,hg⟩ := exists_finite_jordan_image_uniformization ⟨H,hd⟩ e
  change IsConformalEquivalence g (e '' openCompletedRegion H) V at hg
  refine ⟨V,g ∘ e,hV,hg.bijOn.comp e.injective.bijOn_image,
    hg.1.comp he (fun p hp => ⟨p,hW hp,rfl⟩),?_⟩
  have heq : (g ∘ e) ∘ e.symm=g := by funext p; simp only [comp_apply,e.apply_symm_apply]
  simpa only [heq] using hg
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ConstructedFiniteModels ===
section
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem finiteJordanModelUniformization : FiniteJordanModelUniformization := by
  intro n H hd e
  exact exists_finite_jordan_image_uniformization ⟨H,hd⟩ e
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MetricBeltramiCoefficient ===
section
open Matrix
open scoped Topology ContDiff NNReal Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def metricBeltramiDenominator (A : PlanarMetric) : ℝ :=
  A 0 0 + A 1 1 + 2 * Real.sqrt A.det
public def metricBeltramiCoefficient (A : PlanarMetric) : ℂ :=
  (⟨A 0 0 - A 1 1, 2 * A 0 1⟩ : ℂ) / (metricBeltramiDenominator A : ℂ)
lemma metricBeltramiDenominator_pos {A : PlanarMetric} (hA : A.PosDef) :
    0 < metricBeltramiDenominator A := by
  have h0 : 0 < A 0 0 := hA.diag_pos
  have h1 : 0 < A 1 1 := hA.diag_pos
  have hs := Real.sqrt_nonneg A.det
  dsimp [metricBeltramiDenominator]
  linarith
lemma metricBeltramiCoefficient_norm_lt_one {A : PlanarMetric} (hA : A.PosDef) :
    ‖metricBeltramiCoefficient A‖ < 1 := by
  have hsym : A 1 0 = A 0 1 := by
    have h := congrFun (congrFun hA.isHermitian.eq (0 : Fin 2)) (1 : Fin 2)
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  have hdet : A.det = A 0 0 * A 1 1 - (A 0 1)^2 := by
    rw [Matrix.det_fin_two, hsym]
    ring
  have hd := metricBeltramiDenominator_pos hA
  have hs := Real.sqrt_pos.2 hA.det_pos
  have hsq := Real.sq_sqrt hA.det_pos.le
  have hid : (A 0 0 - A 1 1)^2 + (2 * A 0 1)^2 =
      (metricBeltramiDenominator A)^2 -
        4 * Real.sqrt A.det * metricBeltramiDenominator A := by
    dsimp [metricBeltramiDenominator]
    rw [hdet] at hsq ⊢
    nlinarith only [hsq]
  have hn : ‖metricBeltramiCoefficient A‖^2 =
      ((A 0 0 - A 1 1)^2 + (2 * A 0 1)^2) /
        (metricBeltramiDenominator A)^2 := by
    rw [metricBeltramiCoefficient, norm_div, div_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.sq_norm]
    simp only [Complex.normSq_apply]
    ring
  have hlt : ‖metricBeltramiCoefficient A‖^2 < 1 := by
    rw [hn, div_lt_one (sq_pos_of_pos hd), hid]
    have hpos := mul_pos hs hd
    nlinarith
  nlinarith [norm_nonneg (metricBeltramiCoefficient A)]
@[simp] lemma metricBeltramiCoefficient_scalar (r : ℝ) :
    metricBeltramiCoefficient (r • (1 : PlanarMetric)) = 0 := by
  unfold metricBeltramiCoefficient
  have hn : (⟨(r • (1 : PlanarMetric)) 0 0 - (r • (1 : PlanarMetric)) 1 1,
      2 * (r • (1 : PlanarMetric)) 0 1⟩ : ℂ) = 0 := by
    apply Complex.ext <;> simp [Matrix.smul_apply]
  rw [hn, zero_div]
lemma contDiff_metricBeltramiCoefficient
    {g : (ℝ × ℝ) → PlanarMetric} (hg : ContDiff ℝ ∞ g)
    (hPD : ∀ x, (g x).PosDef) :
    ContDiff ℝ ∞ (fun x => metricBeltramiCoefficient (g x)) := by
  have hc (i j : Fin 2) : ContDiff ℝ ∞ (fun x => g x i j) := by
    fun_prop
  have hd : ContDiff ℝ ∞ (fun x => (g x).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have hs := hd.sqrt (fun x => (hPD x).det_pos.ne')
  have hden : ContDiff ℝ ∞ (fun x => metricBeltramiDenominator (g x)) :=
    ((hc 0 0).add (hc 1 1)).add (contDiff_const.mul hs)
  have hn : ContDiff ℝ ∞ (fun x => (⟨g x 0 0 - g x 1 1, 2 * g x 0 1⟩ : ℂ)) := by
    have he (x : ℝ × ℝ) : (⟨g x 0 0 - g x 1 1, 2 * g x 0 1⟩ : ℂ) =
        ((g x 0 0 - g x 1 1 : ℝ) : ℂ) + ((2 * g x 0 1 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp_rw [he]
    exact (Complex.ofRealCLM.contDiff.comp ((hc 0 0).sub (hc 1 1))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hc 0 1))).mul contDiff_const)
  have hinv := hden.inv (fun x => (metricBeltramiDenominator_pos (hPD x)).ne')
  simpa only [metricBeltramiCoefficient, div_eq_mul_inv, Function.comp_apply,
    Pi.inv_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv]
    using hn.mul (Complex.ofRealCLM.contDiff.comp hinv)
lemma metricBeltramiCoefficient_compact_support
    {g : (ℝ × ℝ) → PlanarMetric} {R : ℝ}
    (hfar : ∀ x ∉ Metric.closedBall 0 R, ∃ r : ℝ, g x = r • 1) :
    HasCompactSupport (fun x => metricBeltramiCoefficient (g x)) := by
  apply (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hball
  obtain ⟨r, hr⟩ := hfar x hball
  exact hx (by simp only [hr, metricBeltramiCoefficient_scalar])
lemma metricBeltramiCoefficient_uniform_bound
    {g : (ℝ × ℝ) → PlanarMetric} (hg : ContDiff ℝ ∞ g)
    (hPD : ∀ x, (g x).PosDef) {R : ℝ} (hR : 0 < R)
    (hfar : ∀ x ∉ Metric.closedBall 0 R, ∃ r : ℝ, g x = r • 1) :
    ∃ k : ℝ≥0, k < 1 ∧ ∀ x, ‖metricBeltramiCoefficient (g x)‖ ≤ k := by
  have hc := (contDiff_metricBeltramiCoefficient hg hPD).continuous.norm
  have hne : (Metric.closedBall (0 : ℝ × ℝ) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_isMaxOn
    hne hc.continuousOn
  let k : ℝ≥0 := ⟨(‖metricBeltramiCoefficient (g a)‖ + 1) / 2, by positivity⟩
  have hlt := metricBeltramiCoefficient_norm_lt_one (hPD a)
  refine ⟨k, ?_, ?_⟩
  · change (‖metricBeltramiCoefficient (g a)‖ + 1) / 2 < (1 : ℝ)
    linarith
  · intro x
    change ‖metricBeltramiCoefficient (g x)‖ ≤
      (‖metricBeltramiCoefficient (g a)‖ + 1) / 2
    by_cases hx : x ∈ Metric.closedBall 0 R
    · have hb : ‖metricBeltramiCoefficient (g x)‖ ≤
          ‖metricBeltramiCoefficient (g a)‖ := hmax hx
      linarith
    · obtain ⟨r, hr⟩ := hfar x hx
      simp only [hr, metricBeltramiCoefficient_scalar, norm_zero]
      positivity
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MetricBeltramiReconstruction ===
section
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma metricBeltramiCoefficient_reconstruction {A : PlanarMetric} (hA : A.PosDef) :
    let μ := metricBeltramiCoefficient A
    let d := metricBeltramiDenominator A
    A 0 0 = (d / 4) * ((1 + μ.re)^2 + μ.im^2) ∧
    A 1 1 = (d / 4) * ((1 - μ.re)^2 + μ.im^2) ∧
    A 0 1 = (d / 2) * μ.im := by
  have hsym : A 1 0 = A 0 1 := by
    have h := congrFun (congrFun hA.isHermitian.eq (0 : Fin 2)) (1 : Fin 2)
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  have hdet : A.det = A 0 0 * A 1 1 - (A 0 1)^2 := by
    rw [Matrix.det_fin_two, hsym]
    ring
  have hd := metricBeltramiDenominator_pos hA
  have hs : (Real.sqrt A.det)^2 = A 0 0 * A 1 1 - (A 0 1)^2 := by
    rw [Real.sq_sqrt hA.det_pos.le, hdet]
  have hr : (metricBeltramiCoefficient A).re =
      (A 0 0 - A 1 1) / metricBeltramiDenominator A := by
    simp only [metricBeltramiCoefficient, Complex.div_ofReal_re]
  have hi : (metricBeltramiCoefficient A).im =
      (2 * A 0 1) / metricBeltramiDenominator A := by
    simp only [metricBeltramiCoefficient, Complex.div_ofReal_im]
  dsimp only
  rw [hr, hi]
  constructor
  · field_simp [hd.ne']
    dsimp [metricBeltramiDenominator]
    nlinarith only [hs]
  constructor
  · field_simp [hd.ne']
    dsimp [metricBeltramiDenominator]
    nlinarith only [hs]
  · field_simp [hd.ne']
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MetricBeltramiLinear ===
section
open Matrix
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma metric_gram_of_beltrami_linear {A : PlanarMetric} (hA : A.PosDef)
    (L : ℂ →L[ℝ] ℂ) (a : ℂ) (ha : a ≠ 0)
    (hL : ∀ z, L z = a * z + (metricBeltramiCoefficient A * a) * star z) :
    ∃ scale : ℝ, 0 < scale ∧
      (L 1).re^2 + (L 1).im^2 = scale * A 0 0 ∧
      (L Complex.I).re^2 + (L Complex.I).im^2 = scale * A 1 1 ∧
      (L 1).re * (L Complex.I).re + (L 1).im * (L Complex.I).im = scale * A 0 1 ∧
      0 < (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  let μ := metricBeltramiCoefficient A
  have h1 : L 1 = a * (1 + μ) := by rw [hL]; dsimp [μ]; simp; ring
  have hI : L Complex.I = a * (1 - μ) * Complex.I := by
    rw [hL]
    dsimp [μ]
    simp only [Complex.conj_I]
    ring
  have hxx : (L 1).re^2 + (L 1).im^2 =
      ‖a‖^2 * ((1 + μ.re)^2 + μ.im^2) := by
    rw [h1, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
    ring
  have hyy : (L Complex.I).re^2 + (L Complex.I).im^2 =
      ‖a‖^2 * ((1 - μ.re)^2 + μ.im^2) := by
    rw [hI, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    ring
  have hxy : (L 1).re * (L Complex.I).re + (L 1).im * (L Complex.I).im =
      ‖a‖^2 * (2 * μ.im) := by
    rw [h1, hI, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  have hdet : (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im =
      ‖a‖^2 * (1 - ‖μ‖^2) := by
    rw [h1, hI]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  have hd := metricBeltramiDenominator_pos hA
  have ha2 : 0 < ‖a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hr := metricBeltramiCoefficient_reconstruction hA
  change A 0 0 = _ ∧ A 1 1 = _ ∧ A 0 1 = _ at hr
  refine ⟨4 * ‖a‖^2 / metricBeltramiDenominator A, div_pos (by positivity) hd, ?_, ?_, ?_, ?_⟩
  · rw [hxx, hr.1]
    field_simp [hd.ne']
    ring
  · rw [hyy, hr.2.1]
    field_simp [hd.ne']
    ring
  · rw [hxy, hr.2.2]
    field_simp [hd.ne']
    ring
  · rw [hdet]
    apply mul_pos ha2
    have hm : ‖μ‖ < 1 := metricBeltramiCoefficient_norm_lt_one hA
    nlinarith [norm_nonneg μ]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.SmoothMetricCoefficient ===
section
open Set
open scoped Topology ContDiff NNReal Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exists_smooth_metric_coefficient
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g)
    (hPD : ∀ x, (g x).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ x ∉ Metric.closedBall 0 R,
      ∃ r : ℝ, g x = r • 1) :
    ∃ μ : SchwartzMap ℂ ℂ, HasCompactSupport (μ : ℂ → ℂ) ∧
      (∀ z, μ z = metricBeltramiCoefficient (g (Complex.equivRealProdCLM z))) ∧
      ∃ k : ℝ≥0, k < 1 ∧ ∀ z, ‖μ z‖ ≤ k := by
  obtain ⟨R, hR, hfar⟩ := hfar
  let u : ℂ → ℂ := fun z => metricBeltramiCoefficient (g (Complex.equivRealProdCLM z))
  have hu : ContDiff ℝ ∞ u :=
    (contDiff_metricBeltramiCoefficient hg hPD).comp Complex.equivRealProdCLM.contDiff
  have hs : HasCompactSupport u :=
    (metricBeltramiCoefficient_compact_support hfar).comp_homeomorph
      Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨k, hk, hbound⟩ := metricBeltramiCoefficient_uniform_bound hg hPD hR hfar
  exact ⟨hs.toSchwartzMap hu, hs, fun _ => rfl, k, hk,
    fun z => hbound (Complex.equivRealProdCLM z)⟩
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Uniformization.SmoothMetricPlaneModel ===
section
open Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma sphereLocalMap_onePointCongr_coe (F : ℂ ≃ₜ ℂ) (z : ℂ) :
    sphereLocalMap F.onePointCongr (z : Sphere) = F := by
  funext w
  simp [sphereLocalMap, Homeomorph.onePointCongr_apply, chart, chartSymm, finiteCoord]
lemma smooth_metric_plane_model
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g)
    (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R,
      g z = sphericalMetricFactor z • 1) :
    ∃ F : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ (F : ℂ → ℂ) ∧
      ContDiff ℝ ∞ (F.symm : ℂ → ℂ) ∧
      Tendsto (fun z => F z - z) (Filter.cocompact ℂ) (𝓝 0) ∧
      ∀ z : ℂ, IsMetricConformalAt g F.onePointCongr (z : Sphere) := by
  obtain ⟨μ, hμc, hμ, k, hk, hbound⟩ := exists_smooth_metric_coefficient g hg hPD (by
    obtain ⟨R, hR, hout⟩ := hfar
    exact ⟨R, hR, fun z hz => ⟨sphericalMetricFactor z, hout z hz⟩⟩)
  obtain ⟨F, hF, hlim, he, hn⟩ := CannonBeltrami.smooth_beltrami_homeomorph μ hμc
    k.coe_nonneg (by exact_mod_cast hk) hbound
  have hFi := CannonBeltrami.contDiff_symm_beltrami F hF μ
    (fun z => (hbound z).trans_lt (by exact_mod_cast hk)) he hn
  refine ⟨F, hF, hFi, hlim, ?_⟩
  intro z
  have hL (w : ℂ) : fderiv ℝ (F : ℂ → ℂ) z w =
      CannonBeltrami.partialZ F z * w +
        (metricBeltramiCoefficient (g (Complex.equivRealProdCLM z)) *
          CannonBeltrami.partialZ F z) * star w := by
    rw [CannonBeltrami.fderiv_wirtinger, he, hμ]
  obtain ⟨s, hs, hxx, hyy, hxy, hdet⟩ := metric_gram_of_beltrami_linear
    (hPD (Complex.equivRealProdCLM z)) (fderiv ℝ (F : ℂ → ℂ) z)
    (CannonBeltrami.partialZ F z) (hn z) hL
  have hchart : chart (z : Sphere) (z : Sphere) = z := by
    simp [chart, finiteCoord]
  have hmetric : sphereChartMetric g (z : Sphere) = g (Complex.equivRealProdCLM z) := by
    simp [sphereChartMetric, finiteCoord]
  refine ⟨F.onePointCongr.continuous.continuousAt, ?_, ?_⟩
  · rw [sphereLocalMap_onePointCongr_coe]
    exact hF.differentiable (by simp) _
  · simpa only [sphereLocalMap_onePointCongr_coe, hchart, hmetric] using
      (show ∃ s : ℝ, 0 < s ∧
        (fderiv ℝ (F : ℂ → ℂ) z 1).re^2 + (fderiv ℝ (F : ℂ → ℂ) z 1).im^2 =
          s * g (Complex.equivRealProdCLM z) 0 0 ∧
        (fderiv ℝ (F : ℂ → ℂ) z Complex.I).re^2 +
          (fderiv ℝ (F : ℂ → ℂ) z Complex.I).im^2 = s * g (Complex.equivRealProdCLM z) 1 1 ∧
        (fderiv ℝ (F : ℂ → ℂ) z 1).re * (fderiv ℝ (F : ℂ → ℂ) z Complex.I).re +
          (fderiv ℝ (F : ℂ → ℂ) z 1).im * (fderiv ℝ (F : ℂ → ℂ) z Complex.I).im =
            s * g (Complex.equivRealProdCLM z) 0 1 ∧
        0 < (fderiv ℝ (F : ℂ → ℂ) z 1).re * (fderiv ℝ (F : ℂ → ℂ) z Complex.I).im -
          (fderiv ℝ (F : ℂ → ℂ) z Complex.I).re * (fderiv ℝ (F : ℂ → ℂ) z 1).im from
        ⟨s, hs, hxx, hyy, hxy, hdet⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.SmoothMetricUniformizationProof ===
section
open Set Filter Function
open scoped Matrix.Norms.Elementwise Topology ContDiff OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma metric_plane_model_exterior_holomorphic
    {g : (ℝ × ℝ) → PlanarMetric} {F : ℂ ≃ₜ ℂ}
    (hmetric : ∀ z : ℂ, IsMetricConformalAt g F.onePointCongr (z : Sphere))
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R,
      g z = sphericalMetricFactor z • 1) :
    ∀ᶠ z in Bornology.cobounded ℂ, DifferentiableAt ℂ (F : ℂ → ℂ) z := by
  obtain ⟨R, _, hR⟩ := hfar
  have hc : IsCompact (Complex.equivRealProdCLM ⁻¹' Metric.closedBall 0 R) :=
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  rw [Metric.cobounded_eq_cocompact]
  filter_upwards [hc.compl_mem_cocompact] with z hz
  have hg := hR (Complex.equivRealProdCLM z) hz
  have hm := (hmetric z).isConformalAt
    ⟨sphericalMetricFactor (Complex.equivRealProdCLM z), sphericalMetricFactor_pos _, by
      simpa [sphereChartMetric, finiteCoord] using hg⟩
  obtain ⟨_, d, _, hd⟩ := hm
  have hd' : HasDerivAt (F : ℂ → ℂ) d z := by
    change HasDerivAt (sphereLocalMap F.onePointCongr (z : Sphere)) d
      (chart (z : Sphere) (z : Sphere)) at hd
    simpa only [sphereLocalMap_onePointCongr_coe, chart_coe_self] using hd
  exact hd'.differentiableAt
lemma smoothCompactMetricSphereUniformization : SmoothCompactMetricSphereUniformization := by
  intro g hg hPD hfar
  obtain ⟨F, hF, hFi, hlim, hmetric⟩ := smooth_metric_plane_model g hg hPD hfar
  have hhol := metric_plane_model_exterior_holomorphic hmetric hfar
  have hlim' : Tendsto (fun z => F z - z) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using hlim
  obtain ⟨ha, hd⟩ := principalInversionGerm_analytic_deriv hhol hlim'
  have halocal : AnalyticAt ℂ (sphereLocalMap F.onePointCongr ∞) 0 := by
    rwa [sphereLocalMap_onePointCongr_infty]
  have hdlocal : HasDerivAt (sphereLocalMap F.onePointCongr ∞) 1 0 := by
    rwa [sphereLocalMap_onePointCongr_infty]
  have hfix : F.onePointCongr ∞ = (∞ : Sphere) := rfl
  have hai := analyticAt_inverse_sphereLocalMap_infty F.onePointCongr hfix halocal
    (by rw [hdlocal.deriv]; exact one_ne_zero)
  refine ⟨F.onePointCongr, ?_, ?_, ?_⟩
  · intro p
    cases p using OnePoint.rec with
    | infty =>
      have hconf : IsConformalAt F.onePointCongr OnePoint.infty :=
        ⟨F.onePointCongr.continuous.continuousAt, 1, one_ne_zero,
          by
            convert hdlocal using 1 <;> first | rfl | exact chart_infty_self⟩
      exact hconf.isMetricConformalAt_of_scalar (c := 4)
        (by norm_num) (by simp [sphereChartMetric])
    | coe z => exact hmetric z
  · intro p
    cases p using OnePoint.rec with
    | infty => exact ⟨F.onePointCongr.continuous.continuousAt,
        by simpa only [chart_infty_self] using halocal.contDiffAt.restrict_scalars ℝ⟩
    | coe z =>
      refine ⟨F.onePointCongr.continuous.continuousAt, ?_⟩
      rw [sphereLocalMap_onePointCongr_coe, chart_coe_self]
      exact hF.contDiffAt
  · intro p
    cases p using OnePoint.rec with
    | infty => exact ⟨F.onePointCongr.symm.continuous.continuousAt,
        by simpa only [chart_infty_self] using hai.contDiffAt.restrict_scalars ℝ⟩
    | coe z =>
      refine ⟨F.onePointCongr.symm.continuous.continuousAt, ?_⟩
      change ContDiffAt ℝ (↑(⊤ : ENat)) (sphereLocalMap F.symm.onePointCongr (z : Sphere))
        (chart (z : Sphere) (z : Sphere))
      rw [sphereLocalMap_onePointCongr_coe, chart_coe_self]
      exact hFi.contDiffAt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Theorems ===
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
theorem koebeCircleDomainConjecture_of_finite_circle_uniformization
    (hfinite : FiniteCircleUniformization)
    : KoebeCircleDomainConjecture := by
  have hsch : PlanarSchoenflies := planarSchoenflies
  have hcompact : SmoothCompactMetricSphereUniformization := smoothCompactMetricSphereUniformization
  exact koebeCircleDomainConjecture_of_constructed_quotient (unitDiskAlternatingContinua hsch) planarLipschitzFiberCoarea weightedPlanarScalarCoarea finiteTorusAnalyticMeasurability
    smoothPlanarSard hsch (unitDiskCrosscutSeparation hsch) (smoothRegularJordanCollars unorientedFiniteCircleGreenFormula) borelPathRelationSelection unorientedFiniteCircleGreenFormula (exteriorCoefficientAreaTheorem hsch unorientedFiniteCircleGreenFormula) hcompact (finiteCircleUniformization_jordanModels hfinite) montelExhaustion
    hurwitzUnivalentLimit hurwitzZeroFreeLimit (by
      intro C hC hLC
      let : CompactSpace C := isCompact_iff_compactSpace.mp hC
      let : LocallyConnectedSpace C := hLC
      exact hasSimpleArcsInConnectedOpens_compact_metric C) (by intros; exact standardBorelProbabilityLaws _) (polishProbabilityLaws _) (by intros; exact measureImageDuality _ _) (by intros; exact measurePlanLifting _ _)
theorem koebeCircleDomainConjecture_of_remaining_published_inputs
    (_hmoore : MooreSphereDecomposition) (hfinite : FiniteCircleUniformization) :
    KoebeCircleDomainConjecture :=
  koebeCircleDomainConjecture_of_finite_circle_uniformization hfinite
theorem circleDomainRemovabilityRigidity_of_remaining_published_inputs
    (hfinite : FiniteCircleUniformization)
    : CircleDomainRemovabilityRigidity := by
  have hsch : PlanarSchoenflies := planarSchoenflies
  have hcompact : SmoothCompactMetricSphereUniformization := smoothCompactMetricSphereUniformization
  exact circleDomainRemovabilityRigidity_of_scalar_solver planarMaximalL2 principalConductivityScalarSolver principalRealBeltrami planarSobolevCoarea (unitDiskAlternatingContinua hsch)
    planarLipschitzFiberCoarea weightedPlanarScalarCoarea finiteTorusAnalyticMeasurability smoothPlanarSard hsch (unitDiskCrosscutSeparation hsch) (smoothRegularJordanCollars unorientedFiniteCircleGreenFormula) borelPathRelationSelection unorientedFiniteCircleGreenFormula (exteriorCoefficientAreaTheorem hsch unorientedFiniteCircleGreenFormula) hcompact (finiteCircleUniformization_jordanModels hfinite)
    montelExhaustion hurwitzUnivalentLimit hurwitzZeroFreeLimit (by
      intro C hC hLC
      let : CompactSpace C := isCompact_iff_compactSpace.mp hC
      let : LocallyConnectedSpace C := hLC
      exact hasSimpleArcsInConnectedOpens_compact_metric C) (by intros; exact standardBorelProbabilityLaws _) (polishProbabilityLaws _) (by intros; exact measureImageDuality _ _) (by intros; exact measurePlanLifting _ _) (exteriorOmittedAreaTheorem hsch unorientedFiniteCircleGreenFormula)
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem koebeCircleDomainConjecture
    : KoebeCircleDomainConjecture := by
  let : MeasurableSpace C(PathTime, Sphere) := borel _
  let : BorelSpace C(PathTime, Sphere) := ⟨rfl⟩
  have hsch : PlanarSchoenflies := planarSchoenflies
  have hcompact : SmoothCompactMetricSphereUniformization := smoothCompactMetricSphereUniformization
  exact koebeCircleDomainConjecture_of_constructed_quotient (unitDiskAlternatingContinua hsch) planarLipschitzFiberCoarea weightedPlanarScalarCoarea finiteTorusAnalyticMeasurability
    smoothPlanarSard hsch (unitDiskCrosscutSeparation hsch) (smoothRegularJordanCollars unorientedFiniteCircleGreenFormula) borelPathRelationSelection unorientedFiniteCircleGreenFormula (exteriorCoefficientAreaTheorem hsch unorientedFiniteCircleGreenFormula) hcompact finiteJordanModelUniformization montelExhaustion
    hurwitzUnivalentLimit hurwitzZeroFreeLimit (by
      intro C hC hLC
      let : CompactSpace C := isCompact_iff_compactSpace.mp hC
      let : LocallyConnectedSpace C := hLC
      exact hasSimpleArcsInConnectedOpens_compact_metric C) (by intros; exact standardBorelProbabilityLaws _) (polishProbabilityLaws _) (by intros; exact measureImageDuality _ _) (by intros; exact measurePlanLifting _ _)
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem finiteCircleUniformization : FiniteCircleUniformization := by
  intro U hU hconn _ _
  exact koebeCircleDomainConjecture U hU hconn
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem circleDomainRemovabilityRigidity : CircleDomainRemovabilityRigidity := by
  let : MeasurableSpace C(PathTime, Sphere) := borel _
  let : BorelSpace C(PathTime, Sphere) := ⟨rfl⟩
  exact circleDomainRemovabilityRigidity_of_remaining_published_inputs finiteCircleUniformization
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Main ===
section
open Set CircleDomainRigidity
noncomputable section
namespace Problem047
theorem koebe_circle_domain :
    ∀ U : Set Sphere, IsOpen U → IsConnected U →
      ∃ (V : Set Sphere) (f : Sphere → Sphere),
        IsCircleDomain V ∧ IsConformalEquivalence f U V :=
  CircleDomainRigidity.koebeCircleDomainConjecture
theorem removability_implies_rigidity :
    ∀ (U V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain U → IsCircleDomain V →
      IsConformallyRemovable (frontier U) → IsConformalEquivalence f U V →
      ∃ M : Mobius, ∀ p ∈ U, f p = M • p :=
  CircleDomainRigidity.circleDomainRemovabilityRigidity
end Problem047
end
end
end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m31 : Prop := OAI.CircleDomainRigidity.SmoothCompactMetricSphereUniformization
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m31
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → OAI.CD_SM.m23 → OAI.CD_SM.m24 → OAI.CD_SM.m25 → OAI.CD_SM.m26 → OAI.CD_SM.m27 → OAI.CD_SM.m28 → OAI.CD_SM.m29 → OAI.CD_SM.m30 → OAI.CD_SM.m31 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
