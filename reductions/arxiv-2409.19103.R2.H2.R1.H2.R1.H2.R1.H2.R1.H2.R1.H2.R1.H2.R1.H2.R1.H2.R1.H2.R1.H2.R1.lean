import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Probability.GlobalSphericalDensity ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem spherical_weight_sq_le_areaDensity (z : ℂ) :
    (1 / (1 + ‖z‖ ^ 2)) ^ 2 ≤ sphericalAreaDensity z := by
  rw [div_pow, one_pow, sphericalAreaDensity]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
theorem global_spherical_weighted_density_memLp
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (he : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) :
    MemLp (fun z : ℂ => (g (z : Sphere)).toReal / (1 + ‖z‖ ^ 2)) 2 volume := by
  let k : ℂ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2)) * g (z : Sphere)
  have hden (z : ℂ) : 0 ≤ 1 / (1 + ‖z‖ ^ 2) := by positivity
  have hc : Continuous (fun z : ℂ => 1 / (1 + ‖z‖ ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      (fun z => ne_of_gt (by positivity))
  have hk : Measurable k := by
    apply Measurable.mul
    · exact hc.measurable.ennreal_ofReal
    · exact hg.comp OnePoint.continuous_coe.measurable
  have hke : (∫⁻z, k z ^ 2) < ∞ := by
    rw [lintegral_sphericalArea _ (hg.pow_const 2)] at he
    apply lt_of_le_of_lt (lintegral_mono fun z => ?_) he
    dsimp [k]
    rw [mul_pow, ← ENNReal.ofReal_pow (hden z)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (spherical_weight_sq_le_areaDensity z)) le_rfl
  have hm := memLp_two_toReal_of_lintegral_sq_ne_top volume hk hke.ne
  convert hm using 1
  funext z
  dsimp [k]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hden z)]
  simp only [div_eq_mul_inv, one_mul, mul_comm]
theorem global_spherical_weighted_density_memLp_realProd
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (he : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) :
    MemLp (fun p : ℝ × ℝ =>
      (g ((⟨p.1, p.2⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨p.1, p.2⟩ : ℂ)‖ ^ 2))
      2 volume := by
  exact (global_spherical_weighted_density_memLp g hg he).comp_measurePreserving
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
theorem global_spherical_weighted_density_memLp_euclidean
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (he : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) :
    MemLp (fun x : EuclideanPlane =>
      (g ((⟨x 0, x 1⟩ : ℂ) : Sphere)).toReal / (1 + ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2))
      2 volume := by
  exact (global_spherical_weighted_density_memLp_realProd g hg he).comp_measurePreserving
    euclideanPlaneCoordinates_measurePreserving
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LinearChartWeight ===
section
noncomputable section
namespace CircleDomainRigidity
theorem linear_chart_inverse_quadratic_bound
    {v : RoundAmbient} (A : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z : ℂ) :
    16 * ‖A.toContinuousLinearMap‖ / (‖A z‖ ^ 2 + 4) ≤
      (16 * ‖A.toContinuousLinearMap‖ * (1 + ‖A.symm.toContinuousLinearMap‖ ^ 2)) /
        (1 + ‖z‖ ^ 2) := by
  have hlin : ‖z‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A z‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      A.symm.toContinuousLinearMap.le_opNorm (A z)
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hlin 2
  simp only [mul_pow] at hsq
  have hden : 1 + ‖z‖ ^ 2 ≤
      (1 + ‖A.symm.toContinuousLinearMap‖ ^ 2) * (‖A z‖ ^ 2 + 4) := by
    nlinarith [sq_nonneg ‖A.symm.toContinuousLinearMap‖, sq_nonneg ‖A z‖]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ ≤ (16 * ‖A.toContinuousLinearMap‖) *
        ((1 + ‖A.symm.toContinuousLinearMap‖ ^ 2) * (‖A z‖ ^ 2 + 4)) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = _ := by ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.StereographicDerivativeBound ===
section
open Set Function
open scoped RealInnerProductSpace
noncomputable section
namespace CircleDomainRigidity
theorem stereoInvFunAux_eq_centered (v w : RoundAmbient) :
    stereoInvFunAux v w =
      v + (4 / (‖w‖ ^ 2 + 4)) • (w - (2 : ℝ) • v) := by
  have hn : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have h1 : (‖w‖ ^ 2 + 4)⁻¹ * 4 = 4 / (‖w‖ ^ 2 + 4) := by ring
  have h2 : (‖w‖ ^ 2 + 4)⁻¹ * (‖w‖ ^ 2 - 4) =
      1 - (4 / (‖w‖ ^ 2 + 4)) * 2 := by
    field_simp
    ring
  simp only [stereoInvFunAux, smul_add, smul_smul, h1, h2]; module
theorem stereographic_scalar_bound {r : ℝ} (hr : 0 ≤ r) :
    4 / (r ^ 2 + 4) + 8 * r * (r + 2) / (r ^ 2 + 4) ^ 2 ≤
      16 / (r ^ 2 + 4) := by
  have hD : 0 < r ^ 2 + 4 := by positivity
  have hpoly : 4 * (r ^ 2 + 4) + 8 * r * (r + 2) ≤ 16 * (r ^ 2 + 4) := by
    nlinarith [sq_nonneg (r - 2)]
  calc
    _ = (4 * (r ^ 2 + 4) + 8 * r * (r + 2)) / (r ^ 2 + 4) ^ 2 := by
      field_simp
    _ ≤ (16 * (r ^ 2 + 4)) / (r ^ 2 + 4) ^ 2 :=
      (div_le_div_iff_of_pos_right (sq_pos_of_pos hD)).2 hpoly
    _ = _ := by field_simp
theorem stereoInvFunAux_fderiv_apply (v w h : RoundAmbient) :
    (fderiv ℝ (stereoInvFunAux v) w) h =
      (4 / (‖w‖ ^ 2 + 4)) • h -
        (8 * inner ℝ w h / (‖w‖ ^ 2 + 4) ^ 2) • (w - (2 : ℝ) • v) := by
  let D : ℝ := ‖w‖ ^ 2 + 4
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hQ := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const (4 : ℝ)
  have ha : HasFDerivAt (fun z : RoundAmbient => 4 / (‖z‖ ^ 2 + 4))
      ((-8 / D ^ 2) • innerSL ℝ w) w := by
    have h0 := ((hasFDerivAt_inv hD).comp w hQ).const_mul (4 : ℝ)
    have hfe : (fun z : RoundAmbient => 4 / (‖z‖ ^ 2 + 4)) =
        (fun y => 4 * ((fun x => x⁻¹) ∘ fun x => ‖x‖ ^ 2 + 4) y) := by
      funext z; simp only [Function.comp_apply, div_eq_mul_inv]
    have hd0 : ((-8 / D ^ 2) • innerSL ℝ w) =
        (4 : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ (-(D ^ 2)⁻¹)).comp ((2 : ℕ) • innerSL ℝ w)) := by
      ext z
      simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      dsimp [D]; ring
    rw [hfe, hd0]; exact h0
  have hF := (hasFDerivAt_const v w).add
    (ha.smul ((hasFDerivAt_id w).sub_const ((2 : ℝ) • v)))
  have heq : stereoInvFunAux v =
      fun z : RoundAmbient => v + (4 / (‖z‖ ^ 2 + 4)) • (z - (2 : ℝ) • v) :=
    funext (stereoInvFunAux_eq_centered v)
  have hd := hF.fderiv
  change fderiv ℝ (fun z : RoundAmbient =>
    v + (4 / (‖z‖ ^ 2 + 4)) • (z - (2 : ℝ) • v)) w = _ at hd
  rw [heq, hd]
  simp only [zero_add, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
  module
theorem norm_stereoInvFunAux_fderiv_apply (v w h : RoundAmbient) (hv : ‖v‖ ≤ 1) :
    ‖(fderiv ℝ (stereoInvFunAux v) w) h‖ ≤
      (16 / (‖w‖ ^ 2 + 4)) * ‖h‖ := by
  have hD : 0 < ‖w‖ ^ 2 + 4 := by positivity
  have hc : |8 * inner ℝ w h / (‖w‖ ^ 2 + 4) ^ 2| ≤
      8 * ‖w‖ * ‖h‖ / (‖w‖ ^ 2 + 4) ^ 2 := by
    calc
      _ = 8 * |inner ℝ w h| / (‖w‖ ^ 2 + 4) ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hD)]
        norm_num
      _ ≤ 8 * (‖w‖ * ‖h‖) / (‖w‖ ^ 2 + 4) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w h) (by norm_num))
          (sq_nonneg _)
      _ = _ := by ring
  have hvect : ‖w - (2 : ℝ) • v‖ ≤ ‖w‖ + 2 := by
    calc
      _ ≤ ‖w‖ + ‖(2 : ℝ) • v‖ := norm_sub_le _ _
      _ = ‖w‖ + 2 * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
      _ ≤ _ := by linarith
  have hfirst : ‖(4 / (‖w‖ ^ 2 + 4)) • h‖ = (4 / (‖w‖ ^ 2 + 4)) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hD)]
  have hsecond : ‖(8 * inner ℝ w h / (‖w‖ ^ 2 + 4) ^ 2) • (w - (2 : ℝ) • v)‖ ≤
      (8 * ‖w‖ * ‖h‖ / (‖w‖ ^ 2 + 4) ^ 2) * (‖w‖ + 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hc hvect (norm_nonneg _) (by positivity)
  rw [stereoInvFunAux_fderiv_apply]
  calc
    _ ≤ ‖(4 / (‖w‖ ^ 2 + 4)) • h‖ +
        ‖(8 * inner ℝ w h / (‖w‖ ^ 2 + 4) ^ 2) • (w - (2 : ℝ) • v)‖ := norm_sub_le _ _
    _ ≤ (4 / (‖w‖ ^ 2 + 4)) * ‖h‖ +
        (8 * ‖w‖ * ‖h‖ / (‖w‖ ^ 2 + 4) ^ 2) * (‖w‖ + 2) :=
      add_le_add hfirst.le hsecond
    _ = (4 / (‖w‖ ^ 2 + 4) + 8 * ‖w‖ * (‖w‖ + 2) / (‖w‖ ^ 2 + 4) ^ 2) * ‖h‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (stereographic_scalar_bound (norm_nonneg w)) (norm_nonneg h)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SphereChartDerivativeDecay ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
theorem norm_stereoInvFunAux_fderiv (v w : RoundAmbient) (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (stereoInvFunAux v) w‖ ≤ 16 / (‖w‖ ^ 2 + 4) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  exact norm_stereoInvFunAux_fderiv_apply v w h hv
public def linearSphereChartMap (v : RoundAmbient) (A : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) :
    ℂ →L[ℝ] RoundAmbient := (ℝ ∙ v)ᗮ.subtypeL.comp A.toContinuousLinearMap
theorem norm_linearSphereChartMap (v : RoundAmbient) (A : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) :
    ‖linearSphereChartMap v A‖ ≤ ‖A.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (linearSphereChartMap v A)
    (norm_nonneg A.toContinuousLinearMap)
  intro h
  exact A.toContinuousLinearMap.le_opNorm h
theorem linear_stereo_fderiv (v : RoundAmbient) (A : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z : ℂ) :
    fderiv ℝ (fun z : ℂ => stereoInvFunAux v (A z : RoundAmbient)) z =
      (fderiv ℝ (stereoInvFunAux v) (A z : RoundAmbient)).comp (linearSphereChartMap v A) := by
  have hA : HasFDerivAt (fun z : ℂ => (A z : RoundAmbient)) (linearSphereChartMap v A) z :=
    (ℝ ∙ v)ᗮ.subtypeL.hasFDerivAt.comp z A.hasFDerivAt
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) (stereoInvFunAux v) := contDiff_stereoInvFunAux
  have hD : DifferentiableAt ℝ (stereoInvFunAux v) (A z : RoundAmbient) :=
    (hF.differentiable (by simp)).differentiableAt
  have hFD : HasFDerivAt (stereoInvFunAux v)
      (fderiv ℝ (stereoInvFunAux v) (A z : RoundAmbient)) (A z : RoundAmbient) :=
    hD.hasFDerivAt
  have heq := (hFD.comp z hA).fderiv
  exact heq
theorem linear_stereo_derivative_decay
    (v : RoundAmbient) (hv : ‖v‖ ≤ 1) (A : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z : ℂ) :
    ‖fderiv ℝ (fun z : ℂ => stereoInvFunAux v (A z : RoundAmbient)) z‖ ≤
      (16 * ‖A.toContinuousLinearMap‖ * (1 + ‖A.symm.toContinuousLinearMap‖ ^ 2)) /
        (1 + ‖z‖ ^ 2) := by
  rw [linear_stereo_fderiv]
  calc
    _ ≤ ‖fderiv ℝ (stereoInvFunAux v) (A z : RoundAmbient)‖ *
        ‖linearSphereChartMap v A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (16 / (‖A z‖ ^ 2 + 4)) * ‖A.toContinuousLinearMap‖ :=
      mul_le_mul (norm_stereoInvFunAux_fderiv v _ hv) (norm_linearSphereChartMap v A)
        (norm_nonneg _) (by positivity)
    _ = 16 * ‖A.toContinuousLinearMap‖ / (‖A z‖ ^ 2 + 4) := by ring
    _ ≤ _ := linear_chart_inverse_quadratic_bound A z
theorem finite_sphere_chart_derivative_decay :
    ∃C : ℝ, 0 ≤ C ∧ ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2) := by
  classical
  have hlin (v : RoundAmbient) (A : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (hv : ‖v‖ ≤ 1) :
      ∃C : ℝ, 0 ≤ C ∧ ∀z : ℂ,
        ‖fderiv ℝ (fun z : ℂ => stereoInvFunAux v (A z : RoundAmbient)) z‖ ≤
          C / (1 + ‖z‖ ^ 2) :=
    ⟨_, by positivity, linear_stereo_derivative_decay v hv A⟩
  simp only [roundSphereEquiv, onePointEquivSphereOfFinrankEq, Homeomorph.trans_apply,
    Homeomorph.onePointCongr_apply, OnePoint.map_some, onePointHyperplaneHomeoUnitSphere,
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]
  apply hlin
  simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereChartSmallSets ===
section
open Set Metric
open scoped NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem quadratic_weight_compare {x y : ℂ} (hxy : dist x y ≤ 1) :
    1 + ‖x‖ ^ 2 ≤ 3 * (1 + ‖y‖ ^ 2) := by
  have hnorm : ‖x‖ ≤ ‖y‖ + 1 := by
    have hn := norm_sub_norm_le x y
    rw [← dist_eq_norm] at hn
    linarith
  have hs := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
  nlinarith [sq_nonneg (‖y‖ - 1)]
theorem decay_weight_compare {x y : ℂ} (hxy : dist x y ≤ 1) {C : ℝ} (hC : 0 ≤ C) :
    C / (1 + ‖y‖ ^ 2) ≤ 3 * C / (1 + ‖x‖ ^ 2) := by
  have hx : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hy : 0 < 1 + ‖y‖ ^ 2 := by positivity
  apply (div_le_div_iff₀ hy hx).2
  nlinarith [mul_le_mul_of_nonneg_left (quadratic_weight_compare hxy) hC]
theorem finite_sphere_chart_lipschitz_on_small_convex
    {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    {K : Set ℂ} (hK : Convex ℝ K) (hne : K.Nonempty)
    (hdiam : ∀x ∈ K, ∀y ∈ K, dist x y ≤ 1) :
    ∃L : ℝ≥0, LipschitzOnWith L ((↑) : ℂ → Sphere) K ∧
      ∀z ∈ K, (L : ℝ) ≤ 9 * C / (1 + ‖z‖ ^ 2) := by
  obtain ⟨c, hc⟩ := hne
  let L : ℝ≥0 := ⟨3 * C / (1 + ‖c‖ ^ 2), by positivity⟩
  let F : ℂ → RoundAmbient := fun z => roundSphereEquiv (z : Sphere)
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := contDiff_roundSphere_finite_chart
  have hLip : LipschitzOnWith L F K :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun _ _ => (hF.differentiable (by simp)).differentiableAt)
      (fun z hz => by
        change ‖fderiv ℝ F z‖₊ ≤ L
        exact_mod_cast (hderiv z).trans (decay_weight_compare (hdiam c hc z hz) hC)) hK
  refine ⟨L, ?_, ?_⟩
  · intro z hz w hw
    exact hLip hz hw
  · intro z hz
    change 3 * C / (1 + ‖c‖ ^ 2) ≤ _
    have h := decay_weight_compare (hdiam z hz c hc) (show 0 ≤ 3 * C by positivity)
    convert h using 1
    ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SphericalWeightedLength ===
section
open Set Function Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem finite_sphere_chart_weighted_length_le
    {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    {S : Set ℂ} (hS : MeasurableSet S) (g : Sphere → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻y in ((↑) : ℂ → Sphere) '' S, g y ∂(μH[1] : Measure Sphere)) ≤
      ∫⁻z in S, ENNReal.ofReal (9 * C / (1 + ‖z‖ ^ 2)) * g (z : Sphere)
        ∂(μH[1] : Measure ℂ) := by
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq ℂ
  let V : ℕ → Set ℂ := fun n => closedBall (c n) (1 / 2)
  have hV (n : ℕ) : MeasurableSet (V n) := isClosed_closedBall.measurableSet
  have hcover : ⋃n, V n = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := hc.exists_dist_lt z (by norm_num : (0 : ℝ) < 1 / 2)
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hsmall (n : ℕ) : ∀x ∈ V n, ∀y ∈ V n, dist x y ≤ 1 := by
    intro x hx y hy
    have h1 : dist x (c n) ≤ 1 / 2 := hx
    have h2 : dist (c n) y ≤ 1 / 2 := by
      change dist y (c n) ≤ 1 / 2 at hy
      simpa only [dist_comm] using hy
    exact (dist_triangle x (c n) y).trans (by linarith)
  choose K hK hweight using fun n => finite_sphere_chart_lipschitz_on_small_convex
    hC hderiv (convex_closedBall (c n) (1 / 2))
      (nonempty_closedBall.mpr (by norm_num)) (hsmall n)
  apply lintegral_hausdorff_image_le_of_partition OnePoint.continuous_coe.measurable
    (disjointed V) (MeasurableSet.disjointed hV) (disjoint_disjointed V)
    (by rw [iUnion_disjointed, hcover]) K
    (fun n => (hK n).mono (disjointed_subset V n))
    (fun z => ENNReal.ofReal (9 * C / (1 + ‖z‖ ^ 2)))
    (fun n z hz => ?_) hS g hg
  have hw := ENNReal.ofReal_le_ofReal (hweight n z (disjointed_subset V n hz))
  simpa using hw
theorem spherical_weighted_density_sq_finite
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (he : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) :
    (∫⁻z : ℂ, (ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2)) * g (z : Sphere)) ^ 2) < ∞ := by
  rw [lintegral_sphericalArea _ (hg.pow_const 2)] at he
  apply lt_of_le_of_lt (lintegral_mono fun z => ?_) he
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 1 / (1 + ‖z‖ ^ 2))]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (spherical_weight_sq_le_areaDensity z)) le_rfl
theorem spherical_weighted_length_le_chart
    {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (A : Set Sphere) (hA : MeasurableSet (((↑) : ℂ → Sphere) ⁻¹' A))
    (g : Sphere → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻y in A, g y ∂(μH[1] : Measure Sphere)) ≤
      ∫⁻z in ((↑) : ℂ → Sphere) ⁻¹' A,
        ENNReal.ofReal (9 * C / (1 + ‖z‖ ^ 2)) * g (z : Sphere)
          ∂(μH[1] : Measure ℂ) := by
  let : NullSingletonClass (μH[1] : Measure Sphere) :=
    Measure.nullSingletonClass_hausdorff Sphere (by norm_num)
  have hcover : A ⊆ ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' A) ∪
      {OnePoint.infty} := by
    intro y hy
    cases y using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z => exact Or.inl ⟨z, hy, rfl⟩
  calc
    _ ≤ ∫⁻y in ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' A) ∪
        {OnePoint.infty}, g y ∂(μH[1] : Measure Sphere) := lintegral_mono_set hcover
    _ ≤ (∫⁻y in ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' A),
        g y ∂(μH[1] : Measure Sphere)) +
        ∫⁻y in ({OnePoint.infty} : Set Sphere), g y ∂(μH[1] : Measure Sphere) :=
      lintegral_union_le _ _ _
    _ = ∫⁻y in ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' A),
        g y ∂(μH[1] : Measure Sphere) := by simp
    _ ≤ _ := finite_sphere_chart_weighted_length_le hC hderiv hA g hg
theorem scaled_spherical_weighted_density_sq_finite
    (C : ℝ) (hC : 0 ≤ C) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (he : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) :
    (∫⁻z : ℂ, (ENNReal.ofReal (C / (1 + ‖z‖ ^ 2)) * g (z : Sphere)) ^ 2) < ∞ := by
  have heq (z : ℂ) : ENNReal.ofReal (C / (1 + ‖z‖ ^ 2)) =
      ENNReal.ofReal C * ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2)) := by
    rw [← ENNReal.ofReal_mul hC]
    congr 1
    ring
  simp_rw [heq, mul_assoc, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  apply ENNReal.mul_lt_top (by finiteness)
  simpa only [mul_pow] using spherical_weighted_density_sq_finite g hg he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleAlmostEverywhere ===
section
open Set MeasureTheory
namespace CircleDomainRigidity
theorem ae_real_interval_of_ae_circle (P : UnitAddCircle → Prop)
    (hP : ∀ᵐ t : UnitAddCircle ∂volume, P t) (a : ℝ) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioc a (a + 1)), P (r : UnitAddCircle) :=
  (AddCircle.measurePreserving_mk (1 : ℝ) a).quasiMeasurePreserving.ae hP
theorem ae_circle_of_ae_unit_interval (P : UnitAddCircle → Prop)
    (hP : ∀ᵐ(r : ℝ) ∂volume.restrict (Ico (0 : ℝ) 1), P (r : UnitAddCircle)) :
    ∀ᵐ(t : UnitAddCircle) ∂volume, P t := by
  rw [restrict_Ico_eq_restrict_Ioc] at hP
  have hnull : volume ({r : ℝ | ¬P (r : UnitAddCircle)} ∩ Ioc 0 1) = 0 := by
    simpa only [ae_iff, Measure.restrict_apply' measurableSet_Ioc] using hP
  have hcircle := volume_addCircle_image_eq_zero hnull
  rw [ae_iff]
  apply measure_mono_null _ hcircle
  intro t ht
  let r := AddCircle.equivIoc (1 : ℝ) 0 t
  have hr : (r.val : UnitAddCircle) = t := AddCircle.coe_equivIoc
  refine ⟨r.val, ⟨?_, by simpa using r.property⟩, hr⟩
  change ¬P (r.val : UnitAddCircle)
  change ¬P t at ht
  rwa [hr]
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SphericalWeightedCoarea ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem ae_finite_spherical_weighted_levels
    (hcoarea : WeightedPlanarScalarCoarea)
    {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (hf2 : (∫⁻z in D, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) < ∞)
    (A : UnitAddCircle → Set Sphere)
    (hA : ∀t : UnitAddCircle, ((↑) : ℂ → Sphere) ⁻¹' A t =
      D ∩ {z | (f z : UnitAddCircle) = t})
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞) :
    ∀ᵐt ∂volume, (∫⁻y in A t, g y ∂(μH[1] : Measure Sphere)) < ∞ := by
  let q : ℂ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (9 * C / (1 + ‖z‖ ^ 2)) * g (z : Sphere)
  have hq : Measurable q := by
    apply Measurable.mul
    · apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      exact continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        (fun z => ne_of_gt (by positivity))
    · exact hg.comp OnePoint.continuous_coe.measurable
  have hq2 : (∫⁻z in D, q z ^ 2) < ∞ :=
    (lintegral_mono_set (subset_univ D)).trans_lt (by
      simpa only [Measure.restrict_univ] using
        scaled_spherical_weighted_density_sq_finite (9 * C) (by positivity) g hg henergy)
  have hfinite := (weighted_circle_coarea_extended_finite_energy hcoarea hD hf q hq hq2 hf2).2.2
  apply ae_circle_of_ae_unit_interval
  filter_upwards [hfinite] with t ht
  have hS : MeasurableSet (((↑) : ℂ → Sphere) ⁻¹' A (t : UnitAddCircle)) := by
    rw [hA, unitAddCircle_level_inter_eq_iUnion_integer_levels]
    exact MeasurableSet.iUnion fun k => measurableSet_scalar_level hD hf.continuousOn _
  apply lt_of_le_of_lt (spherical_weighted_length_le_chart hC hderiv _ hS g hg)
  simpa only [hA, weightedCircleLevelLength, q] using ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalCoordinateCoarea ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem physicalRealCoordinate_ae_finite_weighted_levels
    {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
    (hcoarea : WeightedPlanarScalarCoarea)
    (d : PathCodeData X Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → X)
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    (Q : PhysicalRealCoordinate d π)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞) :
    ∀ᵐt ∂volume,
      (∫⁻y in d.physicalDomain ∩ π ⁻¹' {x | (x, t) ∈
        circleBandGraph d.quotientDomain Q.quotient},
        g y ∂(μH[1] : Measure Sphere)) < ∞ := by
  let e := Complex.equivRealProdCLM
  let D := ((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  have hDc : D = e ⁻¹' FiniteTransfer.realChartDomain d.physicalDomain := by
    ext z
    change (z : Sphere) ∈ d.physicalDomain ↔
      (e.symm (e z) : Sphere) ∈ d.physicalDomain
    rw [e.symm_apply_apply]
  have hreal : IsOpen (FiniteTransfer.realChartDomain d.physicalDomain) :=
    hG.preimage (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)
  have hs : ContDiffOn ℝ 1 Q.physical (FiniteTransfer.realChartDomain d.physicalDomain) :=
    Q.physical_smooth.of_le (by simp)
  have hf : ContDiffOn ℝ 1 (Q.physical ∘ e) D := by
    rw [hDc]
    exact hs.comp e.contDiff.contDiffOn (fun _ hx => hx)
  have hf2 : (∫⁻z in D, ENNReal.ofReal (‖fderiv ℝ (Q.physical ∘ e) z‖ ^ 2)) < ∞ := by
    rw [hDc]
    exact complex_chart_differential_energy_finite hreal hs Q.physical_energy
  obtain ⟨C, hC, hderiv⟩ := finite_sphere_chart_derivative_decay
  apply ae_finite_spherical_weighted_levels hcoarea hC hderiv hD hf hf2
    (fun t => d.physicalDomain ∩ π ⁻¹' {x | (x, t) ∈
      circleBandGraph d.quotientDomain Q.quotient}) _ g hg henergy
  intro t
  ext z
  have hzU (hz : (z : Sphere) ∈ d.physicalDomain) : π z ∈ d.quotientDomain := by
    rw [he ⟨z, hz⟩]
    exact (d.domainEquiv ⟨z, hz⟩).property
  constructor
  · rintro ⟨hz, ht⟩
    refine ⟨hz, ?_⟩
    change (Q.physical (e z) : UnitAddCircle) = t
    rw [Q.pullback z hz]
    exact (circleBandGraph_on_open hU Q.quotient_continuous (hzU hz)).mp ht
  · rintro ⟨hz, ht⟩
    refine ⟨hz, (circleBandGraph_on_open hU Q.quotient_continuous (hzU hz)).mpr ?_⟩
    change (Q.physical (e z) : UnitAddCircle) = t at ht
    rwa [Q.pullback z hz] at ht
theorem physicalRealCoordinate_ae_finite_level_length
    {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
    (hcoarea : WeightedPlanarScalarCoarea)
    (d : PathCodeData X Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → X)
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    (Q : PhysicalRealCoordinate d π) :
    ∀ᵐt ∂volume, (μH[1] : Measure Sphere)
      (d.physicalDomain ∩ π ⁻¹' {x | (x, t) ∈ circleBandGraph d.quotientDomain Q.quotient}) < ∞ := by
  have henergy : (∫⁻_ : Sphere, (1 : ℝ≥0∞) ^ 2 ∂sphericalArea) < ∞ := by simp
  simpa only [lintegral_one, Measure.restrict_apply_univ] using
    physicalRealCoordinate_ae_finite_weighted_levels hcoarea d hU hG π he Q
      (fun _ => 1) measurable_const henergy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalRawCompatibility ===
section
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem raw_barrier_compatibility_with_physical_coordinates
    {X : Type*} [MetricSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(PathTime, X)]
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (d : PathCodeData X Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {B F : Set X} (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    (hbad : π '' d.physicalDomainᶜ ⊆ B)
    (hBU : Bᶜ ⊆ d.quotientDomain) (hUB : Disjoint d.quotientDomain B)
    (hBclosure : B ⊆ closure d.quotientDomain)
    (hF : MeasurableSet F) (hFB : F ⊆ B)
    (harcs : ∀C : Set X, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (Q : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (Q i).quotient)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞)
    (m : X → ℝ≥0∞) (hm : (∑'x, m x ^ 2) ≠ ∞) (hmF : ∀x ∈ F, m x = 0)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x ∈ d.quotientDomain, u x ∈ Icc 0 1)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (hband : ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[d.quotientDomain] s) -
      liminf u (𝓝[d.quotientDomain] s)) ≤ 4 * m s)
    (n : ℕ) (labels : Fin (n + 1) → ℕ)
    (hN : (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle)))
      (N n labels) = 0) :
    (volume.prod (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle))))
      (freeComponentFailure F (circleBandGraph d.quotientDomain u)
        (fun i => circleBandGraph d.quotientDomain (Q i).quotient) labels) = 0 := by
  have htrace := (boundaryTrace_of_ennreal_budget hu hBclosure hm hband).2
  apply raw_barrier_compatibility_of_finite_level_payments hLusin d hU hG hdisj
    π hπ hsurj hfiber he hB hTD hbad hBU hUB hF hFB (hFB.trans hBclosure) harcs
    (fun i => circleBandGraph d.quotientDomain (Q i).quotient)
    (fun i => (isCompact_circleBandGraph (fun x _ => by
      rw [abs_of_nonneg ((Q i).quotient_unit x).1]
      exact ((Q i).quotient_unit x).2)).isClosed)
    (fun i x t => by rw [hlevels]; rfl) g m
    (fun i => physicalRealCoordinate_ae_finite_level_length hcoarea d hU hG π he (Q i))
    (fun i => physicalRealCoordinate_ae_finite_weighted_levels hcoarea d hU hG π he
      (Q i) g hg henergy) hm hmF hweights
    (fun i x => by simpa only [hlevels, mem_preimage, Prod.swap_prod_mk] using hpoint i x)
    ν N u (realBoundaryTrace d.quotientDomain u)
    (fun x hx => by rw [abs_of_nonneg (hu x hx).1]; exact (hu x hx).2)
    hpay (fun x hx => htrace x (hFB hx) (hmF x hx)) n labels hN
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothedBarrierCompatibility ===
section
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem smoothed_barrier_compatibility_with_physical_coordinates
    {X : Type*} [MetricSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(PathTime, X)]
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (d : PathCodeData X Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (he : ∀y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    {B F : Set X} (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    (hbad : π '' d.physicalDomainᶜ ⊆ B)
    (hBU : Bᶜ ⊆ d.quotientDomain) (hUB : Disjoint d.quotientDomain B)
    (hBclosure : B ⊆ closure d.quotientDomain)
    (hF : MeasurableSet F) (hFB : F ⊆ B)
    (harcs : ∀C : Set X, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (Q : ℕ → PhysicalRealCoordinate d π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      circleBandGraph d.quotientDomain (Q i).quotient)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞)
    (m : X → ℝ≥0∞) (hm : (∑'x, m x ^ 2) ≠ ∞) (hmF : ∀x ∈ F, m x = 0)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (u : X → ℝ) (hu : ∀x, u x ∈ Icc 0 1)
    (hpay : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ d.quotientDomain → Γ.1.val ⊤ ∈ d.quotientDomain →
      ENNReal.ofReal |u (Γ.1.val ⊤) - u (Γ.1.val ⊥)| ≤ 4 * physicalTollCost d g m Γ.1)
    (hband : ∀s ∈ B, ENNReal.ofReal (limsup u (𝓝[d.quotientDomain] s) -
      liminf u (𝓝[d.quotientDomain] s)) ≤ 4 * m s)
    (v : PhysicalRealCoordinate d π)
    (hcontract : ∀s ∈ B,
      liminf u (𝓝[d.quotientDomain] s) ≤ liminf v.quotient (𝓝[d.quotientDomain] s) ∧
      limsup v.quotient (𝓝[d.quotientDomain] s) ≤ limsup u (𝓝[d.quotientDomain] s))
    (n : ℕ) (labels : Fin (n + 1) → ℕ)
    (hN : (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle)))
      (N n labels) = 0) :
    (volume.prod (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle))))
      (freeComponentFailure F (circleBandGraph d.quotientDomain v.quotient)
        (fun i => circleBandGraph d.quotientDomain (Q i).quotient) labels) = 0 := by
  apply band_contraction_preserves_compatibility
    (volume.prod (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle)))) F
    (circleBandGraph d.quotientDomain v.quotient) (circleBandGraph d.quotientDomain u)
    (fun i => circleBandGraph d.quotientDomain (Q i).quotient) labels
  · intro x hx
    apply circle_band_subset_of_real_band
    apply real_band_subset_of_liminf_limsup d.quotientDomain u v.quotient
      hu v.quotient_unit (hBclosure (hFB hx)) (hcontract x (hFB hx)).1 (hcontract x (hFB hx)).2
  · exact raw_barrier_compatibility_with_physical_coordinates hcoarea hLusin d hU hG hdisj
      π hπ hsurj hfiber he hB hTD hbad hBU hUB hBclosure hF hFB harcs Q hlevels
      g hg henergy m hm hmF hweights hpoint ν N u (fun x _ => hu x) hpay hband n labels hN
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CompatibleRealBarrier ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public structure CompatibleRealBarrier (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (previous : ℕ → PhysicalRealCoordinate d π) (flags EStar : Set Sphere)
    (regions : ℕ → Set Sphere) (f : d.quotientDomain → Sphere) (W₁ : Set Sphere) where
  coordinate : PhysicalRealCoordinate d π
  level : ℕ
  penalty : Set Sphere
  penalty_open : IsOpen penalty
  penalty_inside : closure penalty ⊆ d.quotientDomain
  penalty_disjoint : Disjoint d.anchor (closure penalty)
  penalty_avoids : ∀x : d.quotientDomain, x.val ∈ closure penalty → f x ∉ W₁
  zero : ∀x ∈ EStar, coordinate.quotient x = 0
  one : ∀x ∈ closure (regions level) ∩ d.quotientDomain, coordinate.quotient x = 1
  exclusions : Set Sphere
  exclusions_countable : exclusions.Countable
  prior_flags : flags ⊆ exclusions
  weight : Sphere → ℝ≥0∞
  weight_finite : (∑'s, weight s ^ 2) < ∞
  weight_support : support weight ⊆ exclusions
  band_bound : ∀s ∈ d.dust, ENNReal.ofReal
    (limsup coordinate.quotient (𝓝[d.quotientDomain] s) -
      liminf coordinate.quotient (𝓝[d.quotientDomain] s)) ≤ weight s
  compatible : ∀n labels, (volume.prod (Measure.pi (fun _ : Fin (n + 1) =>
    (volume : Measure UnitAddCircle))))
    (freeComponentFailure (d.dust \ exclusions)
      (circleBandGraph d.quotientDomain coordinate.quotient)
      (fun i => circleBandGraph d.quotientDomain (previous i).quotient) labels) = 0
namespace CompatibleRealBarrier
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {previous : ℕ → PhysicalRealCoordinate d π} {flags EStar : Set Sphere}
  {regions : ℕ → Set Sphere} {f : d.quotientDomain → Sphere} {W₁ : Set Sphere}
public def controlledSize (B : CompatibleRealBarrier d π previous flags EStar regions f W₁) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (∫x in FiniteTransfer.realChartDomain d.physicalDomain \
    (fun x : ℝ × ℝ => π (Complex.equivRealProdCLM.symm x : Sphere)) ⁻¹' B.penalty,
      FiniteTransfer.gradientEnergy B.coordinate.physical
        (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x)) +
    countingSquareNorm B.weight
theorem finite_compatibility
    (B : CompatibleRealBarrier d π previous flags EStar regions f W₁)
    (n : ℕ) (labels : Fin n → ℕ) :
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (d.dust \ B.exclusions)
        (circleBandGraph d.quotientDomain B.coordinate.quotient)
        (fun i => circleBandGraph d.quotientDomain (previous i).quotient) labels) = 0 := by
  cases n with
  | zero => simp only [freeComponentFailure_empty_labels, measure_empty]
  | succ n => exact B.compatible n labels
theorem controlledSize_le_of_partial_bounds
    (B : CompatibleRealBarrier d π previous flags EStar regions f W₁)
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hbound : ∀i : Fin 2, eLpNorm (fun x => (fderiv ℝ B.coordinate.physical x)
      (if i = 0 then (1, 0) else (0, 1))) 2
      (volume.restrict (FiniteTransfer.realChartDomain d.physicalDomain \
        (fun x : ℝ × ℝ => π (Complex.equivRealProdCLM.symm x : Sphere)) ⁻¹' B.penalty)) ≤ A) :
    B.controlledSize ≤ 2 * A + countingSquareNorm B.weight := by
  refine add_le_add ?_ le_rfl
  have hb := physical_coordinate_gradient_size_le d π B.coordinate
    (fun _ hx => hx.1) hA hbound
  have h := ENNReal.ofReal_le_ofReal hb
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hA] using h
end CompatibleRealBarrier
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BarrierRebase ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
public def PhysicalRealCoordinate.rebase {d e : PathCodeData X Sphere} {π : Sphere → X}
    (Q : PhysicalRealCoordinate d π)
    (hG : e.physicalDomain = d.physicalDomain) (hU : e.quotientDomain = d.quotientDomain) :
    PhysicalRealCoordinate e π where
  quotient := Q.quotient
  quotient_continuous := by simpa only [hU] using Q.quotient_continuous
  quotient_unit := Q.quotient_unit
  physical := Q.physical
  physical_measurable := Q.physical_measurable
  physical_smooth := by simpa only [hG] using Q.physical_smooth
  physical_energy := by simpa only [hG] using Q.physical_energy
  pullback := fun z hz => Q.pullback z (hG ▸ hz)
variable [MeasurableSpace C(PathTime, Sphere)]
public def CompatibleRealBarrier.rebase {d e : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {previous : ℕ → PhysicalRealCoordinate d π} {next : ℕ → PhysicalRealCoordinate e π}
    {flags EStar : Set Sphere} {regions : ℕ → Set Sphere}
    {f : d.quotientDomain → Sphere} {g : e.quotientDomain → Sphere} {W : Set Sphere}
    (R : CompatibleRealBarrier d π previous flags EStar regions f W)
    (hG : e.physicalDomain = d.physicalDomain) (hU : e.quotientDomain = d.quotientDomain)
    (hE : e.anchor = d.anchor) (hB : e.dust = d.dust)
    (hprev : ∀ i, (next i).quotient = (previous i).quotient)
    (hfg : ∀ x : e.quotientDomain, g x = f ⟨x.val, hU ▸ x.property⟩) :
    CompatibleRealBarrier e π next flags EStar regions g W where
  coordinate := R.coordinate.rebase hG hU
  level := R.level
  penalty := R.penalty
  penalty_open := R.penalty_open
  penalty_inside := by simpa only [hU] using R.penalty_inside
  penalty_disjoint := by simpa only [hE] using R.penalty_disjoint
  penalty_avoids := by
    intro x hx
    rw [hfg x]
    exact R.penalty_avoids ⟨x.val, hU ▸ x.property⟩ hx
  zero := R.zero
  one := by simpa only [PhysicalRealCoordinate.rebase, hU] using R.one
  exclusions := R.exclusions
  exclusions_countable := R.exclusions_countable
  prior_flags := R.prior_flags
  weight := R.weight
  weight_finite := R.weight_finite
  weight_support := R.weight_support
  band_bound := by
    intro s hs
    change ENNReal.ofReal (limsup R.coordinate.quotient (𝓝[e.quotientDomain] s) -
      liminf R.coordinate.quotient (𝓝[e.quotientDomain] s)) ≤ R.weight s
    rw [hU]
    exact R.band_bound s (hB ▸ hs)
  compatible := by
    intro n labels
    simpa only [PhysicalRealCoordinate.rebase, hU, hB, hprev] using R.compatible n labels
theorem CompatibleRealBarrier.controlledSize_rebase
    {d e : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {previous : ℕ → PhysicalRealCoordinate d π} {next : ℕ → PhysicalRealCoordinate e π}
    {flags EStar : Set Sphere} {regions : ℕ → Set Sphere}
    {f : d.quotientDomain → Sphere} {g : e.quotientDomain → Sphere} {W : Set Sphere}
    (R : CompatibleRealBarrier d π previous flags EStar regions f W)
    (hG : e.physicalDomain = d.physicalDomain) (hU : e.quotientDomain = d.quotientDomain)
    (hE : e.anchor = d.anchor) (hB : e.dust = d.dust)
    (hprev : ∀ i, (next i).quotient = (previous i).quotient)
    (hfg : ∀ x : e.quotientDomain, g x = f ⟨x.val, hU ▸ x.property⟩) :
    (R.rebase hG hU hE hB hprev hfg).controlledSize = R.controlledSize := by
  simp only [CompatibleRealBarrier.controlledSize, CompatibleRealBarrier.rebase,
    PhysicalRealCoordinate.rebase, hG]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.OrderedSelectionSlots ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
theorem exists_ordered_selection_slots {C : Type*} (A : ℕ → Set C)
    (hzero : A 0 = ∅) (hmono : Monotone A)
    (hsingle : ∀ n, (A (n + 1) \ A n).Subsingleton) :
    ∃ q : ℕ → Option C,
      (∀ n c, q n = some c ↔ c ∈ A (n + 1) \ A n) ∧
      (∀ n c, c ∈ A n ↔ ∃ k < n, q k = some c) := by
  classical
  let q (n : ℕ) : Option C :=
    if h : (A (n + 1) \ A n).Nonempty then some h.choose else none
  have hq (n : ℕ) (c : C) : q n = some c ↔ c ∈ A (n + 1) \ A n := by
    dsimp only [q]
    split_ifs with h
    · constructor
      · intro hc
        have he := Option.some.inj hc
        exact he ▸ h.choose_spec
      · intro hc
        exact congrArg some (hsingle n h.choose_spec hc)
    · constructor
      · intro hc
        exact hc.elim
      · intro hc
        exact (h ⟨c, hc⟩).elim
  refine ⟨q, hq, ?_⟩
  intro n c
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
      constructor
      · intro hc
        by_cases hprev : c ∈ A n
        · obtain ⟨k, hk, he⟩ := ih.mp hprev
          exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n), he⟩
        · exact ⟨n, Nat.lt_succ_self n, (hq n c).mpr ⟨hc, hprev⟩⟩
      · rintro ⟨k, hk, he⟩
        by_cases hkn : k < n
        · exact hmono (Nat.le_succ n) (ih.mpr ⟨k, hkn, he⟩)
        · have hke : k = n := Nat.eq_of_lt_succ_of_not_lt hk hkn
          subst k
          exact ((hq n c).mp he).1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.DelayedSelection ===
section
open Set Function
namespace CircleDomainRigidity
public def delayedSelection {C : Type*} (A : ℕ → Set C) : ℕ → Set C
  | 0 => ∅
  | n + 1 => A n
theorem delayedSelection_mono {C : Type*} (A : ℕ → Set C) (hA : Monotone A) :
    Monotone (delayedSelection A) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact empty_subset _
  | succ n => exact hA (Nat.le_succ n)
theorem delayedSelection_single {C : Type*} (A : ℕ → Set C) (hzero : A 0 = ∅)
    (hA : ∀ n, (A (n + 1) \ A n).Subsingleton) (n : ℕ) :
    (delayedSelection A (n + 1) \ delayedSelection A n).Subsingleton := by
  cases n with
  | zero => simp [delayedSelection, hzero]
  | succ n => exact hA n
theorem iUnion_delayedSelection {C : Type*} (A : ℕ → Set C) :
    (⋃ n, delayedSelection A n) = ⋃ n, A n := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    cases n with
    | zero => exact hn.elim
    | succ n => exact mem_iUnion.mpr ⟨n, hn⟩
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n + 1, hn⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BandBudgetNorm ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem real_square_norm_le_counting {A B : Type*}
    (v : A → ℝ) (w : B → ℝ≥0∞) (e : A → B) (he : Injective e)
    (hv : ∀ a, 0 ≤ v a) (hb : ∀ a, ENNReal.ofReal (v a) ≤ w (e a))
    (hw : (∑' b, w b ^ 2) < ∞) :
    Real.sqrt (∑' a, v a ^ 2) ≤ (countingSquareNorm w).toReal := by
  have hE : (∑' a, ENNReal.ofReal (v a ^ 2)) ≤ ∑' b, w b ^ 2 := by
    calc
      _ = ∑' a, ENNReal.ofReal (v a) ^ 2 := by
        congr 1
        funext a
        exact ENNReal.ofReal_pow (hv a) 2
      _ ≤ ∑' a, w (e a) ^ 2 := ENNReal.tsum_le_tsum
        (fun a => pow_le_pow_left' (hb a) 2)
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective he (fun b => w b ^ 2)
  have hr := ENNReal.toReal_mono hw.ne hE
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hr
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hr
  rw [countingSquareNorm, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt hr
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.UngatedBarrier ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace CompatibleRealBarrier
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {previous : ℕ → PhysicalRealCoordinate d π} {flags EStar : Set Sphere}
  {regions : ℕ → Set Sphere} {f : d.quotientDomain → Sphere}
theorem penalty_eq_empty_of_univ
    (R : CompatibleRealBarrier d π previous flags EStar regions f univ) : R.penalty = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact R.penalty_avoids ⟨x, R.penalty_inside (subset_closure hx)⟩
    (subset_closure hx) (mem_univ _)
theorem controlledSize_of_univ
    (R : CompatibleRealBarrier d π previous flags EStar regions f univ) :
    R.controlledSize = ENNReal.ofReal (Real.sqrt (∫ x in FiniteTransfer.realChartDomain d.physicalDomain,
      FiniteTransfer.gradientEnergy R.coordinate.physical
        (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x)) +
      countingSquareNorm R.weight := by
  simp only [controlledSize, R.penalty_eq_empty_of_univ, preimage_empty, sdiff_empty]
end CompatibleRealBarrier
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealCoordinateFamily ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
omit [MeasurableSpace C(PathTime, Sphere)] in
theorem boundary_width_nonneg {U : Set Sphere} {f : Sphere → ℝ}
    (hf : ∀ x ∈ U, |f x| ≤ 1) {x : Sphere} (hx : x ∈ closure U) :
    0 ≤ limsup f (𝓝[U] x) - liminf f (𝓝[U] x) := by
  obtain ⟨t, ht⟩ := clusterGraph_fiber_nonempty_of_mem_closure hf hx
  have hm := subset_intervalFiberHull (clusterGraph U f) ht
  have he := intervalFiberHull_clusterGraph_eq_boundary_band hf hx
  have hi : t ∈ Icc (liminf f (𝓝[U] x)) (limsup f (𝓝[U] x)) := by
    rw [← he]
    exact hm
  exact sub_nonneg.mpr (hi.1.trans hi.2)
public def realCoordinateDataFamily
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain) (π : Sphere → Sphere)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ)
    (Q : ℕ → PhysicalRealCoordinate d π)
    (M : Set Sphere) (hMB : M ⊆ d.dust)
    (w : ℕ → Sphere → ℝ≥0∞) (hw : ∀ i, (∑' x, w i x ^ 2) < ∞)
    (hsupport : ∀ i x, x ∈ d.dust → w i x ≠ 0 → x ∈ M)
    (hbudget : ∀ i x, x ∈ d.dust →
      ENNReal.ofReal (limsup (Q i).quotient (𝓝[d.quotientDomain] x) -
        liminf (Q i).quotient (𝓝[d.quotientDomain] x)) ≤ w i x)
 :
    FiniteTransfer.CountableRealCoordinates d.physicalDomain π (fun x : M => x.val) := by
  let lo (i : ℕ) (x : Sphere) := liminf (Q i).quotient (𝓝[d.quotientDomain] x)
  let hi (i : ℕ) (x : Sphere) := limsup (Q i).quotient (𝓝[d.quotientDomain] x)
  have hunit (i : ℕ) (x : Sphere) (_ : x ∈ d.quotientDomain) : |(Q i).quotient x| ≤ 1 := by
    rw [abs_of_nonneg ((Q i).quotient_unit x).1]
    exact ((Q i).quotient_unit x).2
  have hclosure (x : Sphere) : x ∈ closure d.quotientDomain := by
    rw [hdense.closure_eq]
    trivial
  have hnn (i : ℕ) (x : Sphere) : 0 ≤ hi i x - lo i x :=
    boundary_width_nonneg (hunit i) (hclosure x)
  have hband (i : ℕ) (x : Sphere) :
      {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph d.quotientDomain (Q i).quotient)} =
        Icc (lo i x) (hi i x) :=
    intervalFiberHull_clusterGraph_eq_boundary_band (hunit i) (hclosure x)
  have hsum (i : ℕ) : Summable (fun x : M => (hi i x.val - lo i x.val) ^ 2) := by
    have hfinite : (∑' x : M, ENNReal.ofReal ((hi i x.val - lo i x.val) ^ 2)) < ∞ := by
      calc
        _ = ∑' x : M, (ENNReal.ofReal (hi i x.val - lo i x.val)) ^ 2 := by
          congr 1
          funext x
          exact ENNReal.ofReal_pow (hnn i x.val) 2
        _ ≤ ∑' x : M, w i x.val ^ 2 :=
          ENNReal.tsum_le_tsum (fun x => pow_le_pow_left' (hbudget i x.val (hMB x.property)) 2)
        _ ≤ ∑' x, w i x ^ 2 :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun x => w i x ^ 2)
        _ < ∞ := hw i
    exact (ENNReal.summable_toReal hfinite.ne).congr
      (fun x => ENNReal.toReal_ofReal (sq_nonneg _))
  refine {
    source := d.quotientDomain
    source_open := hU
    coordinate := fun i => (Q i).quotient
    coordinate_continuous := fun i => (Q i).quotient_continuous
    bound := fun _ => 1
    coordinate_bounded := hunit
    physical := fun i => (Q i).physical
    physical_measurable := fun i => (Q i).physical_measurable
    physical_smooth := fun i => (Q i).physical_smooth
    physical_energy := fun i => (Q i).physical_energy
    source_map := ?_
    pullback := fun i => (Q i).pullback
    labels_injective := Subtype.val_injective
    labels_dust := fun x => hB ▸ hMB x.property
    labels_closure := fun x => hclosure x.val
    lower := fun i x => lo i x.val
    upper := fun i x => hi i x.val
    width_nonneg := fun i x => hnn i x.val
    width_summable := hsum
    band := fun i x => hband i x.val
    free_trace := ?_ }
  · intro z hz
    rw [← he ⟨(z : Sphere), hz⟩]
    exact (d.domainEquiv ⟨(z : Sphere), hz⟩).property
  · intro x hx hfree i
    have hxB : x ∈ d.dust := hB.symm ▸ hx
    have hxM : x ∉ M := by
      intro h
      exact hfree ⟨⟨x, h⟩, rfl⟩
    have hw0 : w i x = 0 := by
      by_contra h
      exact hxM (hsupport i x hxB h)
    have hzero : hi i x - lo i x = 0 := le_antisymm
      ((ENNReal.ofReal_eq_zero.mp (le_antisymm (by simpa only [hw0] using hbudget i x hxB)
        bot_le))) (hnn i x)
    refine ⟨lo i x, ?_⟩
    rw [hband, sub_eq_zero.mp hzero, Icc_self]
public def realCoordinateFamily
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain) (π : Sphere → Sphere)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ)
    (Q : ℕ → PhysicalRealCoordinate d π)
    (M : Set Sphere) (hMB : M ⊆ d.dust)
    (w : ℕ → Sphere → ℝ≥0∞) (hw : ∀ i, (∑' x, w i x ^ 2) < ∞)
    (hsupport : ∀ i x, x ∈ d.dust → w i x ≠ 0 → x ∈ M)
    (hbudget : ∀ i x, x ∈ d.dust →
      ENNReal.ofReal (limsup (Q i).quotient (𝓝[d.quotientDomain] x) -
        liminf (Q i).quotient (𝓝[d.quotientDomain] x)) ≤ w i x)
    (_hcompat : ∀ (j n : ℕ) (labels : Fin n → ℕ), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ M) (circleBandGraph d.quotientDomain (Q j).quotient)
          (fun i => circleBandGraph d.quotientDomain (Q i).quotient) labels) = 0) :
    FiniteTransfer.CountableRealCoordinates d.physicalDomain π (fun x : M => x.val) :=
  realCoordinateDataFamily d hU hdense π he hB Q M hMB w hw hsupport hbudget
theorem realCoordinateFamily_naturalCompatibility
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain) (π : Sphere → Sphere)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ)
    (Q : ℕ → PhysicalRealCoordinate d π)
    (M : Set Sphere) (hMB : M ⊆ d.dust)
    (w : ℕ → Sphere → ℝ≥0∞) (hw : ∀ i, (∑' x, w i x ^ 2) < ∞)
    (hsupport : ∀ i x, x ∈ d.dust → w i x ≠ 0 → x ∈ M)
    (hbudget : ∀ i x, x ∈ d.dust →
      ENNReal.ofReal (limsup (Q i).quotient (𝓝[d.quotientDomain] x) -
        liminf (Q i).quotient (𝓝[d.quotientDomain] x)) ≤ w i x)
    (hcompat : ∀ (j n : ℕ) (labels : Fin n → ℕ), (∀ i, labels i < j) →
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ M) (circleBandGraph d.quotientDomain (Q j).quotient)
          (fun i => circleBandGraph d.quotientDomain (Q i).quotient) labels) = 0) :
    (realCoordinateFamily d hU hdense π he hB Q M hMB w hw hsupport hbudget hcompat).NaturalCompatibility := by
  intro j n labels hlt
  have hm : range (fun x : M => x.val) = M := Subtype.range_coe_subtype
  simpa only [realCoordinateFamily, realCoordinateDataFamily, ← hB, hm] using
    hcompat j n labels hlt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealBarrierSize ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace CompatibleRealBarrier
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {previous : ℕ → PhysicalRealCoordinate d π} {flags EStar : Set Sphere}
  {regions : ℕ → Set Sphere} {f : d.quotientDomain → Sphere}
theorem controlledSize_ne_top
    {W : Set Sphere} (R : CompatibleRealBarrier d π previous flags EStar regions f W) :
    R.controlledSize ≠ ∞ := by
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) R.weight_finite.ne
theorem ordinary_norm_le_controlledSize
    (R : CompatibleRealBarrier d π previous flags EStar regions f univ)
    (hclosure : d.dust ⊆ closure d.quotientDomain)
    {A : Type*} (a : A → Sphere) (ha : Injective a) (haB : range a ⊆ d.dust) :
    Real.sqrt (∫ x in FiniteTransfer.realChartDomain d.physicalDomain,
      FiniteTransfer.gradientEnergy R.coordinate.physical
        (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x) +
    Real.sqrt (∑' s, (limsup R.coordinate.quotient (𝓝[d.quotientDomain] (a s)) -
      liminf R.coordinate.quotient (𝓝[d.quotientDomain] (a s))) ^ 2) ≤
      R.controlledSize.toReal := by
  have hunit (x : Sphere) (_ : x ∈ d.quotientDomain) : |R.coordinate.quotient x| ≤ 1 := by
    rw [abs_of_nonneg (R.coordinate.quotient_unit x).1]
    exact (R.coordinate.quotient_unit x).2
  have hnorm := real_square_norm_le_counting
    (fun s => limsup R.coordinate.quotient (𝓝[d.quotientDomain] (a s)) -
      liminf R.coordinate.quotient (𝓝[d.quotientDomain] (a s))) R.weight a ha
    (fun s => boundary_width_nonneg hunit (hclosure (haB (mem_range_self s))))
    (fun s => R.band_bound (a s) (haB (mem_range_self s))) R.weight_finite
  rw [R.controlledSize_of_univ, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (show countingSquareNorm R.weight ≠ ∞ from
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) R.weight_finite.ne),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact add_le_add le_rfl hnorm
end CompatibleRealBarrier
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.GreedyOpenSelection ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
variable {X C : Type*}
private def greedyStep (B : ℕ → Set X) (U : C → Set X)
    (Allowed : Set C → C → Prop) (n : ℕ) (A : Set C) : Set C := by
  classical
  exact if h : ∃ c, Allowed A c ∧ B n ⊆ U c then insert h.choose A else A
private theorem greedyStep_contains (B : ℕ → Set X) (U : C → Set X)
    (Allowed : Set C → C → Prop) (n : ℕ) (A : Set C) :
    A ⊆ greedyStep B U Allowed n A := by
  classical
  unfold greedyStep
  split
  · exact subset_insert _ _
  · exact Subset.refl _
private theorem greedyStep_finite (B : ℕ → Set X) (U : C → Set X)
    (Allowed : Set C → C → Prop) (n : ℕ) {A : Set C} (hA : A.Finite) :
    (greedyStep B U Allowed n A).Finite := by
  classical
  unfold greedyStep
  split
  · exact hA.insert _
  · exact hA
private theorem greedyStep_new_subsingleton (B : ℕ → Set X) (U : C → Set X)
    (Allowed : Set C → C → Prop) (n : ℕ) (A : Set C) :
    (greedyStep B U Allowed n A \ A).Subsingleton := by
  classical
  unfold greedyStep
  split
  · intro c hc d hd
    exact (hc.1.resolve_right hc.2).trans (hd.1.resolve_right hd.2).symm
  · intro c hc
    exact (hc.2 hc.1).elim
theorem exists_countable_open_selection [TopologicalSpace X] [SecondCountableTopology X]
    (U : C → Set X) (hU : ∀ c, IsOpen (U c))
    (Allowed : Set C → C → Prop)
    (hrestrict : ∀ {A D : Set C}, A ⊆ D → ∀ c, Allowed D c →
      ∃ d, Allowed A d ∧ U c ⊆ U d) :
    ∃ A : ℕ → Set C,
      A 0 = ∅ ∧ (∀ n, (A n).Finite) ∧ Monotone A ∧
      (∀ n, (A (n + 1) \ A n).Subsingleton) ∧
      (∀ n c, c ∈ A (n + 1) \ A n → Allowed (A n) c) ∧
      (⋃ n, A n).Countable ∧
      ∀ c, Allowed (⋃ n, A n) c → U c ⊆ ⋃ d ∈ ⋃ n, A n, U d := by
  classical
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis X
  let A : ℕ → Set C := Nat.rec ∅ (fun n D => greedyStep B U Allowed n D)
  have hstep (n : ℕ) : A (n + 1) = greedyStep B U Allowed n (A n) := rfl
  have hmono : Monotone A := monotone_nat_of_le_succ fun n =>
    greedyStep_contains B U Allowed n (A n)
  have hfin (n : ℕ) : (A n).Finite := by
    induction n with
    | zero => exact finite_empty
    | succ n ih => exact greedyStep_finite B U Allowed n ih
  refine ⟨A, rfl, hfin, hmono, fun n => greedyStep_new_subsingleton B U Allowed n (A n),
    ?_, countable_iUnion fun n => (hfin n).countable, ?_⟩
  · intro n c hc
    rw [hstep] at hc
    unfold greedyStep at hc
    split at hc
    · rename_i h
      have he : c = h.choose := hc.1.resolve_right hc.2
      subst c
      exact h.choose_spec.1
    · exact (hc.2 hc.1).elim
  · intro c hc x hx
    obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx (hU c)
    obtain ⟨n, rfl⟩ := hV
    obtain ⟨d, hd, hcd⟩ := hrestrict (subset_iUnion A n) c hc
    have hn : ∃ d, Allowed (A n) d ∧ B n ⊆ U d := ⟨d, hd, hVU.trans hcd⟩
    have hchosen : hn.choose ∈ A (n + 1) := by
      rw [hstep]
      simp only [greedyStep, dif_pos hn, mem_insert_iff, true_or]
    exact mem_iUnion₂.mpr ⟨hn.choose, mem_iUnion.mpr ⟨n + 1, hchosen⟩, hn.choose_spec.2 hxV⟩
theorem exists_countable_graded_open_selection
    [TopologicalSpace X] [SecondCountableTopology X]
    (U : C → Set X) (hU : ∀ c, IsOpen (U c)) (grade : C → ℕ)
    (Allowed : Set C → C → Prop)
    (hrestrict : ∀ {A D : Set C}, A ⊆ D → ∀ c, Allowed D c →
      ∃ d, Allowed A d ∧ grade d = grade c ∧ U c ⊆ U d) :
    ∃ A : ℕ → Set C,
      A 0 = ∅ ∧ (∀ n, (A n).Finite) ∧ Monotone A ∧
      (∀ n, (A (n + 1) \ A n).Subsingleton) ∧
      (∀ n c, c ∈ A (n + 1) \ A n → Allowed (A n) c) ∧
      (⋃ n, A n).Countable ∧
      ∀ c, Allowed (⋃ n, A n) c → ∀ x ∈ U c,
        ∃ d ∈ ⋃ n, A n, grade d = grade c ∧ x ∈ U d := by
  let V : C → Set (ℕ × X) := fun c => {grade c} ×ˢ U c
  have hV (c : C) : IsOpen (V c) := (isOpen_discrete _).prod (hU c)
  have hres {A D : Set C} (hAD : A ⊆ D) (c : C) (hc : Allowed D c) :
      ∃ d, Allowed A d ∧ V c ⊆ V d := by
    obtain ⟨d, hd, hg, hcd⟩ := hrestrict hAD c hc
    refine ⟨d, hd, ?_⟩
    intro p hp
    exact ⟨by simpa only [V, mem_prod, mem_singleton_iff, hg] using hp.1, hcd hp.2⟩
  obtain ⟨A, h0, hfin, hmono, hsingle, hnew, hcount, hcover⟩ :=
    exists_countable_open_selection V hV Allowed hres
  refine ⟨A, h0, hfin, hmono, hsingle, hnew, hcount, ?_⟩
  intro c hc x hx
  obtain ⟨d, hd, hp⟩ := mem_iUnion₂.mp (hcover c hc (show (grade c, x) ∈ V c from ⟨rfl, hx⟩))
  exact ⟨d, hd, hp.1.symm, hp.2⟩
theorem exists_countable_graded_cover
    [TopologicalSpace X] [SecondCountableTopology X]
    (U : C → Set X) (hU : ∀ c, IsOpen (U c)) (grade : C → ℕ)
    (Allowed : Set C → C → Prop)
    (hrestrict : ∀ {A D : Set C}, A ⊆ D → ∀ c, Allowed D c →
      ∃ d, Allowed A d ∧ grade d = grade c ∧ U c ⊆ U d)
    (hunavailable : ∀ A : Set C, A.Countable → ∀ k : ℕ,
      {x | ¬∃ c, Allowed A c ∧ grade c = k ∧ x ∈ U c}.Countable) :
    ∃ A : ℕ → Set C,
      A 0 = ∅ ∧ (∀ n, (A n).Finite) ∧ Monotone A ∧
      (∀ n, (A (n + 1) \ A n).Subsingleton) ∧
      (∀ n c, c ∈ A (n + 1) \ A n → Allowed (A n) c) ∧
      (⋃ n, A n).Countable ∧
      ∃ S : Set X, S.Countable ∧ ∀ x ∉ S, ∀ k,
        ∃ c ∈ ⋃ n, A n, grade c = k ∧ x ∈ U c := by
  classical
  obtain ⟨A, h0, hfin, hmono, hsingle, hnew, hcount, hcover⟩ :=
    exists_countable_graded_open_selection U hU grade Allowed hrestrict
  let S : Set X := ⋃ k : ℕ, {x | ¬∃ c, Allowed (⋃ n, A n) c ∧ grade c = k ∧ x ∈ U c}
  refine ⟨A, h0, hfin, hmono, hsingle, hnew, hcount, S,
    countable_iUnion (fun k => hunavailable _ hcount k), ?_⟩
  intro x hx k
  have hav : ∃ c, Allowed (⋃ n, A n) c ∧ grade c = k ∧ x ∈ U c := by
    by_contra h
    exact hx (mem_iUnion.mpr ⟨k, h⟩)
  obtain ⟨c, hc, hg, hxc⟩ := hav
  obtain ⟨d, hd, hgd, hxd⟩ := hcover c hc x hxc
  exact ⟨d, hd, hgd.trans hg, hxd⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealBarrierTests ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public structure UngatedRealTest (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (EStar : Set Sphere) where
  coordinate : PhysicalRealCoordinate d π
  region : Set Sphere
  region_open : IsOpen region
  zero : ∀ x ∈ EStar, coordinate.quotient x = 0
  one : ∀ x ∈ region ∩ d.quotientDomain, coordinate.quotient x = 1
  exclusions : Set Sphere
  exclusions_countable : exclusions.Countable
  weight : Sphere → ℝ≥0∞
  weight_finite : (∑' x, weight x ^ 2) < ∞
  weight_support : support weight ⊆ exclusions
  band_bound : ∀ x ∈ d.dust, ENNReal.ofReal
    (limsup coordinate.quotient (𝓝[d.quotientDomain] x) -
      liminf coordinate.quotient (𝓝[d.quotientDomain] x)) ≤ weight x
namespace UngatedRealTest
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
public def size (c : UngatedRealTest d π EStar) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (∫ x in FiniteTransfer.realChartDomain d.physicalDomain,
    FiniteTransfer.gradientEnergy c.coordinate.physical
      (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x)) + countingSquareNorm c.weight
theorem ordinary_norm_le_size
    (R : UngatedRealTest d π EStar)
    (hclosure : d.dust ⊆ closure d.quotientDomain)
    {A : Type*} (a : A → Sphere) (ha : Injective a) (haB : range a ⊆ d.dust) :
    Real.sqrt (∫ x in FiniteTransfer.realChartDomain d.physicalDomain,
      FiniteTransfer.gradientEnergy R.coordinate.physical
        (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x) +
    Real.sqrt (∑' s, (limsup R.coordinate.quotient (𝓝[d.quotientDomain] (a s)) -
      liminf R.coordinate.quotient (𝓝[d.quotientDomain] (a s))) ^ 2) ≤
      R.size.toReal := by
  have hunit (x : Sphere) (_ : x ∈ d.quotientDomain) : |R.coordinate.quotient x| ≤ 1 := by
    rw [abs_of_nonneg (R.coordinate.quotient_unit x).1]
    exact (R.coordinate.quotient_unit x).2
  have hnorm := real_square_norm_le_counting
    (fun s => limsup R.coordinate.quotient (𝓝[d.quotientDomain] (a s)) -
      liminf R.coordinate.quotient (𝓝[d.quotientDomain] (a s))) R.weight a ha
    (fun s => boundary_width_nonneg hunit (hclosure (haB (mem_range_self s))))
    (fun s => R.band_bound (a s) (haB (mem_range_self s))) R.weight_finite
  rw [size, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (show countingSquareNorm R.weight ≠ ∞ from
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) R.weight_finite.ne),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact add_le_add le_rfl hnorm
public def openEnds (c : UngatedRealTest d π EStar) : Set d.dust := Subtype.val ⁻¹' c.region
theorem open_openEnds (c : UngatedRealTest d π EStar) : IsOpen c.openEnds :=
  c.region_open.preimage continuous_subtype_val
public def CompatibleWith (c : UngatedRealTest d π EStar)
    (A : Set (UngatedRealTest d π EStar)) : Prop :=
  (∀ a ∈ A, a.exclusions ∩ d.dust ⊆ c.exclusions) ∧
  ∀ (n : ℕ) (q : Fin n → UngatedRealTest d π EStar), (∀ i, q i ∈ A) →
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (d.dust \ c.exclusions)
        (circleBandGraph d.quotientDomain c.coordinate.quotient)
        (fun i : Fin n => circleBandGraph d.quotientDomain (q i).coordinate.quotient) id) = 0
theorem CompatibleWith.mono {c : UngatedRealTest d π EStar}
    {A B : Set (UngatedRealTest d π EStar)} (h : c.CompatibleWith B) (hAB : A ⊆ B) :
    c.CompatibleWith A :=
  ⟨fun a ha => h.1 a (hAB ha), fun n q hq => h.2 n q (fun i => hAB (hq i))⟩
public def of_barrier {previous : ℕ → PhysicalRealCoordinate d π} {flags : Set Sphere}
    {regions : ℕ → Set Sphere} {f : d.quotientDomain → Sphere}
    (R : CompatibleRealBarrier d π previous flags EStar regions f univ)
    (hopen : IsOpen (regions R.level)) : UngatedRealTest d π EStar where
  coordinate := R.coordinate
  region := regions R.level
  region_open := hopen
  zero := R.zero
  one := fun x hx => R.one x ⟨subset_closure hx.1, hx.2⟩
  exclusions := R.exclusions
  exclusions_countable := R.exclusions_countable
  weight := R.weight
  weight_finite := R.weight_finite
  weight_support := R.weight_support
  band_bound := R.band_bound
theorem size_of_barrier {previous : ℕ → PhysicalRealCoordinate d π} {flags : Set Sphere}
    {regions : ℕ → Set Sphere} {f : d.quotientDomain → Sphere}
    (R : CompatibleRealBarrier d π previous flags EStar regions f univ)
    (hopen : IsOpen (regions R.level)) : (of_barrier R hopen).size = R.controlledSize :=
  R.controlledSize_of_univ.symm
omit [MeasurableSpace C(PathTime, Sphere)] in
theorem freeComponentFailure_congr_selected
    {X T I J K : Type*} [TopologicalSpace X]
    (F : Set X) (N : Set (X × T)) (R : I → Set (X × T)) (S : J → Set (X × T))
    (a : K → I) (b : K → J) (h : ∀ k, R (a k) = S (b k)) :
    freeComponentFailure F N R a = freeComponentFailure F N S b := by
  have he : finiteLevelUnionGraph R a = finiteLevelUnionGraph S b := by
    unfold finiteLevelUnionGraph
    apply iUnion_congr
    intro k
    rw [h k]
  unfold freeComponentFailure
  rw [he]
theorem of_barrier_compatible
    {previous : ℕ → PhysicalRealCoordinate d π} {flags : Set Sphere}
    {regions : ℕ → Set Sphere} {f : d.quotientDomain → Sphere}
    (R : CompatibleRealBarrier d π previous flags EStar regions f univ)
    (hopen : IsOpen (regions R.level)) (A : Set (UngatedRealTest d π EStar))
    (labels : UngatedRealTest d π EStar → ℕ)
    (hflags : ∀ c ∈ A, c.exclusions ∩ d.dust ⊆ flags)
    (hQ : ∀ c ∈ A, c.coordinate.quotient = (previous (labels c)).quotient) :
    (of_barrier R hopen).CompatibleWith A := by
  refine ⟨fun c hc => (hflags c hc).trans R.prior_flags, ?_⟩
  intro n q hq
  change (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
    (freeComponentFailure (d.dust \ R.exclusions)
      (circleBandGraph d.quotientDomain R.coordinate.quotient)
      (fun i : Fin n => circleBandGraph d.quotientDomain (q i).coordinate.quotient) id) = 0
  rw [freeComponentFailure_congr_selected (d.dust \ R.exclusions)
    (circleBandGraph d.quotientDomain R.coordinate.quotient)
    (fun i : Fin n => circleBandGraph d.quotientDomain (q i).coordinate.quotient)
    (fun i => circleBandGraph d.quotientDomain (previous i).quotient) id (labels ∘ q)
    (fun i => by simp only [id_eq, Function.comp_apply, hQ (q i) (hq i)])]
  exact R.finite_compatibility n (labels ∘ q)
end UngatedRealTest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FreeLevelSections ===
section
open Set MeasureTheory Filter
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*}
theorem unitAddCircle_volume_singleton (t : UnitAddCircle) : volume ({t} : Set UnitAddCircle) = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  simpa only [Set.image_singleton] using
    (volume_addCircle_image_eq_zero (show volume ({x} : Set ℝ) = 0 from measure_singleton x))
theorem level_section_null_of_unique (H : ℕ → Set (UnitAddCircle × X)) (x : X)
    (hunique : ∀ i t u, (t, x) ∈ H i → (u, x) ∈ H i → t = u) (i : ℕ) :
    volume {t : UnitAddCircle | (t, x) ∈ H i} = 0 := by
  have hs : ({t : UnitAddCircle | (t, x) ∈ H i}).Subsingleton := by
    intro t ht u hu
    exact hunique i t u ht hu
  let : NullSingletonClass (volume : Measure UnitAddCircle) :=
    ⟨unitAddCircle_volume_singleton⟩
  exact hs.countable.measure_zero volume
variable [MeasurableSpace X]
theorem ae_free_level_sections (H : ℕ → Set (UnitAddCircle × X)) (B flags : Set X)
    (ν : Measure X) [NullSingletonClass ν] (hflags : flags.Countable) (hB : ν Bᶜ = 0)
    (hunique : ∀ x ∈ B \ flags, ∀ i t u, (t, x) ∈ H i → (u, x) ∈ H i → t = u) :
    ∀ᵐ x ∂ν, x ∈ B ∧ ∀ i, volume {t : UnitAddCircle | (t, x) ∈ H i} = 0 := by
  have hmem : ∀ᵐ x ∂ν, x ∈ B := by
    rw [ae_iff]
    change ν Bᶜ = 0
    exact hB
  have hnot : ∀ᵐ x ∂ν, x ∉ flags :=
    (measure_eq_zero_iff_ae_notMem).mp (hflags.measure_zero ν)
  filter_upwards [hmem, hnot] with x hx hxflags
  exact ⟨hx, level_section_null_of_unique H x (hunique x ⟨hx, hxflags⟩)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ZeroRealCoordinate ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public def PhysicalRealCoordinate.zero (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere) :
    PhysicalRealCoordinate d π where
  quotient := fun _ => 0
  quotient_continuous := continuousOn_const
  quotient_unit := fun _ => ⟨le_rfl, zero_le_one⟩
  physical := fun _ => 0
  physical_measurable := measurable_const
  physical_smooth := contDiffOn_const
  physical_energy := by
    have he : FiniteTransfer.planarGradient (fun _ : ℝ × ℝ => (0 : ℝ)) = 0 := by
      funext x
      simp [FiniteTransfer.planarGradient]
    rw [he]
    exact MemLp.zero
  pullback := fun _ _ => rfl
omit [MeasurableSpace C(PathTime, Sphere)] in
theorem circleBandGraph_zero_subset (U : Set Sphere) :
    circleBandGraph U (fun _ => 0) ⊆ {p : Sphere × UnitAddCircle | p.2 = 0} := by
  rintro _ ⟨⟨x, t⟩, ht, rfl⟩
  obtain ⟨a, b, s, ha, hb, _, he⟩ := mem_intervalFiberHull_iff.mp ht
  have hza : a = 0 := clusterGraph_fiber_eq_of_continuousAt continuousAt_const ha
  have hzb : b = 0 := clusterGraph_fiber_eq_of_continuousAt continuousAt_const hb
  have ht0 : t = 0 := by simpa only [hza, hzb, mul_zero, add_zero] using he
  change (t : UnitAddCircle) = 0
  rw [ht0]
  rfl
omit [MeasurableSpace C(PathTime, Sphere)] in
theorem zero_coordinate_compatibility (U F : Set Sphere) {I : Type*}
    (R : I → Set (Sphere × UnitAddCircle)) (n : ℕ) (labels : Fin n → I) :
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure F (circleBandGraph U (fun _ => 0)) R labels) = 0 := by
  apply measure_mono_null (t := ({0} : Set UnitAddCircle) ×ˢ univ)
  · rintro _ ⟨⟨x, t, θ⟩, hx, rfl⟩
    exact ⟨circleBandGraph_zero_subset U hx.2.1, mem_univ _⟩
  · simp only [Measure.prod_prod, unitAddCircle_volume_singleton, zero_mul]
public def UngatedRealTest.zeroTest (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (EStar : Set Sphere) : UngatedRealTest d π EStar where
  coordinate := PhysicalRealCoordinate.zero d π
  region := ∅
  region_open := isOpen_empty
  zero := fun _ _ => rfl
  one := fun _ hx => hx.1.elim
  exclusions := ∅
  exclusions_countable := countable_empty
  weight := fun _ => 0
  weight_finite := by simp
  weight_support := by simp
  band_bound := by
    intro x hx
    simp only [PhysicalRealCoordinate.zero]
    by_cases h : NeBot (𝓝[d.quotientDomain] x)
    · let := h
      simp
    · have he : 𝓝[d.quotientDomain] x = ⊥ := not_neBot.mp h
      simp only [he, limsup_eq, liminf_eq, eventually_bot, ofPred_true]
      rw [Real.sInf_of_not_bddBelow not_bddBelow_univ,
        Real.sSup_of_not_bddAbove not_bddAbove_univ]
      norm_num
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.GradedRealSelection ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public structure GradedRealTest (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (EStar : Set Sphere) extends UngatedRealTest d π EStar where
  grade : ℕ
  small : toUngatedRealTest.size < ENNReal.ofReal (1 / ((grade : ℝ) + 1))
namespace GradedRealTest
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
public def Allowed (A : Set (GradedRealTest d π EStar)) (c : GradedRealTest d π EStar) : Prop :=
  c.toUngatedRealTest.CompatibleWith
    (insert (UngatedRealTest.zeroTest d π EStar) (toUngatedRealTest '' A))
theorem Allowed.mono {A B : Set (GradedRealTest d π EStar)} {c : GradedRealTest d π EStar}
    (h : Allowed B c) (hAB : A ⊆ B) : Allowed A c :=
  UngatedRealTest.CompatibleWith.mono h (insert_subset_insert (image_mono hAB))
theorem exists_countable_selection :
    ∃ A : ℕ → Set (GradedRealTest d π EStar),
      A 0 = ∅ ∧ (∀ n, (A n).Finite) ∧ Monotone A ∧
      (∀ n, (A (n + 1) \ A n).Subsingleton) ∧
      (∀ n c, c ∈ A (n + 1) \ A n → Allowed (A n) c) ∧
      (⋃ n, A n).Countable ∧
      ∀ c, Allowed (⋃ n, A n) c → ∀ x ∈ c.toUngatedRealTest.openEnds,
        ∃ e ∈ ⋃ n, A n, e.grade = c.grade ∧ x ∈ e.toUngatedRealTest.openEnds := by
  apply exists_countable_graded_open_selection
    (fun c : GradedRealTest d π EStar => c.toUngatedRealTest.openEnds)
    (fun c => c.toUngatedRealTest.open_openEnds) grade Allowed
  intro A B hAB c hc
  exact ⟨c, hc.mono hAB, rfl, Subset.rfl⟩
theorem exists_delayed_countable_selection :
    ∃ A : ℕ → Set (GradedRealTest d π EStar),
      A 0 = ∅ ∧ A 1 = ∅ ∧ Monotone A ∧
      (∀ n, (A (n + 1) \ A n).Subsingleton) ∧
      (∀ n c, c ∈ A (n + 1) \ A n → Allowed (A n) c) ∧
      (⋃ n, A n).Countable ∧
      ∀ c, Allowed (⋃ n, A n) c → ∀ x ∈ c.toUngatedRealTest.openEnds,
        ∃ e ∈ ⋃ n, A n, e.grade = c.grade ∧ x ∈ e.toUngatedRealTest.openEnds := by
  obtain ⟨A, hzero, _, hmono, hsingle, hnew, hcount, hcover⟩ :=
    exists_countable_selection (d := d) (π := π) (EStar := EStar)
  refine ⟨delayedSelection A, rfl, hzero, delayedSelection_mono A hmono,
    delayedSelection_single A hzero hsingle, ?_, ?_, ?_⟩
  · intro n c hc
    cases n with
    | zero => simp [delayedSelection, hzero] at hc
    | succ n => exact hnew n c hc
  · simpa only [iUnion_delayedSelection] using hcount
  · simpa only [iUnion_delayedSelection] using hcover
end GradedRealTest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TorusProjection ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem torus_projection_measurePreserving {I J : Type*} [Fintype I] [Fintype J]
    (e : J → I) (he : Injective e) :
    MeasurePreserving (fun θ : I → UnitAddCircle => θ ∘ e) volume volume := by
  let f : (I → UnitAddCircle) →+ (J → UnitAddCircle) :=
    { toFun := fun θ => θ ∘ e
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Surjective f := by
    intro θ
    refine ⟨Function.extend e θ (fun _ => 0), ?_⟩
    funext j
    exact he.extend_apply θ (fun _ => 0) j
  apply AddMonoidHom.measurePreserving (f := f)
    (by exact continuous_pi fun j => continuous_apply (e j)) hsurj
  change (Measure.pi (fun _ : I => (volume : Measure UnitAddCircle))) univ =
    (Measure.pi (fun _ : J => (volume : Measure UnitAddCircle))) univ
  simp [Measure.pi_univ, AddCircle.measure_univ]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteTupleCompatibility ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩
variable {X : Type*} [TopologicalSpace X]
public def levelRelation (H : ℕ → Set (UnitAddCircle × X)) (i : ℕ) : Set (X × UnitAddCircle) :=
  Prod.swap ⁻¹' H i
public def OrderedLevelNullCompatibility (H : ℕ → Set (UnitAddCircle × X)) (F : Set X) : Prop :=
  ∀ (j n : ℕ) (l : Fin n → ℕ), (∀ k, l k < j) →
    ((volume : Measure UnitAddCircle).prod
      (volume : Measure (Fin n → UnitAddCircle)))
      (freeComponentFailure F (levelRelation H j) (levelRelation H) l) = 0
theorem ae_finite_tuple_ordered_compatibility
    (H : ℕ → Set (UnitAddCircle × X)) (F : Set X)
    (hP : OrderedLevelNullCompatibility H F) {n m : ℕ}
    (l : Fin n → ℕ) (r : Fin m → ℕ) :
    ∀ᵐ p ∂((volume : Measure (Fin n → UnitAddCircle)).prod
      (volume : Measure (Fin m → UnitAddCircle))),
      ∀ j : Fin m, ∀ A : Finset (Fin n), (∀ k ∈ A, l k < r j) →
        ∀ x ∈ F, (p.2 j, x) ∈ H (r j) →
          ¬ (connectedComponentIn (⋃ k ∈ A, {y | (p.1 k, y) ∈ H (l k)}) x).Nontrivial := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro A
  by_cases horder : ∀ k ∈ A, l k < r j
  · let e : Fin (Fintype.card A) → Fin n := fun k => ((Fintype.equivFin A).symm k).val
    have he : Injective e := Subtype.val_injective.comp (Fintype.equivFin A).symm.injective
    have hp := hP (r j) (Fintype.card A) (l ∘ e) (fun k =>
      horder (e k) ((Fintype.equivFin A).symm k).property)
    have hproj : MeasurePreserving
        (fun p : (Fin n → UnitAddCircle) × (Fin m → UnitAddCircle) => (p.2 j, p.1 ∘ e))
        (volume.prod volume) (volume.prod volume) := by
      exact Measure.measurePreserving_swap.comp
        ((torus_projection_measurePreserving e he).prod
          (measurePreserving_eval (fun _ : Fin m => (volume : Measure UnitAddCircle)) j))
    have hzero := hproj.quasiMeasurePreserving.preimage_null hp
    have hgood : ∀ᵐ p ∂((volume : Measure (Fin n → UnitAddCircle)).prod
        (volume : Measure (Fin m → UnitAddCircle))),
        (p.2 j, p.1 ∘ e) ∉ freeComponentFailure F (levelRelation H (r j))
          (levelRelation H) (l ∘ e) := by
      rw [ae_iff]
      simpa only [Set.preimage, not_not, ofPred_mem_eq] using hzero
    filter_upwards [hgood] with p hp
    intro _ x hx hj hnt
    apply hp
    have hset : {y | (y, p.1 ∘ e) ∈ finiteLevelUnionGraph (levelRelation H) (l ∘ e)} =
        ⋃ k ∈ A, {y | (p.1 k, y) ∈ H (l k)} := by
      ext y
      constructor
      · intro hy
        obtain ⟨k, hk⟩ := mem_iUnion.mp hy
        exact mem_iUnion₂.mpr ⟨e k, ((Fintype.equivFin A).symm k).property, hk⟩
      · intro hy
        obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
        refine mem_iUnion.mpr ⟨(Fintype.equivFin A) ⟨k, hk⟩, ?_⟩
        change (p.1 (e ((Fintype.equivFin A) ⟨k, hk⟩)), y) ∈
          H (l (e ((Fintype.equivFin A) ⟨k, hk⟩)))
        simpa only [e, Equiv.symm_apply_apply, mem_ofPred_eq] using hyk
    refine ⟨(x, p.2 j, p.1 ∘ e), ⟨hx, hj, ?_⟩, rfl⟩
    change (connectedComponentIn {y | (y, p.1 ∘ e) ∈
      finiteLevelUnionGraph (levelRelation H) (l ∘ e)} x).Nontrivial
    rwa [hset]
  · exact Eventually.of_forall fun _ h => (horder h).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealTestLevelData ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public def realTestLevelData (d : PathCodeData Sphere Sphere) {π : Sphere → Sphere}
    {EStar : Set Sphere} (c : ℕ → UngatedRealTest d π EStar) : PathCodeData Sphere Sphere :=
  {d with
    levels := fun i => Prod.swap ⁻¹' circleBandGraph d.quotientDomain (c i).coordinate.quotient
    levelWeights := fun i => d.dust.indicator (c i).weight}
namespace realTestLevelData
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
  (c : ℕ → UngatedRealTest d π EStar)
public def previous (i : ℕ) : PhysicalRealCoordinate (realTestLevelData d c) π :=
  (c i).coordinate.rebase rfl rfl
theorem weight_finite (i : ℕ) : (∑' x, (realTestLevelData d c).levelWeights i x ^ 2) < ∞ := by
  apply lt_of_le_of_lt (b := ∑' x, (c i).weight x ^ 2) _ (c i).weight_finite
  apply ENNReal.tsum_le_tsum
  intro x
  change (d.dust.indicator (c i).weight x) ^ 2 ≤ (c i).weight x ^ 2
  by_cases hx : x ∈ d.dust
  · simp only [indicator_of_mem hx, le_refl]
  · simp only [indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0), zero_le]
theorem marked_weights (M : Set Sphere)
    (hM : ∀ i, (c i).exclusions ∩ d.dust ⊆ M) (i : ℕ) :
    support ((realTestLevelData d c).levelWeights i) ⊆ M := by
  intro x hx
  change d.dust.indicator (c i).weight x ≠ 0 at hx
  by_cases hxB : x ∈ d.dust
  · rw [indicator_of_mem hxB] at hx
    exact hM i ⟨(c i).weight_support hx, hxB⟩
  · exact (hx (indicator_of_notMem hxB _)).elim
theorem point_bound (hU : IsOpen d.quotientDomain) (hdense : Dense d.quotientDomain)
    (hBU : d.dustᶜ ⊆ d.quotientDomain) (i : ℕ) (x : Sphere) :
    volume {t | (t, x) ∈ (realTestLevelData d c).levels i} ≤
      (realTestLevelData d c).levelWeights i x := by
  change volume {t | (x, t) ∈ circleBandGraph d.quotientDomain (c i).coordinate.quotient} ≤
    d.dust.indicator (c i).weight x
  have hunit (y : Sphere) (_ : y ∈ d.quotientDomain) : |(c i).coordinate.quotient y| ≤ 1 := by
    rw [abs_of_nonneg ((c i).coordinate.quotient_unit y).1]
    exact ((c i).coordinate.quotient_unit y).2
  by_cases hx : x ∈ d.dust
  · rw [indicator_of_mem hx]
    exact (volume_circleBandGraph_incidence_le_budget hunit
      (by rw [hdense.closure_eq]; trivial) le_rfl).trans ((c i).band_bound x hx)
  · rw [indicator_of_notMem hx]
    have he : {t | (x, t) ∈ circleBandGraph d.quotientDomain (c i).coordinate.quotient} =
        {((c i).coordinate.quotient x : UnitAddCircle)} := by
      ext t
      change (x, t) ∈ circleBandGraph d.quotientDomain (c i).coordinate.quotient ↔
        t = ((c i).coordinate.quotient x : UnitAddCircle)
      rw [circleBandGraph_on_open hU (c i).coordinate.quotient_continuous (hBU hx)]
      exact eq_comm
    rw [he, unitAddCircle_volume_singleton]
theorem unique_free_trace (hdense : Dense d.quotientDomain) (M : Set Sphere)
    (hM : ∀ i, (c i).exclusions ∩ d.dust ⊆ M)
    (x : Sphere) (hx : x ∈ d.dust \ M) (i : ℕ) (a b : UnitAddCircle)
    (ha : (a, x) ∈ (realTestLevelData d c).levels i)
    (hb : (b, x) ∈ (realTestLevelData d c).levels i) : a = b := by
  have hunit (y : Sphere) (_ : y ∈ d.quotientDomain) : |(c i).coordinate.quotient y| ≤ 1 := by
    rw [abs_of_nonneg ((c i).coordinate.quotient_unit y).1]
    exact ((c i).coordinate.quotient_unit y).2
  have hcl : x ∈ closure d.quotientDomain := by rw [hdense.closure_eq]; trivial
  have hw : (c i).weight x = 0 := by
    by_contra h
    exact hx.2 (hM i ⟨(c i).weight_support h, hx.1⟩)
  have hle : limsup (c i).coordinate.quotient (𝓝[d.quotientDomain] x) -
      liminf (c i).coordinate.quotient (𝓝[d.quotientDomain] x) ≤ 0 := by
    apply ENNReal.ofReal_eq_zero.mp
    exact le_antisymm (by simpa only [hw] using (c i).band_bound x hx.1) bot_le
  have heq : limsup (c i).coordinate.quotient (𝓝[d.quotientDomain] x) =
      liminf (c i).coordinate.quotient (𝓝[d.quotientDomain] x) :=
    sub_eq_zero.mp (le_antisymm hle (boundary_width_nonneg hunit hcl))
  have hf : {t | (x, t) ∈ circleBandGraph d.quotientDomain (c i).coordinate.quotient} =
      {((liminf (c i).coordinate.quotient (𝓝[d.quotientDomain] x) : ℝ) : UnitAddCircle)} := by
    rw [circleBandGraph_fiber_eq_image_realFiber,
      intervalFiberHull_clusterGraph_eq_boundary_band hunit hcl, heq, Icc_self,
      image_singleton]
  have ha' : a ∈ ({t | (x, t) ∈ circleBandGraph d.quotientDomain (c i).coordinate.quotient}) := ha
  have hb' : b ∈ ({t | (x, t) ∈ circleBandGraph d.quotientDomain (c i).coordinate.quotient}) := hb
  rw [hf] at ha' hb'
  exact ha'.trans hb'.symm
theorem level_relation (i : ℕ) :
    levelRelation (realTestLevelData d c).levels i =
      circleBandGraph d.quotientDomain (c i).coordinate.quotient := by
  ext p
  rfl
theorem compatibility {M : Set Sphere}
    (hB : d.dust = π '' d.physicalDomainᶜ)
    (F : FiniteTransfer.CountableRealCoordinates d.physicalDomain π (fun x : M => x.val))
    (hF : F.NaturalCompatibility)
    (hsource : F.source = d.quotientDomain)
    (hcoordinate : ∀ k, F.coordinate k = (c k).coordinate.quotient) :
    OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ M) := by
  intro j n labels hlt
  have h := hF j n labels hlt
  have hrel : levelRelation (realTestLevelData d c).levels =
      (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient) :=
    funext (level_relation c)
  rw [hrel]
  simpa only [← hB, Subtype.range_val, hsource, hcoordinate, level_relation,
    MeasureTheory.volume_pi] using h
end realTestLevelData
omit [MeasurableSpace C(PathTime, Sphere)] in
theorem OrderedLevelNullCompatibility.mono {H : ℕ → Set (UnitAddCircle × Sphere)}
    {F K : Set Sphere} (h : OrderedLevelNullCompatibility H K) (hFK : F ⊆ K) :
    OrderedLevelNullCompatibility H F := by
  intro j n labels hlt
  apply measure_mono_null _ (h j n labels hlt)
  rintro _ ⟨⟨x, t, θ⟩, hx, rfl⟩
  exact ⟨(x, t, θ), ⟨hFK hx.1, hx.2⟩, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SelectedBarrierTest ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace GradedRealTest
theorem exists_allowed_of_small_barrier
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
    (c : ℕ → UngatedRealTest d π EStar) (M : Set Sphere)
    (hM : ∀ i, (c i).exclusions ∩ d.dust ⊆ M)
    (A : Set (GradedRealTest d π EStar))
    (hselected : ∀ a ∈ insert (UngatedRealTest.zeroTest d π EStar)
      (toUngatedRealTest '' A), ∃ i, c i = a)
    {regions : ℕ → Set Sphere}
    (hopen : ∀ n, IsOpen (regions n))
    (R : CompatibleRealBarrier (realTestLevelData d c) π
      (realTestLevelData.previous c) M EStar regions
      (fun _ => ((0 : ℂ) : Sphere)) univ)
    (k : ℕ) (hsmall : R.controlledSize < ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    ∃ b : GradedRealTest d π EStar,
      Allowed A b ∧ b.grade = k ∧ b.region = regions R.level := by
  classical
  let labels (a : UngatedRealTest d π EStar) : ℕ :=
    if h : ∃ i, c i = a then Classical.choose h else 0
  have hlabels (a) (ha : a ∈ insert (UngatedRealTest.zeroTest d π EStar)
      (toUngatedRealTest '' A)) : c (labels a) = a := by
    have h := hselected a ha
    dsimp only [labels]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let R' : CompatibleRealBarrier d π (fun i => (c i).coordinate) M EStar regions
      (fun _ => ((0 : ℂ) : Sphere)) univ :=
    R.rebase rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
  let b : GradedRealTest d π EStar :=
    { toUngatedRealTest := UngatedRealTest.of_barrier R' (hopen R'.level)
      grade := k
      small := by
        rw [UngatedRealTest.size_of_barrier]
        exact hsmall }
  refine ⟨b, ?_, rfl, rfl⟩
  apply UngatedRealTest.of_barrier_compatible R' (hopen R'.level) _ labels
  · intro a ha
    rw [← hlabels a ha]
    exact hM (labels a)
  · intro a ha
    rw [hlabels a ha]
end GradedRealTest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.BorelDensityBudget ===
section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace.CountablyGenerated X]
public def BoundedDensityBudget (σ μ : Measure X) (mass energy : ℝ≥0∞) : Prop :=
  μ univ ≤ mass ∧ ∃ g : X → ℝ≥0∞,
    Measurable g ∧ μ = σ.withDensity g ∧ (∫⁻ x, g x ^ 2 ∂σ) ≤ energy
theorem measurableSet_boundedDensityBudget
    (μ : Z → Measure X) (hμ : Measurable μ)
    (σ : Measure X) [IsFiniteMeasure σ]
    (mass energy : ℝ≥0∞) (hmass : mass < ∞) :
    MeasurableSet {z | BoundedDensityBudget σ (μ z) mass energy} := by
  classical
  let A : Set Z := {z | μ z univ ≤ mass}
  have hA : MeasurableSet A :=
    measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hμ) measurable_const
  let κ : Kernel Z X := ⟨A.piecewise μ (fun _ => 0), hμ.piecewise hA measurable_const⟩
  let : IsFiniteKernel κ := ⟨⟨mass, hmass, fun z => by
    change A.piecewise μ (fun _ => 0) z univ ≤ mass
    by_cases hz : z ∈ A
    · change μ z univ ≤ mass at hz
      simpa only [Set.piecewise_eq_of_mem A μ _ hz] using hz
    · simp [Set.piecewise_eq_of_notMem A μ _ hz]⟩⟩
  let η : Kernel Z X := Kernel.const Z σ
  have heq (z : Z) (hz : z ∈ A) : κ z = μ z := by
    change A.piecewise μ (fun _ => 0) z = μ z
    exact Set.piecewise_eq_of_mem A μ _ hz
  have hrn (z : Z) : κ.rnDeriv η z =ᵐ[σ] (κ z).rnDeriv σ :=
    Kernel.rnDeriv_eq_rnDeriv_measure
  have hmeas : Measurable (fun z => ∫⁻ x, κ.rnDeriv η z x ^ 2 ∂σ) :=
    (Kernel.measurable_rnDeriv κ η).pow_const 2 |>.lintegral_prod_right'
  have hset : MeasurableSet {z | κ z ≪ σ ∧
      (∫⁻ x, κ.rnDeriv η z x ^ 2 ∂σ) ≤ energy} :=
    (Kernel.measurableSet_absolutelyContinuous κ η).inter
      (measurableSet_le hmeas measurable_const)
  convert hA.inter hset using 1
  ext z
  change BoundedDensityBudget σ (μ z) mass energy ↔
    z ∈ A ∧ κ z ≪ σ ∧ (∫⁻ x, κ.rnDeriv η z x ^ 2 ∂σ) ≤ energy
  constructor
  · rintro ⟨hz, g, hg, hμg, hge⟩
    have hk : κ z = σ.withDensity g := (heq z hz).trans hμg
    refine ⟨hz, hk ▸ withDensity_absolutelyContinuous _ _, ?_⟩
    have hrng : κ.rnDeriv η z =ᵐ[σ] g :=
      (hrn z).trans (by rw [hk]; exact Measure.rnDeriv_withDensity σ hg)
    apply le_trans (le_of_eq (lintegral_congr_ae ?_)) hge
    filter_upwards [hrng] with x hx
    exact congrArg (fun t : ℝ≥0∞ => t ^ 2) hx
  · rintro ⟨hz, hac, he⟩
    refine ⟨hz, κ.rnDeriv η z, Kernel.measurable_rnDeriv_right κ η z, ?_, he⟩
    rw [← heq z hz]
    exact ((withDensity_congr_ae (hrn z)).trans
      (Measure.withDensity_rnDeriv_eq (κ z) σ hac)).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.DensityMassBound ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MeasurableSpace X]
public def densityMassBound (σ : Measure X) (energy : ℝ≥0∞) : ℝ≥0∞ :=
  energy ^ (1 / 2 : ℝ) * (σ univ) ^ (1 / 2 : ℝ)
theorem densityMassBound_lt_top (σ : Measure X) [IsFiniteMeasure σ]
    {energy : ℝ≥0∞} (henergy : energy < ∞) : densityMassBound σ energy < ∞ := by
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) henergy.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top σ univ))
theorem mass_le_densityMassBound (σ : Measure X) {g : X → ℝ≥0∞}
    (hg : Measurable g) {energy : ℝ≥0∞} (henergy : (∫⁻ x, g x ^ 2 ∂σ) ≤ energy) :
    (σ.withDensity g) univ ≤ densityMassBound σ energy := by
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hconj hg.aemeasurable
    (g := fun _ => 1) measurable_const.aemeasurable
  have hb : (∫⁻ x, g x ∂σ) ≤
      (∫⁻ x, g x ^ 2 ∂σ) ^ (1 / 2 : ℝ) * (σ univ) ^ (1 / 2 : ℝ) := by
    simpa [Pi.mul_apply, ENNReal.rpow_two] using h
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact hb.trans (mul_le_mul' (ENNReal.rpow_le_rpow henergy (by norm_num)) le_rfl)
theorem boundedDensityBudget_of_square_bound (σ : Measure X) (μ : Measure X)
    {g : X → ℝ≥0∞} (hg : Measurable g) (hμ : μ = σ.withDensity g)
    {energy : ℝ≥0∞} (henergy : (∫⁻ x, g x ^ 2 ∂σ) ≤ energy) :
    BoundedDensityBudget σ μ (densityMassBound σ energy) energy := by
  refine ⟨?_, g, hg, hμ, henergy⟩
  rw [hμ]
  exact mass_le_densityMassBound σ hg henergy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LocalizedSquareMass ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MeasurableSpace X]
theorem localized_square_mass_bound (σ : Measure X) {g : X → ℝ≥0∞}
    (hg : Measurable g) {A : Set X} (hA : MeasurableSet A) :
    ((σ.withDensity g) A) ^ 2 ≤ (∫⁻ x in A, g x ^ 2 ∂σ) * σ A := by
  have h := mass_le_densityMassBound (σ.restrict A) hg
    (le_refl (∫⁻ x, g x ^ 2 ∂σ.restrict A))
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  rw [withDensity_apply _ hA]
  apply (pow_le_pow_left' h 2).trans_eq
  rw [densityMassBound, mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num
theorem tendsto_local_square_energy_zero (σ : Measure X) {g : X → ℝ≥0∞}
    (hgfin : (∫⁻ x, g x ^ 2 ∂σ) < ∞)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A)
    (hnull : σ (⋂ n, A n) = 0) :
    Tendsto (fun n => ∫⁻ x in A n, g x ^ 2 ∂σ) atTop (𝓝 0) := by
  let ν := σ.withDensity (fun x => g x ^ 2)
  have hfin : ν univ < ∞ := by
    rw [show ν = σ.withDensity (fun x => g x ^ 2) from rfl,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hgfin
  have hν : IsFiniteMeasure ν := ⟨hfin⟩
  have hz : ν (⋂ n, A n) = 0 := withDensity_absolutelyContinuous σ _ hnull
  have ht := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (hA n).nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  rw [hz] at ht
  simpa only [Function.comp_def, ν, withDensity_apply _ (hA _)] using ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ShrinkingOccupationEnergy ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem square_density_null_of_density_null {Y : Type*} [MeasurableSpace Y]
    (σ : Measure Y) (g : Y → ℝ≥0∞) (hg : Measurable g)
    {A : Set Y} (hA : MeasurableSet A) (hz : (σ.withDensity g) A = 0) :
    (σ.withDensity (fun x => g x ^ 2)) A = 0 := by
  rw [withDensity_apply _ hA] at hz ⊢
  have he := (lintegral_eq_zero_iff hg).mp hz
  apply (lintegral_eq_zero_iff (hg.pow_const 2)).mpr
  filter_upwards [he] with x hx
  change g x ^ 2 = 0
  have hx' : g x = 0 := hx
  rw [hx', zero_pow (by decide : (2 : ℕ) ≠ 0)]
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem meanCodeOccupation_compl (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (P : ProbabilityMeasure (BasePathCode d)) :
    meanCodeOccupation d P d.physicalDomainᶜ = 0 := by
  rw [meanCodeOccupation_apply d hU P hG.measurableSet.compl]
  have hz (Γ : BasePathCode d) : baseCodeOccupation d Γ d.physicalDomainᶜ = 0 :=
    dyadicPhysicalOccupation_compl d.domainEquiv hG d.basePoint (baseCodePhysicalPath d Γ)
  simp only [hz, lintegral_zero]
theorem tendsto_shrinking_occupation_energy (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (P : ProbabilityMeasure (BasePathCode d)) (σ : Measure Y)
    (g : Y → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanCodeOccupation d P = σ.withDensity g)
    (henergy : (∫⁻ x, g x ^ 2 ∂σ) < ∞)
    (A : ℕ → Set Y) (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A)
    (hshrink : (⋂ n, A n) ⊆ d.physicalDomainᶜ) :
    Tendsto (fun n => ∫⁻ x in A n, g x ^ 2 ∂σ) atTop (𝓝 0) := by
  let ν := σ.withDensity (fun x => g x ^ 2)
  have hfin : IsFiniteMeasure ν := ⟨by
    simpa only [ν, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] using henergy⟩
  have hz : ν d.physicalDomainᶜ = 0 :=
    square_density_null_of_density_null σ g hg hG.measurableSet.compl
      (hocc ▸ meanCodeOccupation_compl d hU hG P)
  have hint : ν (⋂ n, A n) = 0 := measure_mono_null hshrink hz
  have ht := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (hA n).nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  rw [hint] at ht
  simpa only [ν, Function.comp_def, withDensity_apply _ (hA _)] using ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.OccupationNeighborhood ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem exists_open_small_occupation_energy (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (hG : IsOpen d.physicalDomain)
    (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Y → X) (hπ : Continuous π)
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (P : ProbabilityMeasure (BasePathCode d)) (σ : Measure Y) (g : Y → ℝ≥0∞)
    (hg : Measurable g) (hocc : meanCodeOccupation d P = σ.withDensity g)
    (henergy : (∫⁻ y, g y ^ 2 ∂σ) < ∞) (p : X) (hp : p ∈ d.dust)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ (∫⁻ y in π ⁻¹' O, g y ^ 2 ∂σ) < ε := by
  let ν : Measure Y := σ.withDensity (fun y => g y ^ 2)
  let : IsFiniteMeasure ν := ⟨by
    simpa only [ν, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] using henergy⟩
  have hnull : ν d.physicalDomainᶜ = 0 :=
    square_density_null_of_density_null σ g hg hG.measurableSet.compl
      (hocc ▸ meanCodeOccupation_compl d hU hG P)
  have hfiber : π ⁻¹' {p} ⊆ d.physicalDomainᶜ := by
    intro y hy hyG
    have hyp : π y = p := hy
    have hyU := (d.domainEquiv ⟨y, hyG⟩).property
    rw [he ⟨y, hyG⟩, hyp] at hyU
    exact disjoint_left.mp hdisj hyU hp
  have hz : ν.map π {p} = 0 := by
    rw [Measure.map_apply hπ.measurable (measurableSet_singleton p)]
    exact measure_mono_null hfiber hnull
  obtain ⟨O, hpO, hO, hm⟩ := ({p} : Set X).exists_isOpen_lt_of_lt (μ := ν.map π)
    ε (hz ▸ hε)
  refine ⟨O, hO, hpO (mem_singleton p), ?_⟩
  rwa [Measure.map_apply hπ.measurable hO.measurableSet,
    withDensity_apply _ (hπ.measurable hO.measurableSet)] at hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ExitTimeMeasurability ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem firstExit_notMem_of_exists (γ : C(PathTime, X)) {V : Set X}
    (hV : IsOpen V) (hex : ∃ t, γ t ∉ V) : γ (firstExitTime γ V) ∉ V :=
  (hV.isClosed_compl.preimage γ.continuous).isCompact.sInf_mem hex
theorem lt_firstExit_iff_mapsTo (γ : C(PathTime, X)) {V : Set X} (hV : IsOpen V)
    {t : PathTime} (ht : t < ⊤) :
    t < firstExitTime γ V ↔ MapsTo γ (Iic t) V := by
  constructor
  · intro h s hs
    exact mem_before_firstExit γ V (hs.trans_lt h)
  · intro h
    by_contra hn
    have hle : firstExitTime γ V ≤ t := le_of_not_gt hn
    by_cases hex : ∃ s, γ s ∉ V
    · exact firstExit_notMem_of_exists γ hV hex (h hle)
    · have he : {s | γ s ∉ V} = ∅ := not_nonempty_iff_eq_empty.mp hex
      have htop : firstExitTime γ V = ⊤ := by rw [firstExitTime, he, sInf_empty]
      exact ht.not_ge (htop ▸ hle)
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem measurable_firstExitTime (V : Set X) (hV : IsOpen V) :
    Measurable (fun γ : C(PathTime, X) => firstExitTime γ V) := by
  apply measurable_of_Ioi
  intro t
  by_cases ht : t = ⊤
  · subst t
    simp
  · have he : (fun γ : C(PathTime, X) => firstExitTime γ V) ⁻¹' Ioi t =
        {γ : C(PathTime, X) | MapsTo γ (Iic t) V} := by
      ext γ
      exact lt_firstExit_iff_mapsTo γ hV (lt_top_iff_ne_top.mpr ht)
    rw [he]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isClosed_Iic.isCompact hV).measurableSet
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem continuous_reversedPath : Continuous (reversedPath (X := X)) :=
  ContinuousMap.continuous_precomp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
theorem measurable_lastEntryTime (V : Set X) (hV : IsOpen V) :
    Measurable (fun γ : C(PathTime, X) => lastEntryTime γ V) :=
  unitInterval.continuous_symm.measurable.comp
    ((measurable_firstExitTime V hV).comp continuous_reversedPath.measurable)
theorem measurable_lastEntryLocation (V : Set X) (hV : IsOpen V)
    [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun γ : C(PathTime, X) => γ (lastEntryTime γ V)) :=
  continuous_eval.measurable.comp (measurable_id.prodMk (measurable_lastEntryTime V hV))
omit [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)] in
theorem mem_after_lastEntry (γ : C(PathTime, X)) (V : Set X) {t : PathTime}
    (ht : lastEntryTime γ V < t) : γ t ∈ V := by
  have hlt : unitInterval.symm t < firstExitTime (reversedPath γ) V :=
    unitInterval.symm_lt_comm.mpr ht
  have hm := mem_before_firstExit (reversedPath γ) V hlt
  simpa only [reversedPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    unitInterval.symm_symm] using hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LastEntryLaw ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
public noncomputable def pMap {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : ProbabilityMeasure Ω) (f : Ω → T) : ProbabilityMeasure T :=
  open Classical in
  if h : AEMeasurable f μ then μ.map h
  else ⟨Measure.dirac (f (Classical.choice (by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : (μ : Measure Ω) univ = 0 := by rw [eq_empty_of_isEmpty univ, measure_empty]
    simp at h0))), inferInstance⟩
theorem pMap_eq {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : ProbabilityMeasure Ω) {f : Ω → T} (h : AEMeasurable f μ) :
    pMap μ f = μ.map h := by unfold pMap; classical exact dif_pos h
public def lastEntryLaw (μ : ProbabilityMeasure C(PathTime, X)) (V : Set X) : ProbabilityMeasure X :=
  pMap μ (fun γ => γ (lastEntryTime γ V))
theorem lastEntryLaw_singleton_le_hit (μ : ProbabilityMeasure C(PathTime, X))
    (V : Set X) (hV : IsOpen V) (x : X) :
    (lastEntryLaw μ V : Measure X) {x} ≤ pathHitProbability μ x := by
  rw [lastEntryLaw, pMap_eq μ (measurable_lastEntryLocation V hV).aemeasurable,
    ProbabilityMeasure.map_apply' μ (measurable_lastEntryLocation V hV).aemeasurable (measurableSet_singleton x)]
  apply measure_mono
  intro γ hγ
  exact ⟨lastEntryTime γ V, hγ⟩
omit [SecondCountableTopology X] in
theorem lastEntryLaw_boundary_support (μ : ProbabilityMeasure C(PathTime, X))
    (V : Set X) (hV : IsOpen V)
    (hend : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), γ ⊥ ∉ V ∧ γ ⊤ ∈ V) :
    (lastEntryLaw μ V : Measure X) (frontier V)ᶜ = 0 := by
  rw [lastEntryLaw, pMap_eq μ (measurable_lastEntryLocation V hV).aemeasurable,
    ProbabilityMeasure.map_apply' μ (measurable_lastEntryLocation V hV).aemeasurable isClosed_frontier.measurableSet.compl]
  apply measure_mono_null (t := {γ | ¬ (γ ⊥ ∉ V ∧ γ ⊤ ∈ V)})
  · intro γ hγ hends
    exact hγ (lastEntry_frontier γ hV hends.1 hends.2)
  · exact ae_iff.mp hend
theorem lastEntryLaw_nullSingletonClass (μ : ProbabilityMeasure C(PathTime, X))
    (V : Set X) (hV : IsOpen V)
    (hend : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), γ ⊥ ∉ V ∧ γ ⊤ ∈ V)
    (havoid : ∀ x ∈ frontier V, pathHitProbability μ x = 0) :
    NullSingletonClass (lastEntryLaw μ V : Measure X) := by
  constructor
  intro x
  by_cases hx : x ∈ frontier V
  · exact le_antisymm ((lastEntryLaw_singleton_le_hit μ V hV x).trans_eq (havoid x hx)) bot_le
  · exact measure_mono_null (singleton_subset_iff.mpr hx)
      (lastEntryLaw_boundary_support μ V hV hend)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LocalMassVanishing ===
section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem local_mass_vanishing {X : Type*} [MeasurableSpace X]
    (σ : Measure X) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hgfin : (∫⁻ x, g x ^ 2 ∂σ) < ∞)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A)
    (hnull : σ (⋂ n, A n) = 0) (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n)
    (K p : ℝ≥0∞) (hK : K ≠ ∞)
    (harea : ∀ n, σ (A n) ≤ K * (r n : ℝ≥0∞) ^ 2)
    (hmass : ∀ n, (r n : ℝ≥0∞) * p ≤ (σ.withDensity g) (A n)) : p = 0 := by
  have hb (n : ℕ) : p ^ 2 ≤ (∫⁻ x in A n, g x ^ 2 ∂σ) * K := by
    have hmul : p ^ 2 * (r n : ℝ≥0∞) ^ 2 ≤
        ((∫⁻ x in A n, g x ^ 2 ∂σ) * K) * (r n : ℝ≥0∞) ^ 2 := by
      calc
        _ = ((r n : ℝ≥0∞) * p) ^ 2 := by rw [mul_pow, mul_comm]
        _ ≤ ((σ.withDensity g) (A n)) ^ 2 := pow_le_pow_left' (hmass n) 2
        _ ≤ (∫⁻ x in A n, g x ^ 2 ∂σ) * σ (A n) := localized_square_mass_bound σ hg (hA n)
        _ ≤ (∫⁻ x in A n, g x ^ 2 ∂σ) * (K * (r n : ℝ≥0∞) ^ 2) :=
          mul_le_mul' le_rfl (harea n)
        _ = _ := (mul_assoc _ _ _).symm
    exact (ENNReal.mul_le_mul_iff_left
      (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr (hr n).ne'))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)).mp hmul
  have ht := ENNReal.Tendsto.mul_const
    (tendsto_local_square_energy_zero σ hgfin A hA hanti hnull) (Or.inr hK)
  have hp : p ^ 2 ≤ 0 := by
    have ht' : Tendsto (fun n => (∫⁻ x in A n, g x ^ 2 ∂σ) * K) atTop (𝓝 0) := by
      simpa using ht
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht' (Eventually.of_forall hb)
  simpa using (le_antisymm hp bot_le : p ^ 2 = 0)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ProbabilityMixtureMap ===
section
open MeasureTheory
noncomputable section
namespace CircleDomainRigidity
variable {Ω T Z : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace Z]
theorem measurable_probability_pushforward (f : Ω → T) (hf : Measurable f) :
    Measurable (fun μ : ProbabilityMeasure Ω => μ.map hf.aemeasurable) := by
  apply Measurable.subtype_mk
  exact (Measure.measurable_map f hf).comp measurable_subtype_coe
theorem probabilityMixture_map
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure Ω) (hlaw : Measurable law)
    (f : Ω → T) (hf : Measurable f) :
    (probabilityMixture P law hlaw).map hf.aemeasurable =
      probabilityMixture P (fun z => (law z).map hf.aemeasurable)
        ((measurable_probability_pushforward f hf).comp hlaw) := by
  apply Subtype.ext
  ext E hE
  change ((P : Measure Z).bind (fun z => (law z : Measure Ω))).map f E =
    ((P : Measure Z).bind (fun z => ((law z).map hf.aemeasurable : Measure T))) E
  have hm : Measurable (fun z => (law z : Measure Ω)) :=
    measurable_subtype_coe.comp hlaw
  have hn : Measurable (fun z => ((law z).map hf.aemeasurable : Measure T)) :=
    measurable_subtype_coe.comp ((measurable_probability_pushforward f hf).comp hlaw)
  rw [Measure.map_apply hf hE, Measure.bind_apply (hf hE) hm.aemeasurable,
    Measure.bind_apply hE hn.aemeasurable]
  apply lintegral_congr
  intro z
  exact (Measure.map_apply hf hE).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeLawMixtures ===
section
open MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)] [MeasurableSpace Z]
theorem measurable_codePathLaw (d : PathCodeData X Y) :
    Measurable (codePathLaw d) :=
  measurable_probability_pushforward (codePath d) (measurable_codePath d)
theorem codePathLaw_probabilityMixture (d : PathCodeData X Y)
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure (BasePathCode d))
    (hlaw : Measurable law) :
    codePathLaw d (probabilityMixture P law hlaw) =
      probabilityMixture P (fun z => codePathLaw d (law z))
        ((measurable_codePathLaw d).comp hlaw) :=
  probabilityMixture_map P law hlaw (codePath d) (measurable_codePath d)
theorem measurable_meanCodeTuple (d : PathCodeData X Y) :
    Measurable (meanCodeTuple d) :=
  (Measure.measurable_bind' (measurable_baseCodeTuple d)).comp measurable_subtype_coe
theorem meanCodeTuple_probabilityMixture (d : PathCodeData X Y)
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure (BasePathCode d))
    (hlaw : Measurable law) :
    meanCodeTuple d (probabilityMixture P law hlaw) =
      (P : Measure Z).bind (fun z => meanCodeTuple d (law z)) := by
  exact Measure.bind_bind (measurable_subtype_coe.comp hlaw).aemeasurable
    (measurable_baseCodeTuple d).aemeasurable
variable [MeasurableSpace Y] [BorelSpace Y]
  [BorelSpace C(PathTime, X)] [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem measurable_meanCodeOccupation (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) : Measurable (meanCodeOccupation d) :=
  (Measure.measurable_bind' (measurable_baseCodeOccupation d hU)).comp measurable_subtype_coe
theorem meanCodeOccupation_probabilityMixture (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain)
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure (BasePathCode d))
    (hlaw : Measurable law) :
    meanCodeOccupation d (probabilityMixture P law hlaw) =
      (P : Measure Z).bind (fun z => meanCodeOccupation d (law z)) := by
  exact Measure.bind_bind (measurable_subtype_coe.comp hlaw).aemeasurable
    (measurable_baseCodeOccupation d hU).aemeasurable
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FirstExitFragmentGeometry ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem antitone_interval_interiors {α : Type*} [LinearOrder α] (a : ℕ → α) (ha : Antitone a) :
    Pairwise (Disjoint on fun j => Ioo (a (j+1)) (a j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hj.2.trans_le (ha (Nat.add_one_le_iff.mpr hlt))).not_ge hi.1.le
  · exact (hi.2.trans_le (ha (Nat.add_one_le_iff.mpr hgt))).not_ge hj.1.le
variable {X : Type*} [TopologicalSpace X]
theorem firstExitTime_antitone (γ : C(PathTime, X)) (V : ℕ → Set X)
    (hV : ∀j, IsOpen (V j)) (hanti : Antitone V) (hend : γ ⊤ ∉ V 0) :
    Antitone (fun j => firstExitTime γ (V j)) := by
  intro i j hij
  apply firstExit_nested γ (hV i) (hanti hij)
  exact fun h => hend (hanti (Nat.zero_le i) h)
theorem firstExitFragments_disjoint (γ : C(PathTime, X)) (V : ℕ → Set X)
    (hV : ∀j, IsOpen (V j)) (hanti : Antitone V) (hend : γ ⊤ ∉ V 0) :
    Pairwise (Disjoint on fun j => Ioo (firstExitTime γ (V (j+1))) (firstExitTime γ (V j))) :=
  antitone_interval_interiors _ (firstExitTime_antitone γ V hV hanti hend)
theorem firstExitFragments_strict (γ : C(PathTime, X)) (V : ℕ → Set X)
    (hV : ∀j, IsOpen (V j)) (hnest : ∀j, closure (V (j+1)) ⊆ V j)
    {n : ℕ} (hstart : γ ⊥ ∈ V (n+1)) (hend : γ ⊤ ∉ V 0) {j : ℕ} (hj : j ≤ n) :
    firstExitTime γ (V (j+1)) < firstExitTime γ (V j) := by
  have hanti : Antitone V := antitone_nat_of_succ_le (fun j => subset_closure.trans (hnest j))
  exact firstExit_strict_nested γ (hV (j+1)) (hV j) (hnest j)
    (hanti (Nat.add_le_add_right hj 1) hstart)
    (fun h => hend (hanti (Nat.zero_le j) h))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FirstExitFragmentArray ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
public def firstExitFragmentArray (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j)) (n j : ℕ) : TaggedPhysicalPath d :=
  if hj : j ≤ n then restrictTaggedPhysicalPath d hU (Γ n) (hcut n j hj) else Γ n
omit [MeasurableSpace X] in
theorem firstExitFragmentArray_eq (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j)) {n j : ℕ} (hj : j ≤ n) :
    firstExitFragmentArray d hU Γ V hcut n j =
      restrictTaggedPhysicalPath d hU (Γ n) (hcut n j hj) := by
  simp only [firstExitFragmentArray, dif_pos hj]
omit [MeasurableSpace X] in
theorem firstExitFragmentArray_endpoints (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j)) {n j : ℕ} (hj : j ≤ n) :
    (firstExitFragmentArray d hU Γ V hcut n j).1.val ⊥ =
      (Γ n).1.val (firstExitTime (Γ n).1.val (V (j+1))) ∧
    (firstExitFragmentArray d hU Γ V hcut n j).1.val ⊤ =
      (Γ n).1.val (firstExitTime (Γ n).1.val (V j)) := by
  rw [firstExitFragmentArray_eq d hU Γ V hcut hj]
  exact ⟨restrictTaggedPhysicalPath_zero _ _ _ _, restrictTaggedPhysicalPath_one _ _ _ _⟩
omit [MeasurableSpace X] in
theorem firstExitFragmentArray_support (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j))
    (hV : ∀j, IsOpen (V j)) (hanti : Antitone V)
    (hstart : ∀n, (Γ n).1.val ⊥ ∈ V (n+1)) (hend : ∀n, (Γ n).1.val ⊤ ∉ V 0)
    {n j : ℕ} (hj : j ≤ n) :
    range (firstExitFragmentArray d hU Γ V hcut n j).1.val ⊆ closure (V j) := by
  rw [firstExitFragmentArray_eq d hU Γ V hcut hj, restrictTaggedPhysicalPath_range]
  rintro x ⟨t, ht, rfl⟩
  apply firstExit_initial_segment (Γ n).1.val (hV j)
    (hanti (show j ≤ n+1 by omega) (hstart n))
    (fun h => hend n (hanti (Nat.zero_le j) h))
  exact ht.2
variable [MeasurableSingletonClass X]
theorem firstExitFragmentArray_allowed (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (Γ : ℕ → TaggedPhysicalPath d) (V : ℕ → Set X)
    (hcut : ∀n j, j ≤ n → firstExitTime (Γ n).1.val (V (j+1)) <
      firstExitTime (Γ n).1.val (V j))
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (hΓ : ∀n, AllowedTaggedPath d ν N ((Γ n).1.val, (Γ n).2))
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    {n j : ℕ} (hj : j ≤ n) :
    AllowedTaggedPath d ν N ((firstExitFragmentArray d hU Γ V hcut n j).1.val,
      (firstExitFragmentArray d hU Γ V hcut n j).2) := by
  rw [firstExitFragmentArray_eq d hU Γ V hcut hj]
  exact restrictTaggedPhysicalPath_allowed d hU ν N (Γ n) (hΓ n) hpoint (hcut n j hj)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FirstEntryRestriction ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem physicalTollCost_affine_le (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) {a b : PathTime} (hab : a < b)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞) :
    physicalTollCost d g m (affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ hab) ≤
      physicalTollCost d g m γ := by
  unfold physicalTollCost
  rw [physicalCost_affine d.domainEquiv hU d.basePoint γ hab g hg]
  change _ + boundaryToll (affineRestrictedPath a b γ.val) m ≤ _
  rw [boundaryToll_affine γ.val m hab,
    physicalOccupation_integral d.domainEquiv hU d.basePoint γ g hg, boundaryToll_eq_timeToll]
  exact add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl)
    (timeToll_mono γ.val m (subset_univ _))
theorem exists_allowed_first_entry_prefix
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : TaggedPhysicalPath d) (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    {W : Set X} (hW : IsOpen W) (hstart : Γ.1.val ⊥ ∉ closure W)
    (hend : Γ.1.val ⊤ ∈ closure W)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
      ρ.1.val ⊥ = Γ.1.val ⊥ ∧ ρ.1.val ⊤ ∈ frontier W ∧
      range ρ.1.val ⊆ Wᶜ ∧ physicalTollCost d g m ρ.1 ≤ physicalTollCost d g m Γ.1 := by
  let V := (closure W)ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hstop : Γ.1.val ⊤ ∉ V := fun h => h hend
  have hpos := firstExit_pos Γ.1.val hV hstart hstop
  let ρ := restrictTaggedPhysicalPath d hU Γ hpos
  have hlast : ρ.1.val ⊤ = Γ.1.val (firstExitTime Γ.1.val V) :=
    restrictTaggedPhysicalPath_one d hU Γ hpos
  refine ⟨ρ, restrictTaggedPhysicalPath_allowed d hU ν N Γ hΓ hpoint hpos,
    ?_, ?_, ?_, ?_⟩
  · exact restrictTaggedPhysicalPath_zero d hU Γ hpos
  · rw [hlast]
    have h := firstExit_frontier Γ.1.val hV hstart hstop
    rw [frontier_compl] at h
    exact frontier_closure_subset h
  · rw [restrictTaggedPhysicalPath_range d hU Γ hpos]
    rintro x ⟨t, ht, rfl⟩
    apply closure_minimal (compl_subset_compl.mpr subset_closure) hW.isClosed_compl
    exact firstExit_initial_segment Γ.1.val hV hstart hstop ht.2
  · exact physicalTollCost_affine_le d hU Γ.1 hpos g hg m
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FullDomainPhysicalLift ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
public def fullDomainPhysicalLift (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hγ : ∀t, γ.val t ∈ d.quotientDomain) : RectifiablePath Y :=
  ⟨physicalSubpath d.domainEquiv (show (⊥ : PathTime) ≤ ⊤ from bot_le) ⟨γ.val, fun t _ => hγ t⟩,
    physicalSubpath_rectifiable d.domainEquiv hU (show (⊥ : PathTime) ≤ ⊤ from bot_le) γ.val (fun t _ => hγ t)
      d.basePoint γ.property⟩
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  in
theorem fullDomainPhysicalLift_mem (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hγ : ∀t, γ.val t ∈ d.quotientDomain) (t : PathTime) :
    (fullDomainPhysicalLift d hU γ hγ).val t ∈ d.physicalDomain :=
  physicalSubpath_mem d.domainEquiv (show (⊥ : PathTime) ≤ ⊤ from bot_le) _ t
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  in
theorem fullDomainPhysicalLift_value (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hγ : ∀t, γ.val t ∈ d.quotientDomain) (t : PathTime) :
    (fullDomainPhysicalLift d hU γ hγ).val t = (d.domainEquiv.symm ⟨γ.val t, hγ t⟩).val := by
  simp [fullDomainPhysicalLift, physicalSubpath, timeClip]
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  in
theorem fullDomainPhysicalLift_project (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hγ : ∀t, γ.val t ∈ d.quotientDomain) :
    finiteProjectedPhysicalPath d.domainEquiv d.basePoint
      (fullDomainPhysicalLift d hU γ hγ) (fullDomainPhysicalLift_mem d hU γ hγ) = γ := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change (d.domainEquiv ⟨(fullDomainPhysicalLift d hU γ hγ).val t, _⟩).val = γ.val t
  simp only [fullDomainPhysicalLift_value]
  exact congrArg Subtype.val (d.domainEquiv.apply_symm_apply ⟨γ.val t, hγ t⟩)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem fullDomainPhysicalLift_projects
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hγ : ∀t, γ.val t ∈ d.quotientDomain)
    (π : Y → X) (he : ∀y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (t : PathTime) : π ((fullDomainPhysicalLift d hU γ hγ).val t) = γ.val t := by
  simpa [fullDomainPhysicalLift, timeClip] using
    physicalSubpath_projects d.domainEquiv π (fun y => (he y).symm)
      (show (⊥ : PathTime) ≤ ⊤ from bot_le) ⟨γ.val, fun t _ => hγ t⟩ t
omit [MeasurableSpace X] [BorelSpace X] in
theorem dyadicPhysicalOccupation_fullDomainLift
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hγ : ∀t, γ.val t ∈ d.quotientDomain) :
    dyadicPhysicalOccupation d.domainEquiv d.basePoint γ =
      pathOccupation (fullDomainPhysicalLift d hU γ hγ) := by
  calc
    _ = dyadicPhysicalOccupation d.domainEquiv d.basePoint
        (finiteProjectedPhysicalPath d.domainEquiv d.basePoint
          (fullDomainPhysicalLift d hU γ hγ) (fullDomainPhysicalLift_mem d hU γ hγ)) :=
      congrArg (dyadicPhysicalOccupation d.domainEquiv d.basePoint)
        (fullDomainPhysicalLift_project d hU γ hγ).symm
    _ = _ := dyadicPhysicalOccupation_project _ _ _ _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.IndicatorPathPenalty ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
theorem indicator_occupation_of_interior_passage
    (γ : RectifiablePath Y) (O : Set Y) (hO : MeasurableSet O)
    (hinside : ∀t < (⊤ : PathTime), γ.val t ∈ O) (a : ℝ≥0∞) :
    (∫⁻y, O.indicator (fun _ => a) y ∂pathOccupation γ) = a * eVariationOn γ.val univ := by
  rw [lintegral_pathOccupation γ (measurable_const.indicator hO)]
  have hae : ∀ᵐ t ∂pathLengthMeasure γ, O.indicator (fun _ => a) (γ.val t) = a := by
    have hn := (measure_eq_zero_iff_ae_notMem).mp
      (measure_singleton (μ := pathLengthMeasure γ) (⊤ : PathTime))
    filter_upwards [hn] with t ht
    have hne : t ≠ ⊤ := by simpa only [mem_singleton_iff] using ht
    exact Set.indicator_of_mem (hinside t (lt_top_iff_ne_top.mpr hne)) (fun _ => a)
  rw [lintegral_congr_ae hae, lintegral_const, pathLengthMeasure_univ]
theorem indicator_occupation_pays_endpoint_distance
    (γ : RectifiablePath Y) (O : Set Y) (hO : MeasurableSet O)
    (hinside : ∀t < (⊤ : PathTime), γ.val t ∈ O)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδfin : δ ≠ ∞)
    (hsep : δ ≤ edist (γ.val ⊥) (γ.val ⊤)) :
    1 ≤ ∫⁻y, O.indicator (fun _ => δ⁻¹) y ∂pathOccupation γ := by
  rw [indicator_occupation_of_interior_passage γ O hO hinside]
  calc
    1 = δ⁻¹ * δ := (ENNReal.inv_mul_cancel hδ hδfin).symm
    _ ≤ δ⁻¹ * eVariationOn γ.val univ :=
      mul_le_mul' le_rfl (hsep.trans (eVariationOn.edist_le γ.val (mem_univ _) (mem_univ _)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalExitPenalty ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem first_exit_indicator_cost_lower_bound
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (π : Y → X) (hπ : Continuous π)
    (he : ∀y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (O : Set X) (hO : IsOpen O) (hOU : closure O ⊆ d.quotientDomain)
    (A : Set Y) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδfin : δ ≠ ∞)
    (hsep : ∀a ∈ A, ∀b ∉ π ⁻¹' O, δ ≤ edist a b)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hstart : γ.val ⊥ ∈ O) (hend : γ.val ⊤ ∉ O)
    (hA : (d.domainEquiv.symm ⟨γ.val ⊥, hOU (subset_closure hstart)⟩).val ∈ A)
    (m : X → ℝ≥0∞) :
    1 ≤ physicalTollCost d ((π ⁻¹' O).indicator (fun _ => δ⁻¹)) m γ := by
  let t := firstExitTime γ.val O
  have ht : (⊥ : PathTime) < t := firstExit_pos γ.val hO hstart hend
  let ρ := affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ ht
  have hρU (s : PathTime) : ρ.val s ∈ d.quotientDomain := by
    apply hOU
    apply firstExit_initial_segment γ.val hO hstart hend
    exact (affinePathTime_mem_Icc ht.le s).2
  let β := fullDomainPhysicalLift d hU ρ hρU
  have hproject (s : PathTime) : π (β.val s) = ρ.val s :=
    fullDomainPhysicalLift_projects d hU ρ hρU π he s
  have hβA : β.val ⊥ ∈ A := by
    simpa only [β, fullDomainPhysicalLift_value, ρ, affineFinitePhysicalPath,
      affineRestrictedPath, ContinuousMap.comp_apply, affinePathTime_zero] using hA
  have hβout : β.val ⊤ ∉ π ⁻¹' O := by
    change π (β.val ⊤) ∉ O
    rw [hproject]
    change γ.val (affinePathTime ⊥ t ⊤) ∉ O
    rw [affinePathTime_one]
    exact firstExit_notMem γ.val hO hend
  have hβin (s : PathTime) (hs : s < ⊤) : β.val s ∈ π ⁻¹' O := by
    change π (β.val s) ∈ O
    rw [hproject]
    apply mem_before_firstExit γ.val O
    have h := affinePathTime_strictMono ht hs
    rwa [affinePathTime_one] at h
  let h : Y → ℝ≥0∞ := (π ⁻¹' O).indicator (fun _ => δ⁻¹)
  have hh : Measurable h := measurable_const.indicator (hO.preimage hπ).measurableSet
  have hpay : 1 ≤ ∫⁻y, h y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ := by
    rw [dyadicPhysicalOccupation_fullDomainLift d hU ρ hρU]
    exact indicator_occupation_pays_endpoint_distance β _ (hO.preimage hπ).measurableSet
      hβin hδ hδfin (hsep _ hβA _ hβout)
  have hfull : 1 ≤ physicalTollCost d h m ρ := hpay.trans le_self_add
  exact hfull.trans (physicalTollCost_affine_le d hU γ ht h hh m)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PointHitOccupation ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [BorelSpace C(PathTime, X)] in
theorem point_hit_occupation_lower_bound
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (π : Y → X) (hπ : Continuous π)
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (p : Y) (hp : p ∈ d.physicalDomain)
    (O : Set X) (hO : IsOpen O) (hOU : closure O ⊆ d.quotientDomain) (hpO : π p ∈ O)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδfin : δ ≠ ∞)
    (hsep : ∀ b ∉ π ⁻¹' O, δ ≤ edist p b)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hend : γ.val ⊤ ∉ O) (hhit : π p ∈ range γ.val) :
    δ ≤ dyadicPhysicalOccupation d.domainEquiv d.basePoint γ (π ⁻¹' O) := by
  obtain ⟨t, ht⟩ := hhit
  have htt : t < ⊤ := lt_top_iff_ne_top.mpr (by
    intro h
    subst t
    exact hend (ht ▸ hpO))
  let ρ := affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ htt
  have hstart : ρ.val ⊥ = π p := by
    change γ.val (affinePathTime t ⊤ ⊥) = π p
    rwa [affinePathTime_zero]
  have hend' : ρ.val ⊤ ∉ O := by
    change γ.val (affinePathTime t ⊤ ⊤) ∉ O
    rwa [affinePathTime_one]
  have hpre : (d.domainEquiv.symm
      ⟨ρ.val ⊥, hOU (subset_closure (hstart ▸ hpO))⟩).val = p := by
    have hs : (⟨ρ.val ⊥, hOU (subset_closure (hstart ▸ hpO))⟩ : d.quotientDomain) =
        d.domainEquiv ⟨p, hp⟩ := Subtype.ext (hstart.trans (he ⟨p, hp⟩).symm)
    rw [hs, d.domainEquiv.symm_apply_apply]
  let w : Y → ℝ≥0∞ := (π ⁻¹' O).indicator (fun _ => δ⁻¹)
  have hw : Measurable w := measurable_const.indicator (hO.preimage hπ).measurableSet
  have hpay := first_exit_indicator_cost_lower_bound d hU π hπ he O hO hOU {p} hδ hδfin
    (by intro a ha b hb; simpa only [mem_singleton_iff.mp ha] using hsep b hb)
    ρ (hstart ▸ hpO) hend' (by exact hpre) (fun _ => 0)
  have hfull : 1 ≤ physicalTollCost d w (fun _ => 0) γ :=
    hpay.trans (physicalTollCost_affine_le d hU γ htt w hw (fun _ => 0))
  have hmass : 1 ≤ δ⁻¹ *
      dyadicPhysicalOccupation d.domainEquiv d.basePoint γ (π ⁻¹' O) := by
    simpa only [physicalTollCost, boundaryToll, tsum_zero, add_zero, w,
      lintegral_indicator_const (hO.preimage hπ).measurableSet] using hfull
  calc
    δ = δ * 1 := (mul_one _).symm
    _ ≤ δ * (δ⁻¹ * dyadicPhysicalOccupation d.domainEquiv d.basePoint γ (π ⁻¹' O)) :=
      mul_le_mul' le_rfl hmass
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hδ hδfin, one_mul]
variable [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
theorem mean_occupation_ge_point_hit
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (π : Y → X) (hπ : Continuous π)
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (p : Y) (hp : p ∈ d.physicalDomain)
    (O : Set X) (hO : IsOpen O) (hOU : closure O ⊆ d.quotientDomain) (hpO : π p ∈ O)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδfin : δ ≠ ∞)
    (hsep : ∀ b ∉ π ⁻¹' O, δ ≤ edist p b)
    (P : ProbabilityMeasure (BasePathCode d)) (hend : d.target ∉ O) :
    δ * pathHitProbability (codePathLaw d P) (π p) ≤ meanCodeOccupation d P (π ⁻¹' O) := by
  let H : Set (BasePathCode d) := {Γ | π p ∈ range (codePath d Γ)}
  have hH : MeasurableSet H :=
    (measurable_codePath d) (isClosed_paths_hitting (π p)).measurableSet
  have heq : pathHitProbability (codePathLaw d P) (π p) = (P : Measure _) H :=
    pathHitProbability_codePathLaw d P (π p)
  rw [heq, ← lintegral_indicator_const hH δ]
  rw [meanCodeOccupation, Measure.bind_apply (hO.preimage hπ).measurableSet
    (measurable_baseCodeOccupation d hU).aemeasurable]
  apply lintegral_mono
  intro Γ
  by_cases hΓ : Γ ∈ H
  · rw [indicator_of_mem hΓ]
    apply point_hit_occupation_lower_bound d hU π hπ he p hp O hO hOU hpO hδ hδfin hsep
      (baseCodePhysicalPath d Γ)
    · change Γ.val.1 ⊤ ∉ O
      rw [Γ.property.2.1.2.1]
      exact hend
    · exact hΓ
  · simp only [indicator_of_notMem hΓ]
    exact bot_le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereChartInverseControl ===
section
open Set Function Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
theorem linear_stereo_inverse_control (v : RoundAmbient) (hv : ‖v‖ = 1)
    (A : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z : ℂ) :
    ∃ (L : ℝ≥0) (W : Set RoundAmbient), W ∈ 𝓝 (stereoInvFunAux v (A z : RoundAmbient)) ∧
      ∀ w : ℂ, stereoInvFunAux v (A w : RoundAmbient) ∈ W →
        dist w z ≤ L * dist (stereoInvFunAux v (A w : RoundAmbient))
          (stereoInvFunAux v (A z : RoundAmbient)) := by
  let F : ℂ → RoundAmbient := fun w => stereoInvFunAux v (A w : RoundAmbient)
  let g : RoundAmbient → ℂ := fun x => A.symm (stereoToFun v x)
  have hleft (w : ℂ) : g (F w) = w := by
    change A.symm (stereoToFun v (stereoInvFun hv (A w))) = w
    rw [stereo_right_inv, A.symm_apply_apply]
  have hx : ‖F z‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv (A z).property)
  have hneq : innerSL ℝ v (F z) ≠ 1 := by
    intro h
    have he : v = F z := (inner_eq_one_iff_of_norm_eq_one hv hx).mp h
    exact stereoInvFun_ne_north_pole hv (A z) (Subtype.ext he.symm)
  have hopen : IsOpen {x : RoundAmbient | innerSL ℝ v x ≠ 1} :=
    (isClosed_eq (innerSL ℝ v).continuous continuous_const).isOpen_compl
  have hg : ContDiffAt ℝ 1 g (F z) :=
    A.symm.contDiff.contDiffAt.comp (F z)
      ((contDiffOn_stereoToFun (n := 1)).contDiffAt (hopen.mem_nhds hneq))
  obtain ⟨L, W, hW, hL⟩ := hg.exists_lipschitzOnWith
  refine ⟨L, W, hW, fun w hw => ?_⟩
  simpa only [hleft] using hL.dist_le_mul (F w) hw (F z) (mem_of_mem_nhds hW)
theorem finite_sphere_chart_inverse_control (z : ℂ) :
    ∃ (L : ℝ≥0) (W : Set RoundAmbient),
      W ∈ 𝓝 (roundSphereEquiv (z : Sphere) : RoundAmbient) ∧
      ∀ w : ℂ, (roundSphereEquiv (w : Sphere) : RoundAmbient) ∈ W →
        dist w z ≤ L * dist (roundSphereEquiv (w : Sphere) : RoundAmbient)
          (roundSphereEquiv (z : Sphere) : RoundAmbient) := by
  classical
  simp only [roundSphereEquiv, onePointEquivSphereOfFinrankEq, Homeomorph.trans_apply,
    Homeomorph.onePointCongr_apply, OnePoint.map_some, onePointHyperplaneHomeoUnitSphere,
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]
  apply linear_stereo_inverse_control
  simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SphericalBallArea ===
section
open Set Filter Function Metric MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem sphericalArea_singleton (p : Sphere) : sphericalArea {p} = 0 := by
  rw [sphericalArea, Measure.map_apply OnePoint.continuous_coe.measurable
    (measurableSet_singleton p)]
  cases p using OnePoint.rec with
  | infty => simp
  | coe z =>
    have he : ((↑) : ℂ → Sphere) ⁻¹' {(z : Sphere)} = {z} := by
      ext w
      simp
    rw [he]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton z)
theorem sphericalAreaDensity_le_four (z : ℂ) : sphericalAreaDensity z ≤ 4 := by
  rw [sphericalAreaDensity, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖z‖, sq_nonneg (‖z‖ ^ 2)]
theorem exists_small_spherical_ball_area_bound (z : ℂ) :
    ∃ (R : ℝ), 0 < R ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ r : ℝ≥0, (r : ℝ) < R →
        sphericalArea (ball (z : Sphere) r) ≤ K * (r : ℝ≥0∞) ^ 2 := by
  obtain ⟨L, W, hW, hL⟩ := finite_sphere_chart_inverse_control z
  have hc : Continuous (fun p : Sphere => (roundSphereEquiv p : RoundAmbient)) :=
    continuous_subtype_val.comp roundSphereEquiv.continuous
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds hW)
  let K : ℝ≥0∞ := 4 * (↑(L + 1) : ℝ≥0∞) ^ 2 * NNReal.pi
  refine ⟨R, hR, K, by dsimp [K]; finiteness, ?_⟩
  intro r hr
  let A : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' ball (z : Sphere) r
  have hAB : A ⊆ closedBall z ((L + 1 : ℝ≥0) * r) := by
    intro w hw
    have hwR : (w : Sphere) ∈ ball (z : Sphere) R :=
      (ball_subset_ball hr.le) hw
    have hb := hL w (hRW hwR)
    have hd : dist (w : Sphere) (z : Sphere) < r := hw
    change dist w z ≤ (L + 1 : ℝ≥0) * r
    calc
      dist w z ≤ L * dist (w : Sphere) (z : Sphere) := hb
      _ ≤ L * r := mul_le_mul_of_nonneg_left hd.le L.coe_nonneg
      _ ≤ (L + 1 : ℝ≥0) * r :=
        mul_le_mul_of_nonneg_right (by simp) r.coe_nonneg
  rw [sphericalArea, Measure.map_apply OnePoint.continuous_coe.measurable measurableSet_ball,
    withDensity_apply _ (OnePoint.continuous_coe.measurable measurableSet_ball)]
  calc
    _ ≤ ∫⁻ _ in A, (4 : ℝ≥0∞) := by
      apply lintegral_mono
      intro w
      exact (ENNReal.ofReal_le_ofReal (sphericalAreaDensity_le_four w)).trans_eq (by norm_num)
    _ = 4 * volume A := by simp
    _ ≤ 4 * volume (closedBall z ((L + 1 : ℝ≥0) * r)) :=
      mul_le_mul' le_rfl (measure_mono hAB)
    _ = K * (r : ℝ≥0∞) ^ 2 := by
      rw [Complex.volume_closedBall]
      rw [show ENNReal.ofReal ((L + 1 : ℝ≥0) * r) =
        (↑(L + 1) : ℝ≥0∞) * ↑r from by
          rw [← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul], mul_pow]
      dsimp [K]
      ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuotientInteriorBalls ===
section
open Set Function Metric Topology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem component_collapse_preimage_image_subset_domain
    (G : Set Sphere) (π : Sphere → Sphere)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (S : Set Sphere) (hS : S ⊆ G) : π ⁻¹' (π '' S) = S := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases (hr y x).mp hxy with h | ⟨hg, _⟩
    · exact h ▸ hy
    · exact (hg (hS hy)).elim
  · exact fun hx => mem_image_of_mem π hx
variable [MeasurableSpace C(PathTime, Sphere)]
theorem quotient_interior_ball
    (d : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (p : Sphere) {r : ℝ} (hrpos : 0 < r)
    (hball : closedBall p r ⊆ d.physicalDomain) :
    IsOpen (π '' ball p r) ∧ closure (π '' ball p r) ⊆ d.quotientDomain ∧
      π ⁻¹' (π '' ball p r) = ball p r ∧ π p ∈ π '' ball p r := by
  have hsat := component_collapse_preimage_image_subset_domain d.physicalDomain π hr
    (ball p r) (ball_subset_closedBall.trans hball)
  have hopen : IsOpen (π '' ball p r) :=
    (hclosed.isQuotientMap hπ hsurj).isOpen_preimage.mp (by rw [hsat]; exact isOpen_ball)
  refine ⟨hopen, ?_, hsat, mem_image_of_mem π (mem_ball_self hrpos)⟩
  apply (closure_minimal (image_mono ball_subset_closedBall)
    (hclosed _ isClosed_closedBall)).trans
  rintro x ⟨y, hy, rfl⟩
  rw [← he ⟨y, hball hy⟩]
  exact (d.domainEquiv ⟨y, hball hy⟩).property
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FinitePointAvoidance ===
section
open Set Filter Function Metric MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem finite_domain_point_avoided
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hend : d.target ∉ d.quotientDomain)
    (P : ProbabilityMeasure (BasePathCode d)) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity g)
    (henergy : (∫⁻ x, g x ^ 2 ∂sphericalArea) < ∞)
    (z : ℂ) (hz : (z : Sphere) ∈ d.physicalDomain) :
    pathHitProbability (codePathLaw d P) (π (z : Sphere)) = 0 := by
  obtain ⟨RG, hRG, hballG⟩ := Metric.mem_nhds_iff.mp (hG.mem_nhds hz)
  obtain ⟨RA, hRA, K, hK, harea⟩ := exists_small_spherical_ball_area_bound z
  let q : ℝ := min RG RA / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hqG : q < RG := by dsimp [q]; linarith [min_le_left RG RA]
  have hqA : q < RA := by dsimp [q]; linarith [min_le_right RG RA]
  let r : ℕ → ℝ≥0 := fun n => ⟨q / ((n : ℝ) + 1), by positivity⟩
  have hrpos (n : ℕ) : 0 < r n := by change 0 < q / ((n : ℝ) + 1); positivity
  have hrq (n : ℕ) : (r n : ℝ) ≤ q := by
    change q / ((n : ℝ) + 1) ≤ q
    exact div_le_self hq.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hanti : Antitone (fun n => (r n : ℝ)) := by
    intro i j hij
    change q / ((j : ℝ) + 1) ≤ q / ((i : ℝ) + 1)
    apply div_le_div_of_nonneg_left hq.le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have ht : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => q / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul q
  let A : ℕ → Set Sphere := fun n => ball (z : Sphere) (r n)
  have hAnull : sphericalArea (⋂ n, A n) = 0 := by
    apply measure_mono_null _ (sphericalArea_singleton (z : Sphere))
    intro x hx
    have hd : dist x (z : Sphere) ≤ 0 := ge_of_tendsto ht (Eventually.of_forall fun n =>
      (show dist x (z : Sphere) < r n from mem_iInter.mp hx n).le)
    exact dist_le_zero.mp hd
  apply local_mass_vanishing sphericalArea hg henergy A (fun _ => measurableSet_ball)
    (fun i j hij => ball_subset_ball (hanti hij)) hAnull r hrpos K _ hK
  · intro n
    exact harea (r n) ((hrq n).trans_lt hqA)
  · intro n
    have hball : closedBall (z : Sphere) (r n) ⊆ d.physicalDomain := by
      apply Subset.trans _ hballG
      intro x hx
      exact (mem_closedBall.mp hx).trans_lt ((hrq n).trans_lt hqG)
    obtain ⟨hO, hOU, hpre, hpO⟩ := quotient_interior_ball d π hπ hclosed hsurj hr he
      (z : Sphere) (show 0 < (r n : ℝ) from hrpos n) hball
    have hb := mean_occupation_ge_point_hit d hU π hπ he (z : Sphere) hz
      (π '' ball (z : Sphere) (r n)) hO hOU hpO
      (ENNReal.coe_ne_zero.mpr (hrpos n).ne') ENNReal.coe_ne_top
      (δ := (r n : ℝ≥0∞)) (fun b hb => ?_) P
      (fun hh => hend (hOU (subset_closure hh)))
    · rw [hocc, hpre] at hb
      exact hb
    · rw [hpre] at hb
      have hd : (r n : ℝ) ≤ dist b (z : Sphere) := le_of_not_gt hb
      simpa only [edist_dist, dist_comm, ENNReal.ofReal_coe_nnreal] using
        ENNReal.ofReal_le_ofReal hd
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalLastEntryLaw ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem physical_lastEntryLaw_nullSingletonClass
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hend : d.target ∉ d.quotientDomain)
    (P : ProbabilityMeasure (BasePathCode d)) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity g)
    (henergy : (∫⁻ x, g x ^ 2 ∂sphericalArea) < ∞)
    (V : Set Sphere) (hV : IsOpen V) (hfront : frontier V ⊆ d.quotientDomain)
    (hinf : π OnePoint.infty ∉ frontier V)
    (hstart : Disjoint d.anchor V) (htarget : d.target ∈ V) :
    NullSingletonClass (lastEntryLaw (codePathLaw d P) V : Measure Sphere) := by
  apply lastEntryLaw_nullSingletonClass (codePathLaw d P) V hV
  · change ∀ᵐ γ ∂((P : Measure (BasePathCode d)).map (codePath d)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V
    apply (ae_map_iff (measurable_codePath d).aemeasurable
      (((continuous_eval_const ⊥).measurable hV.measurableSet).compl.inter
        ((continuous_eval_const ⊤).measurable hV.measurableSet))).mpr
    exact Eventually.of_forall fun Γ =>
      ⟨fun hv => disjoint_left.mp hstart Γ.property.2.1.1 hv,
       by change Γ.val.1 ⊤ ∈ V; rw [Γ.property.2.1.2.1]; exact htarget⟩
  · intro x hx
    let p : d.physicalDomain := d.domainEquiv.symm ⟨x, hfront hx⟩
    have hp : π p.val = x := by
      rw [← he p]
      exact congrArg Subtype.val (d.domainEquiv.apply_symm_apply ⟨x, hfront hx⟩)
    have hpfin : p.val ≠ OnePoint.infty := by
      intro h
      apply hinf
      simpa only [← hp, h] using hx
    cases heq : p.val using OnePoint.rec with
    | infty => exact (hpfin heq).elim
    | coe z =>
      have hz : (z : Sphere) ∈ d.physicalDomain := heq ▸ p.property
      have hzx : π (z : Sphere) = x := heq ▸ hp
      rw [← hzx]
      exact finite_domain_point_avoided d hU hG π hπ hclosed hsurj hr he hend P g hg
        hocc henergy z hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SquareVisitTolls ===
section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
theorem tsum_mul_le_countingSquareNorm {A : Type*} [Countable A]
    (a b : A → ℝ≥0∞) :
    (∑' x, a x * b x) ≤ countingSquareNorm a * countingSquareNorm b := by
  let : MeasurableSpace A := ⊤
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := Measure.count)
    (p := (2 : ℝ)) (q := (2 : ℝ)) (by constructor <;> norm_num)
    (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable
  simpa only [Pi.mul_apply, ENNReal.rpow_two, lintegral_count, countingSquareNorm] using h
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem lintegral_boundaryToll_le_square_norms (μ : ProbabilityMeasure C(PathTime, X))
    (m : X → ℝ≥0∞) (hm : (support m).Countable) :
    (∫⁻ γ, boundaryToll γ m ∂(μ : Measure _)) ≤
      countingSquareNorm (fun x : support m => m x.val) *
      countingSquareNorm (fun x : support m => meanVisitCount μ x.val) := by
  let : Countable (support m) := hm.to_subtype
  rw [lintegral_boundaryToll μ hm]
  exact tsum_mul_le_countingSquareNorm _ _
theorem ae_boundaryToll_finite (μ : ProbabilityMeasure C(PathTime, X))
    (m : X → ℝ≥0∞) (hm : (support m).Countable)
    (hweight : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support m => meanVisitCount μ x.val) < ∞) :
    ∀ᵐ γ ∂(μ : Measure _), boundaryToll γ m < ∞ := by
  apply ae_lt_top (measurable_boundaryToll hm)
  exact ((lintegral_boundaryToll_le_square_norms μ m hm).trans_lt
    (ENNReal.mul_lt_top hweight hvisits)).ne
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableMeetingBound ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
  [BorelSpace C(PathTime, X)]
omit [BorelSpace C(PathTime, X)] in
theorem code_pair_meeting_bound
    (d e : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (Q : ProbabilityMeasure (BasePathCode e)) (B D : Set X) (hD : D.Countable)
    (hcontacts : ∀ᵐ p ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
      range p.1.val.1 ∩ range p.2.val.1 ∩ B ⊆ D) :
    ((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e)))
      {p | (range p.1.val.1 ∩ range p.2.val.1 ∩ B).Nonempty} ≤
        ∑' x : ↥(D ∩ B), codeHitProbability d P x.val * codeHitProbability e Q x.val := by
  let : Countable ↥(D ∩ B) := (hD.mono inter_subset_left).to_subtype
  let A (x : ↥(D ∩ B)) : Set (BasePathCode d × BasePathCode e) :=
    {Γ | x.val ∈ range Γ.val.1} ×ˢ {Δ | x.val ∈ range Δ.val.1}
  have hsub : {p | (range p.1.val.1 ∩ range p.2.val.1 ∩ B).Nonempty} ≤ᵐ[
      (P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))] ⋃ x, A x := by
    filter_upwards [hcontacts] with p hp hmeet
    obtain ⟨x, hx⟩ := hmeet
    exact mem_iUnion.mpr ⟨⟨x, hp hx, hx.2⟩, hx.1⟩
  apply (measure_mono_ae hsub).trans
  apply (measure_iUnion_le A).trans
  apply le_of_eq
  apply tsum_congr
  intro x
  exact Measure.prod_prod _ _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ProbabilitySquareBounds ===
section
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
theorem sq_lintegral_le_lintegral_sq_of_probability {f : Z → ℝ≥0∞}
    (hf : AEMeasurable f P) : (∫⁻ z, f z ∂P) ^ 2 ≤ ∫⁻ z, f z ^ 2 ∂P := by
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj hf
    (g := fun _ => 1) measurable_const.aemeasurable
  have hb : (∫⁻ z, f z ∂P) ≤ (∫⁻ z, f z ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    simpa [Pi.mul_apply, ENNReal.rpow_two] using h
  apply (pow_le_pow_left' hb 2).trans_eq
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num
theorem finite_square_moment_mixture_bound {I : Type*} (F : Finset I)
    (f : I → Z → ℝ≥0∞) (hf : ∀ i ∈ F, Measurable (f i))
    (E : ℝ≥0∞) (hE : ∀ᵐ z ∂P, ∑ i ∈ F, f i z ^ 2 ≤ E) :
    (∑ i ∈ F, (∫⁻ z, f i z ∂P) ^ 2) ≤ E := by
  calc
    _ ≤ ∑ i ∈ F, ∫⁻ z, f i z ^ 2 ∂P :=
      Finset.sum_le_sum fun i hi => sq_lintegral_le_lintegral_sq_of_probability P (hf i hi).aemeasurable
    _ = ∫⁻ z, ∑ i ∈ F, f i z ^ 2 ∂P :=
      (lintegral_finsetSum F (fun i hi => (hf i hi).pow_const 2)).symm
    _ ≤ ∫⁻ _z, E ∂P := lintegral_mono_ae hE
    _ = E := by simp
theorem density_square_integral_mixture_bound {X : Type*} [MeasurableSpace X]
    (σ : Measure X) [SFinite σ] (g : Z × X → ℝ≥0∞) (hg : Measurable g)
    (E : ℝ≥0∞) (hE : ∀ᵐ z ∂P, ∫⁻ x, g (z, x) ^ 2 ∂σ ≤ E) :
    (∫⁻ x, (∫⁻ z, g (z, x) ∂P) ^ 2 ∂σ) ≤ E := by
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, g (z, x) ^ 2 ∂P ∂σ := by
      apply lintegral_mono
      intro x
      exact sq_lintegral_le_lintegral_sq_of_probability P
        (hg.comp measurable_prodMk_right).aemeasurable
    _ = ∫⁻ z, ∫⁻ x, g (z, x) ^ 2 ∂σ ∂P :=
      lintegral_lintegral_swap ((hg.comp measurable_swap).pow_const 2).aemeasurable
    _ ≤ ∫⁻ _z, E ∂P := lintegral_mono_ae hE
    _ = E := by simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableSquareLawBounds ===
section
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Ω S Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
public def CountableSquareLawBounds (v : S → Ω → ℝ≥0∞) (budget : ℝ≥0∞)
    (μ : ProbabilityMeasure Ω) : Prop :=
  ∀ F : Finset S, ∑ s ∈ F, (∫⁻ w, v s w ∂(μ : Measure Ω)) ^ 2 ≤ budget
theorem measurableSet_countableSquareLawBounds [Countable S]
    (v : S → Ω → ℝ≥0∞) (hv : ∀ s, Measurable (v s)) (budget : ℝ≥0∞) :
    MeasurableSet {μ : ProbabilityMeasure Ω | CountableSquareLawBounds v budget μ} := by
  simp only [CountableSquareLawBounds, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro F
  apply measurableSet_le _ measurable_const
  exact Finset.measurable_sum F fun s _ =>
    (((Measure.measurable_lintegral (hv s)).comp measurable_subtype_coe).pow_const 2)
theorem CountableSquareLawBounds.mixture
    (v : S → Ω → ℝ≥0∞) (hv : ∀ s, Measurable (v s)) (budget : ℝ≥0∞)
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure Ω) (hlaw : Measurable law)
    (hbound : ∀ᵐ z ∂(P : Measure Z), CountableSquareLawBounds v budget (law z)) :
    CountableSquareLawBounds v budget (probabilityMixture P law hlaw) := by
  intro F
  simp_rw [lintegral_probabilityMixture P law hlaw (hv _)]
  apply finite_square_moment_mixture_bound (P : Measure Z) F
    (fun s z => ∫⁻ w, v s w ∂(law z : Measure Ω))
    (fun s _ => (Measure.measurable_lintegral (hv s)).comp
      (measurable_subtype_coe.comp hlaw)) budget
  exact hbound.mono fun z hz => hz F
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.DensityBudgetMixture ===
section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace.CountablyGenerated X]
theorem jointly_measurable_densities_of_bounded_budget
    (μ : Z → Measure X) (hμ : Measurable μ) (σ : Measure X) [IsFiniteMeasure σ]
    (mass energy : ℝ≥0∞) (hmass : mass < ∞)
    (hbudget : ∀ z, BoundedDensityBudget σ (μ z) mass energy) :
    ∃ g : Z × X → ℝ≥0∞, Measurable g ∧ ∀ z,
      μ z = σ.withDensity (fun x => g (z, x)) ∧ (∫⁻ x, g (z, x) ^ 2 ∂σ) ≤ energy := by
  let κ : Kernel Z X := ⟨μ, hμ⟩
  let : IsFiniteKernel κ := ⟨⟨mass, hmass, fun z => (hbudget z).1⟩⟩
  let η : Kernel Z X := Kernel.const Z σ
  let g : Z × X → ℝ≥0∞ := fun p => κ.rnDeriv η p.1 p.2
  refine ⟨g, Kernel.measurable_rnDeriv κ η, ?_⟩
  intro z
  obtain ⟨f, hf, hμf, hfe⟩ := (hbudget z).2
  have hrn : (fun x => g (z, x)) =ᵐ[σ] (μ z).rnDeriv σ :=
    Kernel.rnDeriv_eq_rnDeriv_measure
  have hgf : (fun x => g (z, x)) =ᵐ[σ] f :=
    hrn.trans (by rw [hμf]; exact Measure.rnDeriv_withDensity σ hf)
  refine ⟨hμf.trans (withDensity_congr_ae hgf).symm, ?_⟩
  apply le_trans (le_of_eq (lintegral_congr_ae ?_)) hfe
  filter_upwards [hgf] with x hx
  exact congrArg (fun t : ℝ≥0∞ => t ^ 2) hx
theorem boundedDensityBudget_bind
    (μ : Z → Measure X) (hμ : Measurable μ) (σ : Measure X) [IsFiniteMeasure σ]
    (mass energy : ℝ≥0∞) (hmass : mass < ∞)
    (hbudget : ∀ z, BoundedDensityBudget σ (μ z) mass energy)
    (P : Measure Z) [IsProbabilityMeasure P] :
    BoundedDensityBudget σ (P.bind μ) mass energy := by
  obtain ⟨g, hg, hμg⟩ := jointly_measurable_densities_of_bounded_budget μ hμ σ
    mass energy hmass hbudget
  have hmass' : (P.bind μ) univ ≤ mass := by
    rw [Measure.bind_apply MeasurableSet.univ hμ.aemeasurable]
    calc
      _ ≤ ∫⁻ _z, mass ∂P := lintegral_mono fun z => (hbudget z).1
      _ = mass := by simp
  refine ⟨hmass', (fun x => ∫⁻ z, g (z, x) ∂P),
    (hg.comp measurable_swap).lintegral_prod_right', ?_, ?_⟩
  · ext s hs
    rw [Measure.bind_apply hs hμ.aemeasurable, withDensity_apply _ hs]
    simp_rw [(hμg _).1, withDensity_apply _ hs]
    exact lintegral_lintegral_swap hg.aemeasurable
  · exact density_square_integral_mixture_bound P σ g hg energy
      (Eventually.of_forall fun z => (hμg z).2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeLawCandidates ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y S Z : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
public def codeVisitWeight (d : PathCodeData X Y) (a : S → X) (s : S) (Γ : BasePathCode d) : ℝ≥0∞ :=
  visitCount (codePath d Γ) (a s)
omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem measurable_codeVisitWeight (d : PathCodeData X Y) (a : S → X) (s : S) :
    Measurable (codeVisitWeight d a s) :=
  measurable_visitCount.comp ((measurable_codePath d).prodMk measurable_const)
public def CodeLawCandidate (d : PathCodeData X Y) (a : S → X) (μ : Measure Y)
    (τ : Measure LevelTuple) (massOcc massTuple energy visitBudget : ℝ≥0∞)
    (P : ProbabilityMeasure (BasePathCode d)) : Prop :=
  BoundedDensityBudget μ (meanCodeOccupation d P) massOcc energy ∧
    CountableSquareLawBounds (codeVisitWeight d a) visitBudget P ∧
    BoundedDensityBudget τ (meanCodeTuple d P) massTuple energy
theorem measurableSet_codeLawCandidate [Countable S]
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (a : S → X)
    (μ : Measure Y) [IsFiniteMeasure μ] (τ : Measure LevelTuple) [IsFiniteMeasure τ]
    (massOcc massTuple energy visitBudget : ℝ≥0∞)
    (hOcc : massOcc < ∞) (hTuple : massTuple < ∞) :
    MeasurableSet {P | CodeLawCandidate d a μ τ massOcc massTuple energy visitBudget P} := by
  exact (measurableSet_boundedDensityBudget (meanCodeOccupation d)
    (measurable_meanCodeOccupation d hU) μ massOcc energy hOcc).inter
    ((measurableSet_countableSquareLawBounds (codeVisitWeight d a)
      (measurable_codeVisitWeight d a) visitBudget).inter
    (measurableSet_boundedDensityBudget (meanCodeTuple d) (measurable_meanCodeTuple d)
      τ massTuple energy hTuple))
theorem CodeLawCandidate.mixture [MeasurableSpace Z]
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain) (a : S → X)
    (μ : Measure Y) [IsFiniteMeasure μ] (τ : Measure LevelTuple) [IsFiniteMeasure τ]
    (massOcc massTuple energy visitBudget : ℝ≥0∞)
    (hOcc : massOcc < ∞) (hTuple : massTuple < ∞)
    (P : ProbabilityMeasure Z) (law : Z → ProbabilityMeasure (BasePathCode d))
    (hlaw : Measurable law)
    (h : ∀ z, CodeLawCandidate d a μ τ massOcc massTuple energy visitBudget (law z)) :
    CodeLawCandidate d a μ τ massOcc massTuple energy visitBudget
      (probabilityMixture P law hlaw) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [meanCodeOccupation_probabilityMixture d hU P law hlaw]
    exact boundedDensityBudget_bind (fun z => meanCodeOccupation d (law z))
      ((measurable_meanCodeOccupation d hU).comp hlaw) μ massOcc energy hOcc
      (fun z => (h z).1) (P : Measure Z)
  · exact CountableSquareLawBounds.mixture (codeVisitWeight d a)
      (measurable_codeVisitWeight d a) visitBudget P law hlaw
      (Eventually.of_forall fun z => (h z).2.1)
  · rw [meanCodeTuple_probabilityMixture d P law hlaw]
    exact boundedDensityBudget_bind (fun z => meanCodeTuple d (law z))
      ((measurable_meanCodeTuple d).comp hlaw) τ massTuple energy hTuple
      (fun z => (h z).2.2) (P : Measure Z)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeLawCandidateBounds ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y S : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem meanVisitCount_codePathLaw_eq_integral (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (a : S → X) (s : S) :
    meanVisitCount (codePathLaw d P) (a s) =
      ∫⁻ Γ, codeVisitWeight d a s Γ ∂(P : Measure (BasePathCode d)) := by
  have hv : Measurable (fun γ : C(PathTime, X) => visitCount γ (a s)) :=
    measurable_visitCount.comp (measurable_id.prodMk measurable_const)
  unfold meanVisitCount codePathLaw
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map hv (measurable_codePath d)]
  rfl
omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)] in
theorem countableSquareLawBounds_of_visit_norm (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (a : S → X) {C : ℝ≥0∞}
    (h : countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (a s)) ≤ C) :
    CountableSquareLawBounds (codeVisitWeight d a) (C ^ 2) P := by
  intro F
  simp_rw [← meanVisitCount_codePathLaw_eq_integral]
  have he : countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (a s)) ^ 2 =
      ∑' s, meanVisitCount (codePathLaw d P) (a s) ^ 2 := by
    rw [countingSquareNorm, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  exact (ENNReal.sum_le_tsum F).trans (he ▸ pow_le_pow_left' h 2)
omit [SecondCountableTopology Y] [MeasurableSpace C(PathTime, Y)]
  [BorelSpace C(PathTime, Y)] in
theorem codeLawCandidate_of_extracted_bounds (d : PathCodeData X Y)
    (a : S → X) (μ : Measure Y) (τ : Measure LevelTuple)
    (P : ProbabilityMeasure (BasePathCode d))
    {g : Y → ℝ≥0∞} {q : LevelTuple → ℝ≥0∞} (hg : Measurable g) (hq : Measurable q)
    (hocc : meanCodeOccupation d P = μ.withDensity g)
    (htuple : meanCodeTuple d P = τ.withDensity q)
    {E C : ℝ≥0∞} (hgE : (∫⁻ y, g y ^ 2 ∂μ) ≤ E)
    (hqE : (∫⁻ t, q t ^ 2 ∂τ) ≤ E)
    (hv : countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (a s)) ≤ C) :
    CodeLawCandidate d a μ τ (densityMassBound μ E) (densityMassBound τ E) E (C ^ 2) P :=
  ⟨boundedDensityBudget_of_square_bound μ _ hg hocc hgE,
    countableSquareLawBounds_of_visit_norm d P a hv,
    boundedDensityBudget_of_square_bound τ _ hq htuple hqE⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableLawRestriction ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem countingSquareNorm_comp_injective {A B : Type*} (v : B → ℝ≥0∞)
    (e : A → B) (he : Injective e) : countingSquareNorm (v ∘ e) ≤ countingSquareNorm v := by
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact ENNReal.tsum_comp_le_tsum_of_injective he (fun b => v b ^ 2)
theorem countingSquareNorm_restrict_range {X A B : Type*} (v : X → ℝ≥0∞)
    (a : A → X) (b : B → X) (ha : Injective a) (hab : range a ⊆ range b) :
    countingSquareNorm (v ∘ a) ≤ countingSquareNorm (v ∘ b) := by
  classical
  choose e he using fun s => hab (mem_range_self s)
  have hinj : Injective e := by
    intro s t h
    apply ha
    rw [← he s, ← he t, h]
  simpa only [Function.comp_def, he] using
    countingSquareNorm_comp_injective (v ∘ b) e hinj
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TwoTerminalHitBound ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
public def awayFromTwo {A : Type*} (p q : A) (a : A → ℝ≥0∞) : A → ℝ≥0∞ :=
  fun x => if x = p ∨ x = q then 0 else a x
theorem two_terminal_hit_sum_bound {A : Type*} [Countable A]
    (a b : A → ℝ≥0∞) (p q : A) (ha : a p ≤ 1) (hb : b q ≤ 1) :
    (∑' x, a x * b x) ≤ b p + a q +
      countingSquareNorm (awayFromTwo p q a) * countingSquareNorm (awayFromTwo p q b) := by
  have hpoint (x : A) : a x * b x ≤
      (if x = p then b p else 0) + (if x = q then a q else 0) +
        awayFromTwo p q a x * awayFromTwo p q b x := by
    by_cases hxp : x = p
    · subst x
      have h : a p * b p ≤ b p := by simpa using mul_le_mul' ha (le_refl (b p))
      simpa only [awayFromTwo, true_or, ite_true, zero_mul, add_zero] using
        h.trans (le_add_right le_rfl)
    · by_cases hxq : x = q
      · subst x
        have h : a q * b q ≤ a q := by simpa using mul_le_mul' (le_refl (a q)) hb
        simpa [awayFromTwo, hxp] using h
      · simp [awayFromTwo, hxp, hxq]
  calc
    (∑' x, a x * b x) ≤ ∑' x, ((if x = p then b p else 0) + (if x = q then a q else 0) +
        awayFromTwo p q a x * awayFromTwo p q b x) := ENNReal.tsum_le_tsum hpoint
    _ = b p + a q + ∑' x, awayFromTwo p q a x * awayFromTwo p q b x := by
      rw [ENNReal.tsum_add, ENNReal.tsum_add]
      simp
    _ ≤ _ := add_le_add le_rfl (tsum_mul_le_countingSquareNorm _ _)
theorem two_terminal_hit_sum_le {A : Type*} [Countable A]
    (a b : A → ℝ≥0∞) (p q : A) (ha : a p ≤ 1) (hb : b q ≤ 1)
    {δ : ℝ≥0∞} (hab : b p ≤ δ) (hba : a q ≤ δ)
    (hatail : countingSquareNorm (awayFromTwo p q a) ≤ δ)
    (hbtail : countingSquareNorm (awayFromTwo p q b) ≤ δ) :
    (∑' x, a x * b x) ≤ 2 * δ + δ ^ 2 := by
  apply (two_terminal_hit_sum_bound a b p q ha hb).trans
  calc
    _ ≤ δ + δ + δ * δ := add_le_add (add_le_add hab hba) (mul_le_mul' hatail hbtail)
    _ = 2 * δ + δ ^ 2 := by rw [← two_mul, pow_two]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PuncturedHitProduct ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
theorem countingSquareNorm_point_le {S : Type*} (m : S → ℝ≥0∞) (x : S) :
    m x ≤ countingSquareNorm m := by
  have h := countingSquareNorm_comp_injective m (fun _ : Unit => x)
    (fun _ _ _ => Subsingleton.elim _ _)
  simpa [countingSquareNorm, Function.comp_def, tsum_fintype,
    ← ENNReal.rpow_natCast_mul] using h
public def puncturedHit {S : Type*} (m : S → ℝ≥0∞) (U : Set S) (p : S) : S → ℝ≥0∞ :=
  fun s => if s ∈ U ∧ s ≠ p then m s else 0
theorem punctured_hit_product_sum_le {S : Type*} [Countable S]
    (a b : S → ℝ≥0∞) (U : Set S) (p q : S) (hp : p ∈ U) (hq : q ∈ U)
    (hpq : p ≠ q) (ha : a p ≤ 1) (hb : b q ≤ 1) {δ : ℝ≥0∞}
    (hatail : countingSquareNorm (puncturedHit a U p) ≤ δ)
    (hbtail : countingSquareNorm (puncturedHit b U q) ≤ δ) :
    (∑' x, (if x ∈ U then a x else 0) * (if x ∈ U then b x else 0)) ≤
      2 * δ + δ ^ 2 := by
  apply two_terminal_hit_sum_le
    (fun x => if x ∈ U then a x else 0) (fun x => if x ∈ U then b x else 0) p q
  · simpa [hp] using ha
  · simpa [hq] using hb
  · have h := (countingSquareNorm_point_le (puncturedHit b U q) p).trans hbtail
    simpa [puncturedHit, hp, hpq] using h
  · have h := (countingSquareNorm_point_le (puncturedHit a U p) q).trans hatail
    simpa [puncturedHit, hq, hpq.symm] using h
  · apply (countingSquareNorm_mono (b := puncturedHit a U p) ?_).trans hatail
    intro x
    by_cases hx : x ∈ U <;> by_cases hxp : x = p <;> by_cases hxq : x = q <;>
      simp [awayFromTwo, puncturedHit, hx, hxp, hxq]
  · apply (countingSquareNorm_mono (b := puncturedHit b U q) ?_).trans hbtail
    intro x
    by_cases hx : x ∈ U <;> by_cases hxp : x = p <;> by_cases hxq : x = q <;>
      simp [awayFromTwo, puncturedHit, hx, hxp, hxq]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CodeDustMeetingBound ===
section
open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [BorelSpace C(PathTime, X)] in
theorem code_dust_meeting_bound
    (d e : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (Q : ProbabilityMeasure (BasePathCode e)) (U D : Set X) (hD : D.Countable)
    (hcontacts : ∀ᵐ z ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
      range z.1.val.1 ∩ range z.2.val.1 ∩ d.dust ⊆ D)
    (p q : X) (hp : p ∈ D ∩ (U ∩ d.dust)) (hq : q ∈ D ∩ (U ∩ d.dust)) (hpq : p ≠ q)
    {δ : ℝ≥0∞}
    (hatail : countingSquareNorm (fun x : ↥(D ∩ (U ∩ d.dust)) =>
      if x.val ≠ p then codeHitProbability d P x.val else 0) ≤ δ)
    (hbtail : countingSquareNorm (fun x : ↥(D ∩ (U ∩ d.dust)) =>
      if x.val ≠ q then codeHitProbability e Q x.val else 0) ≤ δ) :
    ((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e)))
      {z | (range z.1.val.1 ∩ range z.2.val.1 ∩ (U ∩ d.dust)).Nonempty} ≤
        2 * δ + δ ^ 2 := by
  have hcount : (D ∩ (U ∩ d.dust)).Countable := hD.mono inter_subset_left
  let : Countable ↥(D ∩ (U ∩ d.dust)) := hcount.to_subtype
  apply (code_pair_meeting_bound d e P Q (U ∩ d.dust) D hD ?_).trans
  · let p' : ↥(D ∩ (U ∩ d.dust)) := ⟨p, hp⟩
    let q' : ↥(D ∩ (U ∩ d.dust)) := ⟨q, hq⟩
    have ha : codeHitProbability d P p ≤ 1 := prob_le_one
    have hb : codeHitProbability e Q q ≤ 1 := prob_le_one
    have hpa : countingSquareNorm (puncturedHit
        (fun x : ↥(D ∩ (U ∩ d.dust)) => codeHitProbability d P x.val) univ p') ≤ δ := by
      convert hatail using 1
      congr 1
      funext x
      simp [puncturedHit, p', Subtype.ext_iff]
    have hqb : countingSquareNorm (puncturedHit
        (fun x : ↥(D ∩ (U ∩ d.dust)) => codeHitProbability e Q x.val) univ q') ≤ δ := by
      convert hbtail using 1
      congr 1
      funext x
      simp [puncturedHit, q', Subtype.ext_iff]
    have h := punctured_hit_product_sum_le
      (fun x : ↥(D ∩ (U ∩ d.dust)) => codeHitProbability d P x.val)
      (fun x : ↥(D ∩ (U ∩ d.dust)) => codeHitProbability e Q x.val)
      univ p' q' (mem_univ _) (mem_univ _)
      (fun h => hpq (congrArg Subtype.val h)) ha hb
      hpa hqb
    simpa only [mem_univ, ite_true] using h
  · filter_upwards [hcontacts] with z hz
    rintro x ⟨hx, hxU, hxB⟩
    exact hz ⟨hx, hxB⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeetingFatou ===
section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace CircleDomainRigidity
theorem measure_event_le_of_eventual_unit_integrals
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω)
    (I : ℕ → Ω → ℝ≥0∞) (hI : ∀ n, Measurable (I n)) {B : ℝ≥0∞}
    (hlower : ∀ p ∈ E, ∀ᶠ n in atTop, 1 ≤ I n p)
    (hupper : ∀ᶠ n in atTop, (∫⁻ p, I n p ∂μ) ≤ B) : μ E ≤ B := by
  apply (meas_le_lintegral₀ (Measurable.liminf hI).aemeasurable
    (fun p hp => le_liminf_of_le (by isBoundedDefault) (hlower p hp))).trans
  apply (lintegral_liminf_le hI).trans
  exact le_trans liminf_le_limsup (limsup_le_of_le (by isBoundedDefault) hupper)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.OccupationProduct ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem measurable_finite_measure_product
    {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : A → Measure X) (ν : B → Measure Y)
    [∀ a, IsFiniteMeasure (μ a)] [∀ b, IsFiniteMeasure (ν b)]
    (hμ : Measurable μ) (hν : Measurable ν) :
    Measurable (fun p : A × B => (μ p.1).prod (ν p.2)) := by
  let mf : A → FiniteMeasure X := fun a => ⟨μ a, inferInstance⟩
  let nf : B → FiniteMeasure Y := fun b => ⟨ν b, inferInstance⟩
  have hm : Measurable mf := hμ.subtype_mk
  have hn : Measurable nf := hν.subtype_mk
  exact FiniteMeasure.measurable_fun_prod.comp
    ((hm.comp measurable_fst).prodMk (hn.comp measurable_snd))
theorem product_bind_finite_measures
    {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure A) (Q : Measure B) [SFinite P] [SFinite Q]
    (μ : A → Measure X) (ν : B → Measure Y)
    [∀ a, IsFiniteMeasure (μ a)] [∀ b, IsFiniteMeasure (ν b)]
    [SigmaFinite (P.bind μ)] [SigmaFinite (Q.bind ν)]
    (hμ : Measurable μ) (hν : Measurable ν) :
    (P.bind μ).prod (Q.bind ν) =
      (P.prod Q).bind (fun p => (μ p.1).prod (ν p.2)) := by
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.bind_apply (hs.prod ht)
    (measurable_finite_measure_product μ ν hμ hν).aemeasurable]
  simp_rw [Measure.prod_prod]
  rw [lintegral_prod_mul
    (show Measurable (fun a => μ a s) from (Measure.measurable_coe hs).comp hμ).aemeasurable
    (show Measurable (fun b => ν b t) from (Measure.measurable_coe ht).comp hν).aemeasurable,
    Measure.bind_apply hs hμ.aemeasurable, Measure.bind_apply ht hν.aemeasurable]
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)]
  [BorelSpace C(PathTime, Y)]
theorem mean_code_pair_occupation (d e : PathCodeData X Y)
    (hd : IsOpen d.quotientDomain) (he : IsOpen e.quotientDomain)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    [SigmaFinite (meanCodeOccupation d P)] [SigmaFinite (meanCodeOccupation e Q)]
    (K : Y × Y → ℝ≥0∞) (hK : Measurable K) :
    (∫⁻ p, ∫⁻ z, K z ∂(baseCodeOccupation d p.1).prod (baseCodeOccupation e p.2)
      ∂(P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))) =
      ∫⁻ z, K z ∂(meanCodeOccupation d P).prod (meanCodeOccupation e Q) := by
  have hm := measurable_baseCodeOccupation d hd
  have hn := measurable_baseCodeOccupation e he
  let : SigmaFinite ((P : Measure (BasePathCode d)).bind (baseCodeOccupation d)) :=
    inferInstanceAs (SigmaFinite (meanCodeOccupation d P))
  let : SigmaFinite ((Q : Measure (BasePathCode e)).bind (baseCodeOccupation e)) :=
    inferInstanceAs (SigmaFinite (meanCodeOccupation e Q))
  rw [meanCodeOccupation, meanCodeOccupation,
    product_bind_finite_measures (P : Measure (BasePathCode d)) (Q : Measure (BasePathCode e))
      (baseCodeOccupation d) (baseCodeOccupation e) hm hn,
    Measure.lintegral_bind (measurable_finite_measure_product _ _ hm hn).aemeasurable
      hK.aemeasurable]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PairKernelEnergy ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MeasurableSpace X]
theorem pair_kernel_energy_bound (σ : Measure X) [SFinite σ]
    (K : X × X → ℝ≥0∞) (hK : Measurable K)
    (g h : X → ℝ≥0∞) (hg : Measurable g) (hh : Measurable h)
    {C E : ℝ≥0∞}
    (hrow : ∀ x, (∫⁻ y, K (x, y) ∂σ) ≤ C)
    (hcol : ∀ y, (∫⁻ x, K (x, y) ∂σ) ≤ C)
    (hgE : (∫⁻ x, g x ^ 2 ∂σ) ≤ E)
    (hhE : (∫⁻ x, h x ^ 2 ∂σ) ≤ E) :
    (∫⁻ p, K p * (g p.1 * h p.2) ∂σ.prod σ) ≤ C * E := by
  let ν := (σ.prod σ).withDensity K
  have hgg : Measurable (fun p : X × X => g p.1 ^ 2) :=
    (hg.comp measurable_fst).pow_const 2
  have hhh : Measurable (fun p : X × X => h p.2 ^ 2) :=
    (hh.comp measurable_snd).pow_const 2
  have hG : (∫⁻ p, g p.1 ^ 2 ∂ν) ≤ C * E := by
    rw [show ν = (σ.prod σ).withDensity K from rfl,
      lintegral_withDensity_eq_lintegral_mul _ hK hgg,
      lintegral_prod _ (hK.mul hgg).aemeasurable]
    calc
      _ = ∫⁻ x, (∫⁻ y, K (x, y) ∂σ) * g x ^ 2 ∂σ := by
        apply lintegral_congr
        intro x
        simpa only [Pi.mul_apply, Function.comp_def, id_eq] using
          (lintegral_mul_const (μ := σ) (g x ^ 2)
            (hK.comp (measurable_const.prodMk measurable_id)))
      _ ≤ ∫⁻ x, C * g x ^ 2 ∂σ :=
        lintegral_mono fun x => mul_le_mul' (hrow x) le_rfl
      _ = C * ∫⁻ x, g x ^ 2 ∂σ := lintegral_const_mul _ (hg.pow_const 2)
      _ ≤ C * E := mul_le_mul' le_rfl hgE
  have hH : (∫⁻ p, h p.2 ^ 2 ∂ν) ≤ C * E := by
    rw [show ν = (σ.prod σ).withDensity K from rfl,
      lintegral_withDensity_eq_lintegral_mul _ hK hhh,
      lintegral_prod_symm _ (hK.mul hhh).aemeasurable]
    calc
      _ = ∫⁻ y, (∫⁻ x, K (x, y) ∂σ) * h y ^ 2 ∂σ := by
        apply lintegral_congr
        intro y
        simpa only [Pi.mul_apply, Function.comp_def, id_eq] using
          (lintegral_mul_const (μ := σ) (h y ^ 2)
            (hK.comp (measurable_id.prodMk measurable_const)))
      _ ≤ ∫⁻ y, C * h y ^ 2 ∂σ :=
        lintegral_mono fun y => mul_le_mul' (hcol y) le_rfl
      _ = C * ∫⁻ y, h y ^ 2 ∂σ := lintegral_const_mul _ (hh.pow_const 2)
      _ ≤ C * E := mul_le_mul' le_rfl hhE
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (hg.comp measurable_fst).aemeasurable (hh.comp measurable_snd).aemeasurable
  have hCS' : (∫⁻ p, g p.1 * h p.2 ∂ν) ≤
      (∫⁻ p, g p.1 ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
      (∫⁻ p, h p.2 ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, Function.comp_def, ENNReal.rpow_two] using hCS
  have hid : (∫⁻ p, g p.1 * h p.2 ∂ν) =
      ∫⁻ p, K p * (g p.1 * h p.2) ∂σ.prod σ :=
    lintegral_withDensity_eq_lintegral_mul _ hK
      (show Measurable (fun p : X × X => g p.1 * h p.2) from
        (hg.comp measurable_fst).mul (hh.comp measurable_snd))
  rw [← hid]
  apply hCS'.trans
  calc
    _ ≤ (C * E) ^ (1 / 2 : ℝ) * (C * E) ^ (1 / 2 : ℝ) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hG (by norm_num))
        (ENNReal.rpow_le_rpow hH (by norm_num))
    _ = C * E := by rw [← sq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BallPairKernel ===
section
open Set Function Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
public def ballPairKernel (A : Set X) (a : ℝ≥0) : X × X → ℝ≥0∞ :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ dist p.1 p.2 < 2 * a}.indicator
    (fun _ => (a : ℝ≥0∞)⁻¹ ^ 2)
theorem measurable_ballPairKernel (A : Set X) (hA : MeasurableSet A) (a : ℝ≥0) :
    Measurable (ballPairKernel A a) := by
  apply measurable_const.indicator
  exact (hA.preimage measurable_fst).inter
    ((hA.preimage measurable_snd).inter (measurableSet_lt measurable_dist measurable_const))
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem ballPairKernel_symm (A : Set X) (a : ℝ≥0) (x y : X) :
    ballPairKernel A a (x, y) = ballPairKernel A a (y, x) := by
  classical
  simp only [ballPairKernel, Set.indicator, mem_ofPred_eq, dist_comm y x]
  congr 1
  exact propext and_left_comm
omit [SecondCountableTopology X] in
theorem ballPairKernel_row_bound (σ : Measure X) (A : Set X) (hA : MeasurableSet A)
    {a : ℝ≥0} (ha : a ≠ 0) {C : ℝ≥0∞}
    (hball : ∀ x ∈ A, σ (ball x (2 * a)) ≤ C * (a : ℝ≥0∞) ^ 2) (x : X) :
    (∫⁻ y, ballPairKernel A a (x, y) ∂σ) ≤ C := by
  classical
  by_cases hx : x ∈ A
  · have hid : (fun y => ballPairKernel A a (x, y)) =
        (A ∩ ball x (2 * a)).indicator (fun _ => (a : ℝ≥0∞)⁻¹ ^ 2) := by
      funext y
      simp only [ballPairKernel, Set.indicator_apply, mem_ofPred_eq,
        mem_inter_iff, mem_ball, hx, true_and, dist_comm]
    rw [hid, lintegral_indicator_const (hA.inter measurableSet_ball)]
    calc
      _ ≤ (a : ℝ≥0∞)⁻¹ ^ 2 * (C * (a : ℝ≥0∞) ^ 2) :=
        mul_le_mul' le_rfl ((measure_mono inter_subset_right).trans (hball x hx))
      _ = C := by
        have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
        rw [mul_left_comm, ← mul_pow, ENNReal.inv_mul_cancel ha0 ENNReal.coe_ne_top]
        simp
  · have hz : (fun y => ballPairKernel A a (x, y)) = 0 := by
      funext y
      simp [ballPairKernel, hx]
    rw [hz]
    change (∫⁻ _ : X, (0 : ℝ≥0∞) ∂σ) ≤ C
    simp
theorem localized_ball_pair_energy_bound (σ : Measure X) [SFinite σ]
    (A : Set X) (hA : MeasurableSet A) {a : ℝ≥0} (ha : a ≠ 0)
    (g h : X → ℝ≥0∞) (hg : Measurable g) (hh : Measurable h) {C E : ℝ≥0∞}
    (hball : ∀ x ∈ A, σ (ball x (2 * a)) ≤ C * (a : ℝ≥0∞) ^ 2)
    (hgE : (∫⁻ x in A, g x ^ 2 ∂σ) ≤ E)
    (hhE : (∫⁻ x in A, h x ^ 2 ∂σ) ≤ E) :
    (∫⁻ p, ballPairKernel A a p * (g p.1 * h p.2) ∂σ.prod σ) ≤ C * E := by
  have hind (f : X → ℝ≥0∞) :
      (fun x => (A.indicator f x) ^ 2) = A.indicator (fun x => f x ^ 2) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hb := pair_kernel_energy_bound σ (ballPairKernel A a)
    (measurable_ballPairKernel A hA a) (A.indicator g) (A.indicator h)
    (hg.indicator hA) (hh.indicator hA) (C := C) (E := E)
    (ballPairKernel_row_bound σ A hA ha hball)
    (fun y => by simpa only [ballPairKernel_symm A a] using
      ballPairKernel_row_bound σ A hA ha hball y)
    (by rw [hind, lintegral_indicator hA]; exact hgE)
    (by rw [hind, lintegral_indicator hA]; exact hhE)
  convert hb using 1
  apply lintegral_congr
  intro p
  by_cases hpa : p.1 ∈ A <;> by_cases hpb : p.2 ∈ A <;>
    simp [ballPairKernel, Set.indicator, hpa, hpb]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodePairOccupation ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
public def codePairProximity (d e : PathCodeData X Y) (A : Set Y) (a : ℝ≥0)
    (p : BasePathCode d × BasePathCode e) : ℝ≥0∞ :=
  ∫⁻ z, ballPairKernel A a z ∂(baseCodeOccupation d p.1).prod (baseCodeOccupation e p.2)
theorem measurable_codePairProximity (d e : PathCodeData X Y)
    (hd : IsOpen d.quotientDomain) (he : IsOpen e.quotientDomain)
    (A : Set Y) (hA : MeasurableSet A) (a : ℝ≥0) :
    Measurable (codePairProximity d e A a) :=
  (Measure.measurable_lintegral (measurable_ballPairKernel A hA a)).comp
    (measurable_finite_measure_product _ _ (measurable_baseCodeOccupation d hd)
      (measurable_baseCodeOccupation e he))
theorem mean_codePairProximity_le (d e : PathCodeData X Y)
    (hd : IsOpen d.quotientDomain) (he : IsOpen e.quotientDomain)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    [SigmaFinite (meanCodeOccupation d P)] [SigmaFinite (meanCodeOccupation e Q)]
    (σ : Measure Y) [SFinite σ] (g h : Y → ℝ≥0∞)
    (hg : Measurable g) (hh : Measurable h)
    (hP : meanCodeOccupation d P = σ.withDensity g)
    (hQ : meanCodeOccupation e Q = σ.withDensity h)
    (A : Set Y) (hA : MeasurableSet A) {a : ℝ≥0} (ha : a ≠ 0) {C E : ℝ≥0∞}
    (hball : ∀ x ∈ A, σ (Metric.ball x (2 * a)) ≤ C * (a : ℝ≥0∞) ^ 2)
    (hgE : (∫⁻ x in A, g x ^ 2 ∂σ) ≤ E)
    (hhE : (∫⁻ x in A, h x ^ 2 ∂σ) ≤ E) :
    (∫⁻ p, codePairProximity d e A a p
      ∂(P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))) ≤ C * E := by
  change (∫⁻ p, ∫⁻ z, ballPairKernel A a z
    ∂(baseCodeOccupation d p.1).prod (baseCodeOccupation e p.2)
    ∂(P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))) ≤ C * E
  rw [mean_code_pair_occupation d e hd he P Q _ (measurable_ballPairKernel A hA a),
    hP, hQ, prod_withDensity hg hh,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun z : Y × Y => g z.1 * h z.2) from
        (hg.comp measurable_fst).mul (hh.comp measurable_snd))
      (measurable_ballPairKernel A hA a)]
  have hb := localized_ball_pair_energy_bound σ A hA ha g h hg hh hball hgE hhE
  simpa only [Pi.mul_apply, Function.comp_def, mul_comm] using hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PointHitPairOccupation ===
section
open Set Function Metric MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem one_le_ball_pair_integral {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ ν : Measure Y) [SFinite ν] (A : Set Y) (p : Y)
    {a : ℝ≥0} (ha : a ≠ 0) (hball : ball p a ⊆ A)
    (hμ : (a : ℝ≥0∞) ≤ μ (ball p a)) (hν : (a : ℝ≥0∞) ≤ ν (ball p a)) :
    1 ≤ ∫⁻ z, ballPairKernel A a z ∂μ.prod ν := by
  let B : Set Y := ball p a
  have hsub : B ×ˢ B ⊆ {z : Y × Y | z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 < 2 * a} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨hball hx, hball hy, ?_⟩
    exact (dist_triangle x p y).trans_lt (by
      have hx' : dist x p < a := hx
      have hy' : dist p y < a := by
        rw [dist_comm]
        exact hy
      linarith)
  have hlow : (B ×ˢ B).indicator (fun _ => (a : ℝ≥0∞)⁻¹ ^ 2) ≤ ballPairKernel A a :=
    indicator_le_indicator_of_subset hsub (fun _ => bot_le)
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
  calc
    1 = (a : ℝ≥0∞)⁻¹ ^ 2 * ((a : ℝ≥0∞) * (a : ℝ≥0∞)) := by
      rw [← pow_two, ← mul_pow, ENNReal.inv_mul_cancel ha0 ENNReal.coe_ne_top, one_pow]
    _ ≤ (a : ℝ≥0∞)⁻¹ ^ 2 * (μ B * ν B) :=
      mul_le_mul' le_rfl (mul_le_mul' hμ hν)
    _ = ∫⁻ z, (B ×ˢ B).indicator (fun _ => (a : ℝ≥0∞)⁻¹ ^ 2) z ∂μ.prod ν := by
      rw [lintegral_indicator_const (measurableSet_ball.prod measurableSet_ball),
        Measure.prod_prod]
    _ ≤ _ := lintegral_mono hlow
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [BorelSpace C(PathTime, Sphere)] in
theorem code_hit_ball_occupation_ge
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hend : d.target ∉ d.quotientDomain)
    (p : Sphere) {a : ℝ≥0} (ha : 0 < a)
    (hball : closedBall p a ⊆ d.physicalDomain)
    (Γ : BasePathCode d) (hhit : π p ∈ range Γ.val.1) :
    (a : ℝ≥0∞) ≤ baseCodeOccupation d Γ (ball p a) := by
  have hp : p ∈ d.physicalDomain := hball (mem_closedBall_self a.coe_nonneg)
  obtain ⟨hO, hOU, hpre, hpO⟩ := quotient_interior_ball d π hπ hclosed hsurj hr he
    p (show 0 < (a : ℝ) from ha) hball
  have h := point_hit_occupation_lower_bound d hU π hπ he p hp
    (π '' ball p a) hO hOU hpO
    (ENNReal.coe_ne_zero.mpr ha.ne') ENNReal.coe_ne_top
    (δ := (a : ℝ≥0∞)) (fun b hb => ?_) (baseCodePhysicalPath d Γ)
    (by change Γ.val.1 ⊤ ∉ π '' ball p a
        rw [Γ.property.2.1.2.1]
        exact fun ht => hend (hOU (subset_closure ht))) hhit
  · simpa only [hpre, baseCodeOccupation] using h
  · rw [hpre] at hb
    have hd : (a : ℝ) ≤ dist b p := le_of_not_gt hb
    simpa only [edist_dist, dist_comm, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal hd
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.DomainMeetingBound ===
section
open Set Function Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem domain_meeting_bound_of_ball_area
    (d e : PathCodeData Sphere Sphere) (hd : IsOpen d.quotientDomain)
    (he : IsOpen e.quotientDomain) (hG : e.physicalDomain = d.physicalDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (hed : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hee : ∀ y : e.physicalDomain, (e.domainEquiv y).val = π y.val)
    (hdend : d.target ∉ d.quotientDomain) (heend : e.target ∉ e.quotientDomain)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    [SigmaFinite (meanCodeOccupation d P)] [SigmaFinite (meanCodeOccupation e Q)]
    (σ : Measure Sphere) [SFinite σ] (g h : Sphere → ℝ≥0∞)
    (hg : Measurable g) (hh : Measurable h)
    (hP : meanCodeOccupation d P = σ.withDensity g)
    (hQ : meanCodeOccupation e Q = σ.withDensity h)
    (A : Set Sphere) (hA : IsOpen A) (hAG : A ⊆ d.physicalDomain)
    (a : ℕ → ℝ≥0) (ha : ∀ n, 0 < a n)
    (hat : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 0)) {C E : ℝ≥0∞}
    (hball : ∀ᶠ n in atTop, ∀ x ∈ A,
      σ (ball x (2 * a n)) ≤ C * (a n : ℝ≥0∞) ^ 2)
    (hgE : (∫⁻ x in A, g x ^ 2 ∂σ) ≤ E)
    (hhE : (∫⁻ x in A, h x ^ 2 ∂σ) ≤ E) :
    ((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e)))
      {p | ∃ x ∈ A, π x ∈ range p.1.val.1 ∧ π x ∈ range p.2.val.1} ≤ C * E := by
  apply measure_event_le_of_eventual_unit_integrals _ _ (fun n => codePairProximity d e A (a n))
    (fun n => measurable_codePairProximity d e hd he A hA.measurableSet (a n))
  · rintro p ⟨x, hx, hxd, hxe⟩
    obtain ⟨R, hR, hRA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds hx)
    filter_upwards [hat.eventually (gt_mem_nhds hR)] with n hn
    have hcl : closedBall x (a n) ⊆ A := fun y hy =>
      hRA ((mem_closedBall.mp hy).trans_lt hn)
    have hmd := code_hit_ball_occupation_ge d hd π hπ hclosed hsurj hr hed hdend x (ha n)
      (hcl.trans hAG) p.1 hxd
    have hre : ∀ x y, π x = π y ↔ x = y ∨
        (x ∈ e.physicalDomainᶜ ∧ y ∈ connectedComponentIn e.physicalDomainᶜ x) := by
      simpa only [hG] using hr
    have hme := code_hit_ball_occupation_ge e he π hπ hclosed hsurj hre hee heend x (ha n)
      (by simpa only [hG] using hcl.trans hAG) p.2 hxe
    exact one_le_ball_pair_integral _ _ A x (ha n).ne' (ball_subset_closedBall.trans hcl) hmd hme
  · filter_upwards [hball] with n hn
    exact mean_codePairProximity_le d e hd he P Q σ g h hg hh hP hQ A hA.measurableSet
      (ha n).ne' hn hgE hhE
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalizedMeetingUnion ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [BorelSpace C(PathTime, X)] in
theorem localized_code_meeting_union_bound
    (d e : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (Q : ProbabilityMeasure (BasePathCode e)) (U B : Set X) (A : Set Y) (π : Y → X)
    (hcover : ∀ x ∈ U, x ∈ B ∨ ∃ y ∈ A, π y = x)
    {b c : ℝ≥0∞}
    (hB : ((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e)))
      {p | (range p.1.val.1 ∩ range p.2.val.1 ∩ (U ∩ B)).Nonempty} ≤ b)
    (hA : ((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e)))
      {p | ∃ y ∈ A, π y ∈ range p.1.val.1 ∧ π y ∈ range p.2.val.1} ≤ c) :
    ((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e)))
      {p | ∃ x ∈ U, x ∈ range p.1.val.1 ∧ x ∈ range p.2.val.1} ≤ b + c := by
  apply (measure_mono (t :=
    {p | (range p.1.val.1 ∩ range p.2.val.1 ∩ (U ∩ B)).Nonempty} ∪
    {p | ∃ y ∈ A, π y ∈ range p.1.val.1 ∧ π y ∈ range p.2.val.1}) ?_).trans
  · exact (measure_union_le _ _).trans (add_le_add hB hA)
  · rintro p ⟨x, hxU, hxp, hxq⟩
    rcases hcover x hxU with hxB | ⟨y, hy, hπy⟩
    · exact Or.inl ⟨x, ⟨hxp, hxq⟩, hxU, hxB⟩
    · exact Or.inr ⟨y, hy, hπy.symm ▸ hxp, hπy.symm ▸ hxq⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalCodeMeetingBound ===
section
open Set Function Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem local_code_meeting_bound
    (d e : PathCodeData Sphere Sphere) (hd : IsOpen d.quotientDomain)
    (he : IsOpen e.quotientDomain) (hG : IsOpen d.physicalDomain)
    (hGe : e.physicalDomain = d.physicalDomain) (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (hed : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hee : ∀ y : e.physicalDomain, (e.domainEquiv y).val = π y.val)
    (hdend : d.target ∉ d.quotientDomain) (heend : e.target ∉ e.quotientDomain)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    [SigmaFinite (meanCodeOccupation d P)] [SigmaFinite (meanCodeOccupation e Q)]
    (σ : Measure Sphere) [SFinite σ] (g h : Sphere → ℝ≥0∞)
    (hg : Measurable g) (hh : Measurable h)
    (hP : meanCodeOccupation d P = σ.withDensity g)
    (hQ : meanCodeOccupation e Q = σ.withDensity h)
    (U D : Set Sphere) (hU : IsOpen U) (hD : D.Countable)
    (hcontacts : ∀ᵐ z ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
      range z.1.val.1 ∩ range z.2.val.1 ∩ d.dust ⊆ D)
    (p q : Sphere) (hp : p ∈ D ∩ (U ∩ d.dust)) (hq : q ∈ D ∩ (U ∩ d.dust)) (hpq : p ≠ q)
    (a : ℕ → ℝ≥0) (ha : ∀ n, 0 < a n) (hat : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 0))
    (C δ : ℝ≥0∞)
    (hball : ∀ᶠ n in atTop, ∀ x ∈ d.physicalDomain ∩ π ⁻¹' U,
      σ (ball x (2 * a n)) ≤ C * (a n : ℝ≥0∞) ^ 2)
    (hgE : (∫⁻ x in d.physicalDomain ∩ π ⁻¹' U, g x ^ 2 ∂σ) ≤ δ ^ 2)
    (hhE : (∫⁻ x in d.physicalDomain ∩ π ⁻¹' U, h x ^ 2 ∂σ) ≤ δ ^ 2)
    (hatail : countingSquareNorm (fun x : ↥(D ∩ (U ∩ d.dust)) =>
      if x.val ≠ p then codeHitProbability d P x.val else 0) ≤ δ)
    (hbtail : countingSquareNorm (fun x : ↥(D ∩ (U ∩ d.dust)) =>
      if x.val ≠ q then codeHitProbability e Q x.val else 0) ≤ δ) :
    ((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e)))
      {z | ∃ x ∈ U, x ∈ range z.1.val.1 ∧ x ∈ range z.2.val.1} ≤
        2 * δ + (1 + C) * δ ^ 2 := by
  have hcover : ∀ x ∈ U, x ∈ d.dust ∨ ∃ y ∈ d.physicalDomain ∩ π ⁻¹' U, π y = x := by
    intro x hx
    by_cases hxB : x ∈ d.dust
    · exact Or.inl hxB
    · right
      let y : d.physicalDomain := d.domainEquiv.symm ⟨x, hBU hxB⟩
      have hy : π y.val = x := by
        rw [← hed y]
        exact congrArg Subtype.val (d.domainEquiv.apply_symm_apply ⟨x, hBU hxB⟩)
      refine ⟨y.val, ⟨y.property, ?_⟩, hy⟩
      change π y.val ∈ U
      rw [hy]
      exact hx
  have hdust := code_dust_meeting_bound d e P Q U D hD hcontacts p q hp hq hpq hatail hbtail
  have hdomain := domain_meeting_bound_of_ball_area d e hd he hGe π hπ hclosed hsurj hr
    hed hee hdend heend P Q σ g h hg hh hP hQ (d.physicalDomain ∩ π ⁻¹' U)
    (hG.inter (hU.preimage hπ)) inter_subset_left a ha hat hball hgE hhE
  apply (localized_code_meeting_union_bound d e P Q U d.dust
    (d.physicalDomain ∩ π ⁻¹' U) π hcover hdust hdomain).trans
  apply le_of_eq
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeightedSmoothContours ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology Manifold
noncomputable section
namespace CircleDomainRigidity
theorem exists_weighted_regular_isolating_obstacle
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    {A F V : Set ℂ} (hA : IsCompact A) (hAF : A ⊆ F)
    (hFA : IsClosed (F \ A)) (hV : IsOpen V) (hAV : A ⊆ V)
    (q : ℂ → ℝ≥0∞) (hq : Measurable q) (hq2 : (∫⁻ z, q z ^ 2) < ∞) :
    ∃ (f : ℂ → ℝ) (t : ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ t ∈ Ioo 0 1 ∧
      IsOpen {z | t < f z} ∧ A ⊆ {z | t < f z} ∧
      IsCompact (closure {z | t < f z}) ∧ closure {z | t < f z} ⊆ V ∧
      closure {z | t < f z} ∩ F = A ∧ IsCompact {z | f z = t} ∧
      IsPlanarRegularValue f t ∧ Disjoint {z | f z = t} F ∧
      weightedScalarLevelLength univ f q t < ∞ := by
  let O := V ∩ (F \ A)ᶜ
  have hO : IsOpen O := hV.inter hFA.isOpen_compl
  have hAO : A ⊆ O := fun z hz => ⟨hAV hz, fun hbad => hbad.2 hz⟩
  obtain ⟨f, t, hf, _, hsupp, _, ht, hopen, hAU, hcompact, hclO,
    hlevel, hregular, _, hfinite⟩ :=
    exists_finite_weighted_regular_superlevel hcoarea hsard hA hO hAO q hq hq2
  have hclF : closure {z | t < f z} ∩ F = A := by
    apply Subset.antisymm
    · intro z hz
      by_contra hzA
      exact (hclO hz.1).2 ⟨hz.2, hzA⟩
    · intro z hz
      exact ⟨subset_closure (hAU hz), hAF hz⟩
  have hdisj : Disjoint {z | f z = t} F := by
    apply disjoint_left.mpr
    intro z hz hzF
    have hzSupp : z ∈ tsupport f := subset_tsupport f (by
      change f z ≠ 0
      rw [hz]
      exact ht.1.ne')
    have hzA : z ∈ A := by
      by_contra hnot
      exact (hsupp hzSupp).2 ⟨hzF, hnot⟩
    have hh := hAU hzA
    change t < f z at hh
    rw [hz] at hh
    exact hh.false
  exact ⟨f, t, hf, ht, hopen, hAU, hcompact, fun z hz => (hclO hz).1,
    hclF, hlevel, hregular, hdisj, hfinite⟩
theorem exists_finite_weighted_contours_isolating_obstacle
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    {A F V : Set ℂ} (hA : IsCompact A) (hAF : A ⊆ F)
    (hFA : IsClosed (F \ A)) (hV : IsOpen V) (hAV : A ⊆ V)
    (q : ℂ → ℝ≥0∞) (hq : Measurable q) (hq2 : (∫⁻ z, q z ^ 2) < ∞) :
    ∃ (f : ℂ → ℝ) (t : ℝ)
      (γ : ConnectedComponents {z // f z = t} → Circle → ℂ),
      Finite (ConnectedComponents {z // f z = t}) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ t ∈ Ioo 0 1 ∧
      IsOpen {z | t < f z} ∧ A ⊆ {z | t < f z} ∧
      IsCompact (closure {z | t < f z}) ∧ closure {z | t < f z} ⊆ V ∧
      closure {z | t < f z} ∩ F = A ∧
      (∀ c, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) (↑(⊤ : ℕ∞)) (γ c) ∧
        Topology.IsEmbedding (γ c) ∧ Disjoint (range (γ c)) F ∧
        (∫⁻ z in range (γ c), q z ∂(μH[1] : Measure ℂ)) < ∞) ∧
      Pairwise (fun c d => Disjoint (range (γ c)) (range (γ d))) ∧
      (⋃ c, range (γ c)) = {z | f z = t} := by
  obtain ⟨f, t, hf, ht, hopen, hAU, hc, hclV, hclF, hlevel, hregular, hdisj, hfinite⟩ :=
    exists_weighted_regular_isolating_obstacle hcoarea hsard hA hAF hFA hV hAV q hq hq2
  obtain ⟨hn, γ, hγ, hpair, hcover⟩ :=
    compact_regular_level_circle_contours hf hregular hlevel
  refine ⟨f, t, γ, hn, hf, ht, hopen, hAU, hc, hclV, hclF, ?_, hpair, hcover⟩
  intro c
  have hsub : range (γ c) ⊆ {z | f z = t} := by
    rw [← hcover]
    exact subset_iUnion (fun c => range (γ c)) c
  refine ⟨(hγ c).1, (hγ c).2, hdisj.mono_left hsub, ?_⟩
  apply lt_of_le_of_lt (lintegral_mono_set (μ := (μH[1] : Measure ℂ)) hsub) _
  simpa only [weightedScalarLevelLength, univ_inter] using hfinite
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedJordanCovers ===
section
open Set Filter Function MeasureTheory
open scoped Topology Manifold ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_finite_weighted_jordan_cover
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {A F V : Set ℂ} (hA : IsCompact A) (hAF : A ⊆ F)
    (hFA : IsClosed (F \ A)) (hV : IsOpen V) (hAV : A ⊆ V)
    (hVconn : IsPreconnected Vᶜ) (hVunbounded : ¬ Bornology.IsBounded Vᶜ)
    (q : ℂ → ℝ≥0∞) (hq : Measurable q) (hq2 : (∫⁻z, q z ^ 2) < ∞) :
    ∃ (f : ℂ → ℝ) (t : ℝ)
      (γ : ConnectedComponents {z // f z = t} → Circle → ℂ)
      (H : ConnectedComponents {z // f z = t} → ℂ ≃ₜ ℂ)
      (s : Set (ConnectedComponents {z // f z = t})),
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ IsPlanarRegularValue f t ∧
      {z | f z = t} ⊆ V ∧ Disjoint {z | f z = t} F ∧
      (∫⁻z in {z | f z = t}, q z ∂(μH[1] : Measure ℂ)) < ∞ ∧
      s.Finite ∧ A ⊆ ⋃ i ∈ s, jordanInterior (H i) ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i ∈ s, closure (jordanInterior (H i)) ⊆ V) ∧
      ∀ i ∈ s, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) (↑(⊤ : ℕ∞)) (γ i) ∧
        Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        Disjoint (frontier (jordanInterior (H i))) F ∧
        frontier (jordanInterior (H i)) ⊆ {z | f z = t} := by
  classical
  obtain ⟨f, t, hf, ht, hU, hAU, hUc, hUV, _, hlevel, hregular, havoid, hcost⟩ :=
    exists_weighted_regular_isolating_obstacle hcoarea hsard hA hAF hFA hV hAV q hq hq2
  obtain ⟨hfinite, γ, hγ, hγdisj, hγcover⟩ :=
    compact_regular_level_circle_contours hf hregular hlevel
  let : Finite (ConnectedComponents {z // f z = t}) := hfinite
  choose H hH using fun i => hschoenflies (γ i) (hγ i).2.continuous (hγ i).2.injective
  have hfront (i) : frontier (jordanInterior (H i)) = range (γ i) :=
    frontier_jordanInterior_eq_circle_range (H i) (γ i) (hH i)
  have hUd : frontier {z | t < f z} = {z | f z = t} :=
    frontier_superlevel_eq_regular_level hf.continuous hregular
  have hfrontlevel (i) : frontier (jordanInterior (H i)) ⊆ {z | f z = t} := by
    rw [hfront, ← hγcover]
    exact subset_iUnion (fun i => range (γ i)) i
  have hpair : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))) := by
    intro i j hij
    simpa only [hfront] using hγdisj hij
  obtain ⟨s, hs, hsd, hdom, _⟩ := exists_outer_jordanInteriors H hpair
  let : Finite s := hs.to_subtype
  have hsd' : Pairwise (Disjoint on fun i : s => closure (jordanInterior (H i))) := by
    intro i j hij
    exact hsd i.property j.property (fun h => hij (Subtype.ext h))
  have hcover : frontier {z | t < f z} ⊆ ⋃ i : s, closure (jordanInterior (H i)) := by
    intro z hz
    rw [hUd, ← hγcover] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hi' : z ∈ closure (jordanInterior (H i)) := by
      apply frontier_subset_closure
      simpa only [hfront] using hi
    obtain ⟨j, hj, hij⟩ := hdom i
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hi'⟩
  have hUcover : {z | t < f z} ⊆ ⋃ i : s, jordanInterior (H i) :=
    open_subset_finite_jordanInteriors_of_frontier_subset (fun i : s => H i) hsd'
      hU (hUc.isBounded.subset subset_closure) hcover
      (fun i => hUd.symm ▸ hfrontlevel i)
  have hlevelV : {z | f z = t} ⊆ V := fun z hz =>
    hUV (frontier_subset_closure (hUd.symm ▸ hz))
  have hfiniteCost : (∫⁻z in {z | f z = t}, q z ∂(μH[1] : Measure ℂ)) < ∞ := by
    simpa only [weightedScalarLevelLength, univ_inter] using hcost
  refine ⟨f, t, γ, H, s, hf, hregular, hlevelV, havoid, hfiniteCost, hs, ?_, hsd, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUcover (hAU hz))
    exact mem_iUnion₂.mpr ⟨i, i.property, hi⟩
  · intro i _
    apply closed_jordanInterior_subset_of_unbounded_connected_compl (H i) hVconn hVunbounded
    intro z hz
    apply hUV
    apply frontier_subset_closure
    rw [hUd]
    exact hfrontlevel i hz
  · intro i _
    exact ⟨(hγ i).1, (hγ i).2, hfront i, havoid.mono_left (hfrontlevel i), hfrontlevel i⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedPhysicalCollars ===
section
open Set Function MeasureTheory
open scoped Topology Manifold ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_weighted_small_physical_disk
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {F V : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hcomponent : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hVconn : IsConnected Vᶜ)
    (hinfty : π OnePoint.infty ∉ closure V)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ F)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (hg2 : (∫⁻z, g z ^ 2) < ∞) :
    ∃ (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ) (f : ℂ → ℝ) (t : ℝ),
      {z : ℂ | π (z : Sphere) = x} ⊆ jordanInterior H ∧
      closure (jordanInterior H) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' V ∧
      ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) (↑(⊤ : ℕ∞)) γ ∧ Topology.IsEmbedding γ ∧
      frontier (jordanInterior H) = range γ ∧
      frontier (jordanInterior H) ⊆ {z | f z = t} ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ IsPlanarRegularValue f t ∧
      {z | f z = t} ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' V ∧
      (∀ z, f z = t → (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F) ∧
      (∫⁻z in {z | f z = t}, g z ∂(μH[1] : Measure ℂ)) < ∞ := by
  classical
  obtain ⟨hphysical, hunbounded⟩ :=
    physical_exterior_connected_unbounded_of_component_collapse G π hπ hclosed hsurj hr
      hV hVconn hinfty
  obtain ⟨A, hAc, hxA, hAF, hAV, hFA⟩ :=
    exists_compact_piece_of_singleton_component hF hx hcomponent hV hxV
  let q : ℂ → X := fun z => π (z : Sphere)
  have hq : Continuous q := hπ.comp OnePoint.continuous_coe
  have hAp : IsCompact (q ⁻¹' A) := by
    apply isCompact_finite_preimage (hAc.isClosed.preimage hπ)
    exact fun h => hinfty (subset_closure (hAV h))
  have hFp : IsClosed ((q ⁻¹' F) \ (q ⁻¹' A)) := by
    simpa only [preimage_sdiff] using hFA.preimage hq
  obtain ⟨f, t, γ, H, s, hf, hreg, hlevelV, havoid, hcost,
    _, hcov, hd, hinside, hcurves⟩ :=
    exists_finite_weighted_jordan_cover hcoarea hsard hschoenflies hAp
      (preimage_mono hAF) hFp (hV.preimage hq) (preimage_mono hAV)
      hphysical hunbounded g hg hg2
  have hfiber : IsConnected {z : ℂ | π (z : Sphere) = x} := by
    apply isConnected_finite_fiber π (connected_fibers_of_component_collapse G π hsurj hr)
    intro heq
    exact hinfty (subset_closure (heq.symm ▸ hxV))
  have hpair : Pairwise (Disjoint on fun i : s => jordanInterior (H i)) := by
    intro i j hij
    exact (hd i.property j.property (fun h => hij (Subtype.ext h))).mono
      subset_closure subset_closure
  have hcover : {z : ℂ | π (z : Sphere) = x} ⊆ ⋃ i : s, jordanInterior (H i) := by
    intro z hz
    have hzA : z ∈ q ⁻¹' A := by
      change π (z : Sphere) ∈ A
      rwa [hz]
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hcov hzA)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨i, hi⟩ := exists_member_containing_connected_set hfiber
    (fun i : s => jordanInterior (H i)) (fun i => jordanInterior_isOpen (H i)) hpair hcover
  obtain ⟨hγ, hemb, hfront, _, hfrontlevel⟩ := hcurves i i.property
  refine ⟨H i, γ i, f, t, hi, hinside i i.property, hγ, hemb, hfront,
    hfrontlevel, hf, hreg, hlevelV, ?_, hcost⟩
  intro z hz
  have hnot : π (z : Sphere) ∉ F := fun h => disjoint_left.mp havoid hz h
  refine ⟨?_, hnot⟩
  by_contra h
  exact hnot (hbad _ h)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularLevelArcs ===
section
open Set Function MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_finite_cost_regular_level_arc {f : ℂ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) {t : ℝ} {z : ℂ}
    (hz : f z = t) (hregular : fderiv ℝ f z ≠ 0)
    (g : ℂ → ℝ≥0∞)
    (hfinite : (∫⁻w in {w | f w = t}, g w ∂(μH[1] : Measure ℂ)) < ∞) :
    ∃ (γ : RectifiablePath ℂ) (V : Set ℂ), IsOpen V ∧ z ∈ V ∧
      V ∩ {w | f w = t} ⊆ range γ.val ∧ range γ.val ⊆ {w | f w = t} ∧
      Injective γ.val ∧ (∫⁻w, g w ∂pathOccupation γ) < ∞ := by
  obtain ⟨e, hze, he, heSmooth, heInv⟩ := exists_smooth_planar_level_chart hf hregular
  let y0 : ℝ := (e z).2
  let φ : ℝ → ℂ := fun y => e.symm (t, y)
  let ψ : ℂ → ℝ := fun w => (e w).2
  have hez : (t, y0) = e z := Prod.ext ((he z).trans hz).symm rfl
  have htarget : (t, y0) ∈ e.target := hez ▸ e.map_source hze
  have hφz : φ y0 = z := by
    change e.symm (t, y0) = z
    rw [hez, e.left_inv hze]
  have hφsmooth : ContDiffAt ℝ (↑(⊤ : ℕ∞)) φ y0 :=
    (heInv.contDiffAt (e.open_target.mem_nhds htarget)).comp y0
      (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨L0, T, hT, hL0⟩ := (hφsmooth.of_le (by simp)).exists_lipschitzOnWith
  obtain ⟨K, U, hU, hK⟩ :=
    (show ContDiffAt ℝ 1 ψ z from
      (contDiff_snd.comp heSmooth).contDiffAt.of_le (by simp)).exists_lipschitzOnWith
  have hφU : φ ⁻¹' U ∈ 𝓝 y0 := by
    apply hφsmooth.continuousAt.preimage_mem_nhds
    rwa [hφz]
  have htargetN : (fun y : ℝ => (t, y)) ⁻¹' e.target ∈ 𝓝 y0 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds htarget)
  obtain ⟨δ, hδ, hδR⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hT hφU) htargetN)
  let a : ℝ := y0 - δ / 2
  let b : ℝ := y0 + δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hI : Icc a b ⊆ ball y0 δ := by
    intro y hy
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b] at hy
    constructor <;> linarith [hy.1, hy.2]
  have hφLip : LipschitzOnWith (L0 + 1) φ (Icc a b) :=
    (hL0.mono (fun y hy => (hδR (hI hy)).1.1)).weaken (le_add_of_nonneg_right zero_le_one)
  have hφU' : MapsTo φ (Icc a b) U := fun y hy => (hδR (hI hy)).1.2
  have hφtarget : ∀ y ∈ Icc a b, (t, y) ∈ e.target := fun y hy => (hδR (hI hy)).2
  have hinv : ∀ y ∈ Icc a b, ψ (φ y) = y := by
    intro y hy
    exact congrArg Prod.snd (e.right_inv (hφtarget y hy))
  have hlevel : φ '' Icc a b ⊆ {w | f w = t} := by
    rintro w ⟨y, hy, rfl⟩
    change f (e.symm (t, y)) = t
    rw [← he, e.right_inv (hφtarget y hy)]
  let γ := intervalChartPath φ hab.le hφLip
  let V := e.source ∩ ψ ⁻¹' Ioo a b
  have hV : IsOpen V := e.open_source.inter (isOpen_Ioo.preimage (continuous_snd.comp heSmooth.continuous))
  have hzV : z ∈ V := by
    refine ⟨hze, ?_⟩
    change a < y0 ∧ y0 < b
    dsimp [a, b]
    constructor <;> linarith
  have hrange : range γ.val = φ '' Icc a b := intervalChartPath_range φ hab hφLip
  refine ⟨γ, V, hV, hzV, ?_, hrange ▸ hlevel, ?_, ?_⟩
  · intro w hw
    rw [hrange]
    refine ⟨ψ w, ⟨hw.1.2.1.le, hw.1.2.2.le⟩, ?_⟩
    change e.symm (t, (e w).2) = w
    have hwcoord : (t, (e w).2) = e w := Prod.ext ((he w).trans hw.2).symm rfl
    rw [hwcoord, e.left_inv hw.1.1]
  · exact (intervalChartPath_antilipschitz φ ψ hab hφLip hK hφU' hinv).injective
  · exact intervalChartPath_cost_lt_top φ ψ hab hφLip (by positivity) hK hφU' hinv hlevel g hfinite
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SmallCollarArcs ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
theorem exists_small_collar_arcs (γ : RectifiablePath X) (g : X → ℝ≥0∞)
    (hg : Measurable g) (hfinite : (∫⁻ t, g (γ.val t) ∂pathLengthMeasure γ) < ∞)
    (r : PathTime) (hsingle : ∀ s, γ.val s = γ.val r → s = r)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ γ.val r ∈ V ∧
      ∀ x ∈ V ∩ range γ.val, ∀ y ∈ V ∩ range γ.val,
        ∃ ρ : RectifiablePath X, ρ.val ⊥ = x ∧ ρ.val ⊤ = y ∧
          range ρ.val ⊆ range γ.val ∧ (∫⁻ z, g z ∂pathOccupation ρ) < ε := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_rectifiable_subarcs γ g hg hfinite r hε
  let K : Set PathTime := {s | δ ≤ dist s r}
  have hK : IsCompact K := (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  let V := (γ.val '' K)ᶜ
  have hr : γ.val r ∈ V := by
    rintro ⟨s, hs, he⟩
    have hsr := hsingle s he
    subst s
    change δ ≤ dist r r at hs
    exact hδ.not_ge (by simpa only [dist_self] using hs)
  refine ⟨V, (hK.image γ.val.continuous).isClosed.isOpen_compl, hr, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha⟩ := hx.2
  obtain ⟨b, hb⟩ := hy.2
  have had : dist a r < δ := by
    by_contra h
    exact hx.1 ⟨a, le_of_not_gt h, ha⟩
  have hbd : dist b r < δ := by
    by_contra h
    exact hy.1 ⟨b, le_of_not_gt h, hb⟩
  obtain ⟨ρ, hρa, hρb, hρrange, hρcost⟩ := hsmall a b had hbd
  exact ⟨ρ, hρa.trans ha, hρb.trans hb, hρrange, hρcost⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SmallRegularLevelArcs ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_small_regular_level_arcs {f : ℂ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) {t : ℝ} {z : ℂ}
    (hz : f z = t) (hregular : fderiv ℝ f z ≠ 0)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g)
    (hfinite : (∫⁻w in {w | f w = t}, g w ∂(μH[1] : Measure ℂ)) < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      ∀ x ∈ V ∩ {w | f w = t}, ∀ y ∈ V ∩ {w | f w = t},
        ∃ ρ : RectifiablePath ℂ, ρ.val ⊥ = x ∧ ρ.val ⊤ = y ∧
          range ρ.val ⊆ {w | f w = t} ∧ (∫⁻w, g w ∂pathOccupation ρ) < ε := by
  obtain ⟨γ, U, hU, hzU, hcover, hrange, hinj, hcost⟩ :=
    exists_finite_cost_regular_level_arc hf hz hregular g hfinite
  obtain ⟨r, hr⟩ := hcover ⟨hzU, hz⟩
  have htime : (∫⁻s, g (γ.val s) ∂pathLengthMeasure γ) < ∞ := by
    rwa [← lintegral_pathOccupation γ hg]
  obtain ⟨W, hW, hrW, hsmall⟩ :=
    exists_small_collar_arcs γ g hg htime r (fun s h => hinj h) hε
  refine ⟨U ∩ W, hU.inter hW, ⟨hzU, hr ▸ hrW⟩, ?_⟩
  intro x hx y hy
  obtain ⟨ρ, hρ0, hρ1, hρrange, hρcost⟩ :=
    hsmall x ⟨hx.1.2, hcover ⟨hx.1.1, hx.2⟩⟩ y ⟨hy.1.2, hcover ⟨hy.1.1, hy.2⟩⟩
  exact ⟨ρ, hρ0, hρ1, hρrange.trans hrange, hρcost⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedCollarNeighborhoods ===
section
open Set Function MeasureTheory
open scoped Topology Manifold ENNReal
noncomputable section
namespace CircleDomainRigidity
public structure WeightedCollar (G : Set Sphere) (π : Sphere → Sphere) (B : Set Sphere)
    (p : Sphere) (g : ℂ → ℝ≥0∞) where
  disk : ℂ ≃ₜ ℂ
  curve : Circle → ℂ
  function : ℂ → ℝ
  level : ℝ
  fiber_inside : {z : ℂ | π (z : Sphere) = p} ⊆ jordanInterior disk
  curve_smooth : ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) (↑(⊤ : ℕ∞)) curve
  curve_embedding : Topology.IsEmbedding curve
  frontier_eq : frontier (jordanInterior disk) = range curve
  frontier_level : frontier (jordanInterior disk) ⊆ {z | function z = level}
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) function
  regular : IsPlanarRegularValue function level
  level_good : ∀z, function z = level → (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B
  cost_finite : (∫⁻z in {z | function z = level}, g z ∂(μH[1] : Measure ℂ)) < ∞
namespace WeightedCollar
variable {G : Set Sphere} {π : Sphere → Sphere} {B : Set Sphere}
  {p : Sphere} {g : ℂ → ℝ≥0∞} (D : WeightedCollar G π B p g)
public def region : Set Sphere := π '' (((↑) : ℂ → Sphere) '' jordanInterior D.disk)
theorem isOpen_region (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    IsOpen D.region :=
  isOpen_image_jordanInterior_of_component_collapse G π hπ hclosed hsurj hr D.disk
    (fun z hz => (D.level_good z (D.frontier_level hz)).1)
theorem point_mem_region (hsurj : Surjective π) (hp : p ≠ π OnePoint.infty) :
    p ∈ D.region := by
  obtain ⟨x, hx⟩ := hsurj p
  cases x using OnePoint.rec with
  | infty => exact (hp hx.symm).elim
  | coe z => exact ⟨z, ⟨z, D.fiber_inside hx, rfl⟩, hx⟩
theorem closure_region_subset_image (hπ : Continuous π) :
    closure D.region ⊆ π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior D.disk)) := by
  apply closure_minimal (image_mono (image_mono subset_closure))
  exact (((isCompact_closure_jordanInterior D.disk).image OnePoint.continuous_coe).image hπ).isClosed
theorem closure_region_subset {V : Set Sphere} (hπ : Continuous π)
    (hV : closure (jordanInterior D.disk) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' V) :
    closure D.region ⊆ V := by
  intro x hx
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := D.closure_region_subset_image hπ hx
  exact hV hz
theorem frontier_region_subset (hπ : Continuous π) (hregion : IsOpen D.region) :
    frontier D.region ⊆ π '' (((↑) : ℂ → Sphere) '' {z | D.function z = D.level}) := by
  intro x hx
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := D.closure_region_subset_image hπ (frontier_subset_closure hx)
  have hznot : z ∉ jordanInterior D.disk := by
    intro h
    rw [hregion.frontier_eq] at hx
    exact hx.2 ⟨z, ⟨z, h, rfl⟩, rfl⟩
  have hzfront : z ∈ frontier (jordanInterior D.disk) := by
    rw [(jordanInterior_isOpen D.disk).frontier_eq]
    exact ⟨hz, hznot⟩
  exact ⟨z, ⟨z, D.frontier_level hzfront, rfl⟩, rfl⟩
end WeightedCollar
theorem exists_weighted_collar_in_neighborhood
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀x ∈ Gᶜ, π x ∈ B) {p : Sphere} (hpB : p ∈ B) (hp : p ≠ π OnePoint.infty)
    {O : Set Sphere} (hO : IsOpen O) (hpO : p ∈ O)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (hg2 : (∫⁻z, g z ^ 2) < ∞) :
    ∃ D : WeightedCollar G π B p g,
      closure D.region ⊆ O ∧ {z | D.function z = D.level} ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' O := by
  obtain ⟨V, hV, hpV, hVO, hVc⟩ := exists_sphere_neighborhood_connected_compl
    (hO.inter isClosed_singleton.isOpen_compl) ⟨hpO, hp⟩
  have hcomponent : connectedComponentIn B p = {p} :=
    (hTD _ (connectedComponentIn_subset B p) isPreconnected_connectedComponentIn).eq_singleton_of_mem
      (mem_connectedComponentIn hpB)
  obtain ⟨H, γ, f, t, hfiber, hinside, hsmooth, hemb, hfront, hfrontlevel,
    hf, hreg, hlevelV, hgood, hcost⟩ :=
    exists_weighted_small_physical_disk hcoarea hsard hsch G π hπ hclosed hsurj hr
      hB hpB hcomponent hV hpV hVc (fun h => (hVO h).2 rfl) hbad g hg hg2
  let D : WeightedCollar G π B p g :=
    ⟨H, γ, f, t, hfiber, hsmooth, hemb, hfront, hfrontlevel, hf, hreg, hgood, hcost⟩
  refine ⟨D, ?_, ?_⟩
  · exact (D.closure_region_subset hπ hinside).trans (fun _ h => (hVO (subset_closure h)).1)
  · exact hlevelV.trans (fun _ h => (hVO (subset_closure h)).1)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableLocalFamily ===
section
open Set Function TopologicalSpace
noncomputable section
namespace CircleDomainRigidity
theorem exists_countable_local_family {X C : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (S : Set X) (U : C → Set X)
    (hU : ∀ c, IsOpen (U c))
    (hlocal : ∀ x ∈ S, ∀ V : Set X, IsOpen V → x ∈ V →
      ∃ c, x ∈ U c ∧ U c ⊆ V) :
    ∃ D : Set C, D.Countable ∧ ∀ x ∈ S, ∀ V : Set X,
      IsOpen V → x ∈ V → ∃ c ∈ D, x ∈ U c ∧ U c ⊆ V := by
  classical
  obtain ⟨B, hB⟩ := exists_seq_basis X
  have hcover (n : ℕ) : ∃ D : Set C, D.Countable ∧
      (∀ c ∈ D, U c ⊆ B n) ∧ S ∩ B n ⊆ ⋃ c ∈ D, U c := by
    let T := {c : C | U c ⊆ B n}
    have hc : S ∩ B n ⊆ ⋃ c : T, U c.val := by
      rintro x ⟨hxS, hxB⟩
      obtain ⟨c, hxc, hc⟩ := hlocal x hxS (B n)
        (hB.isOpen (mem_range_self n)) hxB
      exact mem_iUnion.mpr ⟨⟨c, hc⟩, hxc⟩
    obtain ⟨D, hD, hcov⟩ := (HereditarilyLindelofSpace.isLindelof (S ∩ B n)).elim_countable_subcover
      (fun c : T => U c.val) (fun c => hU c.val) hc
    refine ⟨Subtype.val '' D, hD.image _, ?_, ?_⟩
    · rintro c ⟨d, hd, rfl⟩
      exact d.property
    · intro x hx
      obtain ⟨c, hcD, hxc⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion₂.mpr ⟨c.val, mem_image_of_mem _ hcD, hxc⟩
  choose D hD hDB hcov using hcover
  refine ⟨⋃ n, D n, countable_iUnion hD, ?_⟩
  intro x hxS V hV hxV
  obtain ⟨W, hWB, hxW, hWV⟩ := hB.exists_subset_of_mem_open hxV hV
  obtain ⟨n, rfl⟩ := hWB
  obtain ⟨c, hcD, hxc⟩ := mem_iUnion₂.mp (hcov n ⟨hxS, hxW⟩)
  exact ⟨c, mem_iUnion.mpr ⟨n, hcD⟩, hxc, (hDB n c hcD).trans hWV⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanDiskImages ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
private theorem planar_interior_image
    {f : ℂ → ℂ} {G K : Set ℂ} (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hG : IsOpen G)
    (hi : InjOn f G) (hKG : K ⊆ G) : interior (f '' K) = f '' interior K := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    have hO : IsOpen (G ∩ f ⁻¹' interior (f '' K)) :=
      hc.isOpen_inter_preimage hG isOpen_interior
    have hsub : G ∩ f ⁻¹' interior (f '' K) ⊆ K := by
      rintro z ⟨hzG, hz⟩
      obtain ⟨w, hw, he⟩ := interior_subset hz
      exact (hi (hKG hw) hzG he) ▸ hw
    exact ⟨x, interior_maximal hsub hO ⟨hKG hx, hy⟩, rfl⟩
  · exact interior_maximal (image_mono interior_subset)
      (ho _ isOpen_interior (interior_subset.trans hKG))
private theorem planar_frontier_image
    {f : ℂ → ℂ} {G K : Set ℂ} (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hG : IsOpen G)
    (hi : InjOn f G) (hK : IsCompact K) (hKG : K ⊆ G) :
    frontier (f '' K) = f '' frontier K := by
  have hfc : IsClosed (f '' K) := (hK.image_of_continuousOn (hc.mono hKG)).isClosed
  rw [frontier, hfc.closure_eq, planar_interior_image hc ho hG hi hKG,
    frontier, hK.isClosed.closure_eq]
  exact ((hi.mono hKG).image_sdiff_subset interior_subset).symm
private theorem open_eq_jordan_of_frontier
    (H : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hf : frontier U = frontier (jordanInterior H)) :
    U = jordanInterior H := by
  have hsub : U ⊆ jordanInterior H := by
    have ht := open_subset_finite_jordanInteriors_of_frontier_subset (fun _ : Unit => H)
      (by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim) hU hb
      (by simpa only [iUnion_const, hf] using frontier_subset_closure)
      (fun _ => hf.symm.subset)
    simpa only [iUnion_const] using ht
  apply Subset.antisymm hsub
  apply (isConnected_jordanInterior H).isPreconnected.subset_of_closure_inter_subset hU
  · obtain ⟨z, hz⟩ := hne
    exact ⟨z, hsub hz, hz⟩
  · rintro z ⟨hzcl, hzH⟩
    by_contra hzU
    have hzF : z ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hzcl, hzU⟩
    rw [hf, (jordanInterior_isOpen H).frontier_eq] at hzF
    exact hzF.2 hzH
theorem open_eq_jordanInterior_of_frontier
    (H : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hf : frontier U = frontier (jordanInterior H)) :
    U = jordanInterior H := open_eq_jordan_of_frontier H hU hb hne hf
theorem exists_jordan_image_disk (hsch : PlanarSchoenflies)
    {f : ℂ → ℂ} {G : Set ℂ} (hG : IsOpen G) (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (H : ℂ ≃ₜ ℂ) (hHG : closure (jordanInterior H) ⊆ G) :
    ∃ K : ℂ ≃ₜ ℂ,
      f '' jordanInterior H = jordanInterior K ∧
      f '' closure (jordanInterior H) = closure (jordanInterior K) ∧
      frontier (jordanInterior K) = f '' frontier (jordanInterior H) := by
  let γ : Circle → ℂ := fun t => H t
  have hγ : Continuous γ := H.continuous.comp continuous_subtype_val
  have hγH (t : Circle) : γ t ∈ frontier (jordanInterior H) := by
    rw [frontier_jordanInterior]
    exact ⟨t, t.property, rfl⟩
  have hγG (t : Circle) : γ t ∈ G := hHG (frontier_subset_closure (hγH t))
  have hδ : Continuous (f ∘ γ) := hc.comp_continuous hγ hγG
  have hδinj : Injective (f ∘ γ) := by
    intro s t he
    apply Subtype.ext
    apply H.injective
    exact hi (hγG s) (hγG t) he
  obtain ⟨K, hK⟩ := hsch (f ∘ γ) hδ hδinj
  have hrange : range γ = frontier (jordanInterior H) := by
    rw [frontier_jordanInterior]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have hfront : frontier (jordanInterior K) = f '' frontier (jordanInterior H) := by
    rw [frontier_jordanInterior_eq_circle_range K (f ∘ γ) hK, range_comp, hrange]
  let P := closure (jordanInterior H)
  have hPc : IsCompact P := isCompact_closure_jordanInterior H
  have hPi : interior P = jordanInterior H := interior_closure_jordanInterior H
  have hPfront : frontier P = frontier (jordanInterior H) := by
    simp only [frontier, P, closure_closure, interior_closure_jordanInterior,
      (jordanInterior_isOpen H).interior_eq]
  have hiimage : interior (f '' P) = f '' jordanInterior H := by
    rw [planar_interior_image hc ho hG hi hHG, hPi]
  have hreg : closure (f '' jordanInterior H) = f '' P := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure)
        (hPc.image_of_continuousOn (hc.mono hHG)).isClosed
    · exact (hc.mono hHG).image_closure
  have himagefront : frontier (f '' jordanInterior H) = frontier (jordanInterior K) := by
    rw [frontier, hreg, (ho _ (jordanInterior_isOpen H) (subset_closure.trans hHG)).interior_eq]
    rw [← hiimage]
    have he := planar_frontier_image hc ho hG hi hPc hHG
    rw [hPfront, ← hfront] at he
    simpa only [frontier, (hPc.image_of_continuousOn (hc.mono hHG)).isClosed.closure_eq] using he
  have himage : f '' jordanInterior H = jordanInterior K :=
    open_eq_jordan_of_frontier K (ho _ (jordanInterior_isOpen H) (subset_closure.trans hHG))
      ((hPc.image_of_continuousOn (hc.mono hHG)).isBounded.subset (image_mono subset_closure))
      ((isConnected_jordanInterior H).nonempty.image f) himagefront
  exact ⟨K, himage, by rw [← hreg, himage], hfront⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SaturatedFrontier ===
section
open Set Function
namespace CircleDomainRigidity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
theorem frontier_image_of_saturated_open (π : X → Y) (hπ : Continuous π)
    (U : Set X) (hU : IsOpen U) (ho : IsOpen (π '' U))
    (hc : IsClosed (π '' closure U)) (hsat : π ⁻¹' (π '' U) = U) :
    frontier (π '' U) = π '' frontier U := by
  have hcl : closure (π '' U) = π '' closure U := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hc
    · exact image_closure_subset_closure_image hπ
  rw [ho.frontier_eq, hcl, hU.frontier_eq]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, fun h => hy ⟨x, h, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxn⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    intro h
    exact hxn (hsat ▸ h)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuotientCollarJordan ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem continuousOn_finiteCoord_of_avoids_infty {S : Set Sphere}
    (hS : OnePoint.infty ∉ S) : ContinuousOn finiteCoord S := by
  apply OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.mpr
  apply continuousOn_id.congr
  intro x hx
  change (finiteCoord x : Sphere) = x
  exact CannonMobius.coe_coordinate (fun h => hS (h ▸ hx))
theorem exists_jordan_quotient_collar (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G)
    (hinf : OnePoint.infty ∉ closure (π '' (((↑) : ℂ → Sphere) '' jordanInterior H))) :
    ∃ K : ℂ ≃ₜ ℂ,
      π '' (((↑) : ℂ → Sphere) '' jordanInterior H) =
        ((↑) : ℂ → Sphere) '' jordanInterior K := by
  let W := ((↑) : ℂ → Sphere) '' jordanInterior H
  let V := π '' W
  have hW : IsOpen W := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)
  have hV : IsOpen V := isOpen_image_jordanInterior_of_component_collapse
    G π hπ hclosed hsurj hr H hboundary
  have hWc : IsCompact (closure W) := by
    rw [closure_sphere_image_jordanInterior]
    exact (isCompact_closure_jordanInterior H).image OnePoint.continuous_coe
  have hsat : π ⁻¹' V = W := preimage_image_jordanInterior_of_component_collapse
    G π hsurj hr H hboundary
  have hfront : frontier V = π '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) := by
    rw [frontier_image_of_saturated_open π hπ W hW hV (hWc.image hπ).isClosed hsat,
      frontier_sphere_image_jordanInterior]
  let c : Circle → Sphere := fun t => π ((H (t : ℂ) : ℂ) : Sphere)
  have hc : Continuous c := hπ.comp (OnePoint.continuous_coe.comp
    (H.continuous.comp continuous_subtype_val))
  have hrange : range c = frontier V := by
    rw [hfront, frontier_jordanInterior]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, ⟨t, t.property, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hcf (t : Circle) : c t ≠ OnePoint.infty := by
    intro he
    apply hinf
    rw [← he]
    exact frontier_subset_closure (hrange ▸ mem_range_self t)
  have hci : Injective c := by
    intro s t he
    have hsG : ((H (s : ℂ) : ℂ) : Sphere) ∈ G :=
      hboundary _ (by rw [frontier_jordanInterior]; exact ⟨s, s.property, rfl⟩)
    rcases (hr _ _).mp he with h | h
    · exact Subtype.ext (H.injective (OnePoint.coe_injective h))
    · exact (h.1 hsG).elim
  let δ : Circle → ℂ := finiteCoord ∘ c
  have hδ : Continuous δ :=
    (continuousOn_finiteCoord_of_avoids_infty hinf).comp_continuous hc
      (fun t => frontier_subset_closure (hrange ▸ mem_range_self t))
  have hδi : Injective δ := by
    intro s t h
    apply hci
    have h' := congrArg ((↑) : ℂ → Sphere) h
    change (finiteCoord (c s) : Sphere) = (finiteCoord (c t) : Sphere) at h'
    exact (CannonMobius.coe_coordinate (hcf s)).symm.trans
      (h'.trans (CannonMobius.coe_coordinate (hcf t)))
  obtain ⟨K, hK⟩ := hsch δ hδ hδi
  let A : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' V
  have hAf : frontier A = range δ := by
    rw [← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
      OnePoint.continuous_coe V, ← hrange]
    ext z
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      change finiteCoord (c t) = z
      rw [ht, finiteCoord_coe]
    · rintro ⟨t, rfl⟩
      exact ⟨t, (CannonMobius.coe_coordinate (hcf t)).symm⟩
  have hAn : A.Nonempty := by
    obtain ⟨z, hz⟩ := (isConnected_jordanInterior H).nonempty
    have hx : π (z : Sphere) ∈ V := ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hxne : π (z : Sphere) ≠ OnePoint.infty := fun h => hinf (h ▸ subset_closure hx)
    exact ⟨finiteCoord (π (z : Sphere)), (CannonMobius.coe_coordinate hxne).symm ▸ hx⟩
  have hAK : A = jordanInterior K := open_eq_jordanInterior_of_frontier K
    (hV.preimage OnePoint.continuous_coe)
    ((isCompact_finite_preimage isClosed_closure hinf).isBounded.subset
      (preimage_mono subset_closure)) hAn
    (hAf.trans (frontier_jordanInterior_eq_circle_range K δ hK).symm)
  refine ⟨K, ?_⟩
  change V = ((↑) : ℂ → Sphere) '' jordanInterior K
  rw [← hAK]
  apply Subset.antisymm
  · intro x hx
    have hxne : x ≠ OnePoint.infty := fun h => hinf (h ▸ subset_closure hx)
    exact ⟨finiteCoord x, (CannonMobius.coe_coordinate hxne).symm ▸ hx,
      CannonMobius.coe_coordinate hxne⟩
  · exact image_preimage_subset _ _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CountableJordanCollars ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public def quotientJordanDisk (K : ℂ ≃ₜ ℂ) : Set Sphere :=
  ((↑) : ℂ → Sphere) '' jordanInterior K
theorem exists_countable_jordan_collars
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G U B E : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hB : IsClosed B) (hTD : IsTotallyDisconnected B) (hBU : Bᶜ ⊆ U)
    (hdisj : Disjoint U B) (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (hE : IsClosed E) (hEU : E ⊆ U) (hinf : π OnePoint.infty ∉ B) :
    ∃ C : Set (ℂ ≃ₜ ℂ), C.Countable ∧
      (∀ K ∈ C, frontier (quotientJordanDisk K) ⊆ U ∧
        π OnePoint.infty ∉ closure (quotientJordanDisk K) ∧
        Disjoint E (quotientJordanDisk K)) ∧
      ∀ p ∈ B \ {OnePoint.infty}, ∀ O : Set Sphere, IsOpen O → p ∈ O →
        ∃ K ∈ C, p ∈ quotientJordanDisk K ∧ quotientJordanDisk K ⊆ O := by
  classical
  let Valid (K : ℂ ≃ₜ ℂ) : Prop := frontier (quotientJordanDisk K) ⊆ U ∧
    π OnePoint.infty ∉ closure (quotientJordanDisk K) ∧ Disjoint E (quotientJordanDisk K)
  have hlocal (p : Sphere) (hp : p ∈ B \ {OnePoint.infty})
      (O : Set Sphere) (hO : IsOpen O) (hpO : p ∈ O) :
      ∃ K : {K : ℂ ≃ₜ ℂ // Valid K},
        p ∈ quotientJordanDisk K.val ∧ quotientJordanDisk K.val ⊆ O := by
    have hpE : p ∉ E := fun he => disjoint_left.mp hdisj (hEU he) hp.1
    have hpi : p ≠ π OnePoint.infty := fun he => hinf (he ▸ hp.1)
    let V := O ∩ Eᶜ ∩ {π OnePoint.infty}ᶜ ∩ {OnePoint.infty}ᶜ
    have hV : IsOpen V := ((hO.inter hE.isOpen_compl).inter
      isClosed_singleton.isOpen_compl).inter isClosed_singleton.isOpen_compl
    have hpV : p ∈ V := ⟨⟨⟨hpO, hpE⟩, hpi⟩, hp.2⟩
    obtain ⟨D, hDV, _⟩ := exists_weighted_collar_in_neighborhood hcoarea hsard hsch
      G π hπ hclosed hsurj hr hB hTD hbad hp.1 hpi hV hpV
      (fun _ => 0) measurable_const (by simp)
    have hDo : IsOpen D.region := D.isOpen_region hπ hclosed hsurj hr
    obtain ⟨K, hK⟩ := exists_jordan_quotient_collar hsch G π hπ hclosed hsurj hr
      D.disk (fun z hz => (D.level_good z (D.frontier_level hz)).1)
      (fun hi => (hDV hi).2 rfl)
    have heq : D.region = quotientJordanDisk K := hK
    have hvalid : Valid K := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← heq]
        intro x hx
        obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := D.frontier_region_subset hπ hDo hx
        exact hBU (D.level_good z hz).2
      · rw [← heq]
        exact fun hi => (hDV hi).1.2 rfl
      · apply disjoint_left.mpr
        intro x hxE hxK
        have hxD : x ∈ D.region := heq ▸ hxK
        exact (hDV (subset_closure hxD)).1.1.2 hxE
    refine ⟨⟨K, hvalid⟩, heq ▸ D.point_mem_region hsurj hpi, ?_⟩
    intro x hx
    exact (hDV (subset_closure (heq ▸ hx))).1.1.1
  obtain ⟨C, hC, hc⟩ := exists_countable_local_family (B \ {OnePoint.infty})
    (fun K : {K : ℂ ≃ₜ ℂ // Valid K} => quotientJordanDisk K.val)
    (fun K => OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen K.val)) hlocal
  refine ⟨Subtype.val '' C, hC.image _, ?_, ?_⟩
  · rintro K ⟨k, hk, rfl⟩
    exact k.property
  · intro p hp O hO hpO
    obtain ⟨K, hKC, hpK, hKO⟩ := hc p hp O hO hpO
    exact ⟨K.val, mem_image_of_mem _ hKC, hpK, hKO⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AtomlessQuantiles ===
section
open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
theorem atomless_cdf_leftLim (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : ℝ) : leftLim (cdf μ) x = cdf μ x := by
  have hz := (cdf μ).measure_singleton x
  rw [measure_cdf μ, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at hz
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (sub_nonpos.mp hz)
theorem continuous_atomless_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [atomless_cdf_leftLim μ x, (cdf μ).rightLim_eq x]
theorem exists_atomless_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ x : ℝ, cdf μ x = q := by
  have hi := isPreconnected_univ.intermediate_value_Ioo
    (f := cdf μ) (l₁ := atBot) (l₂ := atTop) (by simp) (by simp)
    (continuous_atomless_cdf μ).continuousOn (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ)
  obtain ⟨x, _, hx⟩ := hi ⟨hq0, hq1⟩
  exact ⟨x, hx⟩
theorem atomless_measure_Ioo_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (a b : ℝ) :
    μ (Ioo a b) = ENNReal.ofReal (cdf μ b - cdf μ a) := by
  simpa only [measure_cdf, atomless_cdf_leftLim] using (cdf μ).measure_Ioo (a := a) (b := b)
theorem exists_eight_ordered_quantiles (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ∃ q : Fin 8 → ℝ, StrictMono q ∧ ∀ i, cdf μ (q i) = ((i.val : ℝ) + 1) / 9 := by
  choose q hq using fun i : Fin 8 => exists_atomless_quantile μ
    (q := ((i.val : ℝ) + 1) / 9) (by positivity) (by
      have hi : (i.val : ℝ) < 8 := by exact_mod_cast i.isLt
      apply (div_lt_one (by norm_num : (0 : ℝ) < 9)).mpr
      linarith)
  refine ⟨q, ?_, hq⟩
  intro i j hij
  by_contra hn
  have hle := (cdf μ).mono (le_of_not_gt hn)
  rw [hq i, hq j] at hle
  have hval : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RationalQuantileIntervals ===
section
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_rational_interval_inside (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b : ℝ) {r : ℝ≥0∞} (hr : r < μ (Ioo a b)) :
    ∃ l u : ℚ, a < (l : ℝ) ∧ l < u ∧ (u : ℝ) < b ∧ r < μ (Ioo (l : ℝ) (u : ℝ)) := by
  obtain ⟨K, hKsub, hK, hrK⟩ := measurableSet_Ioo.exists_lt_isCompact (μ := μ) hr
  have hKne : K.Nonempty := nonempty_of_measure_ne_zero
    (ne_of_gt (lt_of_le_of_lt bot_le hrK))
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne continuous_id.continuousOn
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hKne continuous_id.continuousOn
  obtain ⟨l, hal, hlx⟩ := exists_rat_btwn (hKsub hx).1
  obtain ⟨u, hyu, hub⟩ := exists_rat_btwn (hKsub hy).2
  have hlu : l < u := by exact_mod_cast (hlx.trans_le (hmax hx)).trans hyu
  refine ⟨l, u, hal, hlu, hub, hrK.trans_le (measure_mono ?_)⟩
  intro z hz
  exact ⟨hlx.trans_le (hmin hz), (hmax hz).trans_lt hyu⟩
theorem exists_four_ordered_rational_intervals (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ∃ l u : Fin 4 → ℚ,
      (∀ i, l i < u i ∧ (1 / 10 : ℝ≥0∞) < μ (Ioo (l i : ℝ) (u i : ℝ))) ∧
      ∀ i j, i < j → u i < l j := by
  obtain ⟨q, hmono, hq⟩ := exists_eight_ordered_quantiles μ
  let L (i : Fin 4) : Fin 8 := ⟨2 * i.val, by omega⟩
  let U (i : Fin 4) : Fin 8 := ⟨2 * i.val + 1, by omega⟩
  have hm (i : Fin 4) : (1 / 10 : ℝ≥0∞) < μ (Ioo (q (L i)) (q (U i))) := by
    rw [atomless_measure_Ioo_cdf, hq, hq]
    have he : (((U i).val : ℝ) + 1) / 9 - (((L i).val : ℝ) + 1) / 9 = 1 / 9 := by
      simp only [L, U, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [he]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  choose l u hl hlu hu hmass using fun i => exists_rational_interval_inside μ
    (q (L i)) (q (U i)) (hm i)
  refine ⟨l, u, fun i => ⟨hlu i, hmass i⟩, ?_⟩
  intro i j hij
  have hqij : q (U i) < q (L j) := hmono (by change 2 * i.val + 1 < 2 * j.val; omega)
  exact_mod_cast (hu i).trans (hqij.trans (hl j))
theorem exists_four_ordered_rational_intervals_between (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (a b : ℝ)
    (ha : cdf μ a = 0) (hb : cdf μ b = 1) :
    ∃ l u : Fin 4 → ℚ,
      (∀ i, a < (l i : ℝ) ∧ l i < u i ∧ (u i : ℝ) < b ∧
        (1 / 10 : ℝ≥0∞) < μ (Ioo (l i : ℝ) (u i : ℝ))) ∧
      ∀ i j, i < j → u i < l j := by
  obtain ⟨q, hmono, hq⟩ := exists_eight_ordered_quantiles μ
  have hqa (i : Fin 8) : a < q i := by
    by_contra hn
    have h := (cdf μ).mono (le_of_not_gt hn)
    rw [ha, hq] at h
    have : (0 : ℝ) < ((i.val : ℝ) + 1) / 9 := by positivity
    linarith
  have hqb (i : Fin 8) : q i < b := by
    by_contra hn
    have h := (cdf μ).mono (le_of_not_gt hn)
    rw [hb, hq] at h
    have hi : (i.val : ℝ) < 8 := by exact_mod_cast i.isLt
    linarith
  let L (i : Fin 4) : Fin 8 := ⟨2 * i.val, by omega⟩
  let U (i : Fin 4) : Fin 8 := ⟨2 * i.val + 1, by omega⟩
  have hm (i : Fin 4) : (1 / 10 : ℝ≥0∞) < μ (Ioo (q (L i)) (q (U i))) := by
    rw [atomless_measure_Ioo_cdf, hq, hq]
    have he : (((U i).val : ℝ) + 1) / 9 - (((L i).val : ℝ) + 1) / 9 = 1 / 9 := by
      simp only [L, U, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [he, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  choose l u hl hlu hu hmass using fun i => exists_rational_interval_inside μ
    (q (L i)) (q (U i)) (hm i)
  refine ⟨l, u, fun i => ⟨(hqa _).trans (hl i), hlu i, (hu i).trans (hqb _), hmass i⟩, ?_⟩
  intro i j hij
  have hqij : q (U i) < q (L j) := hmono (by change 2 * i.val + 1 < 2 * j.val; omega)
  exact_mod_cast (hu i).trans (hqij.trans (hl j))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleQuantileArcs ===
section
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
public def unitCircleCut (θ : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 θ
theorem unitCircleCut_mem (θ : UnitAddCircle) : unitCircleCut θ ∈ Ico (0 : ℝ) 1 := by
  simpa only [unitCircleCut, zero_add] using (AddCircle.equivIco 1 0 θ).property
theorem unitCircleCut_injective : Injective unitCircleCut := by
  intro x y h
  exact (AddCircle.equivIco 1 0).injective (Subtype.ext h)
theorem continuousAt_unitCircleCut {θ : UnitAddCircle} (hθ : θ ≠ 0) :
    ContinuousAt unitCircleCut θ :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 hθ)
theorem measurable_unitCircleCut : Measurable unitCircleCut := by
  apply measurable_of_continuousOn_compl_singleton (0 : UnitAddCircle)
  intro θ hθ
  exact (continuousAt_unitCircleCut hθ).continuousWithinAt
public def rationalCircleArc (l u : ℚ) : Set UnitAddCircle :=
  unitCircleCut ⁻¹' Ioo (l : ℝ) (u : ℝ)
theorem measurableSet_rationalCircleArc (l u : ℚ) : MeasurableSet (rationalCircleArc l u) :=
  measurable_unitCircleCut measurableSet_Ioo
theorem isOpen_rationalCircleArc {l u : ℚ} (hl : 0 < l) :
    IsOpen (rationalCircleArc l u) := by
  apply isOpen_iff_mem_nhds.mpr
  intro θ hθ
  have hne : θ ≠ 0 := by
    intro he
    subst θ
    have hz : unitCircleCut 0 = 0 := by
      exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (by norm_num))
    have h := hθ.1
    rw [hz] at h
    have : (0 : ℝ) < l := by exact_mod_cast hl
    linarith
  exact (continuousAt_unitCircleCut hne).preimage_mem_nhds (isOpen_Ioo.mem_nhds hθ)
theorem nullSingletonClass_unitCircleCut_map (μ : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (μ : Measure UnitAddCircle)] :
    NullSingletonClass (μ.map measurable_unitCircleCut.aemeasurable : Measure ℝ) := by
  constructor
  intro x
  rw [ProbabilityMeasure.map_apply' μ measurable_unitCircleCut.aemeasurable (measurableSet_singleton x)]
  apply Set.Subsingleton.measure_zero
  intro a ha b hb
  apply unitCircleCut_injective
  exact ha.trans hb.symm
theorem unitCircleCut_cdf_endpoints (μ : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (μ : Measure UnitAddCircle)] :
    cdf (μ.map measurable_unitCircleCut.aemeasurable : Measure ℝ) 0 = 0 ∧
      cdf (μ.map measurable_unitCircleCut.aemeasurable : Measure ℝ) 1 = 1 := by
  have := nullSingletonClass_unitCircleCut_map μ
  have hzero : (μ.map measurable_unitCircleCut.aemeasurable : Measure ℝ) (Iic 0) = 0 := by
    rw [ProbabilityMeasure.map_apply' μ measurable_unitCircleCut.aemeasurable measurableSet_Iic]
    apply measure_mono_null (t := unitCircleCut ⁻¹' {0})
    · intro θ hθ
      exact le_antisymm hθ (unitCircleCut_mem θ).1
    · apply Set.Subsingleton.measure_zero
      intro a ha b hb
      exact unitCircleCut_injective (ha.trans hb.symm)
  have hone : (μ.map measurable_unitCircleCut.aemeasurable : Measure ℝ) (Iic 1) = 1 := by
    rw [ProbabilityMeasure.map_apply' μ measurable_unitCircleCut.aemeasurable measurableSet_Iic]
    have he : unitCircleCut ⁻¹' Iic (1 : ℝ) = univ := by
      ext θ
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (unitCircleCut_mem θ).2.le
    rw [he, measure_univ]
  constructor
  · rw [cdf_eq_real, measureReal_def, hzero, ENNReal.toReal_zero]
  · rw [cdf_eq_real, measureReal_def, hone, ENNReal.toReal_one]
theorem exists_four_ordered_rational_circle_arcs (μ : ProbabilityMeasure UnitAddCircle)
    [NullSingletonClass (μ : Measure UnitAddCircle)] :
    ∃ l u : Fin 4 → ℚ,
      (∀ i, 0 < l i ∧ l i < u i ∧ u i < 1 ∧
        (1 / 10 : ℝ≥0∞) < (μ : Measure UnitAddCircle) (rationalCircleArc (l i) (u i))) ∧
      ∀ i j, i < j → u i < l j := by
  have := nullSingletonClass_unitCircleCut_map μ
  obtain ⟨hz, ho⟩ := unitCircleCut_cdf_endpoints μ
  obtain ⟨l, u, hlu, hord⟩ := exists_four_ordered_rational_intervals_between
    (μ.map measurable_unitCircleCut.aemeasurable : Measure ℝ) 0 1 hz ho
  refine ⟨l, u, ?_, hord⟩
  intro i
  obtain ⟨hl, hmid, hu, hmass⟩ := hlu i
  refine ⟨by exact_mod_cast hl, hmid, by exact_mod_cast hu, ?_⟩
  rw [ProbabilityMeasure.map_apply' μ measurable_unitCircleCut.aemeasurable measurableSet_Ioo] at hmass
  exact hmass
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskCrossingInput ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
public def standardCirclePoint (θ : UnitAddCircle) : ℂ :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero θ : Circle)
theorem standardCirclePoint_injective : Injective standardCirclePoint :=
  Subtype.val_injective.comp (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
public def UnitDiskAlternatingContinua : Prop :=
  ∀ (A B : Set ℂ), IsCompact A → IsConnected A →
    IsCompact B → IsConnected B →
    A ⊆ closedBall 0 1 → B ⊆ closedBall 0 1 →
    ∀ θ : Fin 4 → UnitAddCircle, StrictMono (unitCircleCut ∘ θ) →
      standardCirclePoint (θ 0) ∈ A → standardCirclePoint (θ 2) ∈ A →
      standardCirclePoint (θ 1) ∈ B → standardCirclePoint (θ 3) ∈ B →
      (A ∩ B).Nonempty
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LastEntryContinua ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def lastEntryTail (γ : C(PathTime, X)) (V : Set X) : Set X :=
  γ '' Ici (lastEntryTime γ V)
theorem isCompact_lastEntryTail (γ : C(PathTime, X)) (V : Set X) :
    IsCompact (lastEntryTail γ V) :=
  isClosed_Ici.isCompact.image γ.continuous
theorem isConnected_lastEntryTail (γ : C(PathTime, X)) (V : Set X) :
    IsConnected (lastEntryTail γ V) :=
  (isConnected_Ici (a := lastEntryTime γ V)).image γ γ.continuous.continuousOn
theorem lastEntry_mem_tail (γ : C(PathTime, X)) (V : Set X) :
    γ (lastEntryTime γ V) ∈ lastEntryTail γ V := ⟨_, mem_Ici.mpr le_rfl, rfl⟩
theorem endpoint_mem_tail (γ : C(PathTime, X)) (V : Set X) :
    γ ⊤ ∈ lastEntryTail γ V := ⟨_, mem_Ici.mpr le_top, rfl⟩
theorem lastEntryTail_subset_closure (γ : C(PathTime, X)) {V : Set X}
    (hV : IsOpen V) (hstart : γ ⊥ ∉ V) (hend : γ ⊤ ∈ V) :
    lastEntryTail γ V ⊆ closure V := by
  rintro x ⟨t, ht, rfl⟩
  exact lastEntry_final_segment γ hV hstart hend ht
theorem lastEntryTail_outside (γ : C(PathTime, X)) (V : Set X) {x : X}
    (hx : x ∈ lastEntryTail γ V) (hxV : x ∉ V) :
    x = γ (lastEntryTime γ V) := by
  obtain ⟨t, ht, rfl⟩ := hx
  have he : t = lastEntryTime γ V := by
    apply le_antisymm _ ht
    by_contra hn
    exact hxV (mem_after_lastEntry γ V (lt_of_not_ge hn))
  rw [he]
theorem isConnected_union_lastEntryTails (γ δ : C(PathTime, X)) (V : Set X)
    (hend : γ ⊤ = δ ⊤) :
    IsConnected (lastEntryTail γ V ∪ lastEntryTail δ V) := by
  apply IsConnected.union
  · exact ⟨γ ⊤, endpoint_mem_tail γ V, hend.symm ▸ endpoint_mem_tail δ V⟩
  · exact isConnected_lastEntryTail γ V
  · exact isConnected_lastEntryTail δ V
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AlternatingTailCrossing ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem alternating_lastEntry_tails_intersect (hcross : UnitDiskAlternatingContinua)
    (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContinuousOn f (closure V)) (hfinj : InjOn f (closure V))
    (hfdisk : MapsTo f (closure V) (closedBall 0 1))
    (γ : Fin 4 → C(PathTime, X))
    (hstart : ∀ i, γ i ⊥ ∉ V) (hend : ∀ i, γ i ⊤ ∈ V)
    (h02 : γ 0 ⊤ = γ 2 ⊤) (h13 : γ 1 ⊤ = γ 3 ⊤)
    (θ : Fin 4 → UnitAddCircle) (hθ : StrictMono (unitCircleCut ∘ θ))
    (hentry : ∀ i, f (γ i (lastEntryTime (γ i) V)) = standardCirclePoint (θ i)) :
    ∃ x ∈ V, (x ∈ lastEntryTail (γ 0) V ∨ x ∈ lastEntryTail (γ 2) V) ∧
      (x ∈ lastEntryTail (γ 1) V ∨ x ∈ lastEntryTail (γ 3) V) := by
  let A := lastEntryTail (γ 0) V ∪ lastEntryTail (γ 2) V
  let B := lastEntryTail (γ 1) V ∪ lastEntryTail (γ 3) V
  have hsub (i : Fin 4) : lastEntryTail (γ i) V ⊆ closure V :=
    lastEntryTail_subset_closure (γ i) hV (hstart i) (hend i)
  have hA : A ⊆ closure V := union_subset (hsub 0) (hsub 2)
  have hB : B ⊆ closure V := union_subset (hsub 1) (hsub 3)
  have hAc : IsCompact A := (isCompact_lastEntryTail (γ 0) V).union
    (isCompact_lastEntryTail (γ 2) V)
  have hBc : IsCompact B := (isCompact_lastEntryTail (γ 1) V).union
    (isCompact_lastEntryTail (γ 3) V)
  have hAn : IsConnected A := isConnected_union_lastEntryTails (γ 0) (γ 2) V h02
  have hBn : IsConnected B := isConnected_union_lastEntryTails (γ 1) (γ 3) V h13
  have hmem (i : Fin 4) : standardCirclePoint (θ i) ∈ f '' lastEntryTail (γ i) V :=
    ⟨_, lastEntry_mem_tail (γ i) V, hentry i⟩
  obtain ⟨z, ⟨x, hx, hfx⟩, y, hy, hfy⟩ := hcross (f '' A) (f '' B)
    (hAc.image_of_continuousOn (hf.mono hA)) (hAn.image f (hf.mono hA))
    (hBc.image_of_continuousOn (hf.mono hB)) (hBn.image f (hf.mono hB))
    (by rintro _ ⟨x, hx, rfl⟩; exact hfdisk (hA hx))
    (by rintro _ ⟨y, hy, rfl⟩; exact hfdisk (hB hy)) θ hθ
    (image_mono subset_union_left (hmem 0)) (image_mono subset_union_right (hmem 2))
    (image_mono subset_union_left (hmem 1)) (image_mono subset_union_right (hmem 3))
  have hxy : x = y := hfinj (hA hx) (hB hy) (hfx.trans hfy.symm)
  subst y
  have hne (i j : Fin 4) (hij : i ≠ j) :
      γ i (lastEntryTime (γ i) V) ≠ γ j (lastEntryTime (γ j) V) := by
    intro he
    have hh := congrArg f he
    rw [hentry i, hentry j] at hh
    exact hij (hθ.injective (congrArg unitCircleCut (standardCirclePoint_injective hh)))
  have hout (i j : Fin 4) (hij : i ≠ j)
      (hxi : x ∈ lastEntryTail (γ i) V) (hxj : x ∈ lastEntryTail (γ j) V) : x ∈ V := by
    by_contra hv
    exact hne i j hij ((lastEntryTail_outside (γ i) V hxi hv).symm.trans
      (lastEntryTail_outside (γ j) V hxj hv))
  refine ⟨x, ?_, hx, hy⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hout 0 1 (by decide) hx hy
  · exact hout 0 3 (by decide) hx hy
  · exact hout 2 1 (by decide) hx hy
  · exact hout 2 3 (by decide) hx hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FourSampleBound ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
public def pairSample (i : Fin 2) (p : X × X) : X := if i = 0 then p.1 else p.2
public def crossSample (i j : Fin 2) (p : (X × X) × (Y × Y)) : X × Y :=
  (pairSample i p.1, pairSample j p.2)
theorem measurePreserving_pairSample (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin 2) :
    MeasurePreserving (pairSample i) (μ.prod μ) μ := by
  fin_cases i
  · have he : pairSample (0 : Fin 2) = (Prod.fst : X × X → X) := by
      funext p
      simp [pairSample]
    change MeasurePreserving (pairSample (0 : Fin 2)) (μ.prod μ) μ
    rw [he]
    exact measurePreserving_fst
  · have he : pairSample (1 : Fin 2) = (Prod.snd : X × X → X) := by
      funext p
      simp [pairSample]
    change MeasurePreserving (pairSample (1 : Fin 2)) (μ.prod μ) μ
    rw [he]
    exact measurePreserving_snd
theorem measurePreserving_crossSample (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i j : Fin 2) :
    MeasurePreserving (crossSample i j) ((μ.prod μ).prod (ν.prod ν)) (μ.prod ν) :=
  (measurePreserving_pairSample μ i).prod (measurePreserving_pairSample ν j)
theorem four_cross_pair_union_bound (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (R : Set (X × Y)) :
    ((μ.prod μ).prod (ν.prod ν)) {p | ∃ i j : Fin 2, crossSample i j p ∈ R} ≤
      4 * (μ.prod ν) R := by
  let M := (μ.prod μ).prod (ν.prod ν)
  have he : {p | ∃ i j : Fin 2, crossSample i j p ∈ R} =
      ⋃ i : Fin 2, ⋃ j : Fin 2, crossSample i j ⁻¹' R := by ext p; simp
  rw [he]
  calc
    M (⋃ i : Fin 2, ⋃ j : Fin 2, crossSample i j ⁻¹' R) ≤
        ∑' i : Fin 2, M (⋃ j : Fin 2, crossSample i j ⁻¹' R) := measure_iUnion_le _
    _ ≤ ∑' i : Fin 2, ∑' j : Fin 2, M (crossSample i j ⁻¹' R) :=
      ENNReal.tsum_le_tsum fun i => measure_iUnion_le _
    _ ≤ ∑' _i : Fin 2, ∑' _j : Fin 2, (μ.prod ν) R :=
      ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j =>
        (measurePreserving_crossSample μ ν i j).measure_preimage_le R
    _ = 4 * (μ.prod ν) R := by simp [tsum_fintype]; ring
theorem four_sample_rectangle_lower_bound (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A₀ A₁ : Set X) (B₀ B₁ : Set Y) (r : ℝ≥0∞)
    (hA₀ : r ≤ μ A₀) (hA₁ : r ≤ μ A₁) (hB₀ : r ≤ ν B₀) (hB₁ : r ≤ ν B₁) :
    r ^ 4 ≤ ((μ.prod μ).prod (ν.prod ν)) ((A₀ ×ˢ A₁) ×ˢ (B₀ ×ˢ B₁)) := by
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  calc
    r ^ 4 = (r * r) * (r * r) := by ring
    _ ≤ (μ A₀ * μ A₁) * (ν B₀ * ν B₁) :=
      mul_le_mul' (mul_le_mul' hA₀ hA₁) (mul_le_mul' hB₀ hB₁)
theorem four_sample_meeting_constraint (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A₀ A₁ : Set X) (B₀ B₁ : Set Y) (R : Set (X × Y)) (r b : ℝ≥0∞)
    (hA₀ : r ≤ μ A₀) (hA₁ : r ≤ μ A₁) (hB₀ : r ≤ ν B₀) (hB₁ : r ≤ ν B₁)
    (hcross : ∀ᵐ p ∂((μ.prod μ).prod (ν.prod ν)),
      p ∈ (A₀ ×ˢ A₁) ×ˢ (B₀ ×ˢ B₁) → ∃ i j : Fin 2, crossSample i j p ∈ R)
    (hR : (μ.prod ν) R ≤ b) : r ^ 4 ≤ 4 * b := by
  exact (four_sample_rectangle_lower_bound μ ν A₀ A₁ B₀ B₁ r hA₀ hA₁ hB₀ hB₁).trans
    ((measure_mono_ae hcross).trans ((four_cross_pair_union_bound μ ν R).trans
      (mul_le_mul' (le_refl 4) hR)))
theorem exists_small_crossing_budget (C : ℝ≥0∞) (hC : C ≠ ∞) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
      4 * (2 * δ + (1 + C) * δ ^ 2) < (1 / 10 : ℝ≥0∞) ^ 4 := by
  have hsum : (1 : ℝ≥0∞) + C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by norm_num, hC⟩
  have hc : Continuous (fun δ : ℝ≥0∞ => 4 * (2 * δ + (1 + C) * δ ^ 2)) :=
    (ENNReal.continuous_const_mul (by norm_num)).comp
      ((ENNReal.continuous_const_mul (by norm_num)).add
        ((ENNReal.continuous_const_mul hsum).comp (ENNReal.continuous_pow 2)))
  have ht : Filter.Tendsto (fun δ : ℝ≥0∞ => 4 * (2 * δ + (1 + C) * δ ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he := ht.eventually_lt_const (ENNReal.pow_pos (ENNReal.div_pos (by norm_num) ENNReal.ofNat_ne_top) 4 :
    (0 : ℝ≥0∞) < (1 / 10 : ℝ≥0∞) ^ 4)
  have hp : ∀ᶠ δ : ℝ≥0∞ in nhdsWithin 0 (Ioi 0), 0 < δ := self_mem_nhdsWithin
  exact (hp.and he).exists
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CollarAlternationProbability ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X A B : Type*} [MetricSpace X] [MeasurableSpace A] [MeasurableSpace B]
theorem collar_alternation_probability (hcross : UnitDiskAlternatingContinua)
    (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContinuousOn f (closure V)) (hfinj : InjOn f (closure V))
    (hfdisk : MapsTo f (closure V) (Metric.closedBall 0 1))
    (χ : X → UnitAddCircle)
    (hχ : ∀ x ∈ frontier V, f x = standardCirclePoint (χ x))
    (P : ProbabilityMeasure A) (Q : ProbabilityMeasure B)
    (a : A → C(PathTime, X)) (b : B → C(PathTime, X))
    (p q : X) (hp : p ∈ V) (hq : q ∈ V)
    (ha : ∀ᵐ z ∂(P : Measure A), a z ⊥ ∉ V ∧ a z ⊤ = p)
    (hb : ∀ᵐ z ∂(Q : Measure B), b z ⊥ ∉ V ∧ b z ⊤ = q)
    (l u : Fin 4 → ℚ) (horder : ∀ i j, i < j → u i < l j)
    (ha0 : (1 / 10 : ℝ≥0∞) ≤ (P : Measure A)
      {z | χ (a z (lastEntryTime (a z) V)) ∈ rationalCircleArc (l 0) (u 0)})
    (ha2 : (1 / 10 : ℝ≥0∞) ≤ (P : Measure A)
      {z | χ (a z (lastEntryTime (a z) V)) ∈ rationalCircleArc (l 2) (u 2)})
    (hb1 : (1 / 10 : ℝ≥0∞) ≤ (Q : Measure B)
      {z | χ (b z (lastEntryTime (b z) V)) ∈ rationalCircleArc (l 1) (u 1)})
    (hb3 : (1 / 10 : ℝ≥0∞) ≤ (Q : Measure B)
      {z | χ (b z (lastEntryTime (b z) V)) ∈ rationalCircleArc (l 3) (u 3)}) :
    (1 / 10 : ℝ≥0∞) ^ 4 ≤ 4 * ((P : Measure A).prod (Q : Measure B))
      {z | ∃ x ∈ V, x ∈ range (a z.1) ∧ x ∈ range (b z.2)} := by
  let E (i : Fin 4) (γ : C(PathTime, X)) :=
    χ (γ (lastEntryTime γ V)) ∈ rationalCircleArc (l i) (u i)
  let R : Set (A × B) := {z | ∃ x ∈ V, x ∈ range (a z.1) ∧ x ∈ range (b z.2)}
  let M := ((P : Measure A).prod (P : Measure A)).prod ((Q : Measure B).prod (Q : Measure B))
  have hA (i : Fin 2) : ∀ᵐ z ∂M,
      a (pairSample i z.1) ⊥ ∉ V ∧ a (pairSample i z.1) ⊤ = p :=
    ((measurePreserving_pairSample (P : Measure A) i).comp
      measurePreserving_fst).quasiMeasurePreserving.ae ha
  have hB (i : Fin 2) : ∀ᵐ z ∂M,
      b (pairSample i z.2) ⊥ ∉ V ∧ b (pairSample i z.2) ⊤ = q :=
    ((measurePreserving_pairSample (Q : Measure B) i).comp
      measurePreserving_snd).quasiMeasurePreserving.ae hb
  apply four_sample_meeting_constraint (P : Measure A) (Q : Measure B)
    {z | E 0 (a z)} {z | E 2 (a z)} {z | E 1 (b z)} {z | E 3 (b z)} R
    (1 / 10) (((P : Measure A).prod (Q : Measure B)) R) ha0 ha2 hb1 hb3 _ le_rfl
  filter_upwards [hA 0, hA 1, hB 0, hB 1] with z hA0 hA1 hB0 hB1 hz
  simp only [pairSample, Fin.isValue, ite_true, one_ne_zero, ite_false] at hA0 hA1 hB0 hB1
  let γ : Fin 4 → C(PathTime, X) := ![a z.1.1, b z.2.1, a z.1.2, b z.2.2]
  have hγstart : ∀ i, γ i ⊥ ∉ V := by
    intro i
    fin_cases i
    · exact hA0.1
    · exact hB0.1
    · exact hA1.1
    · exact hB1.1
  have hγend : ∀ i, γ i ⊤ ∈ V := by
    intro i
    fin_cases i
    · exact hA0.2 ▸ hp
    · exact hB0.2 ▸ hq
    · exact hA1.2 ▸ hp
    · exact hB1.2 ▸ hq
  let θ : Fin 4 → UnitAddCircle := fun i => χ (γ i (lastEntryTime (γ i) V))
  have hθarc : ∀ i, θ i ∈ rationalCircleArc (l i) (u i) := by
    intro i
    fin_cases i
    · exact hz.1.1
    · exact hz.2.1
    · exact hz.1.2
    · exact hz.2.2
  have hθorder : StrictMono (unitCircleCut ∘ θ) := by
    intro i j hij
    have hi := (hθarc i).2
    have hj := (hθarc j).1
    have hmid : (u i : ℝ) < (l j : ℝ) := by exact_mod_cast horder i j hij
    exact hi.trans (hmid.trans hj)
  obtain ⟨x, hxV, hxA, hxB⟩ := alternating_lastEntry_tails_intersect hcross V hV f
    hf hfinj hfdisk γ hγstart hγend (hA0.2.trans hA1.2.symm)
    (hB0.2.trans hB1.2.symm) θ hθorder
    (fun i => hχ _ (lastEntry_frontier (γ i) hV (hγstart i) (hγend i)))
  have htail (γ : C(PathTime, X)) : lastEntryTail γ V ⊆ range γ := image_subset_range _ _
  rcases hxA with hxA | hxA <;> rcases hxB with hxB | hxB
  · exact ⟨0, 0, x, hxV, htail _ hxA, htail _ hxB⟩
  · exact ⟨0, 1, x, hxV, htail _ hxA, htail _ hxB⟩
  · exact ⟨1, 0, x, hxV, htail _ hxA, htail _ hxB⟩
  · exact ⟨1, 1, x, hxV, htail _ hxA, htail _ hxB⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CircleSupportedLaw ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MeasurableSpace X]
theorem circle_supported_map_nullSingletonClass (μ : ProbabilityMeasure X)
    [NullSingletonClass (μ : Measure X)] (c : UnitAddCircle → X)
    (hc : MeasurableEmbedding c) (hs : (μ : Measure X) (range c)ᶜ = 0) :
    NullSingletonClass (μ.map hc.measurable_invFun.aemeasurable : Measure UnitAddCircle) := by
  constructor
  intro θ
  rw [ProbabilityMeasure.map_apply' μ hc.measurable_invFun.aemeasurable (measurableSet_singleton θ)]
  apply measure_mono_null (t := {c θ} ∪ (range c)ᶜ)
  · intro x hx
    by_cases hr : x ∈ range c
    · left
      obtain ⟨t, rfl⟩ := hr
      have ht : t = θ := (hc.leftInverse_invFun t).symm.trans hx
      exact congrArg c ht
    · exact Or.inr hr
  · exact measure_union_null (measure_singleton (c θ)) hs
theorem ae_circle_coordinate_inverse (μ : ProbabilityMeasure X)
    (c : UnitAddCircle → X) (hc : MeasurableEmbedding c)
    (hs : (μ : Measure X) (range c)ᶜ = 0) :
    ∀ᵐ x ∂(μ : Measure X), c (hc.invFun x) = x := by
  have hr : ∀ᵐ x ∂(μ : Measure X), x ∈ range c := by
    exact ae_iff.mpr hs
  filter_upwards [hr] with x hx
  obtain ⟨θ, rfl⟩ := hx
  rw [hc.leftInverse_invFun θ]
theorem exists_four_circle_arcs_of_supported_law (μ : ProbabilityMeasure X)
    [NullSingletonClass (μ : Measure X)] (c : UnitAddCircle → X)
    (hc : MeasurableEmbedding c) (hs : (μ : Measure X) (range c)ᶜ = 0) :
    ∃ l u : Fin 4 → ℚ,
      (∀ i, 0 < l i ∧ l i < u i ∧ u i < 1 ∧ (1 / 10 : ℝ≥0∞) <
        (μ : Measure X) (hc.invFun ⁻¹' rationalCircleArc (l i) (u i))) ∧
      ∀ i j, i < j → u i < l j := by
  have := circle_supported_map_nullSingletonClass μ c hc hs
  obtain ⟨l, u, hmass, hord⟩ := exists_four_ordered_rational_circle_arcs (μ.map hc.measurable_invFun.aemeasurable)
  refine ⟨l, u, ?_, hord⟩
  intro i
  refine ⟨(hmass i).1, (hmass i).2.1, (hmass i).2.2.1, ?_⟩
  have h := (hmass i).2.2.2
  rw [ProbabilityMeasure.map_apply' μ hc.measurable_invFun.aemeasurable
    (measurableSet_rationalCircleArc _ _)] at h
  exact h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LastEntryCircleLaw ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
public def lastEntryCircleLaw (μ : ProbabilityMeasure C(PathTime, X))
    (V : Set X) (χ : X → UnitAddCircle) : ProbabilityMeasure UnitAddCircle :=
  pMap (lastEntryLaw μ V) χ
omit [SecondCountableTopology X] in
theorem lastEntryCircleLaw_apply (μ : ProbabilityMeasure C(PathTime, X))
    (V : Set X) (hV : IsOpen V) (χ : X → UnitAddCircle) (hχ : Measurable χ)
    (l u : ℚ) :
    (lastEntryCircleLaw μ V χ : Measure UnitAddCircle) (rationalCircleArc l u) =
      (μ : Measure C(PathTime, X))
        {γ | χ (γ (lastEntryTime γ V)) ∈ rationalCircleArc l u} := by
  rw [lastEntryCircleLaw, pMap_eq _ hχ.aemeasurable, ProbabilityMeasure.map_apply' _ hχ.aemeasurable
    (measurableSet_rationalCircleArc l u)]
  rw [lastEntryLaw, pMap_eq _ (measurable_lastEntryLocation V hV).aemeasurable, ProbabilityMeasure.map_apply' _
    (measurable_lastEntryLocation V hV).aemeasurable
    (hχ (measurableSet_rationalCircleArc l u))]
  rfl
omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace C(PathTime, X)] in
theorem lastEntryCircleLaw_nullSingletonClass (μ : ProbabilityMeasure C(PathTime, X))
    (V : Set X) (c : UnitAddCircle → X) (hc : MeasurableEmbedding c)
    (hs : (lastEntryLaw μ V : Measure X) (range c)ᶜ = 0)
    [NullSingletonClass (lastEntryLaw μ V : Measure X)] :
    NullSingletonClass (lastEntryCircleLaw μ V hc.invFun : Measure UnitAddCircle) := by
  rw [lastEntryCircleLaw, pMap_eq _ hc.measurable_invFun.aemeasurable]
  exact circle_supported_map_nullSingletonClass (lastEntryLaw μ V) c hc hs
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.UncountableChoice ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_uncountable_common_choice {I K : Type*} [Countable K]
    (S : Set I) (hS : ¬ S.Countable) (P : I → K → Prop)
    (hP : ∀ i ∈ S, ∃ k, P i k) :
    ∃ k, ¬ {i | i ∈ S ∧ P i k}.Countable := by
  by_contra h
  push Not at h
  apply hS
  apply (countable_iUnion h).mono
  intro i hi
  obtain ⟨k, hk⟩ := hP i hi
  exact mem_iUnion.mpr ⟨k, hi, hk⟩
theorem exists_lt_of_uncountable {I : Type*} [LinearOrder I]
    {S : Set I} (hS : ¬ S.Countable) : ∃ i ∈ S, ∃ j ∈ S, i < j := by
  by_contra h
  push Not at h
  apply hS
  apply Set.Subsingleton.countable
  intro i hi j hj
  exact le_antisymm (h j hj i hi) (h i hi j hj)
theorem exists_common_four_circle_arcs {I : Type*} (S : Set I) (hS : ¬ S.Countable)
    (μ : I → ProbabilityMeasure UnitAddCircle)
    (hμ : ∀ i ∈ S, NullSingletonClass (μ i : Measure UnitAddCircle)) :
    ∃ l u : Fin 4 → ℚ,
      (∀ k, 0 < l k ∧ l k < u k ∧ u k < 1) ∧
      (∀ k j, k < j → u k < l j) ∧
      ¬ {i | i ∈ S ∧ ∀ k, (1 / 10 : ℝ≥0∞) <
        (μ i : Measure UnitAddCircle) (rationalCircleArc (l k) (u k))}.Countable := by
  let P (i : I) (a : (Fin 4 → ℚ) × (Fin 4 → ℚ)) : Prop :=
    (∀ k, 0 < a.1 k ∧ a.1 k < a.2 k ∧ a.2 k < 1 ∧
      (1 / 10 : ℝ≥0∞) < (μ i : Measure UnitAddCircle) (rationalCircleArc (a.1 k) (a.2 k))) ∧
    ∀ k j, k < j → a.2 k < a.1 j
  have hex : ∀ i ∈ S, ∃ a, P i a := by
    intro i hi
    have := hμ i hi
    obtain ⟨l, u, hmass, hord⟩ := exists_four_ordered_rational_circle_arcs (μ i)
    exact ⟨(l, u), hmass, hord⟩
  obtain ⟨⟨l, u⟩, h⟩ := exists_uncountable_common_choice S hS P hex
  have hne : {i | i ∈ S ∧ P i (l, u)}.Nonempty := by
    by_contra hn
    exact h (Set.not_nonempty_iff_eq_empty.mp hn ▸ countable_empty)
  obtain ⟨i, hi, hp⟩ := hne
  refine ⟨l, u, fun k => ⟨(hp.1 k).1, (hp.1 k).2.1, (hp.1 k).2.2.1⟩, hp.2, ?_⟩
  intro hc
  apply h
  apply hc.mono
  intro i hi
  exact ⟨hi.1, fun k => (hi.2.1 k).2.2.2⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableCollarLaws ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [LinearOrder I]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [SecondCountableTopology X] in
theorem countable_of_uniformly_small_collar_meetings
    (hcross : UnitDiskAlternatingContinua)
    (S : Set I) (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContinuousOn f (closure V)) (hfinj : InjOn f (closure V))
    (hfdisk : MapsTo f (closure V) (Metric.closedBall 0 1))
    (χ : X → UnitAddCircle) (hχmeas : Measurable χ)
    (hχ : ∀ x ∈ frontier V, f x = standardCirclePoint (χ x))
    (μ : I → ProbabilityMeasure C(PathTime, X)) (p : I → X)
    (hp : ∀ i ∈ S, p i ∈ V)
    (hends : ∀ i ∈ S, ∀ᵐ γ ∂(μ i : Measure C(PathTime, X)),
      γ ⊥ ∉ V ∧ γ ⊤ = p i)
    (hatom : ∀ i ∈ S,
      NullSingletonClass (lastEntryCircleLaw (μ i) V χ : Measure UnitAddCircle))
    (hsmall : ∀ i ∈ S, ∀ j ∈ S, i < j →
      4 * ((μ i : Measure C(PathTime, X)).prod (μ j : Measure C(PathTime, X)))
        {z | ∃ x ∈ V, x ∈ range z.1 ∧ x ∈ range z.2} < (1 / 10 : ℝ≥0∞) ^ 4) :
    S.Countable := by
  by_contra hS
  obtain ⟨l, u, _, horder, hunc⟩ := exists_common_four_circle_arcs S hS
    (fun i => lastEntryCircleLaw (μ i) V χ) hatom
  obtain ⟨i, hi, j, hj, hij⟩ := exists_lt_of_uncountable hunc
  have hm (i : I) (hi : i ∈ S ∧ ∀ k, (1 / 10 : ℝ≥0∞) <
      (lastEntryCircleLaw (μ i) V χ : Measure UnitAddCircle)
        (rationalCircleArc (l k) (u k))) (k : Fin 4) :
      (1 / 10 : ℝ≥0∞) ≤ (μ i : Measure C(PathTime, X))
        {γ | χ (γ (lastEntryTime γ V)) ∈ rationalCircleArc (l k) (u k)} := by
    rw [← lastEntryCircleLaw_apply (μ i) V hV χ hχmeas]
    exact (hi.2 k).le
  have hlow := collar_alternation_probability hcross V hV f hf hfinj hfdisk χ hχ
    (μ i) (μ j) id id (p i) (p j) (hp i hi.1) (hp j hj.1)
    (hends i hi.1) (hends j hj.1) l u horder (hm i hi 0) (hm i hi 2)
    (hm j hj 1) (hm j hj 3)
  exact (not_lt_of_ge hlow) (hsmall i hi.1 j hj.1 hij)
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableCodedCollarLaws ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [LinearOrder I] [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem countable_of_uniformly_small_coded_collar_meetings
    (hcross : UnitDiskAlternatingContinua)
    (S : Set I) (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContinuousOn f (closure V)) (hfinj : InjOn f (closure V))
    (hfdisk : MapsTo f (closure V) (Metric.closedBall 0 1))
    (χ : X → UnitAddCircle) (hχmeas : Measurable χ)
    (hχ : ∀ x ∈ frontier V, f x = standardCirclePoint (χ x))
    (Ω : I → Type*) [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, ProbabilityMeasure (Ω i)) (a : ∀ i, Ω i → C(PathTime, X))
    (ha : ∀ i, Measurable (a i)) (p : I → X) (hp : ∀ i ∈ S, p i ∈ V)
    (hends : ∀ i ∈ S, ∀ᵐ z ∂(μ i : Measure (Ω i)), a i z ⊥ ∉ V ∧ a i z ⊤ = p i)
    (hatom : ∀ i ∈ S,
      NullSingletonClass (lastEntryCircleLaw ((μ i).map (ha i).aemeasurable) V χ : Measure UnitAddCircle))
    (hsmall : ∀ i ∈ S, ∀ j ∈ S, i < j →
      4 * ((μ i : Measure (Ω i)).prod (μ j : Measure (Ω j)))
        {z | ∃ x ∈ V, x ∈ range (a i z.1) ∧ x ∈ range (a j z.2)} <
          (1 / 10 : ℝ≥0∞) ^ 4) : S.Countable := by
  by_contra hS
  obtain ⟨l, u, _, horder, hunc⟩ := exists_common_four_circle_arcs S hS
    (fun i => lastEntryCircleLaw ((μ i).map (ha i).aemeasurable) V χ) hatom
  obtain ⟨i, hi, j, hj, hij⟩ := exists_lt_of_uncountable hunc
  have hm (i : I) (hi : i ∈ S ∧ ∀ k, (1 / 10 : ℝ≥0∞) <
      (lastEntryCircleLaw ((μ i).map (ha i).aemeasurable) V χ : Measure UnitAddCircle)
        (rationalCircleArc (l k) (u k))) (k : Fin 4) :
      (1 / 10 : ℝ≥0∞) ≤ (μ i : Measure (Ω i))
        {z | χ (a i z (lastEntryTime (a i z) V)) ∈ rationalCircleArc (l k) (u k)} := by
    have h := (hi.2 k).le
    rw [lastEntryCircleLaw_apply _ V hV χ hχmeas] at h
    have hs : MeasurableSet {γ : C(PathTime, X) |
        χ (γ (lastEntryTime γ V)) ∈ rationalCircleArc (l k) (u k)} := by
      exact (hχmeas.comp (measurable_lastEntryLocation V hV))
        (measurableSet_rationalCircleArc _ _)
    rw [ProbabilityMeasure.map_apply' (μ i) (ha i).aemeasurable hs] at h
    exact h
  have hlow := collar_alternation_probability hcross V hV f hf hfinj hfdisk χ hχ
    (μ i) (μ j) (a i) (a j) (p i) (p j) (hp i hi.1) (hp j hj.1)
    (hends i hi.1) (hends j hj.1) l u horder (hm i hi 0) (hm i hi 2)
    (hm j hj 1) (hm j hj 3)
  exact (not_lt_of_ge hlow) (hsmall i hi.1 j hj.1 hij)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereJordanCoordinates ===
section
open Set Function Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public def sphereJordanCoordinate (K : ℂ ≃ₜ ℂ) (x : Sphere) : ℂ := K.symm (finiteCoord x)
public def sphereJordanBoundary (K : ℂ ≃ₜ ℂ) (θ : UnitAddCircle) : Sphere :=
  ((K (standardCirclePoint θ) : ℂ) : Sphere)
theorem range_sphereJordanBoundary (K : ℂ ≃ₜ ℂ) :
    range (sphereJordanBoundary K) = frontier (((↑) : ℂ → Sphere) '' jordanInterior K) := by
  rw [frontier_sphere_image_jordanInterior, frontier_jordanInterior]
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨_, ⟨standardCirclePoint θ,
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero θ).property, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective ⟨z, hz⟩
    exact ⟨θ, congrArg (fun z : Circle => ((K (z : ℂ) : ℂ) : Sphere)) hθ⟩
theorem measurableEmbedding_sphereJordanBoundary (K : ℂ ≃ₜ ℂ) :
    MeasurableEmbedding (sphereJordanBoundary K) := by
  have hi : Topology.IsEmbedding (sphereJordanBoundary K) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp (K.isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal.comp
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).isEmbedding))
  exact hi.measurableEmbedding (by rw [range_sphereJordanBoundary]; exact isClosed_frontier.measurableSet)
theorem sphereJordanCoordinate_continuousOn (K : ℂ ≃ₜ ℂ) :
    ContinuousOn (sphereJordanCoordinate K)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)) := by
  exact K.symm.continuous.comp_continuousOn
    (continuousOn_finiteCoord_of_avoids_infty (by
      rw [closure_sphere_image_jordanInterior]
      rintro ⟨z, _, hz⟩
      exact OnePoint.coe_ne_infty z hz))
theorem sphereJordanCoordinate_injOn (K : ℂ ≃ₜ ℂ) :
    InjOn (sphereJordanCoordinate K) (closure (((↑) : ℂ → Sphere) '' jordanInterior K)) := by
  intro x hx y hy h
  rw [closure_sphere_image_jordanInterior] at hx hy
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact congrArg ((↑) : ℂ → Sphere) (K.symm.injective h)
theorem sphereJordanCoordinate_mapsTo (K : ℂ ≃ₜ ℂ) :
    MapsTo (sphereJordanCoordinate K)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior K)) (closedBall 0 1) := by
  intro x hx
  rw [closure_sphere_image_jordanInterior, closure_jordanInterior] at hx
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
  simpa only [sphereJordanCoordinate, finiteCoord_coe, K.symm_apply_apply] using hz
theorem sphereJordanCoordinate_boundary_inverse (K : ℂ ≃ₜ ℂ) :
    ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior K),
      sphereJordanCoordinate K x = standardCirclePoint
        ((measurableEmbedding_sphereJordanBoundary K).invFun x) := by
  intro x hx
  rw [← range_sphereJordanBoundary] at hx
  obtain ⟨θ, rfl⟩ := hx
  rw [(measurableEmbedding_sphereJordanBoundary K).leftInverse_invFun θ]
  simp only [sphereJordanCoordinate, sphereJordanBoundary, finiteCoord_coe, K.symm_apply_apply]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanCollarCountability ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem countable_of_small_jordan_collar_meetings {I : Type*} [LinearOrder I]
    (hcross : UnitDiskAlternatingContinua) (S : Set I) (K : ℂ ≃ₜ ℂ)
    (Ω : I → Type*) [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, ProbabilityMeasure (Ω i)) (a : ∀ i, Ω i → C(PathTime, Sphere))
    (ha : ∀ i, Measurable (a i)) (p : I → Sphere)
    (hp : ∀ i ∈ S, p i ∈ ((↑) : ℂ → Sphere) '' jordanInterior K)
    (hends : ∀ i ∈ S, ∀ᵐ z ∂(μ i : Measure (Ω i)),
      a i z ⊥ ∉ ((↑) : ℂ → Sphere) '' jordanInterior K ∧ a i z ⊤ = p i)
    (hatom : ∀ i ∈ S, NullSingletonClass
      (lastEntryLaw ((μ i).map (ha i).aemeasurable) (((↑) : ℂ → Sphere) '' jordanInterior K) : Measure Sphere))
    (hsmall : ∀ i ∈ S, ∀ j ∈ S, i < j →
      4 * ((μ i : Measure (Ω i)).prod (μ j : Measure (Ω j)))
        {z | ∃ x ∈ ((↑) : ℂ → Sphere) '' jordanInterior K,
          x ∈ range (a i z.1) ∧ x ∈ range (a j z.2)} < (1 / 10 : ℝ≥0∞) ^ 4) :
    S.Countable := by
  let V := ((↑) : ℂ → Sphere) '' jordanInterior K
  have hV : IsOpen V := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen K)
  let c := sphereJordanBoundary K
  let hc := measurableEmbedding_sphereJordanBoundary K
  apply countable_of_uniformly_small_coded_collar_meetings hcross S V hV
    (sphereJordanCoordinate K) (sphereJordanCoordinate_continuousOn K)
    (sphereJordanCoordinate_injOn K) (sphereJordanCoordinate_mapsTo K)
    hc.invFun hc.measurable_invFun (sphereJordanCoordinate_boundary_inverse K)
    Ω μ a ha p hp hends _ hsmall
  intro i hi
  have := hatom i hi
  apply lastEntryCircleLaw_nullSingletonClass ((μ i).map (ha i).aemeasurable) V c hc
  rw [range_sphereJordanBoundary]
  apply lastEntryLaw_boundary_support _ V hV
  change ∀ᵐ γ ∂((μ i : Measure (Ω i)).map (a i)), γ ⊥ ∉ V ∧ γ ⊤ ∈ V
  apply (ae_map_iff (ha i).aemeasurable
    (((continuous_eval_const ⊥).measurable hV.measurableSet).compl.inter
      ((continuous_eval_const ⊤).measurable hV.measurableSet))).mpr
  filter_upwards [hends i hi] with z hz
  refine ⟨hz.1, ?_⟩
  change (a i z) ⊤ ∈ V
  rw [hz.2]
  exact hp i hi
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PuncturedSquareNeighborhood ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
theorem punctured_square_norm_subtype_le {X : Type*} (m : X → ℝ≥0∞)
    (D U B : Set X) (p : X) :
    countingSquareNorm (fun x : ↥(D ∩ (U ∩ B)) => if x.val ≠ p then m x.val else 0) ≤
      countingSquareNorm (fun x : B => if x.val ∈ U ∧ x.val ≠ p then m x.val else 0) := by
  let f : ↥(D ∩ (U ∩ B)) → B := fun x => ⟨x.val, x.property.2.2⟩
  have hf : Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : B => z.val) h)
  have he : (fun x : ↥(D ∩ (U ∩ B)) => if x.val ≠ p then m x.val else 0) =
      (fun x : B => if x.val ∈ U ∧ x.val ≠ p then m x.val else 0) ∘ f := by
    funext x
    simp only [Function.comp_def, f, x.property.2.1, true_and]
  rw [he]
  exact countingSquareNorm_comp_injective _ f hf
theorem exists_open_punctured_square_norm {X A : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (x : A → X) (m : A → ℝ≥0∞) (hm : (∑' a, m a ^ 2) < ∞)
    (p : X) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ O : Set X, IsOpen O ∧ p ∈ O ∧
      countingSquareNorm (fun a => if x a ∈ O ∧ x a ≠ p then m a else 0) < δ := by
  let w : A → ℝ≥0∞ := fun a => if x a ≠ p then m a ^ 2 else 0
  let ν : Measure X := Measure.sum fun a => w a • Measure.dirac (x a)
  have hfin : ν univ < ∞ := by
    dsimp only [ν]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact (ENNReal.tsum_le_tsum (fun a => by dsimp only [w]; split_ifs <;> simp)).trans_lt hm
  let : IsFiniteMeasure ν := ⟨hfin⟩
  have hzero : ν {p} = 0 := by
    dsimp only [ν]
    rw [Measure.sum_apply _ (measurableSet_singleton p)]
    have hz (a : A) : (w a • Measure.dirac (x a)) {p} = 0 := by
      by_cases h : x a = p <;> simp [w, h]
    simp only [hz, tsum_zero]
  obtain ⟨O, hpO, hO, hmass⟩ := ({p} : Set X).exists_isOpen_lt_of_lt (μ := ν)
    (δ ^ 2) (hzero ▸ ENNReal.pow_pos hδ 2)
  have he : ν O = ∑' a, (if x a ∈ O ∧ x a ≠ p then m a else 0) ^ 2 := by
    dsimp only [ν]
    rw [Measure.sum_apply _ hO.measurableSet]
    apply tsum_congr
    intro a
    by_cases ho : x a ∈ O <;> by_cases hp : x a = p <;> simp [w, ho, hp]
  refine ⟨O, hO, hpO (mem_singleton p), ?_⟩
  have hroot := ENNReal.rpow_lt_rpow hmass (by norm_num : (0 : ℝ) < 1 / 2)
  rw [he] at hroot
  have hpow : (δ ^ 2) ^ (1 / 2 : ℝ) = δ := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  simpa only [countingSquareNorm, Function.comp_def, hpow] using hroot
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableDiffuseCodeLaws ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem countable_diffuse_code_laws {I : Type*} [LinearOrder I]
    (hcross : UnitDiskAlternatingContinua)
    (G U B E : Set Sphere) (hG : IsOpen G) (hU : IsOpen U)
    (hdisj : Disjoint U B) (hBU : Bᶜ ⊆ U)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (d : I → PathCodeData Sphere Sphere)
    (hGd : ∀ i, (d i).physicalDomain = G) (hUd : ∀ i, (d i).quotientDomain = U)
    (hBd : ∀ i, (d i).dust = B) (hEd : ∀ i, (d i).anchor = E)
    (hed : ∀ i, ∀ y : (d i).physicalDomain, ((d i).domainEquiv y).val = π y.val)
    (htarget : ∀ i, (d i).target ∈ B \ {OnePoint.infty})
    (hinj : Injective (fun i => (d i).target))
    (P : ∀ i, ProbabilityMeasure (BasePathCode (d i)))
    [∀ i, SigmaFinite (meanCodeOccupation (d i) (P i))]
    (g : I → Sphere → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hocc : ∀ i, meanCodeOccupation (d i) (P i) = sphericalArea.withDensity (g i))
    (henergy : ∀ i, (∫⁻ x, g i x ^ 2 ∂sphericalArea) < ∞)
    (hhit : ∀ i, (∑' x : B, codeHitProbability (d i) (P i) x.val ^ 2) < ∞)
    (hcontacts : ∀ i j, i < j → ∃ D : Set Sphere, D.Countable ∧
      ∀ᵐ z ∂((P i : Measure (BasePathCode (d i))).prod (P j : Measure (BasePathCode (d j)))),
        range z.1.val.1 ∩ range z.2.val.1 ∩ (d i).dust ⊆ D)
    (K : Set (ℂ ≃ₜ ℂ)) (hK : K.Countable)
    (hgood : ∀ k ∈ K, frontier (quotientJordanDisk k) ⊆ U ∧
      π OnePoint.infty ∉ closure (quotientJordanDisk k) ∧ Disjoint E (quotientJordanDisk k))
    (hbasis : ∀ p ∈ B \ {OnePoint.infty}, ∀ O : Set Sphere, IsOpen O → p ∈ O →
      ∃ k ∈ K, p ∈ quotientJordanDisk k ∧ quotientJordanDisk k ⊆ O)
    (a : ℕ → ℝ≥0) (ha : ∀ n, 0 < a n) (hat : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 0))
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (A : Set Sphere) (hKA : ∀ k ∈ K, π ⁻¹' quotientJordanDisk k ⊆ A)
    (hball : ∀ᶠ n in atTop, ∀ x ∈ A,
      sphericalArea (Metric.ball x (2 * a n)) ≤ C * (a n : ℝ≥0∞) ^ 2) : Countable I := by
  obtain ⟨δ, hδ, hbudget⟩ := exists_small_crossing_budget C hC
  have hδ2 : 0 < δ ^ 2 := ENNReal.pow_pos hδ 2
  have hu (i : I) : IsOpen (d i).quotientDomain := by simpa only [hUd i] using hU
  have hphys (i : I) : IsOpen (d i).physicalDomain := by simpa only [hGd i] using hG
  have hdb (i : I) : Disjoint (d i).quotientDomain (d i).dust := by
    simpa only [hUd i, hBd i] using hdisj
  have hri (i : I) : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ (d i).physicalDomainᶜ ∧ y ∈ connectedComponentIn (d i).physicalDomainᶜ x) := by
    simpa only [hGd i] using hr
  have hpB (i : I) : (d i).target ∈ (d i).dust := by
    simpa only [hBd i] using (htarget i).1
  have hpend (i : I) : (d i).target ∉ (d i).quotientDomain :=
    fun hi => disjoint_left.mp (hdb i) hi (hpB i)
  let Good (k : ℂ ≃ₜ ℂ) (i : I) : Prop :=
    (d i).target ∈ quotientJordanDisk k ∧
    (∫⁻ x in π ⁻¹' quotientJordanDisk k, g i x ^ 2 ∂sphericalArea) ≤ δ ^ 2 ∧
    countingSquareNorm (fun x : B =>
      if x.val ∈ quotientJordanDisk k ∧ x.val ≠ (d i).target
        then codeHitProbability (d i) (P i) x.val else 0) ≤ δ
  have hcover (i : I) : ∃ k ∈ K, Good k i := by
    obtain ⟨O, hO, hpO, hOE⟩ := exists_open_small_occupation_energy (d i) (hu i) (hphys i)
      (hdb i) π hπ (hed i) (P i) sphericalArea (g i) (hg i) (hocc i) (henergy i)
      (d i).target (hpB i) hδ2
    obtain ⟨V, hV, hpV, hVH⟩ := exists_open_punctured_square_norm
      (fun x : B => x.val) (fun x : B => codeHitProbability (d i) (P i) x.val)
      (hhit i) (d i).target hδ
    obtain ⟨k, hk, hpk, hsub⟩ := hbasis (d i).target (htarget i) (O ∩ V)
      (hO.inter hV) ⟨hpO, hpV⟩
    refine ⟨k, hk, hpk, ?_, ?_⟩
    · exact (lintegral_mono_set (preimage_mono (hsub.trans inter_subset_left))).trans hOE.le
    · apply (countingSquareNorm_mono ?_).trans hVH.le
      intro x
      by_cases hx : x.val ∈ quotientJordanDisk k ∧ x.val ≠ (d i).target
      · have hxV : x.val ∈ V ∧ x.val ≠ (d i).target := ⟨(hsub hx.1).2, hx.2⟩
        simp only [hx, hxV, le_refl]
      · simp only [hx, ite_false, zero_le]
  have hcount (k : ℂ ≃ₜ ℂ) (hk : k ∈ K) : {i | Good k i}.Countable := by
    let V := quotientJordanDisk k
    have hV : IsOpen V := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen k)
    obtain ⟨hfront, hinf, hE⟩ := hgood k hk
    apply countable_of_small_jordan_collar_meetings hcross {i | Good k i} k
      (fun i => BasePathCode (d i)) P (fun i => codePath (d i))
      (fun i => measurable_codePath (d i)) (fun i => (d i).target)
    · exact fun i hi => hi.1
    · intro i hi
      exact Eventually.of_forall fun z => ⟨fun hx => disjoint_left.mp hE
        ((hEd i) ▸ z.property.2.1.1) hx, z.property.2.1.2.1⟩
    · intro i hi
      exact physical_lastEntryLaw_nullSingletonClass (d i) (hu i) (hphys i) π hπ hclosed
        hsurj (hri i) (hed i) (hpend i) (P i) (g i) (hg i) (hocc i) (henergy i)
        V hV (by simpa only [hUd i] using hfront) (fun h => hinf (frontier_subset_closure h))
        (by simpa only [hEd i] using hE) hi.1
    · intro i hi j hj hij
      obtain ⟨D₀, hD₀, hcontact⟩ := hcontacts i j hij
      let D := insert (d i).target (insert (d j).target D₀)
      have hD : D.Countable := (hD₀.insert _).insert _
      have hc : ∀ᵐ z ∂((P i : Measure (BasePathCode (d i))).prod
          (P j : Measure (BasePathCode (d j)))),
          range z.1.val.1 ∩ range z.2.val.1 ∩ (d i).dust ⊆ D :=
        hcontact.mono fun z hz => hz.trans (subset_insert _ _ |>.trans (subset_insert _ _))
      have hpi : (d i).target ∈ D ∩ (V ∩ (d i).dust) :=
        ⟨mem_insert _ _, hi.1, hpB i⟩
      have hpj : (d j).target ∈ D ∩ (V ∩ (d i).dust) := by
        refine ⟨mem_insert_of_mem _ (mem_insert _ _), hj.1, ?_⟩
        simpa only [hBd i] using (htarget j).1
      have ht (i : I) (hi : Good k i) :
          countingSquareNorm (fun x : ↥(D ∩ (V ∩ B)) =>
            if x.val ≠ (d i).target then codeHitProbability (d i) (P i) x.val else 0) ≤ δ :=
        (punctured_square_norm_subtype_le (codeHitProbability (d i) (P i)) D V B
          (d i).target).trans hi.2.2
      have hb : ∀ᶠ n in atTop, ∀ x ∈ (d i).physicalDomain ∩ π ⁻¹' V,
          sphericalArea (Metric.ball x (2 * a n)) ≤ C * (a n : ℝ≥0∞) ^ 2 := by
        filter_upwards [hball] with n hn
        intro x hx
        exact hn x (hKA k hk hx.2)
      have hbU : (d i).dustᶜ ⊆ (d i).quotientDomain := by
        simpa only [hBd i, hUd i] using hBU
      have heG : (d j).physicalDomain = (d i).physicalDomain := (hGd j).trans (hGd i).symm
      have heI : (∫⁻ x in (d i).physicalDomain ∩ π ⁻¹' V,
          g i x ^ 2 ∂sphericalArea) ≤ δ ^ 2 :=
        (lintegral_mono_set inter_subset_right).trans hi.2.1
      have heJ : (∫⁻ x in (d i).physicalDomain ∩ π ⁻¹' V,
          g j x ^ 2 ∂sphericalArea) ≤ δ ^ 2 :=
        (lintegral_mono_set inter_subset_right).trans hj.2.1
      have hti : countingSquareNorm (fun x : ↥(D ∩ (V ∩ (d i).dust)) =>
          if x.val ≠ (d i).target then codeHitProbability (d i) (P i) x.val else 0) ≤ δ := by
        rw [hBd i]
        exact ht i hi
      have htj : countingSquareNorm (fun x : ↥(D ∩ (V ∩ (d i).dust)) =>
          if x.val ≠ (d j).target then codeHitProbability (d j) (P j) x.val else 0) ≤ δ := by
        rw [hBd i]
        exact ht j hj
      have hbound := local_code_meeting_bound (d i) (d j) (hu i) (hu j) (hphys i) heG hbU
        π hπ hclosed hsurj (hri i) (hed i) (hed j) (hpend i) (hpend j) (P i) (P j)
        sphericalArea (g i) (g j) (hg i) (hg j) (hocc i) (hocc j) V D hV hD hc
        (d i).target (d j).target hpi hpj (fun h => (ne_of_lt hij) (hinj h))
        a ha hat C δ hb heI heJ
        hti htj
      exact (mul_le_mul' (le_refl 4) hbound).trans_lt hbudget
  have hall : (univ : Set I) ⊆ ⋃ k ∈ K, {i | Good k i} := by
    intro i _
    obtain ⟨k, hk, hi⟩ := hcover i
    exact mem_iUnion₂.mpr ⟨k, hk, hi⟩
  exact Set.countable_univ_iff.mp ((hK.biUnion hcount).mono hall)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereChartInversePairs ===
section
open Set Function Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
theorem linear_stereo_inverse_pairs (v : RoundAmbient) (hv : ‖v‖ = 1)
    (A : ℂ ≃L[ℝ] (ℝ ∙ v)ᗮ) (z : ℂ) :
    ∃ (L : ℝ≥0) (W : Set RoundAmbient),
      W ∈ 𝓝 (stereoInvFunAux v (A z : RoundAmbient)) ∧
      ∀ w u : ℂ, stereoInvFunAux v (A w : RoundAmbient) ∈ W →
        stereoInvFunAux v (A u : RoundAmbient) ∈ W →
        dist w u ≤ L * dist (stereoInvFunAux v (A w : RoundAmbient))
          (stereoInvFunAux v (A u : RoundAmbient)) := by
  let F : ℂ → RoundAmbient := fun w => stereoInvFunAux v (A w : RoundAmbient)
  let g : RoundAmbient → ℂ := fun x => A.symm (stereoToFun v x)
  have hleft (w : ℂ) : g (F w) = w := by
    change A.symm (stereoToFun v (stereoInvFun hv (A w))) = w
    rw [stereo_right_inv, A.symm_apply_apply]
  have hx : ‖F z‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv (A z).property)
  have hneq : innerSL ℝ v (F z) ≠ 1 := by
    intro h
    have he : v = F z := (inner_eq_one_iff_of_norm_eq_one hv hx).mp h
    exact stereoInvFun_ne_north_pole hv (A z) (Subtype.ext he.symm)
  have hopen : IsOpen {x : RoundAmbient | innerSL ℝ v x ≠ 1} :=
    (isClosed_eq (innerSL ℝ v).continuous continuous_const).isOpen_compl
  have hg : ContDiffAt ℝ 1 g (F z) :=
    A.symm.contDiff.contDiffAt.comp (F z)
      ((contDiffOn_stereoToFun (n := 1)).contDiffAt (hopen.mem_nhds hneq))
  obtain ⟨L, W, hW, hL⟩ := hg.exists_lipschitzOnWith
  refine ⟨L, W, hW, fun w u hw hu => ?_⟩
  simpa only [hleft] using hL.dist_le_mul (F w) hw (F u) hu
theorem finite_sphere_chart_inverse_pairs (z : ℂ) :
    ∃ (L : ℝ≥0) (W : Set RoundAmbient),
      W ∈ 𝓝 (roundSphereEquiv (z : Sphere) : RoundAmbient) ∧
      ∀ w u : ℂ, (roundSphereEquiv (w : Sphere) : RoundAmbient) ∈ W →
        (roundSphereEquiv (u : Sphere) : RoundAmbient) ∈ W →
        dist w u ≤ L * dist (roundSphereEquiv (w : Sphere) : RoundAmbient)
          (roundSphereEquiv (u : Sphere) : RoundAmbient) := by
  classical
  simp only [roundSphereEquiv, onePointEquivSphereOfFinrankEq, Homeomorph.trans_apply,
    Homeomorph.onePointCongr_apply, OnePoint.map_some, onePointHyperplaneHomeoUnitSphere,
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]
  apply linear_stereo_inverse_pairs
  simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.UniformSphericalBallArea ===
section
open Set Filter Function Metric MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem spherical_ball_area_bound_near (z : ℂ) :
    ∃ V : Set Sphere, IsOpen V ∧ (z : Sphere) ∈ V ∧
      ∃ R : ℝ, 0 < R ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧
        ∀ w : ℂ, (w : Sphere) ∈ V → ∀ r : ℝ≥0, (r : ℝ) < R →
          sphericalArea (ball (w : Sphere) r) ≤ K * (r : ℝ≥0∞) ^ 2 := by
  obtain ⟨L, W, hW, hL⟩ := finite_sphere_chart_inverse_pairs z
  have hc : Continuous (fun p : Sphere => (roundSphereEquiv p : RoundAmbient)) :=
    continuous_subtype_val.comp roundSphereEquiv.continuous
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds hW)
  let K : ℝ≥0∞ := 4 * (↑(L + 1) : ℝ≥0∞) ^ 2 * NNReal.pi
  refine ⟨ball (z : Sphere) (R / 2), isOpen_ball, mem_ball_self (by positivity),
    R / 2, by positivity, K, by dsimp [K]; finiteness, ?_⟩
  intro w hw r hr
  have hwW : (roundSphereEquiv (w : Sphere) : RoundAmbient) ∈ W :=
    hRW (ball_subset_ball (by linarith : R / 2 ≤ R) hw)
  let A : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' ball (w : Sphere) r
  have hAB : A ⊆ closedBall w ((L + 1 : ℝ≥0) * r) := by
    intro u hu
    have huR : (u : Sphere) ∈ ball (z : Sphere) R := by
      exact (dist_triangle (u : Sphere) (w : Sphere) (z : Sphere)).trans_lt
        (by have h1 : dist (u : Sphere) (w : Sphere) < r := hu
            have h2 : dist (w : Sphere) (z : Sphere) < R / 2 := hw
            linarith)
    have hb := hL u w (hRW huR) hwW
    have hd : dist (u : Sphere) (w : Sphere) < r := hu
    change dist u w ≤ (L + 1 : ℝ≥0) * r
    calc
      dist u w ≤ L * dist (u : Sphere) (w : Sphere) := hb
      _ ≤ L * r := mul_le_mul_of_nonneg_left hd.le L.coe_nonneg
      _ ≤ (L + 1 : ℝ≥0) * r :=
        mul_le_mul_of_nonneg_right (by simp) r.coe_nonneg
  rw [sphericalArea, Measure.map_apply OnePoint.continuous_coe.measurable measurableSet_ball,
    withDensity_apply _ (OnePoint.continuous_coe.measurable measurableSet_ball)]
  calc
    _ ≤ ∫⁻ _ in A, (4 : ℝ≥0∞) := by
      apply lintegral_mono
      intro u
      exact (ENNReal.ofReal_le_ofReal (sphericalAreaDensity_le_four u)).trans_eq (by norm_num)
    _ = 4 * volume A := by simp
    _ ≤ 4 * volume (closedBall w ((L + 1 : ℝ≥0) * r)) :=
      mul_le_mul' le_rfl (measure_mono hAB)
    _ = K * (r : ℝ≥0∞) ^ 2 := by
      rw [Complex.volume_closedBall]
      rw [show ENNReal.ofReal ((L + 1 : ℝ≥0) * r) =
        (↑(L + 1) : ℝ≥0∞) * ↑r from by
          rw [← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul], mul_pow]
      dsimp [K]
      ring
theorem spherical_ball_area_bound_on_compact {T : Set ℂ} (hT : IsCompact T) :
    ∃ R : ℝ, 0 < R ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ z ∈ T, ∀ r : ℝ≥0, (r : ℝ) < R →
        sphericalArea (ball (z : Sphere) r) ≤ K * (r : ℝ≥0∞) ^ 2 := by
  classical
  choose V hVo hVm R hRp K hK hbound using spherical_ball_area_bound_near
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover
    (fun z : ℂ => ((↑) : ℂ → Sphere) ⁻¹' V z)
    (fun z => (hVo z).preimage OnePoint.continuous_coe)
    (fun z _ => mem_iUnion.mpr ⟨z, hVm z⟩)
  have hmin : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ s, r ≤ R z := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert z s hz ih =>
      obtain ⟨r, hr, hrR⟩ := ih
      refine ⟨min r (R z), lt_min hr (hRp z), ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hrR w hw)
  obtain ⟨r, hr, hrR⟩ := hmin
  refine ⟨r, hr, ∑ z ∈ s, K z, ENNReal.sum_ne_top.mpr (fun z _ => hK z), ?_⟩
  intro z hz a ha
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hs hz)
  exact (hbound w z hzw a (ha.trans_le (hrR w hw))).trans
    (mul_le_mul' (Finset.single_le_sum (fun _ _ => zero_le) hw) le_rfl)
theorem spherical_ball_area_bound_away_infinity (A : Set Sphere)
    (hinf : OnePoint.infty ∉ closure A) :
    ∃ R : ℝ, 0 < R ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ p ∈ A, ∀ r : ℝ≥0, (r : ℝ) < R →
        sphericalArea (ball p r) ≤ K * (r : ℝ≥0∞) ^ 2 := by
  have hT : IsCompact (((↑) : ℂ → Sphere) ⁻¹' closure A) :=
    isCompact_finite_preimage isClosed_closure hinf
  obtain ⟨R, hR, K, hK, hb⟩ := spherical_ball_area_bound_on_compact hT
  refine ⟨R, hR, K, hK, ?_⟩
  intro p hp
  cases p using OnePoint.rec with
  | infty => exact (hinf (subset_closure hp)).elim
  | coe z => exact hb z (subset_closure hp)
theorem spherical_ball_sequence_area_bound (A : Set Sphere)
    (hinf : OnePoint.infty ∉ closure A) (a : ℕ → ℝ≥0)
    (hat : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 0)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ n in atTop, ∀ p ∈ A,
      sphericalArea (ball p (2 * a n)) ≤ C * (a n : ℝ≥0∞) ^ 2 := by
  obtain ⟨R, hR, K, hK, hb⟩ := spherical_ball_area_bound_away_infinity A hinf
  refine ⟨4 * K, by finiteness, ?_⟩
  filter_upwards [hat.eventually (gt_mem_nhds (half_pos hR))] with n hn
  intro p hp
  have h2 : ((2 * a n : ℝ≥0) : ℝ) < R := by
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    linarith
  calc
    sphericalArea (ball p (2 * a n)) ≤ K * ((2 * a n : ℝ≥0) : ℝ≥0∞) ^ 2 :=
      hb p hp (2 * a n) h2
    _ = (4 * K) * (a n : ℝ≥0∞) ^ 2 := by
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_pow]
      ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableQuotientCodeLaws ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem countable_quotient_code_laws {I : Type*} [LinearOrder I]
    (hcross : UnitDiskAlternatingContinua)
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G U B E : Set Sphere) (hG : IsOpen G) (hU : IsOpen U)
    (hdisj : Disjoint U B) (hBU : Bᶜ ⊆ U) (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hE : IsClosed E) (hEU : E ⊆ U)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B) (hinf : π OnePoint.infty ∉ B)
    (d : I → PathCodeData Sphere Sphere)
    (hGd : ∀ i, (d i).physicalDomain = G) (hUd : ∀ i, (d i).quotientDomain = U)
    (hBd : ∀ i, (d i).dust = B) (hEd : ∀ i, (d i).anchor = E)
    (hed : ∀ i, ∀ y : (d i).physicalDomain, ((d i).domainEquiv y).val = π y.val)
    (htarget : ∀ i, (d i).target ∈ B \ {OnePoint.infty})
    (hinj : Injective (fun i => (d i).target))
    (P : ∀ i, ProbabilityMeasure (BasePathCode (d i)))
    [∀ i, SigmaFinite (meanCodeOccupation (d i) (P i))]
    (g : I → Sphere → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hocc : ∀ i, meanCodeOccupation (d i) (P i) = sphericalArea.withDensity (g i))
    (henergy : ∀ i, (∫⁻ x, g i x ^ 2 ∂sphericalArea) < ∞)
    (hhit : ∀ i, (∑' x : B, codeHitProbability (d i) (P i) x.val ^ 2) < ∞)
    (hcontacts : ∀ i j, i < j → ∃ D : Set Sphere, D.Countable ∧
      ∀ᵐ z ∂((P i : Measure (BasePathCode (d i))).prod (P j : Measure (BasePathCode (d j)))),
        range z.1.val.1 ∩ range z.2.val.1 ∩ (d i).dust ⊆ D) : Countable I := by
  obtain ⟨K, hK, hgood, hbasis⟩ := exists_countable_jordan_collars hcoarea hsard hsch
    G U B E π hπ hclosed hsurj hr hB hTD hBU hdisj hbad hE hEU hinf
  obtain ⟨W, hW, hBW, hWi⟩ := normal_exists_closure_subset hB
    (isClosed_singleton (x := π OnePoint.infty)).isOpen_compl
    (fun x hx h => hinf (h ▸ hx))
  let K' := {k | k ∈ K ∧ quotientJordanDisk k ⊆ W}
  have hK' : K'.Countable := hK.mono (fun _ h => h.1)
  have hg' : ∀ k ∈ K', frontier (quotientJordanDisk k) ⊆ U ∧
      π OnePoint.infty ∉ closure (quotientJordanDisk k) ∧ Disjoint E (quotientJordanDisk k) :=
    fun k hk => hgood k hk.1
  have hb' : ∀ p ∈ B \ {OnePoint.infty}, ∀ O : Set Sphere, IsOpen O → p ∈ O →
      ∃ k ∈ K', p ∈ quotientJordanDisk k ∧ quotientJordanDisk k ⊆ O := by
    intro p hp O hO hpO
    obtain ⟨k, hk, hpk, hsub⟩ := hbasis p hp (O ∩ W) (hO.inter hW) ⟨hpO, hBW hp.1⟩
    exact ⟨k, ⟨hk, hsub.trans inter_subset_right⟩, hpk, hsub.trans inter_subset_left⟩
  let A := π ⁻¹' W
  have hsub : closure A ⊆ π ⁻¹' closure W :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hπ)
  have hAi : OnePoint.infty ∉ closure A := fun h => hWi (hsub h) rfl
  let a : ℕ → ℝ≥0 := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have ha (n : ℕ) : 0 < a n := by change 0 < 1 / ((n : ℝ) + 1); positivity
  have hat : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C, hC, hball⟩ := spherical_ball_sequence_area_bound A hAi a hat
  exact countable_diffuse_code_laws hcross G U B E hG hU hdisj hBU π hπ hclosed hsurj hr
    d hGd hUd hBd hEd hed htarget hinj P g hg hocc henergy hhit hcontacts
    K' hK' hg' hb' a ha hat C hC A (fun _ hk => preimage_mono hk.2) hball
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CodeLawCandidateConsequences ===
section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y S : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem countableSquareLawBounds_visit_norm (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (a : S → X) {C : ℝ≥0∞}
    (h : CountableSquareLawBounds (codeVisitWeight d a) (C ^ 2) P) :
    countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (a s)) ≤ C := by
  have hs : (∑' s, meanVisitCount (codePathLaw d P) (a s) ^ 2) ≤ C ^ 2 := by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    simpa only [meanVisitCount_codePathLaw_eq_integral] using h F
  calc
    _ ≤ (C ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hs (by norm_num)
    _ = C := by rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace C(PathTime, X)] in
theorem CodeLawCandidate.slot_absolutelyContinuous
    (d : PathCodeData X Y) (a : S → X) (μ : Measure Y) (τ : Measure LevelTuple)
    (M N E V : ℝ≥0∞) (P : ProbabilityMeasure (BasePathCode d))
    (h : CodeLawCandidate d a μ τ M N E V P) (k : ℕ) : slotLaw d P k ≪ τ := by
  obtain ⟨q, _, hq, _⟩ := h.2.2.2
  exact slotLaw_absolutelyContinuous d P τ (hq ▸ withDensity_absolutelyContinuous τ q) k
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem ae_finite_prescribed_visits [Countable S]
    (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d)) (a : S → X)
    {V : ℝ≥0∞} (hV : V < ∞)
    (h : CountableSquareLawBounds (codeVisitWeight d a) V P) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ s, visitCount (codePath d Γ) (a s) < ∞ := by
  classical
  apply ae_all_iff.mpr
  intro s
  have hb : (∫⁻ Γ, codeVisitWeight d a s Γ ∂(P : Measure (BasePathCode d))) ^ 2 < ∞ := by
    simpa using (h {s}).trans_lt hV
  apply ae_lt_top (measurable_codeVisitWeight d a s)
  intro hh
  rw [hh] at hb
  simp at hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableDeletions ===
section
open Set Function Filter
noncomputable section
namespace CircleDomainRigidity
theorem exists_finite_deletions {X : Type*} (S : Set X) (hS : S.Countable) :
    ∃ F : ℕ → Finset X, Monotone F ∧ (∀ n, (F n : Set X) ⊆ S) ∧
      ∀ x ∈ S, ∀ᶠ n in atTop, x ∈ F n := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun _ _ _ => le_rfl, by simp, by simp⟩
  obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
  refine ⟨fun n => (Finset.range n).image f, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Finset.image_mono f (Finset.range_mono hmn)
  · intro n x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact mem_range_self i
  · rintro x ⟨i, rfl⟩
    exact eventually_atTop.2 ⟨i + 1, fun n hn =>
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i) hn), rfl⟩⟩
theorem exists_countable_enumeration_with_default {I A : Type*} [Countable I]
    (f : I → A) (a₀ : A) :
    ∃ g : ℕ → A, (∀ i, ∃ n, g n = f i) ∧ ∀ n, g n = a₀ ∨ ∃ i, g n = f i := by
  let := Encodable.ofCountable I
  let g (n : ℕ) : A := (Encodable.decode (α := I) n).elim a₀ f
  refine ⟨g, ?_, ?_⟩
  · intro i
    exact ⟨Encodable.encode i, by simp [g]⟩
  · intro n
    cases h : Encodable.decode (α := I) n with
    | none => exact Or.inl (by simp [g, h])
    | some i => exact Or.inr ⟨i, by simp [g, h]⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ResidualTailNull ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
theorem tendsto_deleted_series_zero {A : Type*} [Countable A]
    (f : A → ℝ≥0∞) (hf : (∑' a, f a) ≠ ∞) (P : ℕ → Set A)
    (hP : ∀ a, ∀ᶠ n in atTop, a ∈ P n) :
    Tendsto (fun n => ∑' a, if a ∈ P n then 0 else f a) atTop (𝓝 0) := by
  let : MeasurableSpace A := ⊤
  have h := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := fun n a => if a ∈ P n then 0 else f a) (f := fun _ => 0) f
    (fun _ => measurable_of_countable _)
    (fun n => Eventually.of_forall fun a => by
      change (if a ∈ P n then 0 else f a) ≤ f a
      split_ifs <;> simp)
    (by simpa only [lintegral_count] using hf)
    (Eventually.of_forall fun a => tendsto_const_nhds.congr' ((hP a).mono fun n hn => by simp [hn]))
  simpa only [lintegral_count, tsum_zero] using h
variable {X : Type*} [MetricSpace X]
theorem residualVisitCount_le_visitCount (B : Set X) (I : Set PathTime)
    (Γ : TaggedPath X) (x : X) : residualVisitCount B I Γ x ≤ visitCount Γ.1 x := by
  rw [residualVisitCount, timeCount, visitCount_eq_tsum]
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases h : (Γ.1 t = x)
  · simp only [h, ite_true]
    split_ifs <;> simp
  · have hn : ((Γ, x), t) ∉ residualVisitRelation B I := fun hh => h hh.2.2
    simp only [h, hn, ite_false, le_refl]
theorem residualToll_deleted_le (B : Set X) (I : Set PathTime)
    (m : X → ℝ≥0∞) (P : Set X) (Γ : TaggedPath X) :
    residualToll B I (deletedWeight P m) Γ ≤
      ∑' x : support m, if x.val ∈ P then 0 else m x.val * visitCount Γ.1 x.val := by
  rw [residualToll_eq_visits]
  have he : (∑' x, deletedWeight P m x * residualVisitCount B I Γ x) =
      ∑' x : support m, deletedWeight P m x.val * residualVisitCount B I Γ x.val := by
    symm
    apply tsum_subtype_eq_of_support_subset
      (f := fun x : X => deletedWeight P m x * residualVisitCount B I Γ x)
    intro x hx
    by_contra hn
    have hz : m x = 0 := notMem_support.mp hn
    simp [deletedWeight, hz] at hx
  rw [he]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x.val ∈ P
  · simp [deletedWeight, hx]
  · simpa only [deletedWeight, hx, ite_false] using
      mul_le_mul' (le_refl (m x.val)) (residualVisitCount_le_visitCount B I Γ x.val)
theorem residual_incidence_envelope_null {Z : Type*} [MeasurableSpace Z]
    (B : Set X) (I : Set PathTime) (R : Set (Z × X)) (ν : Measure Z)
    (m : X → ℝ≥0∞) (hm : (support m).Countable) (P : ℕ → Set X)
    (hcover : ∀ x ∈ support m, ∀ᶠ n in atTop, x ∈ P n)
    (Γ : TaggedPath X) (hfinite : boundaryToll Γ.1 m < ∞)
    (hbound : ∀ n, ResidualIncidenceBound B I R (P n) ν m Γ) :
    ν (⋂ n, {z | (Γ, z) ∈ residualIncidence B I R (P n)}) = 0 := by
  let : Countable (support m) := hm.to_subtype
  have ht := tendsto_deleted_series_zero
    (fun x : support m => m x.val * visitCount Γ.1 x.val)
    (by simpa only [← boundaryToll_eq_support] using hfinite.ne)
    (fun n => {x : support m | x.val ∈ P n})
    (fun x => hcover x.val x.property)
  apply le_antisymm _ bot_le
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro n
  exact (measure_mono (iInter_subset _ n)).trans
    ((hbound n).trans (residualToll_deleted_le B I m (P n) Γ))
theorem residual_incidence_null_off_support {Z : Type*} [MeasurableSpace Z]
    (B : Set X) (I : Set PathTime) (R : Set (Z × X)) (ν : Measure Z)
    (m : X → ℝ≥0∞) (hm : (support m).Countable) (P : ℕ → Set X)
    (hP : ∀ n, P n ⊆ support m)
    (hcover : ∀ x ∈ support m, ∀ᶠ n in atTop, x ∈ P n)
    (Γ : TaggedPath X) (hfinite : boundaryToll Γ.1 m < ∞)
    (hbound : ∀ n, ResidualIncidenceBound B I R (P n) ν m Γ) :
    ν {z | ∃ t ∈ residualTimes B Γ, t ∈ I ∧ (z, Γ.1 t) ∈ R ∧
      Γ.1 t ∉ support m} = 0 := by
  let : Countable (support m) := hm.to_subtype
  have ht := tendsto_deleted_series_zero
    (fun x : support m => m x.val * visitCount Γ.1 x.val)
    (by simpa only [← boundaryToll_eq_support] using hfinite.ne)
    (fun n => {x : support m | x.val ∈ P n})
    (fun x => hcover x.val x.property)
  apply le_antisymm _ bot_le
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro n
  apply (measure_mono ?_).trans ((hbound n).trans (residualToll_deleted_le B I m (P n) Γ))
  rintro z ⟨t, ht, hI, hR, hm⟩
  exact ⟨t, ht, hI, hR, fun hp => hm (hP n hp)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CodeResidualAvoidance ===
section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
private def rationalStart : RationalPathTime := ⟨0, by norm_num⟩
private def rationalEnd : RationalPathTime := ⟨1, by norm_num⟩
private theorem rationalStart_eq : rationalStart.toTime = (⊥ : PathTime) := by
  apply Subtype.ext
  norm_num [rationalStart, RationalPathTime.toTime]
private theorem rationalEnd_eq : rationalEnd.toTime = (⊤ : PathTime) := by
  apply Subtype.ext
  norm_num [rationalEnd, RationalPathTime.toTime]
theorem baseCode_prior_bound (d : PathCodeData X Y) (Γ : BasePathCode d) (i n : ℕ) :
    ResidualIncidenceBound d.dust univ pathHitSet (d.priorDeletions i n)
      (d.priorLaws i) (priorHitMass (d.priorLaws i)) Γ.val := by
  have h := Γ.property.1.2.2.1 i n rationalStart rationalEnd
  simpa only [rationalStart_eq, rationalEnd_eq, Icc_bot_top] using h
theorem baseCode_level_bound (d : PathCodeData X Y) (Γ : BasePathCode d) (i n : ℕ) :
    ResidualIncidenceBound d.dust univ (d.levels i) (d.flagDeletions n)
      volume (d.levelWeights i) Γ.val := by
  have h := Γ.property.1.2.2.2.1 i n rationalStart rationalEnd
  simpa only [rationalStart_eq, rationalEnd_eq, Icc_bot_top] using h
variable [BorelSpace X] [SecondCountableTopology X] [BorelSpace C(PathTime, X)]
theorem ae_code_boundaryToll_finite (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (m : X → ℝ≥0∞)
    (hm : (support m).Countable)
    (hweight : countingSquareNorm (fun x : support m => m x.val) < ∞)
    (hvisits : countingSquareNorm
      (fun x : support m => meanVisitCount (codePathLaw d P) x.val) < ∞) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), boundaryToll Γ.val.1 m < ∞ := by
  have h := ae_boundaryToll_finite (codePathLaw d P) m hm hweight hvisits
  exact (ae_map_iff (measurable_codePath d).aemeasurable
    (measurableSet_lt (measurable_boundaryToll hm) measurable_const)).mp h
theorem ae_code_prior_envelope_null (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (i : ℕ)
    (hm : (support (priorHitMass (d.priorLaws i))).Countable)
    (hweight : countingSquareNorm (fun x : support (priorHitMass (d.priorLaws i)) =>
      priorHitMass (d.priorLaws i) x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (priorHitMass (d.priorLaws i)) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hcover : ∀ x ∈ support (priorHitMass (d.priorLaws i)),
      ∀ᶠ n in atTop, x ∈ d.priorDeletions i n) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), (d.priorLaws i)
      (⋂ n, {η | (Γ.val, η) ∈ residualIncidence d.dust univ pathHitSet
        (d.priorDeletions i n)}) = 0 := by
  filter_upwards [ae_code_boundaryToll_finite d P _ hm hweight hvisits] with Γ hΓ
  exact residual_incidence_envelope_null d.dust univ pathHitSet _ _ hm _ hcover
    Γ.val hΓ (baseCode_prior_bound d Γ i)
theorem ae_code_level_envelope_null (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (i : ℕ)
    (hm : (support (d.levelWeights i)).Countable)
    (hweight : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hcover : ∀ x ∈ support (d.levelWeights i),
      ∀ᶠ n in atTop, x ∈ d.flagDeletions n) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), volume
      (⋂ n, {t | (Γ.val, t) ∈ residualIncidence d.dust univ (d.levels i)
        (d.flagDeletions n)}) = 0 := by
  filter_upwards [ae_code_boundaryToll_finite d P _ hm hweight hvisits] with Γ hΓ
  exact residual_incidence_envelope_null d.dust univ (d.levels i) _ _ hm _ hcover
    Γ.val hΓ (baseCode_level_bound d Γ i)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ResidualProductAvoidance ===
section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
theorem ae_no_residual_incidence_of_null_envelopes
    (d : PathCodeData X Y) (hB : IsClosed d.dust)
    (R : Set (Z × X)) (hR : IsClosed R)
    (P : ProbabilityMeasure (BasePathCode d)) (ν : Measure Z) [SFinite ν]
    (F : ℕ → Finset X) (S : Set X) (hFS : ∀ n, (F n : Set X) ⊆ S)
    (hnull : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      ν (⋂ n, {z | (Γ.val, z) ∈ residualIncidence d.dust univ R (F n)}) = 0) :
    ∀ᵐ q ∂((P : Measure (BasePathCode d)).prod ν),
      ∀ t ∈ residualTimes d.dust q.1.val, (q.2, q.1.val.1 t) ∈ R → q.1.val.1 t ∈ S := by
  let E : Set (BasePathCode d × Z) :=
    ⋂ n, {q | (q.1.val, q.2) ∈ residualIncidence d.dust univ R (F n)}
  have hE : MeasurableSet E := by
    apply MeasurableSet.iInter
    intro n
    exact (measurableSet_residualIncidence hB isClosed_univ hR (F n).finite_toSet).preimage
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hzero : ((P : Measure (BasePathCode d)).prod ν) E = 0 := by
    rw [Measure.prod_apply hE]
    calc
      _ = ∫⁻ _Γ, (0 : ℝ≥0∞) ∂(P : Measure (BasePathCode d)) := by
        apply lintegral_congr_ae
        filter_upwards [hnull] with Γ hΓ
        simpa only [E, preimage_iInter, preimage_ofPred_eq, Prod.mk.injEq] using hΓ
      _ = 0 := by simp
  have hae : ∀ᵐ q ∂((P : Measure (BasePathCode d)).prod ν), q ∉ E := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hzero
  filter_upwards [hae] with q hq
  intro t ht hR
  by_contra hS
  apply hq
  apply mem_iInter.mpr
  intro n
  exact ⟨t, ht, mem_univ t, hR, fun h => hS (hFS n h)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PriorResidualContacts ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem ae_later_residual_contact_in_prior_support
    (d e : PathCodeData X Y) (hB : IsClosed e.dust)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    (i : ℕ) (hprior : e.priorLaws i = (codePathLaw d P : Measure C(PathTime, X)))
    (hm : (support (priorHitMass (e.priorLaws i))).Countable)
    (hweight : countingSquareNorm (fun x : support (priorHitMass (e.priorLaws i)) =>
      priorHitMass (e.priorLaws i) x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (priorHitMass (e.priorLaws i)) =>
      meanVisitCount (codePathLaw e Q) x.val) < ∞)
    (hcover : ∀ x ∈ support (priorHitMass (e.priorLaws i)),
      ∀ᶠ n in atTop, x ∈ e.priorDeletions i n)
    (hsub : ∀ n, (e.priorDeletions i n : Set X) ⊆ support (priorHitMass (e.priorLaws i))) :
    ∀ᵐ p ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
      ∀ t ∈ residualTimes e.dust p.2.val, p.2.val.1 t ∈ range p.1.val.1 →
        p.2.val.1 t ∈ support (priorHitMass (e.priorLaws i)) := by
  let : SFinite (e.priorLaws i) := by rw [hprior]; infer_instance
  have hb := ae_no_residual_incidence_of_null_envelopes e hB pathHitSet isClosed_pathHitSet
    Q (e.priorLaws i) (e.priorDeletions i) (support (priorHitMass (e.priorLaws i))) hsub
    (ae_code_prior_envelope_null e Q i hm hweight hvisits hcover)
  have hb' : ∀ᵐ q ∂((Q : Measure (BasePathCode e)).prod
      (codePathLaw d P : Measure C(PathTime, X))),
      ∀ t ∈ residualTimes e.dust q.1.val, (q.2, q.1.val.1 t) ∈ pathHitSet →
        q.1.val.1 t ∈ support (priorHitMass (e.priorLaws i)) := by
    simpa only [hprior] using hb
  have hpath : MeasurePreserving (codePath d) (P : Measure (BasePathCode d))
      (codePathLaw d P : Measure C(PathTime, X)) :=
    ⟨measurable_codePath d, rfl⟩
  have hprod := Measure.measurePreserving_swap.comp
    (hpath.prod (MeasurePreserving.id (Q : Measure (BasePathCode e))))
  exact hprod.quasiMeasurePreserving.ae hb'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.DustPriorContacts ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
public def dustPriorHitMass {X : Type*} [MetricSpace X]
    [MeasurableSpace C(PathTime, X)] (B : Set X) (μ : Measure C(PathTime, X)) : X → ℝ≥0∞ :=
  fun x => if x ∈ B then priorHitMass μ x else 0
theorem support_dustPriorHitMass {X : Type*} [MetricSpace X]
    [MeasurableSpace C(PathTime, X)] (B : Set X) (μ : Measure C(PathTime, X)) :
    support (dustPriorHitMass B μ) = B ∩ support (priorHitMass μ) := by
  ext x
  by_cases hx : x ∈ B <;> simp [dustPriorHitMass, hx]
theorem residualToll_dust_restriction {X : Type*} [MetricSpace X]
    (B I : Set X) (J : Set PathTime) (m : X → ℝ≥0∞) (Γ : TaggedPath X) :
    residualToll B J (deletedWeight I (fun x => if x ∈ B then m x else 0)) Γ =
      residualToll B J (deletedWeight I m) Γ := by
  apply tsum_congr
  intro t
  by_cases ht : t ∈ residualTimes B Γ ∧ t ∈ J
  · have hb : Γ.1 t ∈ B := ht.1.1
    simp only [ht, ite_true, deletedWeight, hb]
  · simp only [ht, ite_false]
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem ae_code_dust_prior_envelope_null (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (i : ℕ)
    (hm : (support (dustPriorHitMass d.dust (d.priorLaws i))).Countable)
    (hweight : countingSquareNorm (fun x : support (dustPriorHitMass d.dust (d.priorLaws i)) =>
      dustPriorHitMass d.dust (d.priorLaws i) x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (dustPriorHitMass d.dust (d.priorLaws i)) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hcover : ∀ x ∈ support (dustPriorHitMass d.dust (d.priorLaws i)),
      ∀ᶠ n in atTop, x ∈ d.priorDeletions i n) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), (d.priorLaws i)
      (⋂ n, {η | (Γ.val, η) ∈ residualIncidence d.dust univ pathHitSet
        (d.priorDeletions i n)}) = 0 := by
  filter_upwards [ae_code_boundaryToll_finite d P _ hm hweight hvisits] with Γ hΓ
  apply residual_incidence_envelope_null d.dust univ pathHitSet _ _ hm _ hcover Γ.val hΓ
  intro n
  change _ ≤ residualToll d.dust univ
    (deletedWeight (d.priorDeletions i n)
      (fun x => if x ∈ d.dust then priorHitMass (d.priorLaws i) x else 0)) Γ.val
  rw [residualToll_dust_restriction]
  exact baseCode_prior_bound d Γ i n
theorem ae_later_residual_contact_in_prior_support_of_dust_bounds
    (d e : PathCodeData X Y) (hB : IsClosed e.dust)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    (i : ℕ) (hprior : e.priorLaws i = (codePathLaw d P : Measure C(PathTime, X)))
    (hm : (support (dustPriorHitMass e.dust (e.priorLaws i))).Countable)
    (hweight : countingSquareNorm (fun x : support (dustPriorHitMass e.dust (e.priorLaws i)) =>
      dustPriorHitMass e.dust (e.priorLaws i) x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (dustPriorHitMass e.dust (e.priorLaws i)) =>
      meanVisitCount (codePathLaw e Q) x.val) < ∞)
    (hcover : ∀ x ∈ support (dustPriorHitMass e.dust (e.priorLaws i)),
      ∀ᶠ n in atTop, x ∈ e.priorDeletions i n)
    (hsub : ∀ n, (e.priorDeletions i n : Set X) ⊆ support (priorHitMass (e.priorLaws i))) :
    ∀ᵐ p ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
      ∀ t ∈ residualTimes e.dust p.2.val, p.2.val.1 t ∈ range p.1.val.1 →
        p.2.val.1 t ∈ support (priorHitMass (e.priorLaws i)) := by
  let : SFinite (e.priorLaws i) := by rw [hprior]; infer_instance
  have hb := ae_no_residual_incidence_of_null_envelopes e hB pathHitSet isClosed_pathHitSet
    Q (e.priorLaws i) (e.priorDeletions i) (support (priorHitMass (e.priorLaws i))) hsub
    (ae_code_dust_prior_envelope_null e Q i hm hweight hvisits hcover)
  have hb' : ∀ᵐ q ∂((Q : Measure (BasePathCode e)).prod
      (codePathLaw d P : Measure C(PathTime, X))),
      ∀ t ∈ residualTimes e.dust q.1.val, (q.2, q.1.val.1 t) ∈ pathHitSet →
        q.1.val.1 t ∈ support (priorHitMass (e.priorLaws i)) := by
    simpa only [hprior] using hb
  have hpath : MeasurePreserving (codePath d) (P : Measure (BasePathCode d))
      (codePathLaw d P : Measure C(PathTime, X)) := ⟨measurable_codePath d, rfl⟩
  exact (Measure.measurePreserving_swap.comp
    (hpath.prod (MeasurePreserving.id (Q : Measure (BasePathCode e))))).quasiMeasurePreserving.ae hb'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PriorLawPresentation ===
section
open Set Function Filter MeasureTheory
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X] [MeasurableSpace C(PathTime, X)]
public structure PriorLawPresentation (B S : Set X) (μ : ℕ → Measure C(PathTime, X)) where
  marks : Set X
  marks_countable : marks.Countable
  marks_dust : marks ⊆ B
  extra_marks : S ⊆ marks
  prior_marks : ∀ i, support (dustPriorHitMass B (μ i)) ⊆ marks
  priorDeletions : ℕ → ℕ → Finset X
  prior_monotone : ∀ i, Monotone (priorDeletions i)
  prior_subset : ∀ i n, (priorDeletions i n : Set X) ⊆ support (priorHitMass (μ i))
  prior_cover : ∀ i x, x ∈ support (priorHitMass (μ i)) →
    ∀ᶠ n in atTop, x ∈ priorDeletions i n
  flagDeletions : ℕ → Finset X
  flag_monotone : Monotone flagDeletions
  flag_subset : ∀ n, (flagDeletions n : Set X) ⊆ S
  flag_cover : ∀ x ∈ S, ∀ᶠ n in atTop, x ∈ flagDeletions n
theorem nonempty_priorLawPresentation (B S : Set X) (μ : ℕ → Measure C(PathTime, X))
    (hS : S.Countable) (hSB : S ⊆ B)
    (hμ : ∀ i, (support (priorHitMass (μ i))).Countable) :
    Nonempty (PriorLawPresentation B S μ) := by
  classical
  let M := S ∪ ⋃ i, support (dustPriorHitMass B (μ i))
  have hM : M.Countable := hS.union (countable_iUnion fun i => by
    rw [support_dustPriorHitMass]
    exact (hμ i).mono inter_subset_right)
  have hMB : M ⊆ B := by
    rintro x (hx | hx)
    · exact hSB hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ((support_dustPriorHitMass B (μ i)) ▸ hi).1
  choose F hFm hFs hFc using fun i => exists_finite_deletions _ (hμ i)
  obtain ⟨L, hLm, hLs, hLc⟩ := exists_finite_deletions S hS
  exact ⟨{
    marks := M
    marks_countable := hM
    marks_dust := hMB
    extra_marks := subset_union_left
    prior_marks := fun i x hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
    priorDeletions := F
    prior_monotone := hFm
    prior_subset := hFs
    prior_cover := hFc
    flagDeletions := L
    flag_monotone := hLm
    flag_subset := hLs
    flag_cover := hLc }⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FiniteHitSquareEnergy ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [MeasurableSpace X] [BorelSpace C(PathTime, X)] in
theorem pathHit_square_tsum_le (μ : ProbabilityMeasure C(PathTime, X))
    (B : Set X) (C : ℝ)
    (hfinite : ∀ F : Finset B, ∑ x ∈ F, pathHitReal μ x.val ^ 2 ≤ C ^ 2) :
    (∑' x : B, pathHitProbability μ x.val ^ 2) ≤ ENNReal.ofReal (C ^ 2) := by
  apply ENNReal.summable.tsum_le_of_sum_le
  intro F
  have he : (∑ x ∈ F, pathHitProbability μ x.val ^ 2) =
      ENNReal.ofReal (∑ x ∈ F, pathHitReal μ x.val ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro x hx
    rw [ENNReal.ofReal_pow (pathHitReal_nonneg μ x.val), pathHitReal,
      ENNReal.ofReal_toReal (ne_of_lt ((pathHitProbability_le_one μ x.val).trans_lt (by simp)))]
  rw [he]
  exact ENNReal.ofReal_le_ofReal (hfinite F)
theorem codeHit_square_tsum_le (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (C : ℝ)
    (hfinite : ∀ F : Finset d.dust,
      ∑ x ∈ F, pathHitReal (codePathLaw d P) x.val ^ 2 ≤ C ^ 2) :
    (∑' x : d.dust, codeHitProbability d P x.val ^ 2) ≤ ENNReal.ofReal (C ^ 2) := by
  simpa only [pathHitProbability_codePathLaw] using
    pathHit_square_tsum_le (codePathLaw d P) d.dust C hfinite
theorem codeHit_square_tsum_restrict {S : Set X}
    (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d)) (C : ℝ)
    (hfinite : ∀ F : Finset d.dust,
      ∑ x ∈ F, pathHitReal (codePathLaw d P) x.val ^ 2 ≤ C ^ 2)
    (hS : S ⊆ d.dust) : (∑' x : S, codeHitProbability d P x.val ^ 2) < ∞ := by
  let f : S → d.dust := fun x => ⟨x.val, hS x.property⟩
  have hf : Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : d.dust => z.val) h)
  exact (ENNReal.tsum_comp_le_tsum_of_injective hf
    (fun x : d.dust => codeHitProbability d P x.val ^ 2)).trans_lt
      ((codeHit_square_tsum_le d P C hfinite).trans_lt ENNReal.ofReal_lt_top)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.DustPriorBudgets ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
omit [MeasurableSpace Y] [BorelSpace Y] [BorelSpace X] [SecondCountableTopology X] in
theorem priorHitMass_codePathLaw (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (x : X) :
    priorHitMass (codePathLaw d P : Measure C(PathTime, X)) x = codeHitProbability d P x :=
  pathHitProbability_codePathLaw d P x
omit [MeasurableSpace Y] [BorelSpace Y] [BorelSpace X] [SecondCountableTopology X] in
theorem dust_prior_weight_norm_finite (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (B : Set X)
    (hhit : (∑' x : B, codeHitProbability d P x.val ^ 2) < ∞) :
    countingSquareNorm (fun x : support (dustPriorHitMass B (codePathLaw d P : Measure _)) =>
      dustPriorHitMass B (codePathLaw d P : Measure _) x.val) < ∞ := by
  let M := support (dustPriorHitMass B (codePathLaw d P : Measure C(PathTime, X)))
  have hMB (x : M) : x.val ∈ B := by
    have hx : x.val ∈ support (dustPriorHitMass B (codePathLaw d P : Measure _)) := x.property
    rw [support_dustPriorHitMass] at hx
    exact hx.1
  let f : M → B := fun x => ⟨x.val, hMB x⟩
  have hf : Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : B => x.val) h)
  have he : (fun x : M => dustPriorHitMass B (codePathLaw d P : Measure _) x.val) =
      (fun x : B => codeHitProbability d P x.val) ∘ f := by
    funext x
    have hx : x.val ∈ B := hMB x
    simp only [dustPriorHitMass, hx, ite_true, priorHitMass_codePathLaw, comp_apply, f]
  rw [he]
  apply (countingSquareNorm_comp_injective _ f hf).trans_lt
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hhit.ne
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem candidate_visit_norm_on_marks (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (M T : Set X) (hTM : T ⊆ M)
    {C : ℝ≥0∞}
    (hb : CountableSquareLawBounds (codeVisitWeight d (fun x : M => x.val)) (C ^ 2) P) :
    countingSquareNorm (fun x : T => meanVisitCount (codePathLaw d P) x.val) ≤ C := by
  have hsub : range (fun x : T => x.val) ⊆ range (fun x : M => x.val) := by
    rintro x ⟨t, rfl⟩
    exact ⟨⟨t.val, hTM t.property⟩, rfl⟩
  exact (countingSquareNorm_restrict_range (meanVisitCount (codePathLaw d P))
    (fun x : T => x.val) (fun x : M => x.val) Subtype.val_injective hsub).trans
      (countableSquareLawBounds_visit_norm d P (fun x : M => x.val) hb)
theorem PriorLawPresentation.prior_visit_norm_finite
    {B S : Set X} {μ : ℕ → Measure C(PathTime, X)} (R : PriorLawPresentation B S μ)
    (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    (σ : Measure Y) (τ : Measure LevelTuple) (M N E C : ℝ≥0∞) (hC : C < ∞)
    (hb : CodeLawCandidate d (fun x : R.marks => x.val) σ τ M N E (C ^ 2) P) (i : ℕ) :
    countingSquareNorm (fun x : support (dustPriorHitMass B (μ i)) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞ :=
  (candidate_visit_norm_on_marks d P R.marks _ (R.prior_marks i) hb.2.1).trans_lt hC
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FullHitSupport ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem codeHitProbability_zero_off_dust
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hend : d.target ∉ d.quotientDomain)
    (P : ProbabilityMeasure (BasePathCode d)) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity g)
    (henergy : (∫⁻ x, g x ^ 2 ∂sphericalArea) < ∞)
    (x : Sphere) (hx : x ∉ d.dust) (hxi : x ≠ π OnePoint.infty) :
    codeHitProbability d P x = 0 := by
  let y : d.physicalDomain := d.domainEquiv.symm ⟨x, hBU hx⟩
  have hy : π y.val = x := by
    rw [← he y]
    exact congrArg Subtype.val (d.domainEquiv.apply_symm_apply ⟨x, hBU hx⟩)
  have hyi : y.val ≠ OnePoint.infty := fun h => hxi (hy.symm.trans (congrArg π h))
  cases heq : y.val using OnePoint.rec with
  | infty => exact (hyi heq).elim
  | coe z =>
    have hz : (z : Sphere) ∈ d.physicalDomain := heq ▸ y.property
    have hzx : π (z : Sphere) = x := heq ▸ hy
    rw [← pathHitProbability_codePathLaw, ← hzx]
    exact finite_domain_point_avoided d hU hG π hπ hclosed hsurj hr he hend P g hg hocc henergy z hz
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem countable_full_hit_support {X : Type*} (m : X → ℝ≥0∞) (B : Set X) (p : X)
    (hB : {x | x ∈ B ∧ 0 < m x}.Countable)
    (hz : ∀ x, x ∉ B → x ≠ p → m x = 0) : (support m).Countable := by
  apply (hB.insert p).mono
  intro x hx
  by_cases hxp : x = p
  · exact Or.inl hxp
  · right
    have hxB : x ∈ B := by
      by_contra hn
      exact hx (hz x hn hxp)
    exact ⟨hxB, pos_iff_ne_zero.mpr hx⟩
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem full_hit_square_sum_lt_top {X : Type*} (m : X → ℝ≥0∞) (B : Set X) (p : X)
    (hm : ∀ x, m x ≤ 1) (hB : (∑' x : B, m x.val ^ 2) < ∞)
    (hz : ∀ x, x ∉ B → x ≠ p → m x = 0) : (∑' x, m x ^ 2) < ∞ := by
  classical
  have hbound (x : X) : m x ^ 2 ≤
      (if x ∈ B then m x ^ 2 else 0) + (if x = p then 1 else 0) := by
    by_cases hx : x ∈ B
    · simp only [hx, ite_true]
      exact le_add_right le_rfl
    · by_cases hp : x = p
      · simp only [hx, ite_false]
        simp only [hp, ite_true, zero_add]
        simpa only [hp, one_pow] using pow_le_pow_left' (hm x) 2
      · simp [hx, hp, hz x hx hp]
  have he : (∑' x, if x ∈ B then m x ^ 2 else 0) = ∑' x : B, m x.val ^ 2 := by
    exact (tsum_subtype B (fun x => m x ^ 2)).symm
  apply (ENNReal.tsum_le_tsum hbound).trans_lt
  rw [ENNReal.tsum_add, he]
  have hs : (∑' x : X, if x = p then (1 : ℝ≥0∞) else 0) = 1 := by simp
  rw [hs]
  exact ENNReal.add_lt_top.2 ⟨hB, by simp⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.RecursiveCodeLaw ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public structure RecursiveCodeGeometry (base : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (flags : Set Sphere) where
  data : PathCodeData Sphere Sphere
  physical_eq : data.physicalDomain = base.physicalDomain
  quotient_eq : data.quotientDomain = base.quotientDomain
  dust_eq : data.dust = base.dust
  anchor_eq : data.anchor = base.anchor
  levels_eq : data.levels = base.levels
  weights_eq : data.levelWeights = base.levelWeights
  domain_agrees : ∀ y : data.physicalDomain, (data.domainEquiv y).val = π y.val
  target_dust : data.target ∈ base.dust
  presentation : PriorLawPresentation base.dust flags data.priorLaws
  prior_deletions_eq : data.priorDeletions = presentation.priorDeletions
  flag_deletions_eq : data.flagDeletions = presentation.flagDeletions
public structure RecursiveLawBudgets where
  occupationMass : ℝ≥0∞
  tupleMass : ℝ≥0∞
  energy : ℝ≥0∞
  visitConstant : ℝ≥0∞
  occupationMass_finite : occupationMass < ∞
  energy_finite : energy < ∞
  visitConstant_finite : visitConstant < ∞
public def RecursiveLawWitness (d : PathCodeData Sphere Sphere) (marks : Set Sphere)
    (ω : TupleType → ℝ≥0∞) :=
  Σ budgets : RecursiveLawBudgets, {law : ProbabilityMeasure (BasePathCode d) //
    CodeLawCandidate d (fun x : marks => x.val) sphericalArea (tupleReference ω)
      budgets.occupationMass budgets.tupleMass budgets.energy (budgets.visitConstant ^ 2) law ∧
    ∃ hitConstant : ℝ,
      (∀ F : Finset d.dust,
        ∑ x ∈ F, pathHitReal (codePathLaw d law) x.val ^ 2 ≤ hitConstant ^ 2) ∧
      {x | x ∈ d.dust ∧ 0 < codeHitProbability d law x}.Countable}
namespace RecursiveLawWitness
variable {d : PathCodeData Sphere Sphere} {marks : Set Sphere}
  {ω : TupleType → ℝ≥0∞} (W : RecursiveLawWitness d marks ω)
public abbrev budgets := W.1
public abbrev law := W.2.val
public abbrev candidate := W.2.property.1
public def hitConstant : ℝ := Classical.choose W.2.property.2
theorem finite_hit_tests : ∀ F : Finset d.dust,
    ∑ x ∈ F, pathHitReal (codePathLaw d W.law) x.val ^ 2 ≤ W.hitConstant ^ 2 :=
  (Classical.choose_spec W.2.property.2).1
theorem countable_dust_hits : {x | x ∈ d.dust ∧ 0 < codeHitProbability d W.law x}.Countable :=
  (Classical.choose_spec W.2.property.2).2
end RecursiveLawWitness
public def RecursiveCodeLaw (base : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (flags : Set Sphere) (ω : TupleType → ℝ≥0∞) :=
  Σ geometry : RecursiveCodeGeometry base π flags,
    RecursiveLawWitness geometry.data geometry.presentation.marks ω
namespace RecursiveCodeLaw
variable {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
  (L : RecursiveCodeLaw base π flags ω)
public abbrev geometry := L.1
public abbrev witness := L.2
public abbrev data := L.geometry.data
public abbrev physical_eq := L.geometry.physical_eq
public abbrev quotient_eq := L.geometry.quotient_eq
public abbrev dust_eq := L.geometry.dust_eq
public abbrev anchor_eq := L.geometry.anchor_eq
public abbrev levels_eq := L.geometry.levels_eq
public abbrev weights_eq := L.geometry.weights_eq
public abbrev domain_agrees := L.geometry.domain_agrees
public abbrev target_dust := L.geometry.target_dust
public abbrev presentation := L.geometry.presentation
public abbrev prior_deletions_eq := L.geometry.prior_deletions_eq
public abbrev flag_deletions_eq := L.geometry.flag_deletions_eq
public abbrev law := L.witness.law
public abbrev candidate := L.witness.candidate
public abbrev hitConstant := L.witness.hitConstant
public abbrev finite_hit_tests := L.witness.finite_hit_tests
public abbrev countable_dust_hits := L.witness.countable_dust_hits
public abbrev occupationMass := L.witness.budgets.occupationMass
public abbrev tupleMass := L.witness.budgets.tupleMass
public abbrev energy := L.witness.budgets.energy
public abbrev visitConstant := L.witness.budgets.visitConstant
public abbrev occupationMass_finite := L.witness.budgets.occupationMass_finite
public abbrev energy_finite := L.witness.budgets.energy_finite
public abbrev visitConstant_finite := L.witness.budgets.visitConstant_finite
public def density : Sphere → ℝ≥0∞ := Classical.choose L.candidate.1.2
theorem density_measurable : Measurable L.density := (Classical.choose_spec L.candidate.1.2).1
theorem occupation_eq : meanCodeOccupation L.data L.law = sphericalArea.withDensity L.density :=
  (Classical.choose_spec L.candidate.1.2).2.1
theorem density_energy_finite : (∫⁻ x, L.density x ^ 2 ∂sphericalArea) < ∞ :=
  (Classical.choose_spec L.candidate.1.2).2.2.trans_lt L.energy_finite
theorem finite_occupation : IsFiniteMeasure (meanCodeOccupation L.data L.law) :=
  ⟨L.candidate.1.1.trans_lt L.occupationMass_finite⟩
variable [BorelSpace C(PathTime, Sphere)]
theorem hit_square_finite : (∑' x : base.dust, codeHitProbability L.data L.law x.val ^ 2) < ∞ := by
  have h := (codeHit_square_tsum_le L.data L.law L.hitConstant L.finite_hit_tests).trans_lt
    ENNReal.ofReal_lt_top
  change (∑' x : L.data.dust, codeHitProbability L.data L.law x.val ^ 2) < ∞ at h
  rw [L.dust_eq] at h
  exact h
omit [BorelSpace C(PathTime, Sphere)] in
theorem tuple_absolutelyContinuous : meanCodeTuple L.data L.law ≪ tupleReference ω := by
  obtain ⟨q, _, hq, _⟩ := L.candidate.2.2.2
  rw [hq]
  exact withDensity_absolutelyContinuous _ _
theorem prior_visit_norm_finite (i : ℕ) :
    countingSquareNorm (fun x : support (dustPriorHitMass base.dust (L.data.priorLaws i)) =>
      meanVisitCount (codePathLaw L.data L.law) x.val) < ∞ :=
  L.presentation.prior_visit_norm_finite L.data L.law sphericalArea (tupleReference ω)
    L.occupationMass L.tupleMass L.energy L.visitConstant L.visitConstant_finite L.candidate i
theorem flag_visit_norm_finite (i : ℕ) (hflags : support (base.levelWeights i) ⊆ flags) :
    countingSquareNorm (fun x : support (base.levelWeights i) =>
      meanVisitCount (codePathLaw L.data L.law) x.val) < ∞ :=
  (candidate_visit_norm_on_marks L.data L.law L.presentation.marks _
    (hflags.trans L.presentation.extra_marks) L.candidate.2.1).trans_lt L.visitConstant_finite
theorem full_hit_support_countable
    (hU : IsOpen base.quotientDomain) (hG : IsOpen base.physicalDomain)
    (hBU : base.dustᶜ ⊆ base.quotientDomain)
    (hdisj : Disjoint base.quotientDomain base.dust)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x)) :
    (support (priorHitMass (codePathLaw L.data L.law : Measure C(PathTime, Sphere)))).Countable := by
  have hz (x : Sphere) (hx : x ∉ L.data.dust) (hi : x ≠ π OnePoint.infty) :
      codeHitProbability L.data L.law x = 0 := by
    apply codeHitProbability_zero_off_dust L.data (by simpa only [L.quotient_eq] using hU)
      (by simpa only [L.physical_eq] using hG)
      (by simpa only [L.dust_eq, L.quotient_eq] using hBU)
      π hπ hclosed hsurj (by simpa only [L.physical_eq] using hr) L.domain_agrees
      (fun ht => disjoint_left.mp hdisj (L.quotient_eq ▸ ht) L.target_dust)
      L.law L.density L.density_measurable L.occupation_eq L.density_energy_finite x hx hi
  have hc := countable_full_hit_support (codeHitProbability L.data L.law) L.data.dust
    (π OnePoint.infty) L.countable_dust_hits hz
  apply hc.mono
  intro x hx
  change priorHitMass (codePathLaw L.data L.law : Measure _) x ≠ 0 at hx
  change codeHitProbability L.data L.law x ≠ 0
  rwa [priorHitMass_codePathLaw] at hx
end RecursiveCodeLaw
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.NullLevelTuples ===
section
open Set Function MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem measurableEmbedding_tupleFiber (i : TupleType) : MeasurableEmbedding (tupleFiber i) := by
  apply (measurable_tupleFiber i).measurableEmbedding
  intro x y h
  have hp : (i.2, x) = (i.2, y) :=
    sigma_mk_injective (β := fun n : ℕ =>
      (Fin (n + 1) → ℕ) × (Fin (n + 1) → UnitAddCircle)) h
  exact congrArg Prod.snd hp
theorem levelTuple_eq_iUnion_fibers (A : Set LevelTuple) :
    A = ⋃ i : TupleType, tupleFiber i '' (tupleFiber i ⁻¹' A) := by
  ext q
  constructor
  · intro hq
    rcases q with ⟨n, l, t⟩
    exact mem_iUnion.mpr ⟨⟨n, l⟩, t, hq, rfl⟩
  · intro h
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp h
    exact ht
theorem measurableSet_levelTuple_of_fibers (A : Set LevelTuple)
    (hA : ∀ i : TupleType, MeasurableSet (tupleFiber i ⁻¹' A)) : MeasurableSet A := by
  rw [levelTuple_eq_iUnion_fibers A]
  exact MeasurableSet.iUnion fun i => (measurableEmbedding_tupleFiber i).measurableSet_image.mpr (hA i)
public def tuplesWithBadLevel (N : ℕ → Set UnitAddCircle) : Set LevelTuple :=
  {q | ∃ j : Fin (q.1 + 1), q.2.2 j ∈ N (q.2.1 j)}
theorem measurableSet_tuplesWithBadLevel (N : ℕ → Set UnitAddCircle)
    (hN : ∀ i, MeasurableSet (N i)) : MeasurableSet (tuplesWithBadLevel N) := by
  apply measurableSet_levelTuple_of_fibers
  intro i
  change MeasurableSet {t : Fin (i.1 + 1) → UnitAddCircle | ∃ j, t j ∈ N (i.2 j)}
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun j => (hN (i.2 j)).preimage (measurable_pi_apply j)
theorem tupleReference_badLevel_null (ω : TupleType → ℝ≥0∞)
    (N : ℕ → Set UnitAddCircle) (hN : ∀ i, MeasurableSet (N i))
    (hzero : ∀ i, volume (N i) = 0) : tupleReference ω (tuplesWithBadLevel N) = 0 := by
  rw [tupleReference_apply ω (measurableSet_tuplesWithBadLevel N hN), ENNReal.tsum_eq_zero]
  intro i
  have he : tupleFiber i ⁻¹' tuplesWithBadLevel N =
      ⋃ j : Fin (i.1 + 1), {t : Fin (i.1 + 1) → UnitAddCircle | t j ∈ N (i.2 j)} := by
    ext t
    simp only [mem_iUnion]
    rfl
  rw [he]
  have hz : volume (⋃ j : Fin (i.1 + 1),
      {t : Fin (i.1 + 1) → UnitAddCircle | t j ∈ N (i.2 j)}) = 0 := by
    apply measure_iUnion_null
    intro j
    exact Measure.pi_eval_preimage_null
      (fun _ : Fin (i.1 + 1) => (volume : Measure UnitAddCircle)) (hzero (i.2 j))
  rw [hz, mul_zero]
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
theorem ae_slots_zero_on_null_tuples (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (τ : Measure LevelTuple)
    (hτ : meanCodeTuple d P ≪ τ) (A : Set LevelTuple) (hA : MeasurableSet A)
    (hz : τ A = 0) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ k, slotTupleMeasure (Γ.val.2 k) A = 0 := by
  apply ae_all_iff.mpr
  intro k
  have h := slotLaw_absolutelyContinuous d P τ hτ k hz
  rw [slotLaw_apply d P k hA] at h
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp
    (measurable_baseCodeSlot d k))).mp h
theorem no_tag_level_in_null_set (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (ω : TupleType → ℝ≥0∞)
    (hτ : meanCodeTuple d P ≪ tupleReference ω)
    (N : ℕ → Set UnitAddCircle) (hN : ∀ i, MeasurableSet (N i))
    (hzero : ∀ i, volume (N i) = 0) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)),
      ∀ k q, Γ.val.2 k = Sum.inr q → ∀ j, q.2.2.1 j ∉ N (q.2.1 j) := by
  filter_upwards [ae_slots_zero_on_null_tuples d P (tupleReference ω) hτ
    (tuplesWithBadLevel N) (measurableSet_tuplesWithBadLevel N hN)
    (tupleReference_badLevel_null ω N hN hzero)] with Γ hΓ
  intro k q hq j hj
  have hmem : tagDataTuple q ∈ tuplesWithBadLevel N := ⟨j, hj⟩
  have h := hΓ k
  rw [hq, slotTupleMeasure, Sum.elim_inr,
    Measure.dirac_apply' _ (measurableSet_tuplesWithBadLevel N hN),
    indicator_of_mem hmem, Pi.one_apply] at h
  exact one_ne_zero h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ParametricNullTuples ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {Ω : Type*} [MeasurableSpace Ω]
public def badTupleGraph (N : Ω → ℕ → Set UnitAddCircle) : Set (Ω × LevelTuple) :=
  {q | q.2 ∈ tuplesWithBadLevel (N q.1)}
theorem measurableSet_badTupleGraph (N : Ω → ℕ → Set UnitAddCircle)
    (hN : ∀ i, MeasurableSet {q : Ω × UnitAddCircle | q.2 ∈ N q.1 i}) :
    MeasurableSet (badTupleGraph N) := by
  let f (i : TupleType) : Ω × (Fin (i.1 + 1) → UnitAddCircle) → Ω × LevelTuple :=
    Prod.map id (tupleFiber i)
  have he : badTupleGraph N = ⋃ i : TupleType, f i '' (f i ⁻¹' badTupleGraph N) := by
    ext q
    constructor
    · intro hq
      rcases q with ⟨ω, n, l, t⟩
      exact mem_iUnion.mpr ⟨⟨n, l⟩, (ω, t), hq, rfl⟩
    · intro h
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp h
      exact hp
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  apply (MeasurableEmbedding.id.prodMap (measurableEmbedding_tupleFiber i)).measurableSet_image.mpr
  change MeasurableSet {q : Ω × (Fin (i.1 + 1) → UnitAddCircle) |
    ∃ j, q.2 j ∈ N q.1 (i.2 j)}
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun j => (hN (i.2 j)).preimage
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
public def badSlotGraph (N : Ω → ℕ → Set UnitAddCircle) : Set (Ω × TagSlot) :=
  {p | ∃ q, p.2 = Sum.inr q ∧ tagDataTuple q ∈ tuplesWithBadLevel (N p.1)}
theorem measurableSet_badSlotGraph (N : Ω → ℕ → Set UnitAddCircle)
    (hN : ∀ i, MeasurableSet {q : Ω × UnitAddCircle | q.2 ∈ N q.1 i}) :
    MeasurableSet (badSlotGraph N) := by
  let : MeasurableSpace TagData := borel TagData
  let : BorelSpace TagData := ⟨rfl⟩
  have he : badSlotGraph N = Prod.map id activeTagSlot ''
      (Prod.map id tagDataTuple ⁻¹' badTupleGraph N) := by
    ext p
    constructor
    · rintro ⟨q, hq, hmem⟩
      exact ⟨(p.1, q), hmem, Prod.ext rfl hq.symm⟩
    · rintro ⟨⟨ω, q⟩, hq, rfl⟩
      exact ⟨q, rfl, hq⟩
  rw [he]
  have hi : Topology.IsOpenEmbedding activeTagSlot :=
    Topology.IsOpenEmbedding.inr
  have hme : MeasurableEmbedding activeTagSlot :=
    Topology.IsOpenEmbedding.measurableEmbedding (α := TagData) (β := TagSlot) hi
  apply (MeasurableEmbedding.id.prodMap hme).measurableSet_image.mpr
  exact (measurableSet_badTupleGraph N hN).preimage
    (measurable_id.prodMap continuous_tagDataTuple.measurable)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ResidualTagAvoidance ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
theorem ae_product_no_bad_tag_level (P : ProbabilityMeasure Ω)
    (d : PathCodeData X Y) (Q : ProbabilityMeasure (BasePathCode d))
    (ω : TupleType → ℝ≥0∞) (hτ : meanCodeTuple d Q ≪ tupleReference ω)
    (N : Ω → ℕ → Set UnitAddCircle)
    (hN : ∀ i, MeasurableSet {q : Ω × UnitAddCircle | q.2 ∈ N q.1 i})
    (hzero : ∀ᵐ a ∂(P : Measure Ω), ∀ i, volume (N a i) = 0) :
    ∀ᵐ p ∂((P : Measure Ω).prod (Q : Measure (BasePathCode d))),
      ∀ k q, p.2.val.2 k = Sum.inr q → ∀ j, q.2.2.1 j ∉ N p.1 (q.2.1 j) := by
  have hall : ∀ k, ∀ᵐ p ∂((P : Measure Ω).prod (Q : Measure (BasePathCode d))),
      (p.1, p.2.val.2 k) ∉ badSlotGraph N := by
    intro k
    let E : Set (Ω × BasePathCode d) := {p | (p.1, p.2.val.2 k) ∈ badSlotGraph N}
    have hE : MeasurableSet E := (measurableSet_badSlotGraph N hN).preimage
      (measurable_fst.prodMk ((measurable_pi_apply k).comp
        (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd))))
    have hz : ((P : Measure Ω).prod (Q : Measure (BasePathCode d))) E = 0 := by
      rw [Measure.prod_apply hE]
      calc
        _ = ∫⁻ _a, (0 : ℝ≥0∞) ∂(P : Measure Ω) := by
          apply lintegral_congr_ae
          filter_upwards [hzero] with a ha
          have hNa : ∀ i, MeasurableSet (N a i) := fun i =>
            (hN i).preimage (measurable_const.prodMk measurable_id)
          have hgood := no_tag_level_in_null_set d Q ω hτ (N a) hNa ha
          have hnot : ∀ᵐ Γ ∂(Q : Measure (BasePathCode d)), Γ ∉ Prod.mk a ⁻¹' E := by
            filter_upwards [hgood] with Γ hΓ
            rintro ⟨q, hq, j, hj⟩
            exact hΓ k q hq j hj
          simpa only [ae_iff, not_not, ofPred_mem_eq] using hnot
        _ = 0 := by simp
    have hnot : ∀ᵐ p ∂((P : Measure Ω).prod (Q : Measure (BasePathCode d))), p ∉ E := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hz
    exact hnot
  filter_upwards [ae_all_iff.mpr hall] with p hp
  intro k q hq j hj
  exact hp k ⟨q, hq, j, hj⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ResidualTagContacts ===
section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem ae_residual_tag_contact_in_flags
    (d e : PathCodeData X Y) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i)) (hle : e.levels = d.levels)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    (ω : TupleType → ℝ≥0∞) (hτ : meanCodeTuple e Q ≪ tupleReference ω)
    (hm : ∀ i, (support (d.levelWeights i)).Countable)
    (hweight : ∀ i, countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞)
    (hvisits : ∀ i, countingSquareNorm (fun x : support (d.levelWeights i) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hcover : ∀ i x, x ∈ support (d.levelWeights i) →
      ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (S : Set X) (hFS : ∀ n, (d.flagDeletions n : Set X) ⊆ S) :
    ∀ᵐ p ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
      ∀ s ∈ residualTimes d.dust p.1.val, ∀ k t,
        tagLeft (p.2.val.2 k) < t → t < tagRight (p.2.val.2 k) →
        p.2.val.1 t = p.1.val.1 s → p.1.val.1 s ∈ S := by
  let N : BasePathCode d → ℕ → Set UnitAddCircle := fun Γ i =>
    ⋂ n, {t | (Γ.val, t) ∈ residualIncidence d.dust univ (d.levels i) (d.flagDeletions n)}
  have hN : ∀ i, MeasurableSet {p : BasePathCode d × UnitAddCircle | p.2 ∈ N p.1 i} := by
    intro i
    simp only [N, mem_iInter, ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    exact (measurableSet_residualIncidence hB isClosed_univ (hH i)
      (d.flagDeletions n).finite_toSet).preimage
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hz : ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ i, volume (N Γ i) = 0 :=
    ae_all_iff.mpr fun i => ae_code_level_envelope_null d P i (hm i)
      (hweight i) (hvisits i) (hcover i)
  filter_upwards [ae_product_no_bad_tag_level P e Q ω hτ N hN hz] with p hp
  intro s hs k t hl hr heq
  by_contra hx
  have hc := (p.2.property.1.2.1 k).2.1 t hl hr
  cases hslot : p.2.val.2 k with
  | inl u =>
    simp only [hslot, tagLeft, Sum.elim_inl] at hl
    exact (not_lt_of_ge le_top) hl
  | inr q =>
    have hactive : ∃ j, (q.2.2.1 j, p.2.val.1 t) ∈ d.levels (q.2.1 j) := by
      rw [hslot] at hc
      simpa only [tagLevelGraph, activeTagLevelGraph, mem_ofPred_eq, hle] using hc
    obtain ⟨j, hj⟩ := hactive
    apply hp k q hslot j
    apply mem_iInter.mpr
    intro n
    exact ⟨s, hs, mem_univ s, heq ▸ hj, fun h => hx (hFS n h)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SlotPairNull ===
section
open Set Filter Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public def activeSlotPairs (E : Set (LevelTuple × LevelTuple)) : Set (TagSlot × TagSlot) :=
  {p | ∃ q r, p.1 = Sum.inr q ∧ p.2 = Sum.inr r ∧ (tagDataTuple q, tagDataTuple r) ∈ E}
theorem measurableSet_activeSlotPairs (E : Set (LevelTuple × LevelTuple))
    (hE : MeasurableSet E) : MeasurableSet (activeSlotPairs E) := by
  let : MeasurableSpace TagData := borel TagData
  let : BorelSpace TagData := ⟨rfl⟩
  have hi : Topology.IsOpenEmbedding activeTagSlot := Topology.IsOpenEmbedding.inr
  have hme : MeasurableEmbedding activeTagSlot :=
    Topology.IsOpenEmbedding.measurableEmbedding (α := TagData) (β := TagSlot) hi
  have he : activeSlotPairs E = Prod.map activeTagSlot activeTagSlot ''
      (Prod.map tagDataTuple tagDataTuple ⁻¹' E) := by
    ext p
    constructor
    · rintro ⟨q, r, hq, hr, hqr⟩
      exact ⟨(q, r), hqr, Prod.ext hq.symm hr.symm⟩
    · rintro ⟨⟨q, r⟩, hqr, rfl⟩
      exact ⟨q, r, rfl, rfl, hqr⟩
  rw [he]
  apply (hme.prodMap hme).measurableSet_image.mpr
  exact hE.preimage (continuous_tagDataTuple.measurable.prodMap continuous_tagDataTuple.measurable)
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
theorem ae_active_slots_avoid (d : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (τ : Measure LevelTuple)
    (hτ : meanCodeTuple d P ≪ τ) (A : Set LevelTuple) (hA : MeasurableSet A)
    (hz : τ A = 0) :
    ∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ∀ k q,
      Γ.val.2 k = Sum.inr q → tagDataTuple q ∉ A := by
  filter_upwards [ae_slots_zero_on_null_tuples d P τ hτ A hA hz] with Γ hΓ
  intro k q hq hmem
  have h := hΓ k
  rw [hq, slotTupleMeasure, Sum.elim_inr, Measure.dirac_apply' _ hA,
    indicator_of_mem hmem, Pi.one_apply] at h
  exact one_ne_zero h
theorem ae_slot_pair_avoids_product_null
    (d e : PathCodeData X Y)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    (τ : Measure LevelTuple) [SFinite τ]
    (hP : meanCodeTuple d P ≪ τ) (hQ : meanCodeTuple e Q ≪ τ)
    (E : Set (LevelTuple × LevelTuple)) (hzero : (τ.prod τ) E = 0) :
    ∀ᵐ p ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
      ∀ k l q r, p.1.val.2 k = Sum.inr q → p.2.val.2 l = Sum.inr r →
        (tagDataTuple q, tagDataTuple r) ∉ E := by
  obtain ⟨E', hEE', hE', hz⟩ := exists_measurable_superset_of_null hzero
  let A : Set LevelTuple := {t | τ (Prod.mk t ⁻¹' E') ≠ 0}
  have hA : MeasurableSet A := ((measurable_measure_prodMk_left hE')
    (measurableSet_singleton 0)).compl
  have hzA : τ A = 0 := by
    have h := Measure.measure_ae_null_of_prod_null hz
    change ∀ᵐ t ∂τ, τ (Prod.mk t ⁻¹' E') = 0 at h
    exact ae_iff.mp h
  have hfirst := ae_active_slots_avoid d P τ hP A hA hzA
  have hpair (k l : ℕ) :
      ∀ᵐ p ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
        (p.1.val.2 k, p.2.val.2 l) ∉ activeSlotPairs E' := by
    have hmeas : MeasurableSet {p : BasePathCode d × BasePathCode e |
        (p.1.val.2 k, p.2.val.2 l) ∉ activeSlotPairs E'} :=
      (measurableSet_activeSlotPairs E' hE').compl.preimage
        (((measurable_pi_apply k).comp (measurable_snd.comp
          (measurable_subtype_coe.comp measurable_fst))).prodMk
        ((measurable_pi_apply l).comp (measurable_snd.comp
          (measurable_subtype_coe.comp measurable_snd))))
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    filter_upwards [hfirst] with Γ hΓ
    cases hslot : Γ.val.2 k with
    | inl a =>
      apply Eventually.of_forall
      intro Δ h
      obtain ⟨q, r, hq, _, _⟩ := h
      change (Sum.inl a : TagSlot) = Sum.inr q at hq
      cases hq
    | inr q =>
      have hsec : τ (Prod.mk (tagDataTuple q) ⁻¹' E') = 0 := by
        exact not_ne_iff.mp (hΓ k q hslot)
      filter_upwards [ae_active_slots_avoid e Q τ hQ _
        (hE'.preimage (measurable_const.prodMk measurable_id)) hsec] with Δ hΔ
      rintro ⟨q', r, hq', hr, hqr⟩
      have hqq' : q = q' := Sum.inr.inj hq'
      subst q'
      exact hΔ l r hr hqr
  have hall := ae_all_iff.mpr fun k => ae_all_iff.mpr (hpair k)
  filter_upwards [hall] with p hp
  intro k l q r hq hr hmem
  exact hp k l ⟨q, r, hq, hr, hEE' hmem⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.TupleProductNull ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem tupleReference_product_null (ω : TupleType → ℝ≥0∞)
    (E : Set (LevelTuple × LevelTuple))
    (hE : ∀ i j : TupleType,
      ((volume : Measure (Fin (i.1 + 1) → UnitAddCircle)).prod
        (volume : Measure (Fin (j.1 + 1) → UnitAddCircle)))
        (Prod.map (tupleFiber i) (tupleFiber j) ⁻¹' E) = 0) :
    ((tupleReference ω).prod (tupleReference ω)) E = 0 := by
  rw [tupleReference, Measure.prod_sum, Measure.sum_apply_eq_zero]
  intro p
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_prod_map _ _ (measurable_tupleFiber _) (measurable_tupleFiber _),
    ((measurableEmbedding_tupleFiber _).prodMap
      (measurableEmbedding_tupleFiber _)).map_apply]
  rw [hE, mul_zero, mul_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TuplePairCompatibility ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩
variable {X : Type*} [TopologicalSpace X]
public def TuplePairCompatible (H : ℕ → Set (UnitAddCircle × X)) (F : Set X)
    (q r : LevelTuple) : Prop :=
  (∀ i j, q.2.1 i = r.2.1 j → q.2.2 i ≠ r.2.2 j) ∧
  (∀ j (A : Finset (Fin (q.1 + 1))), (∀ k ∈ A, q.2.1 k < r.2.1 j) →
    ∀ x ∈ F, (r.2.2 j, x) ∈ H (r.2.1 j) →
      ¬ (connectedComponentIn (⋃ k ∈ A, {y | (q.2.2 k, y) ∈ H (q.2.1 k)}) x).Nontrivial) ∧
  (∀ i (A : Finset (Fin (r.1 + 1))), (∀ k ∈ A, r.2.1 k < q.2.1 i) →
    ∀ x ∈ F, (q.2.2 i, x) ∈ H (q.2.1 i) →
      ¬ (connectedComponentIn (⋃ k ∈ A, {y | (r.2.2 k, y) ∈ H (r.2.1 k)}) x).Nontrivial)
theorem ae_torus_pair_distinct {n m : ℕ} :
    ∀ᵐ p ∂((volume : Measure (Fin n → UnitAddCircle)).prod
      (volume : Measure (Fin m → UnitAddCircle))), ∀ i j, p.1 i ≠ p.2 j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  have hd : ((volume : Measure UnitAddCircle).prod volume)
      {p : UnitAddCircle × UnitAddCircle | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have hz : (volume : Measure UnitAddCircle) {0} = 0 := by
      simpa only [image_singleton, AddCircle.coe_zero] using
        (volume_addCircle_image_eq_zero (A := {(0 : ℝ)}) (measure_singleton 0))
    simp [hz]
  have hp := (measurePreserving_eval (fun _ : Fin n => (volume : Measure UnitAddCircle)) i).prod
    (measurePreserving_eval (fun _ : Fin m => (volume : Measure UnitAddCircle)) j)
  have hgood : ∀ᵐ p ∂((volume : Measure UnitAddCircle).prod volume), p.1 ≠ p.2 := by
    rw [ae_iff]
    simpa only [not_not] using hd
  exact hp.quasiMeasurePreserving.ae hgood
theorem tupleReference_pair_incompatible_null
    (H : ℕ → Set (UnitAddCircle × X)) (F : Set X)
    (hP : OrderedLevelNullCompatibility H F) (ω : TupleType → ℝ≥0∞) :
    ((tupleReference ω).prod (tupleReference ω))
      {p | ¬ TuplePairCompatible H F p.1 p.2} = 0 := by
  apply tupleReference_product_null
  intro i j
  have hleft := ae_finite_tuple_ordered_compatibility H F hP i.2 j.2
  have hright := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (ae_finite_tuple_ordered_compatibility H F hP j.2 i.2)
  have hall : ∀ᵐ p ∂((volume : Measure (Fin (i.1 + 1) → UnitAddCircle)).prod
      (volume : Measure (Fin (j.1 + 1) → UnitAddCircle))),
      TuplePairCompatible H F (tupleFiber i p.1) (tupleFiber j p.2) := by
    filter_upwards [ae_torus_pair_distinct, hleft, hright] with p hp hl hr
    exact ⟨fun a b _ => hp a b, hl, hr⟩
  exact ae_iff.mp hall
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TagComponents ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X] [T2Space X]
omit [T2Space X] in
theorem nontrivial_component_of_tag (γ : C(PathTime, X)) (s : TagSlot)
    (hshape : (γ, s) ∈ validTagShape) (A : Set X)
    (hcontain : ∀ t, tagLeft s < t → t < tagRight s → γ t ∈ A)
    (t : PathTime) (hl : tagLeft s < t) (hr : t < tagRight s) :
    (connectedComponentIn A (γ t)).Nontrivial := by
  have hnonconstant : (γ, s) ∈ nonconstantTagSegment := by
    rcases hshape with h | h
    · obtain ⟨u, hu⟩ := h
      change Sum.inl u = s at hu
      rw [← hu] at hl
      exact (not_lt_of_ge le_top hl).elim
    · exact h
  obtain ⟨a, b, ha, ha', hb, hb', hab⟩ := hnonconstant
  have hconn : IsPreconnected (γ '' Ioo (tagLeft s) (tagRight s)) :=
    isPreconnected_Ioo.image γ γ.continuous.continuousOn
  have hsub : γ '' Ioo (tagLeft s) (tagRight s) ⊆ A := by
    rintro x ⟨u, hu, rfl⟩
    exact hcontain u hu.1 hu.2
  have hcc := hconn.subset_connectedComponentIn (mem_image_of_mem γ ⟨hl, hr⟩) hsub
  exact ⟨γ a, hcc (mem_image_of_mem γ ⟨ha, ha'⟩),
    γ b, hcc (mem_image_of_mem γ ⟨hb, hb'⟩), hab⟩
omit [T2Space X] in
theorem active_tag_nontrivial_component
    (H : ℕ → Set (UnitAddCircle × X)) (γ : C(PathTime, X)) (q : TagData)
    (hshape : (γ, Sum.inr q) ∈ validTagShape)
    (hcontain : (γ, Sum.inr q) ∈ tagContainment H)
    (t : PathTime) (hl : tagLeft (Sum.inr q) < t) (hr : t < tagRight (Sum.inr q)) :
    (connectedComponentIn (⋃ j : Fin (q.1 + 1), {x | (q.2.2.1 j, x) ∈ H (q.2.1 j)})
      (γ t)).Nontrivial := by
  apply nontrivial_component_of_tag γ (Sum.inr q) hshape _ _ t hl hr
  intro u hu hu'
  exact mem_iUnion.mpr (hcontain u hu hu')
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TagPairTopology ===
section
open Set Function
open scoped Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
theorem tag_impossible_below_compatible_level
    (H : ℕ → Set (UnitAddCircle × X)) (hH : ∀ i, IsClosed (H i))
    (γ : C(PathTime, X)) (q : TagData)
    (hshape : (γ, Sum.inr q) ∈ validTagShape)
    (hcontain : (γ, Sum.inr q) ∈ tagContainment H)
    (t : PathTime) (hl : tagLeft (Sum.inr q) < t) (hr : t < tagRight (Sum.inr q))
    (j : ℕ)
    (hbelow : ∀ k, (q.2.2.1 k, γ t) ∈ H (q.2.1 k) → q.2.1 k < j)
    (hcompat : ∀ A : Finset (Fin (q.1 + 1)), (∀ k ∈ A, q.2.1 k < j) →
      ¬ (connectedComponentIn (⋃ k ∈ A, {x | (q.2.2.1 k, x) ∈ H (q.2.1 k)})
        (γ t)).Nontrivial) : False := by
  let L : Fin (q.1 + 1) → Set X := fun k => {x | (q.2.2.1 k, x) ∈ H (q.2.1 k)}
  let A : Finset (Fin (q.1 + 1)) := Finset.univ.filter (fun k => γ t ∈ L k)
  have hx : γ t ∈ ⋃ k, L k := mem_iUnion.mpr (hcontain t hl hr)
  have hxA : γ t ∈ ⋃ k ∈ A, L k := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, hk⟩
  have he : (⋃ k ∈ (Finset.univ : Finset (Fin (q.1 + 1))),
      ⋃ (_ : γ t ∈ L k), L k) = ⋃ k ∈ A, L k := by
    ext x
    simp only [mem_iUnion, exists_prop, Finset.mem_univ, true_and, A, Finset.mem_filter]
  have hsmall : connectedComponentIn (⋃ k ∈ A, L k) (γ t) = {γ t} :=
    (Set.not_nontrivial_iff.mp (hcompat A (fun k hk =>
      hbelow k (Finset.mem_filter.mp hk).2))).eq_singleton_of_mem (mem_connectedComponentIn hxA)
  have hsingle : connectedComponentIn (⋃ k, L k) (γ t) = {γ t} := by
    have h := component_finite_union_eq_singleton Finset.univ L
      (fun k _ => (hH _).preimage (continuous_const.prodMk continuous_id))
      (by simpa only [Finset.mem_univ, iUnion_true] using hx)
      (by rw [he]; exact hsmall)
    simpa only [Finset.mem_univ, iUnion_true] using h
  have hn := active_tag_nontrivial_component H γ q hshape hcontain t hl hr
  rw [hsingle] at hn
  exact Set.not_nontrivial_singleton hn
theorem incompatible_tag_pair_at_point
    (H : ℕ → Set (UnitAddCircle × X)) (hH : ∀ i, IsClosed (H i))
    (γ δ : C(PathTime, X)) (q r : TagData)
    (hqshape : (γ, Sum.inr q) ∈ validTagShape)
    (hrshape : (δ, Sum.inr r) ∈ validTagShape)
    (hqcontain : (γ, Sum.inr q) ∈ tagContainment H)
    (hrcontain : (δ, Sum.inr r) ∈ tagContainment H)
    (t u : PathTime) (htl : tagLeft (Sum.inr q) < t) (htr : t < tagRight (Sum.inr q))
    (hul : tagLeft (Sum.inr r) < u) (hur : u < tagRight (Sum.inr r))
    (heq : δ u = γ t)
    (hunique : ∀ i a b, (a, γ t) ∈ H i → (b, γ t) ∈ H i → a = b)
    (hcross : ∀ i j, q.2.1 i = r.2.1 j → q.2.2.1 i ≠ r.2.2.1 j)
    (hleft : ∀ j, (r.2.2.1 j, γ t) ∈ H (r.2.1 j) →
      ∀ A : Finset (Fin (q.1 + 1)), (∀ k ∈ A, q.2.1 k < r.2.1 j) →
        ¬ (connectedComponentIn (⋃ k ∈ A, {x | (q.2.2.1 k, x) ∈ H (q.2.1 k)})
          (γ t)).Nontrivial)
    (hright : ∀ i, (q.2.2.1 i, δ u) ∈ H (q.2.1 i) →
      ∀ A : Finset (Fin (r.1 + 1)), (∀ k ∈ A, r.2.1 k < q.2.1 i) →
        ¬ (connectedComponentIn (⋃ k ∈ A, {x | (r.2.2.1 k, x) ∈ H (r.2.1 k)})
          (δ u)).Nontrivial) : False := by
  let L := Finset.univ.filter (fun i : Fin (q.1 + 1) => (q.2.2.1 i, γ t) ∈ H (q.2.1 i))
  let R := Finset.univ.filter (fun j : Fin (r.1 + 1) => (r.2.2.1 j, γ t) ∈ H (r.2.1 j))
  have hL : L.Nonempty := by
    obtain ⟨i, hi⟩ := hqcontain t htl htr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hR : R.Nonempty := by
    have hr' : ∃ j, (r.2.2.1 j, γ t) ∈ H (r.2.1 j) := by
      simpa only [heq, tagLevelGraph, activeTagLevelGraph, mem_ofPred_eq] using hrcontain u hul hur
    obtain ⟨j, hj⟩ := hr'
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨i, hi, hmaxi⟩ := L.exists_max_image q.2.1 hL
  obtain ⟨j, hj, hmaxj⟩ := R.exists_max_image r.2.1 hR
  have hqi : (q.2.2.1 i, γ t) ∈ H (q.2.1 i) := (Finset.mem_filter.mp hi).2
  have hrj : (r.2.2.1 j, γ t) ∈ H (r.2.1 j) := (Finset.mem_filter.mp hj).2
  rcases lt_trichotomy (q.2.1 i) (r.2.1 j) with hlt | he | hgt
  · apply tag_impossible_below_compatible_level H hH γ q hqshape hqcontain t htl htr
      (r.2.1 j) _ (hleft j hrj)
    intro k hk
    exact (hmaxi k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)).trans_lt hlt
  · exact hcross i j he (hunique (q.2.1 i) _ _ hqi (he ▸ hrj))
  · apply tag_impossible_below_compatible_level H hH δ r hrshape hrcontain u hul hur
      (q.2.1 i) _ (hright i (heq ▸ hqi))
    intro k hk
    have hk' : (r.2.2.1 k, γ t) ∈ H (r.2.1 k) := heq ▸ hk
    exact (hmaxj k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)).trans_lt hgt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TagPairAvoidance ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
theorem ae_no_tag_pair_contact
    (d e : PathCodeData X Y) (hle : e.levels = d.levels)
    (hH : ∀ i, IsClosed (d.levels i)) (F : Set X)
    (hP : OrderedLevelNullCompatibility d.levels F)
    (hunique : ∀ x ∈ F, ∀ i a b, (a, x) ∈ d.levels i → (b, x) ∈ d.levels i → a = b)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτP : meanCodeTuple d P ≪ tupleReference ω)
    (hτQ : meanCodeTuple e Q ≪ tupleReference ω) :
    ∀ᵐ p ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
      ∀ k l t u, tagLeft (p.1.val.2 k) < t → t < tagRight (p.1.val.2 k) →
        tagLeft (p.2.val.2 l) < u → u < tagRight (p.2.val.2 l) →
        p.1.val.1 t ∈ F → p.2.val.1 u ≠ p.1.val.1 t := by
  have hnull := tupleReference_pair_incompatible_null d.levels F hP ω
  filter_upwards [ae_slot_pair_avoids_product_null d e P Q (tupleReference ω) hτP hτQ
    {p | ¬ TuplePairCompatible d.levels F p.1 p.2} hnull] with p hp
  intro k l t u htl htr hul hur hx heq
  cases hq : p.1.val.2 k with
  | inl a =>
    simp only [hq, tagLeft, Sum.elim_inl] at htl
    exact not_lt_of_ge le_top htl
  | inr q =>
    cases hr : p.2.val.2 l with
    | inl a =>
      simp only [hr, tagLeft, Sum.elim_inl] at hul
      exact not_lt_of_ge le_top hul
    | inr r =>
      have hc : TuplePairCompatible d.levels F (tagDataTuple q) (tagDataTuple r) :=
        not_not.mp (hp k l q r hq hr)
      have hrc : (p.2.val.1, (Sum.inr r : TagSlot)) ∈ tagContainment d.levels := by
        rw [← hle]
        exact hr ▸ (p.2.property.1.2.1 l).2.1
      apply incompatible_tag_pair_at_point d.levels hH p.1.val.1 p.2.val.1 q r
        (hq ▸ (p.1.property.1.2.1 k).1) (hr ▸ (p.2.property.1.2.1 l).1)
        (hq ▸ (p.1.property.1.2.1 k).2.1)
        hrc
        t u (hq ▸ htl) (hq ▸ htr) (hr ▸ hul) (hr ▸ hur) heq
        (hunique _ hx) hc.1
      · intro j hj A hA
        exact hc.2.1 j A hA _ hx hj
      · intro i hi A hA
        exact hc.2.2 i A hA _ (heq ▸ hx) hi
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.DustBoundDiffuseIntersections ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
private theorem tag_interval_of_not_residual {X : Type*} [TopologicalSpace X]
    (B : Set X) (Γ : TaggedPath X) (t : PathTime) (ht : Γ.1 t ∈ B)
    (hres : t ∉ residualTimes B Γ) :
    ∃ k, tagLeft (Γ.2 k) < t ∧ t < tagRight (Γ.2 k) := by
  by_contra h
  apply hres
  refine ⟨ht, ?_⟩
  intro k
  by_cases hl : t ≤ tagLeft (Γ.2 k)
  · exact Or.inl hl
  · right
    by_contra hr
    exact h ⟨k, lt_of_not_ge hl, lt_of_not_ge hr⟩
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem ae_diffuse_dust_intersections_of_dust_bounds
    (d e : PathCodeData X Y) (hB : IsClosed d.dust) (hde : e.dust = d.dust)
    (hH : ∀ i, IsClosed (d.levels i)) (hle : e.levels = d.levels)
    (P : ProbabilityMeasure (BasePathCode d)) (Q : ProbabilityMeasure (BasePathCode e))
    (i : ℕ) (hprior : e.priorLaws i = (codePathLaw d P : Measure C(PathTime, X)))
    (hm : (support (dustPriorHitMass e.dust (e.priorLaws i))).Countable)
    (hweight : countingSquareNorm (fun x : support (dustPriorHitMass e.dust (e.priorLaws i)) =>
      dustPriorHitMass e.dust (e.priorLaws i) x.val) < ∞)
    (hvisits : countingSquareNorm (fun x : support (dustPriorHitMass e.dust (e.priorLaws i)) =>
      meanVisitCount (codePathLaw e Q) x.val) < ∞)
    (hcover : ∀ x ∈ support (dustPriorHitMass e.dust (e.priorLaws i)),
      ∀ᶠ n in atTop, x ∈ e.priorDeletions i n)
    (hsub : ∀ n, (e.priorDeletions i n : Set X) ⊆ support (priorHitMass (e.priorLaws i)))
    (S : Set X) (hFS : ∀ n, (d.flagDeletions n : Set X) ⊆ S)
    (hmlevel : ∀ j, (support (d.levelWeights j)).Countable)
    (hwlevel : ∀ j, countingSquareNorm (fun x : support (d.levelWeights j) =>
      d.levelWeights j x.val) < ∞)
    (hvlevel : ∀ j, countingSquareNorm (fun x : support (d.levelWeights j) =>
      meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hflagcover : ∀ j x, x ∈ support (d.levelWeights j) →
      ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hcompat : OrderedLevelNullCompatibility d.levels (d.dust \ S))
    (hunique : ∀ x ∈ d.dust \ S, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτP : meanCodeTuple d P ≪ tupleReference ω)
    (hτQ : meanCodeTuple e Q ≪ tupleReference ω) :
    ∀ᵐ p ∂((P : Measure (BasePathCode d)).prod (Q : Measure (BasePathCode e))),
      range p.1.val.1 ∩ range p.2.val.1 ∩ d.dust ⊆
        S ∪ support (priorHitMass (e.priorLaws i)) := by
  have hpriorAE := ae_later_residual_contact_in_prior_support_of_dust_bounds d e (hde ▸ hB)
    P Q i hprior hm hweight hvisits hcover hsub
  have hresAE := ae_residual_tag_contact_in_flags d e hB hH hle P Q ω hτQ
    hmlevel hwlevel hvlevel hflagcover S hFS
  have htagAE := ae_no_tag_pair_contact d e hle hH (d.dust \ S)
    hcompat hunique P Q ω hτP hτQ
  filter_upwards [hpriorAE, hresAE, htagAE] with p hp hr ht
  rintro x ⟨⟨⟨t, htx⟩, ⟨u, hux⟩⟩, hxB⟩
  by_cases hxS : x ∈ S
  · exact Or.inl hxS
  have hnewB : p.2.val.1 u ∈ e.dust := by rw [hux, hde]; exact hxB
  by_cases hnew : u ∈ residualTimes e.dust p.2.val
  · right
    rw [← hux]
    exact hp u hnew ⟨t, htx.trans hux.symm⟩
  obtain ⟨l, hul, hur⟩ := tag_interval_of_not_residual e.dust p.2.val u hnewB hnew
  have holdB : p.1.val.1 t ∈ d.dust := htx ▸ hxB
  by_cases hold : t ∈ residualTimes d.dust p.1.val
  · exact (hxS (htx ▸ hr t hold l u hul hur (hux.trans htx.symm))).elim
  obtain ⟨k, htl, htr⟩ := tag_interval_of_not_residual d.dust p.1.val t holdB hold
  exact (ht k l t u htl htr hul hur ⟨holdB, htx ▸ hxS⟩ (hux.trans htx.symm)).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.RecursiveLawContacts ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem RecursiveCodeLaw.countable_contacts
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {flags : Set Sphere} {ω : TupleType → ℝ≥0∞} [SFinite (tupleReference ω)]
    (L M : RecursiveCodeLaw base π flags ω)
    (hB : IsClosed base.dust) (hflags : flags.Countable)
    (hH : ∀ i, IsClosed (base.levels i))
    (hweights : ∀ i, (∑' x, base.levelWeights i x ^ 2) < ∞)
    (hmarked : ∀ i, support (base.levelWeights i) ⊆ flags)
    (hcompat : OrderedLevelNullCompatibility base.levels (base.dust \ flags))
    (hunique : ∀ x ∈ base.dust \ flags, ∀ j a b,
      (a, x) ∈ base.levels j → (b, x) ∈ base.levels j → a = b)
    (i : ℕ) (hprior : M.data.priorLaws i = (codePathLaw L.data L.law : Measure C(PathTime, Sphere))) :
    ∃ D : Set Sphere, D.Countable ∧
      ∀ᵐ z ∂((L.law : Measure (BasePathCode L.data)).prod
        (M.law : Measure (BasePathCode M.data))),
        range z.1.val.1 ∩ range z.2.val.1 ∩ L.data.dust ⊆ D := by
  have hde : M.data.dust = L.data.dust := M.dust_eq.trans L.dust_eq.symm
  have heq : support (dustPriorHitMass M.data.dust (M.data.priorLaws i)) =
      {x | x ∈ L.data.dust ∧ 0 < codeHitProbability L.data L.law x} := by
    rw [hde, hprior, support_dustPriorHitMass]
    ext x
    simp only [mem_inter_iff, mem_support, priorHitMass_codePathLaw, mem_ofPred_eq,
      pos_iff_ne_zero]
  have hm : (support (dustPriorHitMass M.data.dust (M.data.priorLaws i))).Countable :=
    heq.symm ▸ L.countable_dust_hits
  have hw : countingSquareNorm (fun x : support
      (dustPriorHitMass M.data.dust (M.data.priorLaws i)) =>
        dustPriorHitMass M.data.dust (M.data.priorLaws i) x.val) < ∞ := by
    rw [M.dust_eq, hprior]
    exact dust_prior_weight_norm_finite L.data L.law base.dust L.hit_square_finite
  have hv : countingSquareNorm (fun x : support
      (dustPriorHitMass M.data.dust (M.data.priorLaws i)) =>
        meanVisitCount (codePathLaw M.data M.law) x.val) < ∞ := by
    rw [M.dust_eq]
    exact M.prior_visit_norm_finite i
  have hc : ∀ x ∈ support (dustPriorHitMass M.data.dust (M.data.priorLaws i)),
      ∀ᶠ n in atTop, x ∈ M.data.priorDeletions i n := by
    intro x hx
    rw [support_dustPriorHitMass] at hx
    simpa only [M.prior_deletions_eq] using M.presentation.prior_cover i x hx.2
  have hs : ∀ n, (M.data.priorDeletions i n : Set Sphere) ⊆
      support (priorHitMass (M.data.priorLaws i)) := by
    intro n
    simpa only [M.prior_deletions_eq] using M.presentation.prior_subset i n
  have hf : ∀ n, (L.data.flagDeletions n : Set Sphere) ⊆ flags := by
    intro n
    simpa only [L.flag_deletions_eq] using L.presentation.flag_subset n
  have hlcount (j : ℕ) : (support (L.data.levelWeights j)).Countable := by
    rw [L.weights_eq]
    exact hflags.mono (hmarked j)
  have hlweight (j : ℕ) : countingSquareNorm (fun x : support (L.data.levelWeights j) =>
      L.data.levelWeights j x.val) < ∞ := by
    rw [L.weights_eq]
    apply (countingSquareNorm_comp_injective (base.levelWeights j)
      (fun x : support (base.levelWeights j) => x.val) Subtype.val_injective).trans_lt
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hweights j).ne
  have hlvisit (j : ℕ) : countingSquareNorm (fun x : support (L.data.levelWeights j) =>
      meanVisitCount (codePathLaw L.data L.law) x.val) < ∞ := by
    rw [L.weights_eq]
    exact L.flag_visit_norm_finite j (hmarked j)
  have hlcover : ∀ j x, x ∈ support (L.data.levelWeights j) →
      ∀ᶠ n in atTop, x ∈ L.data.flagDeletions n := by
    intro j x hx
    rw [L.weights_eq] at hx
    simpa only [L.flag_deletions_eq] using L.presentation.flag_cover x (hmarked j hx)
  have hraw := ae_diffuse_dust_intersections_of_dust_bounds L.data M.data
    (by simpa only [L.dust_eq] using hB) hde
    (by simpa only [L.levels_eq] using hH) (M.levels_eq.trans L.levels_eq.symm)
    L.law M.law i hprior hm hw hv hc hs flags hf hlcount hlweight hlvisit hlcover
    (by simpa only [L.levels_eq, L.dust_eq] using hcompat)
    (by simpa only [L.levels_eq, L.dust_eq] using hunique)
    ω L.tuple_absolutelyContinuous M.tuple_absolutelyContinuous
  refine ⟨flags ∪ support (dustPriorHitMass M.data.dust (M.data.priorLaws i)),
    hflags.union hm, ?_⟩
  filter_upwards [hraw] with z hz
  intro x hx
  rcases hz hx with hxf | hxp
  · exact Or.inl hxf
  · right
    rw [support_dustPriorHitMass]
    exact ⟨hde.symm ▸ hx.2, hxp⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CountableRecursiveLaws ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem countable_recursive_code_laws {I : Type*} [LinearOrder I]
    (hcross : UnitDiskAlternatingContinua)
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (base : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdisj : Disjoint base.quotientDomain base.dust) (hBU : base.dustᶜ ⊆ base.quotientDomain)
    (hB : IsClosed base.dust) (hTD : IsTotallyDisconnected base.dust)
    (hE : IsClosed base.anchor) (hEU : base.anchor ⊆ base.quotientDomain)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (hbad : ∀ x ∈ base.physicalDomainᶜ, π x ∈ base.dust)
    (hinf : π OnePoint.infty ∉ base.dust)
    (flags : Set Sphere) (hflags : flags.Countable)
    (hH : ∀ i, IsClosed (base.levels i))
    (hweights : ∀ i, (∑' x, base.levelWeights i x ^ 2) < ∞)
    (hmarked : ∀ i, support (base.levelWeights i) ⊆ flags)
    (hcompat : OrderedLevelNullCompatibility base.levels (base.dust \ flags))
    (hunique : ∀ x ∈ base.dust \ flags, ∀ j a b,
      (a, x) ∈ base.levels j → (b, x) ∈ base.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (L : I → RecursiveCodeLaw base π flags ω)
    (hfinite : ∀ i, (L i).data.target ≠ OnePoint.infty)
    (hinj : Injective (fun i => (L i).data.target))
    (hprior : ∀ i j, i < j → ∃ n,
      (L j).data.priorLaws n = (codePathLaw (L i).data (L i).law : Measure C(PathTime, Sphere))) : Countable I := by
  let : ∀ i, IsFiniteMeasure (meanCodeOccupation (L i).data (L i).law) :=
    fun i => (L i).finite_occupation
  apply countable_quotient_code_laws hcross hcoarea hsard hsch
    base.physicalDomain base.quotientDomain base.dust base.anchor hG hU hdisj hBU hB hTD hE hEU
    π hπ hclosed hsurj hr hbad hinf (fun i => (L i).data)
    (fun i => (L i).physical_eq) (fun i => (L i).quotient_eq)
    (fun i => (L i).dust_eq) (fun i => (L i).anchor_eq)
    (fun i => (L i).domain_agrees) (fun i => ⟨(L i).target_dust, hfinite i⟩) hinj
    (fun i => (L i).law) (fun i => (L i).density) (fun i => (L i).density_measurable)
    (fun i => (L i).occupation_eq) (fun i => (L i).density_energy_finite)
    (fun i => (L i).hit_square_finite)
  intro i j hij
  obtain ⟨n, hn⟩ := hprior i j hij
  exact (L i).countable_contacts (L j) hB hflags hH hweights hmarked hcompat hunique n hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PositiveCountableWeights ===
section
open Function
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem sum_slotWeight_succ : (∑' k, slotWeight (k + 1)) = 1 := by
  simp_rw [Nat.add_comm _ 1, slotWeight_add]
  rw [ENNReal.tsum_mul_left, tsum_slotWeight]
  simpa only [slotWeight, pow_one] using
    (ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num))
theorem exists_positive_summable_weights (D : Type*) [Countable D] :
    ∃ c : D → ℝ≥0∞, (∀ s, 0 < c s) ∧ (∑' s, c s) ≤ 1 := by
  classical
  let := Encodable.ofCountable D
  refine ⟨fun s => slotWeight (Encodable.encode s + 1), fun s => slotWeight_pos _, ?_⟩
  exact (ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective
    (fun k => slotWeight (k + 1))).trans_eq sum_slotWeight_succ
theorem exists_positive_square_summable_weights (D : Type*) [Countable D] :
    ∃ c : D → ℝ≥0∞, (∀ s, 0 < c s) ∧ (∑' s, (c s) ^ 2) ≤ 1 := by
  obtain ⟨c, hc, hsum⟩ := exists_positive_summable_weights D
  refine ⟨c, hc, le_trans (ENNReal.tsum_le_tsum fun s => ?_) hsum⟩
  have hs : c s ≤ 1 := (ENNReal.le_tsum s).trans hsum
  simpa only [pow_two, mul_one] using mul_le_mul' (le_refl (c s)) hs
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CountablePositiveWeights ===
section
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem exists_positive_finite_square_weights (S : Type*) [Countable S] :
    ∃ w : S → ℝ≥0∞, (∀ s, w s ≠ 0) ∧ (∀ s, w s ≠ ∞) ∧
      (∑' s, w s) < ∞ ∧ (∑' s, w s ^ 2) < ∞ := by
  obtain ⟨w, hw, hsum⟩ := exists_positive_summable_weights S
  have hw1 : ∀ s, w s ≤ 1 := fun s => (ENNReal.le_tsum s).trans hsum
  refine ⟨w, fun s => (hw s).ne', fun s => ne_of_lt ((hw1 s).trans_lt (by simp)),
    hsum.trans_lt (by simp), ?_⟩
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (hsum.trans_lt (by simp))
  intro s
  simpa only [pow_two, mul_one] using mul_le_mul' le_rfl (hw1 s)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AllowedPathReversal ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace C(PathTime, X)]
theorem allowedTaggedPath_reversed (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀ n : ℕ, (Fin (n + 1) → ℕ) → Set (Fin (n + 1) → UnitAddCircle))
    (Γ : TaggedPath X) (hΓ : AllowedTaggedPath d ν N Γ)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    AllowedTaggedPath d ν N (reversedTaggedPath Γ) := by
  refine ⟨?_, tagRules_reversed d.levels N Γ hΓ.2.1, ?_, ?_, ?_⟩
  · change physicalDomainLength d.domainEquiv d.basePoint (reversedPath Γ.1) < ∞
    rw [physicalDomainLength_reversed]
    exact hΓ.1
  · apply residualConstraintFamily_reversed d.dust (fun _ => pathHitSet)
      d.priorDeletions d.priorLaws (fun i => priorHitMass (d.priorLaws i)) Γ hΓ.2.2.1
    intro i x
    exact le_rfl
  · exact residualConstraintFamily_reversed d.dust d.levels (fun _ => d.flagDeletions)
      (fun _ => volume) d.levelWeights Γ hΓ.2.2.2.1 hpoint
  · rw [residualImage_reversed]
    exact hΓ.2.2.2.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ReversedBoundaryTolls ===
section
open Set Function
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem boundaryToll_reversed (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    boundaryToll (reversedPath γ) m = boundaryToll γ m := by
  exact unitInterval.symmHomeomorph.toEquiv.tsum_eq (fun t => m (γ t))
theorem preterminalToll_reversed_add_initial (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    preterminalToll (reversedPath γ) m + m (γ ⊥) =
      preterminalToll γ m + m (γ ⊤) := by
  have he : reversedPath γ ⊤ = γ ⊥ := by
    change γ (unitInterval.symm (1 : PathTime)) = γ (0 : PathTime)
    rw [unitInterval.symm_one]
  rw [← he, preterminalToll_add_terminal, boundaryToll_reversed,
    preterminalToll_add_terminal]
theorem preterminalToll_reversed_of_zero_endpoints (γ : C(PathTime, X)) (m : X → ℝ≥0∞)
    (hstart : m (γ ⊥) = 0) (hend : m (γ ⊤) = 0) :
    preterminalToll (reversedPath γ) m = preterminalToll γ m := by
  simpa only [hstart, hend, add_zero] using preterminalToll_reversed_add_initial γ m
theorem interiorToll_reversed (γ : C(PathTime, X)) (m : X → ℝ≥0∞) :
    timeToll (reversedPath γ) (Ioo (⊥ : PathTime) ⊤) m =
      timeToll γ (Ioo (⊥ : PathTime) ⊤) m := by
  have hmap : ∀ s ∈ Ioo (⊥ : PathTime) ⊤, unitInterval.symm s ∈ Ioo (⊥ : PathTime) ⊤ := by
    intro s hs
    constructor
    · change (0 : ℝ) < 1 - (s : ℝ)
      exact sub_pos.mpr hs.2
    · change 1 - (s : ℝ) < (1 : ℝ)
      have hpos : (0 : ℝ) < s := hs.1
      linarith
  have he : unitInterval.symm '' Ioo (⊥ : PathTime) ⊤ = Ioo ⊥ ⊤ := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hmap s hs
    · intro ht
      refine ⟨unitInterval.symm t, ?_, unitInterval.symm_symm t⟩
      exact hmap t ht
  exact (timeToll_image γ unitInterval.symm unitInterval.symm_bijective.injective
    (Ioo (⊥ : PathTime) ⊤) m).symm.trans (congrArg (fun A => timeToll γ A m) he)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ReversedPhysicalOccupation ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
theorem rectifiableOccupationCode_reversed (γ : C(PathTime, Y)) :
    rectifiableOccupationCode (reversedPath γ) = rectifiableOccupationCode γ := by
  have hiff : BoundedVariationOn (reversedPath γ) univ ↔ BoundedVariationOn γ univ := by
    change eVariationOn (reversedPath γ) univ ≠ ∞ ↔ eVariationOn γ univ ≠ ∞
    rw [variation_reversedPath]
  by_cases hγ : BoundedVariationOn γ univ
  · rw [rectifiableOccupationCode_eq (hiff.mpr hγ), rectifiableOccupationCode_eq hγ]
    exact pathOccupation_reversed ⟨γ, hγ⟩
  · simp only [rectifiableOccupationCode, dif_neg hγ, dif_neg (hiff.not.mpr hγ)]
public def reversedFinitePhysicalPath {G : Set Y} {U : Set X} (e : G ≃ₜ U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) : FinitePhysicalPath e y₀ :=
  ⟨reversedPath γ.val, by rw [physicalDomainLength_reversed]; exact γ.property⟩
theorem physicalStageOccupation_reversed {G : Set Y} {U : Set X} (e : G ≃ₜ U) (y₀ : Y)
    (γ : C(PathTime, X)) (n : ℕ) :
    physicalStageOccupation e y₀ n (reversedPath γ) = physicalStageOccupation e y₀ n γ := by
  unfold physicalStageOccupation
  simp_rw [physicalDyadicPath_reversed, rectifiableOccupationCode_reversed]
  exact Equiv.sum_comp (Fin.revPerm (n := 2 ^ n))
    (fun i => rectifiableOccupationCode (physicalDyadicPath e y₀ n i γ))
theorem dyadicPhysicalOccupation_reversed {G : Set Y} {U : Set X} (e : G ≃ₜ U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) :
    dyadicPhysicalOccupation e y₀ (reversedFinitePhysicalPath e y₀ γ) =
      dyadicPhysicalOccupation e y₀ γ := by
  ext S hS
  rw [dyadicPhysicalOccupation_apply e y₀ _ hS, dyadicPhysicalOccupation_apply e y₀ _ hS]
  simp only [reversedFinitePhysicalPath, physicalStageOccupation_reversed]
variable [MeasurableSpace C(PathTime, X)]
public def reversedTaggedPhysicalPath (d : PathCodeData X Y) (Γ : TaggedPhysicalPath d) :
    TaggedPhysicalPath d :=
  (reversedFinitePhysicalPath d.domainEquiv d.basePoint Γ.1, fun k => reversedTag (Γ.2 k))
theorem physicalTollCost_reversed (d : PathCodeData X Y)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (γ : FinitePhysicalPath d.domainEquiv d.basePoint) :
    physicalTollCost d g m (reversedFinitePhysicalPath d.domainEquiv d.basePoint γ) =
      physicalTollCost d g m γ := by
  unfold physicalTollCost
  rw [dyadicPhysicalOccupation_reversed]
  exact congrArg _ (boundaryToll_reversed γ.val m)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedDensityEnergy ===
section
open MeasureTheory
open scoped ENNReal NNReal
namespace CircleDomainRigidity
theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a+b)^2 ≤ 2 * (a^2+b^2) := by
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact_mod_cast (add_sq_le : (a+b)^2 ≤ 2 * (a^2+b^2))
theorem lintegral_add_sq_lt_top_of_bounded
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g h : X → ℝ≥0∞) (hg : Measurable g)
    (hg₂ : (∫⁻x, g x ^ 2 ∂μ) < ∞) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hh : ∀x, h x ≤ C) : (∫⁻x, (g x + h x)^2 ∂μ) < ∞ := by
  have hpoint (x : X) : (g x + h x)^2 ≤ 2 * (g x ^ 2 + C^2) :=
    (ennreal_add_sq_le _ _).trans (mul_le_mul' le_rfl (add_le_add le_rfl (pow_le_pow_left' (hh x) 2)))
  have hbound : (∫⁻x, (g x + h x)^2 ∂μ) ≤ 2 * ((∫⁻x, g x ^ 2 ∂μ) + C^2 * μ Set.univ) := by
    calc
      _ ≤ ∫⁻x, 2 * (g x ^ 2 + C^2) ∂μ := lintegral_mono hpoint
      _ = _ := by
        have hm : Measurable (fun x => g x ^ 2 + C^2) := (hg.pow_const 2).add measurable_const
        rw [lintegral_const_mul 2 hm, lintegral_add_left (hg.pow_const 2), lintegral_const]
  exact hbound.trans_lt (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨hg₂, ENNReal.mul_lt_top (ENNReal.pow_lt_top hC.lt_top) (measure_lt_top μ _)⟩))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactExitPenalty ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_compact_exit_penalty
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (π : Y → X) (hπ : Continuous π)
    (he : ∀y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (O : Set X) (hO : IsOpen O) (hOU : closure O ⊆ d.quotientDomain)
    (A : Set Y) (hA : IsCompact A) (hAO : A ⊆ π ⁻¹' O) :
    ∃h : Y → ℝ≥0∞, ∃C : ℝ≥0∞,
      Measurable h ∧ C ≠ ∞ ∧ (∀y, h y ≤ C) ∧ (∀y ∉ π ⁻¹' O, h y = 0) ∧
      ∀γ : FinitePhysicalPath d.domainEquiv d.basePoint,
        ∀hs : γ.val ⊥ ∈ O, γ.val ⊤ ∉ O →
        (d.domainEquiv.symm ⟨γ.val ⊥, hOU (subset_closure hs)⟩).val ∈ A →
        ∀m : X → ℝ≥0∞, 1 ≤ physicalTollCost d h m γ := by
  have hd : Disjoint A (π ⁻¹' O)ᶜ := Set.disjoint_left.mpr fun _ ha hn => hn (hAO ha)
  obtain ⟨δ, hδ, hsep⟩ := Metric.exists_pos_forall_lt_edist hA (hO.preimage hπ).isClosed_compl hd
  have hδ0 : (δ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hδ.ne'
  let C : ℝ≥0∞ := (δ : ℝ≥0∞)⁻¹
  let h : Y → ℝ≥0∞ := (π ⁻¹' O).indicator (fun _ => C)
  refine ⟨h, C, measurable_const.indicator (hO.preimage hπ).measurableSet,
    ENNReal.inv_ne_top.mpr hδ0, ?_, ?_, ?_⟩
  · intro y
    change (π ⁻¹' O).indicator (fun _ => C) y ≤ C
    by_cases hy : y ∈ π ⁻¹' O
    · exact le_of_eq (Set.indicator_of_mem hy _)
    · rw [Set.indicator_of_notMem hy]
      exact bot_le
  · intro y hy
    exact Set.indicator_of_notMem hy _
  · intro γ hs ht ha m
    exact first_exit_indicator_cost_lower_bound d hU π hπ he O hO hOU A hδ0 (by simp)
      (fun a ha b hb => (hsep a ha b hb).le) γ hs ht ha m
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.GatePenaltyDensity ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_gate_penalty_density
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (F S : Set Sphere) (hF : IsCompact F) (hS : IsOpen S) (hFS : F ⊆ S)
    (hSU : S ⊆ d.quotientDomain)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hg₂ : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞) :
    ∃O : Set Sphere, ∃g₁ : Sphere → ℝ≥0∞,
      IsOpen O ∧ F ⊆ O ∧ closure O ⊆ S ∧ Measurable g₁ ∧
      (∀y, g y ≤ g₁ y) ∧ (∀y, π y ∉ O → g₁ y = g y) ∧
      (∫⁻y, g₁ y ^ 2 ∂sphericalArea) < ∞ ∧
      ∀γ : FinitePhysicalPath d.domainEquiv d.basePoint,
        γ.val ⊥ ∉ O → γ.val ⊤ ∈ F → ∀m : Sphere → ℝ≥0∞,
          1 ≤ physicalTollCost d g₁ m γ := by
  obtain ⟨O, hOo, hFO, hOS⟩ := hF.exists_isOpen_closure_subset (hS.mem_nhdsSet.mpr hFS)
  have hOU : closure O ⊆ d.quotientDomain := hOS.trans hSU
  let A := π ⁻¹' F
  have hA : IsCompact A := (hF.isClosed.preimage hπ).isCompact
  obtain ⟨h, C, hh, hC, hbound, hzero, hpay⟩ := exists_compact_exit_penalty
    d hU π hπ he O hOo hOU A hA (preimage_mono hFO)
  let g₁ : Sphere → ℝ≥0∞ := fun y => g y + h y
  refine ⟨O, g₁, hOo, hFO, hOS, hg.add hh, fun y => le_self_add, ?_, ?_, ?_⟩
  · intro y hy
    change g y + h y = g y
    rw [hzero y hy, add_zero]
  · exact lintegral_add_sq_lt_top_of_bounded sphericalArea g h hg hg₂ C hC hbound
  · intro γ hstart hend m
    let ρ := reversedFinitePhysicalPath d.domainEquiv d.basePoint γ
    have hρ0 : ρ.val ⊥ ∈ O := by
      change reversedPath γ.val ⊥ ∈ O
      rw [reversedPath_zero]
      exact hFO hend
    have hρ1 : ρ.val ⊤ ∉ O := by
      change reversedPath γ.val ⊤ ∉ O
      rwa [reversedPath_one]
    have hρA : (d.domainEquiv.symm ⟨ρ.val ⊥, hOU (subset_closure hρ0)⟩).val ∈ A := by
      change π (d.domainEquiv.symm ⟨ρ.val ⊥, _⟩).val ∈ F
      rw [← he]
      simp only [Homeomorph.apply_symm_apply]
      change reversedPath γ.val ⊥ ∈ F
      rwa [reversedPath_zero]
    have hp := hpay ρ hρ0 hρ1 hρA m
    rw [physicalTollCost_reversed] at hp
    apply hp.trans
    apply add_le_add _ le_rfl
    apply lintegral_mono
    intro y
    change h y ≤ g y + h y
    calc
      h y = 0 + h y := (zero_add _).symm
      _ ≤ g y + h y := add_le_add bot_le le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.GateForbiddenSet ===
section
open Set Function
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def gateForbiddenSet (C K : ℕ → Set X) : Set X := ⋃i, C i \ K i
theorem gateRules_iff_avoids (C K : ℕ → Set X) (γ : C(PathTime, X)) :
    GateRules C K γ ↔ ∀t, γ t ∉ gateForbiddenSet C K := by
  constructor
  · intro h t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact hi.2 (h i t hi.1)
  · intro h i t ht
    by_contra hn
    exact h t (mem_iUnion.mpr ⟨i, ht, hn⟩)
omit [MetricSpace X] in
theorem avoids_gateForbiddenSet_of_avoids_contours
    (C K : ℕ → Set X) {x : X} (h : ∀i, x ∉ C i) : x ∉ gateForbiddenSet C K := by
  intro hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact h i hi.1
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteGateObstacles ===
section
open Set Function
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def finiteGateForbiddenSet (k : ℕ) (C K : ℕ → Set X) : Set X :=
  ⋃i : Fin (k+1), C i.val \ K i.val
theorem isCompact_finiteGateForbiddenSet (k : ℕ) (C K : ℕ → Set X)
    (hC : ∀j ≤ k, IsCompact (C j)) (hK : ∀j ≤ k, IsOpen (K j)) :
    IsCompact (finiteGateForbiddenSet k C K) := by
  apply isCompact_iUnion
  intro i
  exact (hC i.val (by omega)).inter_right (hK i.val (by omega)).isClosed_compl
theorem finiteGateRules_iff_avoids (k : ℕ) (C K : ℕ → Set X) (γ : C(PathTime, X)) :
    (∀j ≤ k, GateRule (C j) (K j) γ) ↔ ∀t, γ t ∉ finiteGateForbiddenSet k C K := by
  constructor
  · intro h t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact hi.2 (h i.val (by omega) t hi.1)
  · intro h j hj t ht
    by_contra hn
    exact h t (mem_iUnion.mpr ⟨⟨j, by omega⟩, ht, hn⟩)
theorem exists_forbidden_hit_of_not_finiteGateRules
    (k : ℕ) (C K : ℕ → Set X) (γ : C(PathTime, X))
    (h : ¬ ∀j ≤ k, GateRule (C j) (K j) γ) :
    ∃t, γ t ∈ finiteGateForbiddenSet k C K := by
  classical
  rw [finiteGateRules_iff_avoids] at h
  simpa only [not_forall, not_not] using h
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.GatePenaltySeparation ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_ungated_half_separation
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (ν : Measure Sphere)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (E H : Set Sphere) (k : ℕ) (C K : ℕ → Set Sphere)
    (hC : ∀j ≤ k, IsCompact (C j)) (hK : ∀j ≤ k, IsOpen (K j))
    (S : Set Sphere) (hS : IsOpen S) (hSU : S ⊆ d.quotientDomain)
    (hFS : finiteGateForbiddenSet k C K ⊆ S) (hES : Disjoint E S)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hg₂ : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞) (m : Sphere → ℝ≥0∞)
    (hgood : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ E → Γ.1.val ⊤ ∈ H → (∀j ≤ k, GateRule (C j) (K j) Γ.1.val) →
      ENNReal.ofReal ((1 : ℝ)/2) ≤ physicalTollCost d g m Γ.1) :
    ∃O : Set Sphere, ∃g₁ : Sphere → ℝ≥0∞,
      IsOpen O ∧ closure O ⊆ S ∧ Measurable g₁ ∧
      (∀y, g y ≤ g₁ y) ∧ (∀y, π y ∉ O → g₁ y = g y) ∧
      (∫⁻y, g₁ y ^ 2 ∂sphericalArea) < ∞ ∧
      ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
        Γ.1.val ⊥ ∈ E → Γ.1.val ⊤ ∈ H →
          ENNReal.ofReal ((1 : ℝ)/2) ≤ physicalTollCost d g₁ m Γ.1 := by
  obtain ⟨O, g₁, hOo, _, hOS, hg₁, hgg₁, hoff, henergy, hpay⟩ :=
    exists_gate_penalty_density d hU π hπ he (finiteGateForbiddenSet k C K) S
      (isCompact_finiteGateForbiddenSet k C K hC hK) hS hFS hSU g hg hg₂
  refine ⟨O, g₁, hOo, hOS, hg₁, hgg₁, hoff, henergy, ?_⟩
  intro Γ hΓ hΓ0 hΓ1
  by_cases hgates : ∀j ≤ k, GateRule (C j) (K j) Γ.1.val
  · apply (hgood Γ hΓ hΓ0 hΓ1 hgates).trans
    exact add_le_add (lintegral_mono hgg₁) le_rfl
  · obtain ⟨t, ht⟩ := exists_forbidden_hit_of_not_finiteGateRules k C K Γ.1.val hgates
    have htpos : (⊥ : PathTime) < t := by
      apply bot_lt_iff_ne_bot.mpr
      intro heq
      exact Set.disjoint_left.mp hES hΓ0 (heq ▸ hFS ht)
    let ρ := affineFinitePhysicalPath d.domainEquiv hU d.basePoint Γ.1 htpos
    have hρ0 : ρ.val ⊥ ∉ O := by
      change Γ.1.val (affinePathTime ⊥ t ⊥) ∉ O
      rw [affinePathTime_zero]
      intro h
      exact Set.disjoint_left.mp hES hΓ0 (hOS (subset_closure h))
    have hρ1 : ρ.val ⊤ ∈ finiteGateForbiddenSet k C K := by
      change Γ.1.val (affinePathTime ⊥ t ⊤) ∈ _
      rwa [affinePathTime_one]
    have hp := hpay ρ hρ0 hρ1 m
    have hwhole : (1 : ℝ≥0∞) ≤ physicalTollCost d g₁ m Γ.1 :=
      hp.trans (physicalTollCost_affine_le d hU Γ.1 htpos g₁ hg₁ m)
    exact (show ENNReal.ofReal ((1 : ℝ)/2) ≤ 1 by norm_num).trans hwhole
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SafeGateNeighborhood ===
section
open Set Function
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
theorem exists_safe_gate_neighborhood
    (U E F : Set X) (hU : IsOpen U) (hE : IsClosed E) (hF : IsCompact F)
    (hFU : F ⊆ U) (hEF : Disjoint E F)
    (f : U → Y) (hf : Continuous f) (Q : Set Y) (hQ : IsClosed Q)
    (hFQ : ∀x : U, x.val ∈ F → f x ∉ Q) :
    ∃S : Set X, IsOpen S ∧ F ⊆ S ∧ closure S ⊆ U ∧
      Disjoint E (closure S) ∧ ∀x : U, x.val ∈ closure S → f x ∉ Q := by
  let V : Set X := Subtype.val '' ((f ⁻¹' Qᶜ) ∩ (Subtype.val ⁻¹' Eᶜ))
  have hVo : IsOpen V := hU.isOpenMap_subtype_val _
    ((hQ.isOpen_compl.preimage hf).inter (hE.isOpen_compl.preimage continuous_subtype_val))
  have hFV : F ⊆ V := by
    intro x hx
    refine ⟨⟨x, hFU hx⟩, ?_, rfl⟩
    exact ⟨hFQ _ hx, fun hxE => Set.disjoint_left.mp hEF hxE hx⟩
  obtain ⟨S, hSo, hFS, hSV⟩ := hF.exists_isOpen_closure_subset (hVo.mem_nhdsSet.mpr hFV)
  refine ⟨S, hSo, hFS, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := hSV hx
    exact y.property
  · apply Set.disjoint_left.mpr
    intro x hxE hxS
    obtain ⟨y, hy, heq⟩ := hSV hxS
    exact hy.2 (heq.symm ▸ hxE)
  · intro x hx
    obtain ⟨y, hy, heq⟩ := hSV hx
    have hyx : y = x := Subtype.ext heq
    exact hyx ▸ hy.1
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.GeometricGatePenalty ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_geometric_gate_penalty
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (ν : Measure Sphere)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (E H : Set Sphere) (hE : IsClosed E) (k : ℕ) (C : ℕ → Set Sphere)
    (hC : ∀j ≤ k, IsCompact (C j)) (hCU : ∀j ≤ k, C j ⊆ d.quotientDomain)
    (hEC : ∀j ≤ k, Disjoint E (C j))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hg₂ : (∫⁻y, g y ^ 2 ∂sphericalArea) < ∞) (m : Sphere → ℝ≥0∞)
    (hgood : ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
      Γ.1.val ⊥ ∈ E → Γ.1.val ⊤ ∈ H →
      (∀j ≤ k, GateRule (C j) (Subtype.val '' (f ⁻¹' W₂)) Γ.1.val) →
      ENNReal.ofReal ((1 : ℝ)/2) ≤ physicalTollCost d g m Γ.1) :
    ∃O : Set Sphere, ∃g₁ : Sphere → ℝ≥0∞,
      IsOpen O ∧ closure O ⊆ d.quotientDomain ∧ Disjoint E (closure O) ∧
      (∀x : d.quotientDomain, x.val ∈ closure O → f x ∉ W₁) ∧
      Measurable g₁ ∧ (∀y, g y ≤ g₁ y) ∧ (∀y, π y ∉ O → g₁ y = g y) ∧
      (∫⁻y, g₁ y ^ 2 ∂sphericalArea) < ∞ ∧
      ∀Γ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (Γ.1.val, Γ.2) →
        Γ.1.val ⊥ ∈ E → Γ.1.val ⊤ ∈ H →
          ENNReal.ofReal ((1 : ℝ)/2) ≤ physicalTollCost d g₁ m Γ.1 := by
  let K : ℕ → Set Sphere := fun _ => Subtype.val '' (f ⁻¹' W₂)
  have hK : ∀j ≤ k, IsOpen (K j) := fun _ _ =>
    hU.isOpenMap_subtype_val _ (hW₂.preimage hf)
  let F := finiteGateForbiddenSet k C K
  have hF : IsCompact F := isCompact_finiteGateForbiddenSet k C K hC hK
  have hFU : F ⊆ d.quotientDomain := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hCU i.val (by omega) hi.1
  have hEF : Disjoint E F := by
    apply Set.disjoint_left.mpr
    intro x hxE hxF
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
    exact Set.disjoint_left.mp (hEC i.val (by omega)) hxE hi.1
  have hFQ (x : d.quotientDomain) (hx : x.val ∈ F) : f x ∉ W₁ := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    intro h
    exact hi.2 ⟨x, hW₁₂ h, rfl⟩
  obtain ⟨S, hSo, hFS, hSU, hES, hSW⟩ := exists_safe_gate_neighborhood
    d.quotientDomain E F hU hE hF hFU hEF f hf W₁ hW₁ hFQ
  obtain ⟨O, g₁, hOo, hOS, hg₁, hgg₁, hoff, henergy, hlower⟩ :=
    exists_ungated_half_separation d hU π hπ he ν N E H k C K hC hK S hSo
      (subset_closure.trans hSU) hFS (hES.mono_right subset_closure) g hg hg₂ m hgood
  exact ⟨O, g₁, hOo, hOS.trans (subset_closure.trans hSU),
    hES.mono_right (hOS.trans subset_closure), fun x hx => hSW x (subset_closure (hOS hx)),
    hg₁, hgg₁, hoff, henergy, hlower⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteChainPotential ===
section
open Set
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} (R : X → X → ℝ≥0∞ → Prop)
public inductive PaidChain : X → X → ℝ≥0∞ → Prop where
  | refl (x : X) : PaidChain x x 0
  | cons {x y z : X} {a b : ℝ≥0∞} :
      R x y a → PaidChain y z b → PaidChain x z (a + b)
namespace PaidChain
variable {R}
theorem single {x y : X} {a : ℝ≥0∞} (h : R x y a) : PaidChain R x y a := by
  simpa using cons h (refl y)
theorem append {x y z : X} {a b : ℝ≥0∞}
    (h : PaidChain R x y a) (k : PaidChain R y z b) : PaidChain R x z (a + b) := by
  induction h with
  | refl => simpa using k
  | cons h _ ih => simpa only [add_assoc] using cons h (ih k)
theorem reverse (hR : ∀ x y a, R x y a → R y x a)
    {x y : X} {a : ℝ≥0∞} (h : PaidChain R x y a) : PaidChain R y x a := by
  induction h with
  | refl x => exact refl x
  | @cons x y z a b h _ ih =>
      simpa only [add_comm] using ih.append (single (hR x y a h))
end PaidChain
public def chainDistance (E : Set X) (y : X) : ℝ≥0∞ :=
  ⨅ (x : X) (_ : x ∈ E) (a : ℝ≥0∞) (_ : PaidChain R x y a), a
theorem chainDistance_le {E : Set X} {x y : X} {a : ℝ≥0∞}
    (hx : x ∈ E) (h : PaidChain R x y a) : chainDistance R E y ≤ a :=
  iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le a (iInf_le_of_le h le_rfl)))
theorem chainDistance_anchor {E : Set X} {x : X} (hx : x ∈ E) :
    chainDistance R E x = 0 :=
  bot_unique (chainDistance_le R hx (PaidChain.refl x))
theorem le_chainDistance {E : Set X} {y : X} {b : ℝ≥0∞}
    (h : ∀ x ∈ E, ∀ a, PaidChain R x y a → b ≤ a) : b ≤ chainDistance R E y :=
  le_iInf fun x => le_iInf fun hx => le_iInf fun a => le_iInf fun ha => h x hx a ha
theorem chainDistance_extend {E : Set X} {x y : X} {a : ℝ≥0∞}
    (h : R x y a) : chainDistance R E y ≤ chainDistance R E x + a := by
  change chainDistance R E y ≤
    (⨅ (z : X) (_ : z ∈ E) (b : ℝ≥0∞) (_ : PaidChain R z x b), b) + a
  simp only [ENNReal.iInf_add]
  refine le_iInf fun z => le_iInf fun hz => le_iInf fun b => le_iInf fun hb => ?_
  exact chainDistance_le R hz (hb.append (PaidChain.single h))
public def chainPotential (E : Set X) (x : X) : ℝ≥0∞ := min 1 (4 * chainDistance R E x)
theorem chainPotential_le_one (E : Set X) (x : X) : chainPotential R E x ≤ 1 := min_le_left _ _
theorem chainPotential_anchor {E : Set X} {x : X} (hx : x ∈ E) :
    chainPotential R E x = 0 := by simp [chainPotential, chainDistance_anchor R hx]
theorem chainPotential_separated {E : Set X} {y : X}
    (h : ∀ x ∈ E, ∀ a, PaidChain R x y a → (1 / 4 : ℝ≥0∞) ≤ a) :
    chainPotential R E y = 1 := by
  apply min_eq_left
  have hd := mul_le_mul' (show (4 : ℝ≥0∞) ≤ 4 from le_rfl) (le_chainDistance R h)
  rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)] at hd
  exact hd
private theorem min_one_add_le (a b : ℝ≥0∞) : min 1 (a + b) ≤ min 1 a + b := by
  by_cases ha : 1 ≤ a
  · rw [min_eq_left ha]
    exact (min_le_left _ _).trans le_self_add
  · rw [min_eq_right (le_of_not_ge ha)]
    exact min_le_right _ _
theorem chainPotential_extend {E : Set X} {x y : X} {a : ℝ≥0∞}
    (h : R x y a) : chainPotential R E y ≤ chainPotential R E x + 4 * a := by
  have hd := mul_le_mul' (show (4 : ℝ≥0∞) ≤ 4 from le_rfl) (chainDistance_extend R (E := E) h)
  rw [mul_add] at hd
  exact (min_le_min_left 1 hd).trans (min_one_add_le _ _)
theorem chainPotential_two_sided (hR : ∀ x y a, R x y a → R y x a)
    {E : Set X} {x y : X} {a : ℝ≥0∞} (h : R x y a) :
    chainPotential R E y ≤ chainPotential R E x + 4 * a ∧
      chainPotential R E x ≤ chainPotential R E y + 4 * a :=
  ⟨chainPotential_extend R h, chainPotential_extend R (hR x y a h)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ChainPotentialOscillation ===
section
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*}
public def realChainPotential (R : X → X → ℝ≥0∞ → Prop) (E : Set X) (x : X) : ℝ :=
  (chainPotential R E x).toReal
theorem chainPotential_ne_top (R : X → X → ℝ≥0∞ → Prop) (E : Set X) (x : X) :
    chainPotential R E x ≠ ∞ :=
  (lt_of_le_of_lt (chainPotential_le_one R E x) (by simp)).ne
theorem realChainPotential_mem_Icc (R : X → X → ℝ≥0∞ → Prop) (E : Set X) (x : X) :
    realChainPotential R E x ∈ Icc 0 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  change (chainPotential R E x).toReal ≤ 1
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) (chainPotential_le_one R E x)
theorem realChainPotential_difference (R : X → X → ℝ≥0∞ → Prop)
    (hR : ∀ x y a, R x y a → R y x a) {E : Set X} {x y : X} {a : ℝ≥0∞}
    (h : R x y a) : ENNReal.ofReal |realChainPotential R E y - realChainPotential R E x| ≤ 4 * a := by
  by_cases ha : a = ∞
  · simp [ha]
  have hcost : (4 : ℝ≥0∞) * a ≠ ∞ := ENNReal.mul_ne_top (by simp) ha
  obtain ⟨hyx, hxy⟩ := chainPotential_two_sided R hR (E := E) h
  have hyxr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨chainPotential_ne_top R E x, hcost⟩) hyx
  have hxyr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨chainPotential_ne_top R E y, hcost⟩) hxy
  rw [ENNReal.toReal_add (chainPotential_ne_top R E x) hcost] at hyxr
  rw [ENNReal.toReal_add (chainPotential_ne_top R E y) hcost] at hxyr
  apply (ENNReal.ofReal_le_iff_le_toReal hcost).mpr
  apply abs_le.mpr
  change -(4 * a).toReal ≤ (chainPotential R E y).toReal - (chainPotential R E x).toReal ∧
    (chainPotential R E y).toReal - (chainPotential R E x).toReal ≤ (4 * a).toReal
  constructor <;> linarith
variable [TopologicalSpace X] [FirstCountableTopology X]
theorem clusterGraph_oscillation_of_neighborhood {G V : Set X} {f : X → ℝ}
    {s : X} {a b : ℝ} {c : ℝ≥0∞} (hV : V ∈ 𝓝 s)
    (hbound : ∀ x ∈ G ∩ V, ∀ y ∈ G ∩ V, ENNReal.ofReal |f x - f y| ≤ c)
    (ha : (s, a) ∈ clusterGraph G f) (hb : (s, b) ∈ clusterGraph G f) :
    ENNReal.ofReal |a - b| ≤ c := by
  obtain ⟨v, hfv, hv⟩ := (mem_clusterGraph_iff_mapClusterPt.mp ha).exists_seq_tendsto
  obtain ⟨w, hfw, hw⟩ := (mem_clusterGraph_iff_mapClusterPt.mp hb).exists_seq_tendsto
  have hvg := (tendsto_nhdsWithin_iff.mp hv).2
  have hwg := (tendsto_nhdsWithin_iff.mp hw).2
  have hvv := (tendsto_nhdsWithin_iff.mp hv).1.eventually hV
  have hwv := (tendsto_nhdsWithin_iff.mp hw).1.eventually hV
  apply le_of_tendsto (ENNReal.tendsto_ofReal ((hfv.sub hfw).abs))
  filter_upwards [hvg, hwg, hvv, hwv] with n hvg hwg hvv hwv
  exact hbound (v n) ⟨hvg, hvv⟩ (w n) ⟨hwg, hwv⟩
theorem clusterGraph_oscillation_of_jumps (R : X → X → ℝ≥0∞ → Prop)
    (hR : ∀ x y a, R x y a → R y x a) (E G : Set X)
    {s : X} {V : ℕ → Set X} (hV : ∀ j, V j ∈ 𝓝 s) (c : ℕ → ℝ≥0∞)
    (hj : ∀ j, ∀ x ∈ G ∩ V j, ∀ y ∈ G ∩ V j, R x y (c j))
    {a b : ℝ} (ha : (s, a) ∈ clusterGraph G (realChainPotential R E))
    (hb : (s, b) ∈ clusterGraph G (realChainPotential R E)) :
    ENNReal.ofReal |a - b| ≤ 4 * limsup c atTop := by
  have hc (j : ℕ) : ENNReal.ofReal |a - b| ≤ 4 * c j :=
    clusterGraph_oscillation_of_neighborhood (hV j)
      (fun x hx y hy => realChainPotential_difference R hR (hj j y hy x hx)) ha hb
  have hl : ENNReal.ofReal |a - b| ≤ limsup (fun j => (4 : ℝ≥0∞) * c j) atTop := by
    apply le_limsup_of_le (h := ?_)
    intro t ht
    obtain ⟨j, hj⟩ := ht.exists
    exact (hc j).trans hj
  have hm := ENNReal.limsup_mul_le' (f := atTop)
    (u := fun _ : ℕ => (4 : ℝ≥0∞)) (v := c)
    (Or.inl (by simp)) (Or.inl (by simp))
  simp only [limsup_const] at hm
  exact hl.trans hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ShrinkingJumpNeighborhoods ===
section
open Set Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem shrinking_thickenings {s : X} {V : ℕ → Set X} {r τ : ℕ → ℝ}
    (hV : ∀ j, V j ⊆ ball s (r j)) (hr : Tendsto r atTop (𝓝 0))
    (hτ : Tendsto τ atTop (𝓝 0)) :
    ∀ W ∈ 𝓝 s, ∀ᶠ j in atTop, thickening (τ j) (V j) ⊆ W := by
  intro W hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  have hsmall : ∀ᶠ j in atTop, r j + τ j < ε := by
    have hsum : Tendsto (fun j => r j + τ j) atTop (𝓝 0) := by simpa using hr.add hτ
    exact hsum.eventually (gt_mem_nhds hε)
  filter_upwards [hsmall] with j hj
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  apply hball
  have hy' : dist y s < r j := hV j hy
  change dist x s < ε
  exact (dist_triangle x y s).trans_lt ((add_lt_add hxy hy').trans_eq (add_comm _ _)) |>.trans hj
theorem shrinking_thickening_toll_limsup {m : X → ℝ≥0∞}
    (hm : (∑' x, m x ^ 2) ≠ ∞) {s : X} {V : ℕ → Set X} {r τ : ℕ → ℝ}
    (hV : ∀ j, V j ⊆ ball s (r j)) (hr : Tendsto r atTop (𝓝 0))
    (hτ : Tendsto τ atTop (𝓝 0)) {ρ : ℕ → ℝ≥0∞} (hρ : Tendsto ρ atTop (𝓝 0)) :
    limsup (fun j => max (ρ j) (neighborhoodTollSup m (thickening (τ j) (V j)))) atTop ≤ m s :=
  shrinking_jump_toll_limsup hm (shrinking_thickenings hV hr hτ) hρ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ChainPotentialBands ===
section
open Set Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem chainPotential_cluster_bound
    (R : X → X → ℝ≥0∞ → Prop) (hR : ∀ x y a, R x y a → R y x a)
    (E G : Set X) {m : X → ℝ≥0∞} (hm : (∑' x, m x ^ 2) ≠ ∞)
    {s : X} {V : ℕ → Set X} (hV : ∀ j, V j ∈ 𝓝 s)
    {r τ : ℕ → ℝ} (hVr : ∀ j, V j ⊆ ball s (r j))
    (hr : Tendsto r atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 0))
    {ρ : ℕ → ℝ≥0∞} (hρ : Tendsto ρ atTop (𝓝 0))
    (hj : ∀ j, ∀ x ∈ G ∩ V j, ∀ y ∈ G ∩ V j,
      R x y (max (ρ j) (neighborhoodTollSup m (thickening (τ j) (V j)))))
    {a b : ℝ} (ha : (s, a) ∈ clusterGraph G (realChainPotential R E))
    (hb : (s, b) ∈ clusterGraph G (realChainPotential R E)) :
    ENNReal.ofReal |a - b| ≤ 4 * m s :=
  (clusterGraph_oscillation_of_jumps R hR E G hV _ hj ha hb).trans
    (mul_le_mul' le_rfl (shrinking_thickening_toll_limsup hm hVr hr hτ hρ))
theorem chainPotential_boundary_band
    (R : X → X → ℝ≥0∞ → Prop) (hR : ∀ x y a, R x y a → R y x a)
    (E G : Set X) {m : X → ℝ≥0∞} (hm : (∑' x, m x ^ 2) ≠ ∞)
    {s : X} (hs : s ∈ closure G) {V : ℕ → Set X} (hV : ∀ j, V j ∈ 𝓝 s)
    {r τ : ℕ → ℝ} (hVr : ∀ j, V j ⊆ ball s (r j))
    (hr : Tendsto r atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 0))
    {ρ : ℕ → ℝ≥0∞} (hρ : Tendsto ρ atTop (𝓝 0))
    (hj : ∀ j, ∀ x ∈ G ∩ V j, ∀ y ∈ G ∩ V j,
      R x y (max (ρ j) (neighborhoodTollSup m (thickening (τ j) (V j))))) :
    ENNReal.ofReal (limsup (realChainPotential R E) (𝓝[G] s) -
      liminf (realChainPotential R E) (𝓝[G] s)) ≤ 4 * m s := by
  let : NeBot (𝓝[G] s) := mem_closure_iff_nhdsWithin_neBot.mp hs
  have he : ∀ᶠ x in 𝓝[G] s, 0 ≤ realChainPotential R E x ∧ realChainPotential R E x ≤ 1 :=
    Eventually.of_forall (realChainPotential_mem_Icc R E)
  have hlo := isBoundedUnder_of_eventually_ge (he.mono fun _ h => h.1)
  have hhi := isBoundedUnder_of_eventually_le (he.mono fun _ h => h.2)
  have ha : (s, limsup (realChainPotential R E) (𝓝[G] s)) ∈
      clusterGraph G (realChainPotential R E) :=
    mem_clusterGraph_iff_mapClusterPt.mpr
      (isGreatest_mapClusterPt_limsup hlo.isCoboundedUnder_le hhi).1
  have hb : (s, liminf (realChainPotential R E) (𝓝[G] s)) ∈
      clusterGraph G (realChainPotential R E) :=
    mem_clusterGraph_iff_mapClusterPt.mpr
      (isLeast_mapClusterPt_liminf hhi.isCoboundedUnder_ge hlo).1
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
    (chainPotential_cluster_bound R hR E G hm hV hVr hr hτ hρ hj ha hb)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BarrierJumpLosses ===
section
noncomputable section
namespace CircleDomainRigidity
public def barrierStageLower (n : ℕ) : ℝ := 7/16 + 1/16 * (1/2)^n
public def barrierStageLoss (n : ℕ) : ℝ := 1/32 * (1/2)^n
@[simp] theorem barrierStageLower_zero : barrierStageLower 0 = 1/2 := by
  norm_num [barrierStageLower]
theorem barrierStageLower_sub_loss (n : ℕ) :
    barrierStageLower n - barrierStageLoss n = barrierStageLower (n+1) := by
  simp only [barrierStageLower, barrierStageLoss, pow_succ]
  ring
theorem barrierStageLoss_pos (n : ℕ) : 0 < barrierStageLoss n := by
  unfold barrierStageLoss
  positivity
theorem barrierStageLoss_lt (n : ℕ) : barrierStageLoss n < barrierStageLower n := by
  have h : (0 : ℝ) < (1/2)^n := pow_pos (by norm_num) _
  unfold barrierStageLoss barrierStageLower
  nlinarith
theorem quarter_lt_barrierStageLower (n : ℕ) : (1 : ℝ)/4 < barrierStageLower n := by
  have h : (0 : ℝ) < (1/2)^n := pow_pos (by norm_num) _
  unfold barrierStageLower
  nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JoinedPaths ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [TopologicalSpace X]
public def joinedPath (γ δ : C(PathTime, X)) (h : γ ⊤ = δ ⊥) : C(PathTime, X) :=
  ((⟨γ, rfl, rfl⟩ : Path (γ ⊥) (γ ⊤)).trans (⟨δ, h.symm, rfl⟩ : Path (γ ⊤) (δ ⊤))).toContinuousMap
theorem joinedPath_first (γ δ : C(PathTime, X)) (h : γ ⊤ = δ ⊥) (s : PathTime) :
    joinedPath γ δ h (affinePathTime ⊥ (collarTime 1) s) = γ s := by
  change ((⟨γ, rfl, rfl⟩ : Path (γ ⊥) (γ ⊤)).trans
    (⟨δ, h.symm, rfl⟩ : Path (γ ⊤) (δ ⊤))) _ = _
  rw [Path.trans_apply]
  have hhalf : (affinePathTime ⊥ (collarTime 1) s : ℝ) ≤ 1/2 := by
    rw [affinePathTime_coe]
    simp only [collarTime, pow_one]
    change ((1:ℝ)/2 - 0) * (s : ℝ) + 0 ≤ 1/2
    nlinarith [s.property.2]
  rw [dif_pos hhalf]
  apply congrArg γ
  apply Subtype.ext
  simp only [affinePathTime_coe, collarTime, pow_one]
  change 2 * ((1/2 - 0) * (s : ℝ) + 0) = (s : ℝ)
  ring
theorem joinedPath_second (γ δ : C(PathTime, X)) (h : γ ⊤ = δ ⊥) (s : PathTime) :
    joinedPath γ δ h (affinePathTime (collarTime 1) ⊤ s) = δ s := by
  change ((⟨γ, rfl, rfl⟩ : Path (γ ⊥) (γ ⊤)).trans
    (⟨δ, h.symm, rfl⟩ : Path (γ ⊤) (δ ⊤))) _ = _
  rw [Path.trans_apply]
  split_ifs with ht
  · have hs : (s : ℝ) = 0 := by
      have hs0 := s.property.1
      have hh : (1 - 1/2) * (s : ℝ) + 1/2 ≤ (1:ℝ)/2 := by
        rw [affinePathTime_coe] at ht
        simpa only [collarTime, pow_one, Set.Icc.coe_top] using ht
      linarith
    have hs' : s = ⊥ := Subtype.ext hs
    subst s
    change γ _ = δ ⊥
    rw [← h]
    apply congrArg γ
    apply Subtype.ext
    simp [affinePathTime_zero, collarTime]
  · apply congrArg δ
    apply Subtype.ext
    simp only [affinePathTime_coe, collarTime, pow_one]
    change 2 * ((1 - 1/2) * (s : ℝ) + 1/2) - 1 = (s : ℝ)
    ring
theorem joinedPath_collar_succ (γ δ : C(PathTime, X)) (h : γ ⊤ = δ ⊥)
    (n : ℕ) (s : PathTime) :
    joinedPath γ δ h (affinePathTime (collarTime (n+2)) (collarTime (n+1)) s) =
      γ (affinePathTime (collarTime (n+1)) (collarTime n) s) := by
  have he : affinePathTime (collarTime (n+2)) (collarTime (n+1)) s =
      affinePathTime ⊥ (collarTime 1)
        (affinePathTime (collarTime (n+1)) (collarTime n) s) := by
    apply Subtype.ext
    simp only [affinePathTime_coe, collarTime, pow_succ, pow_zero, one_mul]
    change ((1/2:ℝ)^n * (1/2) - (1/2)^n * (1/2) * (1/2)) * (s:ℝ) +
      (1/2)^n * (1/2) * (1/2) =
      ((1/2)-0) * (((1/2)^n - (1/2)^n*(1/2))*(s:ℝ) + (1/2)^n*(1/2)) + 0
    ring
  rw [he, joinedPath_first]
theorem joinedPath_zero (γ δ : C(PathTime, X)) (h : γ ⊤ = δ ⊥) :
    joinedPath γ δ h ⊥ = γ ⊥ := by
  simpa only [affinePathTime_zero] using joinedPath_first γ δ h ⊥
theorem joinedPath_one (γ δ : C(PathTime, X)) (h : γ ⊤ = δ ⊥) :
    joinedPath γ δ h ⊤ = δ ⊤ := by
  simpa only [affinePathTime_one] using joinedPath_second γ δ h ⊤
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JoinedPhysicalPaths ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Set Y} {U : Set X}
public def collarRestrictions (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (n : ℕ) : FinitePhysicalPath e y₀ :=
  affineFinitePhysicalPath e hU y₀ γ (collarTime_strictAnti (Nat.lt_succ_self n))
theorem collarRestrictions_length_sum (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) :
    (∑'n, physicalDomainLength e y₀ (collarRestrictions e hU y₀ γ n).val) =
      physicalDomainLength e y₀ γ.val :=
  (physicalDomainLength_collarPieces e hU y₀ γ (collarRestrictions e hU y₀ γ)
    (fun _ _ => rfl)).symm
public def joinedPhysicalPieces (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ δ : FinitePhysicalPath e y₀) : ℕ → FinitePhysicalPath e y₀
  | 0 => δ
  | n+1 => collarRestrictions e hU y₀ γ n
theorem joinedPhysicalPieces_match (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ δ : FinitePhysicalPath e y₀) (h : γ.val ⊤ = δ.val ⊥) (n : ℕ) (s : PathTime) :
    joinedPath γ.val δ.val h (affinePathTime (collarTime (n+1)) (collarTime n) s) =
      (joinedPhysicalPieces e hU y₀ γ δ n).val s := by
  cases n with
  | zero =>
    change joinedPath γ.val δ.val h (affinePathTime (collarTime 1) (collarTime 0) s) = δ.val s
    rw [collarTime_zero]
    exact joinedPath_second γ.val δ.val h s
  | succ n => exact joinedPath_collar_succ γ.val δ.val h n s
theorem joinedPhysicalPieces_length_sum (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ δ : FinitePhysicalPath e y₀) :
    (∑'n, physicalDomainLength e y₀ (joinedPhysicalPieces e hU y₀ γ δ n).val) =
      physicalDomainLength e y₀ δ.val + physicalDomainLength e y₀ γ.val := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact congrArg (fun a => physicalDomainLength e y₀ δ.val + a)
    (collarRestrictions_length_sum e hU y₀ γ)
public def joinedFinitePhysicalPath (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ δ : FinitePhysicalPath e y₀) (h : γ.val ⊤ = δ.val ⊥) : FinitePhysicalPath e y₀ :=
  ⟨joinedPath γ.val δ.val h, by
    apply (physicalDomainLength_collarPieces_le e hU y₀
      (joinedPhysicalPieces e hU y₀ γ δ) _ (joinedPhysicalPieces_match e hU y₀ γ δ h)).trans_lt
    rw [joinedPhysicalPieces_length_sum]
    exact ENNReal.add_lt_top.mpr ⟨δ.property, γ.property⟩⟩
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
theorem collarRestrictions_cost_sum (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ : FinitePhysicalPath e y₀) (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∑'n, ∫⁻y, g y ∂dyadicPhysicalOccupation e y₀ (collarRestrictions e hU y₀ γ n)) =
      ∫⁻y, g y ∂dyadicPhysicalOccupation e y₀ γ :=
  (physicalCost_collarPieces e hU y₀ γ (collarRestrictions e hU y₀ γ)
    (fun _ _ => rfl) g hg).symm
theorem physicalCost_joined (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ δ : FinitePhysicalPath e y₀) (h : γ.val ⊤ = δ.val ⊥)
    (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻y, g y ∂dyadicPhysicalOccupation e y₀ (joinedFinitePhysicalPath e hU y₀ γ δ h)) =
      (∫⁻y, g y ∂dyadicPhysicalOccupation e y₀ γ) +
        (∫⁻y, g y ∂dyadicPhysicalOccupation e y₀ δ) := by
  rw [physicalCost_collarPieces e hU y₀ _ (joinedPhysicalPieces e hU y₀ γ δ)
    (joinedPhysicalPieces_match e hU y₀ γ δ h) g hg, tsum_eq_zero_add' ENNReal.summable]
  change (∫⁻y, g y ∂dyadicPhysicalOccupation e y₀ δ) +
    (∑'n, ∫⁻y, g y ∂dyadicPhysicalOccupation e y₀ (collarRestrictions e hU y₀ γ n)) = _
  rw [collarRestrictions_cost_sum e hU y₀ γ g hg, add_comm]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JoinedAllowedPaths ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_joined_path
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ Δ : TaggedPhysicalPath d)
    (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    (hΔ : AllowedTaggedPath d ν N (Δ.1.val, Δ.2))
    (h : Γ.1.val ⊤ = Δ.1.val ⊥)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃θ : ℕ → TagSlot, AllowedTaggedPath d ν N (joinedPath Γ.1.val Δ.1.val h, θ) := by
  let P : ℕ → TaggedPath X := fun n => match n with
    | 0 => (Δ.1.val, Δ.2)
    | j+1 => affineRestrictedTaggedPath (collarTime (j+1)) (collarTime j) (Γ.1.val, Γ.2)
  have hP (n : ℕ) : AllowedTaggedPath d ν N (P n) := by
    cases n with
    | zero => exact hΔ
    | succ j =>
      exact allowedTaggedPath_affine d hU ν N (Γ.1.val, Γ.2) hΓ hpoint
        (collarTime_strictAnti (Nat.lt_succ_self j))
  have hfinite : physicalDomainLength d.domainEquiv d.basePoint
      (joinedPath Γ.1.val Δ.1.val h) < ∞ :=
    (joinedFinitePhysicalPath d.domainEquiv hU d.basePoint Γ.1 Δ.1 h).property
  apply exists_allowed_countable_concatenation d ν N _ hfinite
    (fun n => collarTime (n+1)) collarTime
    (fun n => collarTime_strictAnti (Nat.lt_succ_self n))
    collarCell_disjoint_interiors collarCell_complement_countable P hP
  · intro n s _
    cases n with
    | zero =>
      change joinedPath Γ.1.val Δ.1.val h
        (affinePathTime (collarTime 1) (collarTime 0) s) = Δ.1.val s
      rw [collarTime_zero]
      exact joinedPath_second Γ.1.val Δ.1.val h s
    | succ j => exact joinedPath_collar_succ Γ.1.val Δ.1.val h j s
  · exact hpoint
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JoinedPathTolls ===
section
open Set Function
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem joinedPath_interior_toll (γ δ : C(PathTime, X)) (h : γ ⊤ = δ ⊥)
    (m : X → ℝ≥0∞) (hm : m (γ ⊤) = 0) :
    timeToll (joinedPath γ δ h) (Ioo (⊥ : PathTime) ⊤) m =
      timeToll γ (Ioo (⊥ : PathTime) ⊤) m + timeToll δ (Ioo (⊥ : PathTime) ⊤) m := by
  let c := collarTime 1
  have hmid : joinedPath γ δ h c = γ ⊤ := by
    simpa only [affinePathTime_one] using joinedPath_first γ δ h ⊤
  have hsplit : timeToll (joinedPath γ δ h) (Ioo (⊥ : PathTime) ⊤) m =
      timeToll (joinedPath γ δ h) (Ioo ⊥ c ∪ Ioo c ⊤) m := by
    apply timeToll_eq_of_zero_difference
    · rintro t (ht | ht)
      · exact ⟨ht.1, ht.2.trans_le le_top⟩
      · exact ⟨lt_of_le_of_lt bot_le ht.1, ht.2⟩
    · intro t ht
      have he : t = c := by
        rcases lt_trichotomy t c with hlt | he | hgt
        · exact (ht.2 (Or.inl ⟨ht.1.1, hlt⟩)).elim
        · exact he
        · exact (ht.2 (Or.inr ⟨hgt, ht.1.2⟩)).elim
      rw [he, hmid, hm]
  rw [hsplit, timeToll_union _ _ (by
    apply disjoint_left.mpr
    intro t ht hs
    exact ht.2.not_gt hs.1)]
  congr 1
  · rw [← interiorToll_affine (joinedPath γ δ h) m (collarTime_pos 1)]
    apply timeToll_congr_path
    intro t _
    exact joinedPath_first γ δ h t
  · have hc : c < (⊤ : PathTime) := by
      exact (collarTime_zero ▸ collarTime_strictAnti (by omega : 0 < 1))
    rw [← interiorToll_affine (joinedPath γ δ h) m hc]
    apply timeToll_congr_path
    intro t _
    exact joinedPath_second γ δ h t
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.JoinedPhysicalCost ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
public def interiorPhysicalTollCost (d : PathCodeData X Y) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) : ℝ≥0∞ :=
  (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint γ) +
    timeToll γ.val (Ioo (⊥ : PathTime) ⊤) m
theorem interiorPhysicalTollCost_joined (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (γ δ : FinitePhysicalPath d.domainEquiv d.basePoint) (h : γ.val ⊤ = δ.val ⊥)
    (hm : m (γ.val ⊤) = 0) :
    interiorPhysicalTollCost (X := X) (Y := Y) d g m (joinedFinitePhysicalPath d.domainEquiv hU d.basePoint γ δ h) =
      interiorPhysicalTollCost (X := X) (Y := Y) d g m γ + interiorPhysicalTollCost (X := X) (Y := Y) d g m δ := by
  unfold interiorPhysicalTollCost
  rw [physicalCost_joined d.domainEquiv hU d.basePoint γ δ h g hg]
  change _ + timeToll (joinedPath γ.val δ.val h) (Ioo (⊥ : PathTime) ⊤) m = _
  rw [joinedPath_interior_toll γ.val δ.val h m hm]
  ac_rfl
theorem exists_allowed_joined_interior_cost (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ Δ : TaggedPhysicalPath d)
    (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    (hΔ : AllowedTaggedPath d ν N (Δ.1.val, Δ.2))
    (h : Γ.1.val ⊤ = Δ.1.val ⊥)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞) (hm : m (Γ.1.val ⊤) = 0)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = Γ.1.val ⊥ ∧ ρ.val ⊤ = Δ.1.val ⊤ ∧
      interiorPhysicalTollCost (X := X) (Y := Y) d g m ρ =
        interiorPhysicalTollCost (X := X) (Y := Y) d g m Γ.1 + interiorPhysicalTollCost (X := X) (Y := Y) d g m Δ.1 := by
  obtain ⟨θ, hθ⟩ := exists_allowed_joined_path d hU ν N Γ Δ hΓ hΔ h hpoint
  exact ⟨joinedFinitePhysicalPath d.domainEquiv hU d.basePoint Γ.1 Δ.1 h, θ, hθ,
    joinedPath_zero _ _ h, joinedPath_one _ _ h,
    interiorPhysicalTollCost_joined d hU g hg m Γ.1 Δ.1 h hm⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.InteriorPhysicalCost ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
omit [MeasurableSpace X] [BorelSpace X] in
theorem interiorPhysicalTollCost_le_full (d : PathCodeData X Y)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (γ : FinitePhysicalPath d.domainEquiv d.basePoint) :
    interiorPhysicalTollCost d g m γ ≤ physicalTollCost d g m γ := by
  unfold interiorPhysicalTollCost physicalTollCost
  apply add_le_add le_rfl
  rw [boundaryToll_eq_timeToll]
  exact timeToll_mono γ.val m (subset_univ _)
omit [MeasurableSpace X] [BorelSpace X] in
theorem interiorPhysicalTollCost_eq_full (d : PathCodeData X Y)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (γ : FinitePhysicalPath d.domainEquiv d.basePoint)
    (hzero : m (γ.val ⊥) = 0) (hone : m (γ.val ⊤) = 0) :
    interiorPhysicalTollCost (X := X) (Y := Y) d g m γ = physicalTollCost d g m γ := by
  unfold interiorPhysicalTollCost physicalTollCost
  rw [timeToll_eq_interior_of_zero_endpoints γ.val m hzero hone]
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(PathTime, X)] in
theorem preterminalToll_eq_interior_of_initial_zero
    (γ : C(PathTime, X)) (m : X → ℝ≥0∞) (hzero : m (γ ⊥) = 0) :
    preterminalToll γ m = timeToll γ (Ioo (⊥ : PathTime) ⊤) m := by
  rw [preterminalToll_eq_timeToll]
  apply timeToll_eq_of_zero_difference
  · exact fun _ h => h.2
  · intro t ht
    have he : t = ⊥ := by
      by_contra hn
      exact ht.2 ⟨bot_lt_iff_ne_bot.mpr hn, ht.1⟩
    exact he ▸ hzero
omit [MeasurableSpace X] [BorelSpace X] in
theorem interiorPhysicalTollCost_reversed (d : PathCodeData X Y)
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞) (γ : FinitePhysicalPath d.domainEquiv d.basePoint) :
    interiorPhysicalTollCost (X := X) (Y := Y) d g m (reversedFinitePhysicalPath d.domainEquiv d.basePoint γ) =
      interiorPhysicalTollCost (X := X) (Y := Y) d g m γ := by
  unfold interiorPhysicalTollCost
  rw [dyadicPhysicalOccupation_reversed]
  exact congrArg _ (interiorToll_reversed γ.val m)
omit [BorelSpace X] in
theorem exists_allowed_reversed_interior_cost
    (d : PathCodeData X Y) (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : TaggedPhysicalPath d) (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = Γ.1.val ⊤ ∧ ρ.val ⊤ = Γ.1.val ⊥ ∧
      interiorPhysicalTollCost (X := X) (Y := Y) d g m ρ = interiorPhysicalTollCost (X := X) (Y := Y) d g m Γ.1 := by
  refine ⟨reversedFinitePhysicalPath d.domainEquiv d.basePoint Γ.1,
    fun k => reversedTag (Γ.2 k), ?_, ?_, ?_, ?_⟩
  · exact allowedTaggedPath_reversed d ν N (Γ.1.val, Γ.2) hΓ hpoint
  · exact reversedPath_zero Γ.1.val
  · exact reversedPath_one Γ.1.val
  · exact interiorPhysicalTollCost_reversed d g m Γ.1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.JoinedJunctionCost ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
theorem joinedPath_interior_toll_with_junction
    (γ δ : C(PathTime, X)) (h : γ ⊤ = δ ⊥) (m : X → ℝ≥0∞) :
    timeToll (joinedPath γ δ h) (Ioo (⊥ : PathTime) ⊤) m =
      timeToll γ (Ioo (⊥ : PathTime) ⊤) m +
        timeToll δ (Ioo (⊥ : PathTime) ⊤) m + m (γ ⊤) := by
  let c := collarTime 1
  have hc0 : (⊥ : PathTime) < c := collarTime_pos 1
  have hc1 : c < (⊤ : PathTime) :=
    collarTime_zero ▸ collarTime_strictAnti (by omega : 0 < 1)
  have hmid : joinedPath γ δ h c = γ ⊤ := by
    simpa only [affinePathTime_one] using joinedPath_first γ δ h ⊤
  have hset : Ioo (⊥ : PathTime) ⊤ = (Ioo ⊥ c ∪ Ioo c ⊤) ∪ {c} := by
    ext t
    constructor
    · intro ht
      rcases lt_trichotomy t c with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨ht.1, hlt⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inr ⟨hgt, ht.2⟩)
    · rintro ((ht | ht) | ht)
      · exact ⟨ht.1, ht.2.trans hc1⟩
      · exact ⟨hc0.trans ht.1, ht.2⟩
      · exact ht.symm ▸ ⟨hc0, hc1⟩
  have hd : Disjoint (Ioo (⊥ : PathTime) c) (Ioo c ⊤) := by
    apply disjoint_left.mpr
    intro t ht hs
    exact ht.2.not_gt hs.1
  have hdc : Disjoint (Ioo (⊥ : PathTime) c ∪ Ioo c ⊤) {c} := by
    apply disjoint_singleton_right.mpr
    simp
  have hsingle : timeToll (joinedPath γ δ h) {c} m = m (γ ⊤) := by
    rw [timeToll_eq_indicator]
    simp [hmid]
  conv_lhs => rw [hset]
  rw [timeToll_union _ _ hdc, timeToll_union _ _ hd, hsingle]
  congr 1
  congr 1
  · rw [← interiorToll_affine (joinedPath γ δ h) m hc0]
    exact timeToll_congr_path m (fun t _ => joinedPath_first γ δ h t)
  · rw [← interiorToll_affine (joinedPath γ δ h) m hc1]
    exact timeToll_congr_path m (fun t _ => joinedPath_second γ δ h t)
variable {Y : Type*} [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem interiorPhysicalTollCost_joined_with_junction (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (γ δ : FinitePhysicalPath d.domainEquiv d.basePoint) (h : γ.val ⊤ = δ.val ⊥) :
    interiorPhysicalTollCost d g m (joinedFinitePhysicalPath d.domainEquiv hU d.basePoint γ δ h) =
      interiorPhysicalTollCost d g m γ + interiorPhysicalTollCost d g m δ + m (γ.val ⊤) := by
  unfold interiorPhysicalTollCost
  rw [physicalCost_joined d.domainEquiv hU d.basePoint γ δ h g hg]
  change _ + timeToll (joinedPath γ.val δ.val h) (Ioo (⊥ : PathTime) ⊤) m = _
  rw [joinedPath_interior_toll_with_junction γ.val δ.val h m]
  ac_rfl
theorem exists_allowed_joined_junction_cost (d : PathCodeData X Y)
    (hU : IsOpen d.quotientDomain) (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ Δ : TaggedPhysicalPath d)
    (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    (hΔ : AllowedTaggedPath d ν N (Δ.1.val, Δ.2))
    (h : Γ.1.val ⊤ = Δ.1.val ⊥)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ = Γ.1.val ⊥ ∧ ρ.val ⊤ = Δ.1.val ⊤ ∧
      interiorPhysicalTollCost d g m ρ =
        interiorPhysicalTollCost d g m Γ.1 + interiorPhysicalTollCost d g m Δ.1 + m (Γ.1.val ⊤) := by
  obtain ⟨θ, hθ⟩ := exists_allowed_joined_path d hU ν N Γ Δ hΓ hΔ h hpoint
  exact ⟨joinedFinitePhysicalPath d.domainEquiv hU d.basePoint Γ.1 Δ.1 h, θ, hθ,
    joinedPath_zero _ _ h, joinedPath_one _ _ h,
    interiorPhysicalTollCost_joined_with_junction d hU g hg m Γ.1 Δ.1 h⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.JoinedDomainCost ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_joined_full_cost
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (Γ Δ : TaggedPhysicalPath d)
    (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    (hΔ : AllowedTaggedPath d ν N (Δ.1.val, Δ.2))
    (hΓ0 : Γ.1.val ⊥ ∈ d.quotientDomain) (hΓ1 : Γ.1.val ⊤ ∈ d.quotientDomain)
    (hΔ1 : Δ.1.val ⊤ ∈ d.quotientDomain) (hjoin : Γ.1.val ⊤ = Δ.1.val ⊥)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
      ρ.1.val ⊥ = Γ.1.val ⊥ ∧ ρ.1.val ⊤ = Δ.1.val ⊤ ∧
      physicalTollCost d g m ρ.1 = physicalTollCost d g m Γ.1 + physicalTollCost d g m Δ.1 := by
  obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := exists_allowed_joined_junction_cost
    d hU ν N Γ Δ hΓ hΔ hjoin g hg m hpoint
  refine ⟨(ρ, θ), hρ, hρ0, hρ1, ?_⟩
  rw [← interiorPhysicalTollCost_eq_full d g m ρ (hm _ (hρ0.symm ▸ hΓ0))
    (hm _ (hρ1.symm ▸ hΔ1)), hc, hm _ hΓ1, add_zero,
    interiorPhysicalTollCost_eq_full d g m Γ.1 (hm _ hΓ0) (hm _ hΓ1),
    interiorPhysicalTollCost_eq_full d g m Δ.1 (hm _ (hjoin ▸ hΓ1)) (hm _ hΔ1)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PaidBlockAssembly ===
section
open Set
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*}
theorem exists_paid_chain_from_approximate_blocks
    (R : X → X → ℝ≥0∞ → Prop) (n : ℕ)
    (E : Fin (n+2) → Set X) (A : Fin (n+1) → ℝ≥0∞) (J : Fin n → ℝ≥0∞)
    (hjump : ∀i : Fin n, ∀x ∈ E i.succ.castSucc, ∀y ∈ E i.succ.castSucc, R x y (J i))
    (hblock : ∀i : Fin (n+1), ∀ε : ℝ, 0 < ε →
      ∃x ∈ E i.castSucc, ∃y ∈ E i.succ, ∃c : ℝ≥0∞,
        PaidChain R x y c ∧ c ≤ A i + ENNReal.ofReal ε)
    {η : ℝ} (hη : 0 < η) :
    ∃x ∈ E 0, ∃y ∈ E (Fin.last (n+1)), ∃c : ℝ≥0∞,
      PaidChain R x y c ∧ c ≤ (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
  induction n generalizing η with
  | zero =>
      obtain ⟨x, hx, y, hy, c, hc, hcost⟩ := hblock 0 η hη
      exact ⟨x, hx, y, hy, c, hc, by simpa using hcost⟩
  | succ n ih =>
      have hh : 0 < η/2 := by positivity
      let E' : Fin (n+2) → Set X := fun i => E i.castSucc
      let A' : Fin (n+1) → ℝ≥0∞ := fun i => A i.castSucc
      let J' : Fin n → ℝ≥0∞ := fun i => J i.castSucc
      have hj' (i : Fin n) (x : X) (hx : x ∈ E' i.succ.castSucc)
          (y : X) (hy : y ∈ E' i.succ.castSucc) : R x y (J' i) :=
        hjump i.castSucc x hx y hy
      have hb' (i : Fin (n+1)) (ε : ℝ) (hε : 0 < ε) :
          ∃x ∈ E' i.castSucc, ∃y ∈ E' i.succ, ∃c : ℝ≥0∞,
            PaidChain R x y c ∧ c ≤ A' i + ENNReal.ofReal ε :=
        hblock i.castSucc ε hε
      obtain ⟨x, hx, z, hz, a, hα, hαc⟩ := ih E' A' J' hj' hb' hh
      obtain ⟨z', hz', y, hy, b, hβ, hβc⟩ := hblock (Fin.last (n+1)) (η/2) hh
      have hbridge := hjump (Fin.last n) z hz z' hz'
      refine ⟨x, hx, y, hy, (a + J (Fin.last n)) + b,
        (hα.append (PaidChain.single hbridge)).append hβ, ?_⟩
      have herr : ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hh.le hh.le]
        congr 1
        ring
      have hsA := Fin.sum_univ_castSucc A
      have hsJ := Fin.sum_univ_castSucc J
      calc
        a + J (Fin.last n) + b ≤
            ((∑i, A' i) + (∑i, J' i) + ENNReal.ofReal (η/2)) + J (Fin.last n) +
              (A (Fin.last (n+1)) + ENNReal.ofReal (η/2)) :=
          add_le_add (add_le_add hαc le_rfl) hβc
        _ = (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
          rw [hsA, hsJ, ← herr]
          dsimp [A', J']
          ac_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PositiveJumpCount ===
section
open Set
open scoped ENNReal
namespace CircleDomainRigidity
theorem exists_uniform_jump_count_bound
    {δ : ℝ} (hδ : 0 < δ) {M : ℝ≥0∞} (hM : M < ∞) :
    ∃N : ℕ, ∀n : ℕ, ∀c : Fin n → ℝ≥0∞,
      (∀i, ENNReal.ofReal δ ≤ c i) → (∑i, c i) ≤ M → n ≤ N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M.toReal / δ)
  refine ⟨N, fun n c hc hsum => ?_⟩
  have hfloor : (n : ℝ≥0∞) * ENNReal.ofReal δ ≤ M := by
    calc
      (n : ℝ≥0∞) * ENNReal.ofReal δ = ∑_i : Fin n, ENNReal.ofReal δ := by simp
      _ ≤ ∑i, c i := Finset.sum_le_sum (fun i _ => hc i)
      _ ≤ M := hsum
  have hreal : (n : ℝ) * δ ≤ M.toReal := by
    have h := ENNReal.toReal_mono hM.ne hfloor
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] using h
  have hn : (n : ℝ) < N := (le_div_iff₀ hδ).mpr hreal |>.trans_lt hN
  exact (Nat.cast_lt.mp hn).le
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteJumpPattern ===
section
open Set Function Filter
namespace CircleDomainRigidity
theorem exists_constant_finite_pattern_subsequence
    {I : Type*} [Finite I] (f : ℕ → I) :
    ∃p : I, ∃s : ℕ → ℕ, StrictMono s ∧ ∀k, f (s k) = p := by
  obtain ⟨p, hp⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {p}).Infinite := infinite_coe_iff.mp hp
  obtain ⟨s, hs, heq⟩ := Nat.exists_strictMono_subsequence (fun N => by
    obtain ⟨k, hk, hNk⟩ := hinf.exists_gt N
    exact ⟨k, hNk, hk⟩)
  exact ⟨p, s, hs, heq⟩
public abbrev BoundedJumpPattern (I : Type*) (N : ℕ) :=
  Σn : Fin (N+1), Fin n.val → Option I
theorem exists_fixed_bounded_jump_pattern
    {I : Type*} [Finite I] (N : ℕ) (f : ℕ → BoundedJumpPattern I N) :
    ∃p : BoundedJumpPattern I N, ∃s : ℕ → ℕ, StrictMono s ∧ ∀k, f (s k) = p :=
  exists_constant_finite_pattern_subsequence f
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AnchorTruncation ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
private theorem exists_domain_time_inside_anchor
    (γ : C(PathTime, X)) {U A : Set X} (hU : IsOpen U)
    (hfront : frontier A ⊆ U) (hstart : γ ⊥ ∈ interior A)
    (hend : γ ⊤ ∉ interior A) :
    ∃t : PathTime, t < ⊤ ∧ γ t ∈ interior A ∩ U := by
  let s := firstExitTime γ (interior A)
  have hspos : ⊥ < s := firstExit_pos γ isOpen_interior hstart hend
  have hsU : γ s ∈ U :=
    hfront (frontier_interior_subset (firstExit_frontier γ isOpen_interior hstart hend))
  have hscl : s ∈ closure (Iio s) := by
    rw [closure_Iio' ⟨⊥, hspos⟩]
    exact (le_rfl : s ≤ s)
  obtain ⟨t, htU, hts⟩ := mem_closure_iff.mp hscl (γ ⁻¹' U)
    (hU.preimage γ.continuous) hsU
  exact ⟨t, hts.trans_le le_top, mem_before_firstExit γ (interior A) hts, htU⟩
variable {Y : Type*} [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem interiorPhysicalTollCost_affine_le
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (γ : FinitePhysicalPath d.domainEquiv d.basePoint) {a b : PathTime} (hab : a < b)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞) :
    interiorPhysicalTollCost d g m (affineFinitePhysicalPath d.domainEquiv hU d.basePoint γ hab) ≤
      interiorPhysicalTollCost d g m γ := by
  unfold interiorPhysicalTollCost
  rw [physicalCost_affine d.domainEquiv hU d.basePoint γ hab g hg,
    physicalOccupation_integral d.domainEquiv hU d.basePoint γ g hg]
  change _ + timeToll (affineRestrictedPath a b γ.val) (Ioo ⊥ ⊤) m ≤ _
  rw [interiorToll_affine γ.val m hab]
  apply add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl)
  apply timeToll_mono
  intro t ht
  exact ⟨bot_le.trans_lt ht.1, ht.2.trans_le le_top⟩
theorem exists_allowed_suffix_from_anchor
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : TaggedPhysicalPath d) (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    {A : Set X} (hfront : frontier A ⊆ d.quotientDomain)
    (hstart : Γ.1.val ⊥ ∈ interior A) (hend : Γ.1.val ⊤ ∉ interior A)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
      ρ.1.val ⊥ ∈ interior A ∩ d.quotientDomain ∧ ρ.1.val ⊤ = Γ.1.val ⊤ ∧
      interiorPhysicalTollCost d g m ρ.1 ≤ interiorPhysicalTollCost d g m Γ.1 := by
  obtain ⟨t, ht, htm⟩ := exists_domain_time_inside_anchor Γ.1.val hU hfront hstart hend
  let ρ := restrictTaggedPhysicalPath d hU Γ ht
  refine ⟨ρ, restrictTaggedPhysicalPath_allowed d hU ν N Γ hΓ hpoint ht, ?_, ?_, ?_⟩
  · exact (restrictTaggedPhysicalPath_zero d hU Γ ht).symm ▸ htm
  · exact restrictTaggedPhysicalPath_one d hU Γ ht
  · exact interiorPhysicalTollCost_affine_le d hU Γ.1 ht g hg m
theorem exists_allowed_prefix_to_anchor
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (Γ : TaggedPhysicalPath d) (hΓ : AllowedTaggedPath d ν N (Γ.1.val, Γ.2))
    {A : Set X} (hfront : frontier A ⊆ d.quotientDomain)
    (hstart : Γ.1.val ⊥ ∉ interior A) (hend : Γ.1.val ⊤ ∈ interior A)
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x) :
    ∃ρ : TaggedPhysicalPath d, AllowedTaggedPath d ν N (ρ.1.val, ρ.2) ∧
      ρ.1.val ⊥ = Γ.1.val ⊥ ∧ ρ.1.val ⊤ ∈ interior A ∩ d.quotientDomain ∧
      interiorPhysicalTollCost d g m ρ.1 ≤ interiorPhysicalTollCost d g m Γ.1 := by
  obtain ⟨t, ht, htm⟩ := exists_domain_time_inside_anchor (reversedPath Γ.1.val) hU hfront
    (by simpa only [reversedPath_zero] using hend)
    (by simpa only [reversedPath_one] using hstart)
  have hcut : (⊥ : PathTime) < unitInterval.symm t := by
    have h : unitInterval.symm (1 : PathTime) < unitInterval.symm t :=
      unitInterval.symm_lt_symm.mpr ht
    rw [unitInterval.symm_one] at h
    exact h
  let ρ := restrictTaggedPhysicalPath d hU Γ hcut
  refine ⟨ρ, restrictTaggedPhysicalPath_allowed d hU ν N Γ hΓ hpoint hcut, ?_, ?_, ?_⟩
  · exact restrictTaggedPhysicalPath_zero d hU Γ hcut
  · exact (restrictTaggedPhysicalPath_one d hU Γ hcut).symm ▸ htm
  · exact interiorPhysicalTollCost_affine_le d hU Γ.1 hcut g hg m
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConstantPhysicalPath ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_constant_physical_path
    (d : PathCodeData X Y) (hdisj : Disjoint d.quotientDomain d.dust)
    (ν : Measure X)
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    {x : X} (hx : x ∈ d.quotientDomain) (g : Y → ℝ≥0∞) (m : X → ℝ≥0∞)
    (hm : m x = 0) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ (∀t, ρ.val t = x) ∧
      physicalTollCost d g m ρ = 0 := by
  let y := d.domainEquiv.symm ⟨x, hx⟩
  let β := constantRectifiablePath y.val
  have hβ (t : PathTime) : β.val t ∈ d.physicalDomain := y.property
  let γ := projectDomainPath d.domainEquiv β.val hβ
  have hγ (t : PathTime) : γ t = x := by
    change (d.domainEquiv y).val = x
    exact congrArg Subtype.val (d.domainEquiv.apply_symm_apply ⟨x, hx⟩)
  have hlen : physicalDomainLength d.domainEquiv d.basePoint γ = 0 := by
    rw [physicalDomainLength_project d.domainEquiv d.basePoint β hβ]
    exact (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ => edist_self _
  let ρ : FinitePhysicalPath d.domainEquiv d.basePoint := ⟨γ, by rw [hlen]; exact ENNReal.zero_lt_top⟩
  have hocc : dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [dyadicPhysicalOccupation_univ]
    exact hlen
  refine ⟨ρ, fun _ => inactiveTag,
    projected_physical_path_allowed d hdisj ν N β hβ, hγ, ?_⟩
  unfold physicalTollCost
  rw [hocc, lintegral_zero_measure, zero_add]
  change (∑'t : PathTime, m (γ t)) = 0
  simp only [hγ, hm, tsum_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AnchorTailAttachment ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_anchor_tail_attachment
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (hdisj : Disjoint d.quotientDomain d.dust) (hdense : Dense d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (F H : Set X) (hF : frontier F ⊆ d.quotientDomain) (hH : frontier H ⊆ d.quotientDomain)
    (p : X) (L R J : ℝ≥0∞) (hpaid : m p ≤ J)
    (hleft : p ∈ interior F ∨
      ∃ (α : FinitePhysicalPath d.domainEquiv d.basePoint) (θα : ℕ → TagSlot),
        AllowedTaggedPath d ν N (α.val, θα) ∧ α.val ⊥ ∈ F ∩ d.quotientDomain ∧
        α.val ⊤ = p ∧ interiorPhysicalTollCost d g m α ≤ L)
    (hright : p ∈ interior H ∨
      ∃ (β : FinitePhysicalPath d.domainEquiv d.basePoint) (θβ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (β.val, θβ) ∧ β.val ⊥ ∈ H ∩ d.quotientDomain ∧
        β.val ⊤ = p ∧ interiorPhysicalTollCost d g m β ≤ R) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧
      ρ.val ⊥ ∈ F ∩ d.quotientDomain ∧ ρ.val ⊤ ∈ H ∩ d.quotientDomain ∧
      physicalTollCost d g m ρ ≤ L + R + J := by
  classical
  have hL : L ≤ L + R + J := le_add_right (le_add_right le_rfl)
  have hR : R ≤ L + R + J := le_add_right (le_add_left le_rfl)
  have finish (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot)
      (hρ : AllowedTaggedPath d ν N (ρ.val, θ))
      (hρ0 : ρ.val ⊥ ∈ F ∩ d.quotientDomain) (hρ1 : ρ.val ⊤ ∈ H ∩ d.quotientDomain)
      (hc : interiorPhysicalTollCost d g m ρ ≤ L + R + J) :
      ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∩ d.quotientDomain ∧
        ρ.val ⊤ ∈ H ∩ d.quotientDomain ∧ physicalTollCost d g m ρ ≤ L + R + J := by
    refine ⟨ρ, θ, hρ, hρ0, hρ1, ?_⟩
    rw [← interiorPhysicalTollCost_eq_full d g m ρ (hm _ hρ0.2) (hm _ hρ1.2)]
    exact hc
  have constant (x : X) (hxF : x ∈ F ∩ d.quotientDomain) (hxH : x ∈ H) :
      ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∩ d.quotientDomain ∧
        ρ.val ⊤ ∈ H ∩ d.quotientDomain ∧ physicalTollCost d g m ρ ≤ L + R + J := by
    obtain ⟨ρ, θ, hρ, heq, hc⟩ := exists_allowed_constant_physical_path d hdisj ν N hxF.2
      g m (hm _ hxF.2)
    exact ⟨ρ, θ, hρ, (heq ⊥).symm ▸ hxF, (heq ⊤).symm ▸ ⟨hxH, hxF.2⟩,
      hc.le.trans bot_le⟩
  rcases hleft with hpF | ⟨α, θα, hα, hα0, hα1, hαc⟩
  · rcases hright with hpH | ⟨β, θβ, hβ, hβ0, hβ1, hβc⟩
    · obtain ⟨x, hxU, hxF, hxH⟩ := hdense.exists_mem_open (isOpen_interior.inter isOpen_interior)
        ⟨p, hpF, hpH⟩
      exact constant x ⟨interior_subset hxF, hxU⟩ (interior_subset hxH)
    · by_cases hstart : β.val ⊥ ∈ interior F
      · exact constant (β.val ⊥) ⟨interior_subset hstart, hβ0.2⟩ hβ0.1
      · obtain ⟨σ, hσ, hσ0, hσ1, hσc⟩ := exists_allowed_prefix_to_anchor
          d hU ν N (β, θβ) hβ hF hstart (hβ1.symm ▸ hpF) g hg m hpoint
        obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ :=
          exists_allowed_reversed_interior_cost d ν N σ hσ g m hpoint
        exact finish ρ θ hρ (hρ0.symm ▸ ⟨interior_subset hσ1.1, hσ1.2⟩)
          (hρ1.symm ▸ hσ0.symm ▸ hβ0) (hc.le.trans (hσc.trans (hβc.trans hR)))
  · rcases hright with hpH | ⟨β, θβ, hβ, hβ0, hβ1, hβc⟩
    · by_cases hstart : α.val ⊥ ∈ interior H
      · exact constant (α.val ⊥) hα0 (interior_subset hstart)
      · obtain ⟨ρ, hρ, hρ0, hρ1, hc⟩ := exists_allowed_prefix_to_anchor
          d hU ν N (α, θα) hα hH hstart (hα1.symm ▸ hpH) g hg m hpoint
        exact finish ρ.1 ρ.2 hρ (hρ0.symm ▸ hα0) ⟨interior_subset hρ1.1, hρ1.2⟩
          (hc.trans (hαc.trans hL))
    · obtain ⟨βr, θr, hβr, hβr0, hβr1, hβrc⟩ :=
        exists_allowed_reversed_interior_cost d ν N (β, θβ) hβ g m hpoint
      obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := exists_allowed_joined_junction_cost
        d hU ν N (α, θα) (βr, θr) hα hβr (hα1.trans (hβ1.symm.trans hβr0.symm))
        g hg m hpoint
      apply finish ρ θ hρ (hρ0.symm ▸ hα0) (hρ1.symm ▸ hβr1.symm ▸ hβ0)
      rw [hc, hβrc, hα1]
      exact add_le_add (add_le_add hαc hβc) hpaid
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FinitePaidConcatenation ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_finite_paid_concatenation
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (n : ℕ) (Γ : Fin (n+1) → TaggedPhysicalPath d)
    (hΓ : ∀i, AllowedTaggedPath d ν N ((Γ i).1.val, (Γ i).2))
    (hjoin : ∀i : Fin n, (Γ i.castSucc).1.val ⊤ = (Γ i.succ).1.val ⊥) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧
      ρ.val ⊥ = (Γ 0).1.val ⊥ ∧ ρ.val ⊤ = (Γ (Fin.last n)).1.val ⊤ ∧
      interiorPhysicalTollCost d g m ρ =
        (∑i, interiorPhysicalTollCost d g m (Γ i).1) +
        ∑i : Fin n, m ((Γ i.castSucc).1.val ⊤) := by
  induction n with
  | zero =>
      refine ⟨(Γ 0).1, (Γ 0).2, hΓ 0, rfl, rfl, ?_⟩
      simp
  | succ n ih =>
      let Γ' : Fin (n+1) → TaggedPhysicalPath d := fun i => Γ i.castSucc
      have hΓ' (i : Fin (n+1)) : AllowedTaggedPath d ν N ((Γ' i).1.val, (Γ' i).2) :=
        hΓ i.castSucc
      have hj' (i : Fin n) : (Γ' i.castSucc).1.val ⊤ = (Γ' i.succ).1.val ⊥ :=
        hjoin i.castSucc
      obtain ⟨α, θα, hα, hα0, hα1, hαcost⟩ := ih Γ' hΓ' hj'
      have hj : α.val ⊤ = (Γ (Fin.last (n+1))).1.val ⊥ :=
        hα1.trans (hjoin (Fin.last n))
      obtain ⟨ρ, θ, hρ, hρ0, hρ1, hρcost⟩ := exists_allowed_joined_junction_cost
        d hU ν N (α, θα) (Γ (Fin.last (n+1))) hα (hΓ _) hj g hg m hpoint
      refine ⟨ρ, θ, hρ, hρ0.trans hα0, hρ1, ?_⟩
      have hs₁ := Fin.sum_univ_castSucc
        (fun i : Fin (n+2) => interiorPhysicalTollCost d g m (Γ i).1)
      have hs₂ := Fin.sum_univ_castSucc
        (fun i : Fin (n+1) => m ((Γ i.castSucc).1.val ⊤))
      rw [hρcost, hαcost, hα1, hs₁, hs₂]
      dsimp [Γ']
      ac_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ApproximateFiniteConcatenation ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_approximate_finite_concatenation
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (n : ℕ) (E : Fin (n+2) → Set X) (A : Fin (n+1) → ℝ≥0∞)
    (J : Fin n → ℝ≥0∞)
    (hsingle : ∀i : Fin n, (E i.succ.castSucc).Subsingleton)
    (hpaid : ∀i : Fin n, ∀x ∈ E i.succ.castSucc, m x ≤ J i)
    (hpiece : ∀i : Fin (n+1), ∀ε : ℝ, 0 < ε →
      ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (ρ.val, θ) ∧
        ρ.val ⊥ ∈ E i.castSucc ∧ ρ.val ⊤ ∈ E i.succ ∧
        interiorPhysicalTollCost d g m ρ ≤ A i + ENNReal.ofReal ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧
      ρ.val ⊥ ∈ E 0 ∧ ρ.val ⊤ ∈ E (Fin.last (n+1)) ∧
      interiorPhysicalTollCost d g m ρ ≤ (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
  induction n generalizing η with
  | zero =>
      obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := hpiece 0 η hη
      exact ⟨ρ, θ, hρ, hρ0, hρ1, by simpa using hc⟩
  | succ n ih =>
      have hh : 0 < η/2 := by positivity
      let E' : Fin (n+2) → Set X := fun i => E i.castSucc
      let A' : Fin (n+1) → ℝ≥0∞ := fun i => A i.castSucc
      let J' : Fin n → ℝ≥0∞ := fun i => J i.castSucc
      have hs' (i : Fin n) : (E' i.succ.castSucc).Subsingleton := hsingle i.castSucc
      have hp' (i : Fin n) (x : X) (hx : x ∈ E' i.succ.castSucc) : m x ≤ J' i :=
        hpaid i.castSucc x hx
      have hpieces' (i : Fin (n+1)) (ε : ℝ) (hε : 0 < ε) :
          ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
            AllowedTaggedPath d ν N (ρ.val, θ) ∧
            ρ.val ⊥ ∈ E' i.castSucc ∧ ρ.val ⊤ ∈ E' i.succ ∧
            interiorPhysicalTollCost d g m ρ ≤ A' i + ENNReal.ofReal ε :=
        hpiece i.castSucc ε hε
      obtain ⟨α, θα, hα, hα0, hα1, hαc⟩ := ih E' A' J' hs' hp' hpieces' hh
      obtain ⟨β, θβ, hβ, hβ0, hβ1, hβc⟩ := hpiece (Fin.last (n+1)) (η/2) hh
      have hj : α.val ⊤ = β.val ⊥ := hsingle (Fin.last n) hα1 hβ0
      obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := exists_allowed_joined_junction_cost
        d hU ν N (α, θα) (β, θβ) hα hβ hj g hg m hpoint
      refine ⟨ρ, θ, hρ, hρ0.symm ▸ hα0, hρ1.symm ▸ hβ1, ?_⟩
      have herr : ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hh.le hh.le]
        congr 1
        ring
      have hsA := Fin.sum_univ_castSucc A
      have hsJ := Fin.sum_univ_castSucc J
      calc
        interiorPhysicalTollCost d g m ρ =
            interiorPhysicalTollCost d g m α + interiorPhysicalTollCost d g m β + m (α.val ⊤) := hc
        _ ≤ ((∑i, A' i) + (∑i, J' i) + ENNReal.ofReal (η/2)) +
            (A (Fin.last (n+1)) + ENNReal.ofReal (η/2)) + J (Fin.last n) :=
          add_le_add (add_le_add hαc hβc) (hpaid (Fin.last n) _ hα1)
        _ = (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
          rw [hsA, hsJ, ← herr]
          dsimp [A', J']
          ac_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CollapsingJunctionChain ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_collapsing_junction_prefix
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (F : Set X) (n : ℕ) (p : Fin (n+1) → X)
    (A : Fin (n+1) → ℝ≥0∞) (J : Fin n → ℝ≥0∞)
    (hpaid : ∀i : Fin n, m (p i.castSucc) ≤ J i)
    (hfirst : ∀ε : ℝ, 0 < ε →
      ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p 0 ∧
        interiorPhysicalTollCost d g m ρ ≤ A 0 + ENNReal.ofReal ε)
    (hstep : ∀i : Fin n, p i.castSucc ≠ p i.succ → ∀ε : ℝ, 0 < ε →
      ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (ρ.val, θ) ∧
        ρ.val ⊥ = p i.castSucc ∧ ρ.val ⊤ = p i.succ ∧
        interiorPhysicalTollCost d g m ρ ≤ A i.succ + ENNReal.ofReal ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p (Fin.last n) ∧
      interiorPhysicalTollCost d g m ρ ≤ (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
  classical
  induction n generalizing η with
  | zero =>
      obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := hfirst η hη
      exact ⟨ρ, θ, hρ, hρ0, hρ1, by simpa using hc⟩
  | succ n ih =>
      have hh : 0 < η/2 := by positivity
      let p' : Fin (n+1) → X := fun i => p i.castSucc
      let A' : Fin (n+1) → ℝ≥0∞ := fun i => A i.castSucc
      let J' : Fin n → ℝ≥0∞ := fun i => J i.castSucc
      have hp' (i : Fin n) : m (p' i.castSucc) ≤ J' i := hpaid i.castSucc
      have hf' : ∀ε : ℝ, 0 < ε →
          ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
            AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∧ ρ.val ⊤ = p' 0 ∧
            interiorPhysicalTollCost d g m ρ ≤ A' 0 + ENNReal.ofReal ε := hfirst
      have hs' (i : Fin n) (hne : p' i.castSucc ≠ p' i.succ) (ε : ℝ) (hε : 0 < ε) :
          ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
            AllowedTaggedPath d ν N (ρ.val, θ) ∧
            ρ.val ⊥ = p' i.castSucc ∧ ρ.val ⊤ = p' i.succ ∧
            interiorPhysicalTollCost d g m ρ ≤ A' i.succ + ENNReal.ofReal ε :=
        hstep i.castSucc hne ε hε
      obtain ⟨α, θα, hα, hα0, hα1, hαc⟩ := ih p' A' J' hp' hf' hs' hh
      have hsA := Fin.sum_univ_castSucc A
      have hsJ := Fin.sum_univ_castSucc J
      by_cases heq : p (Fin.last n).castSucc = p (Fin.last (n+1))
      · refine ⟨α, θα, hα, hα0, hα1.trans heq, ?_⟩
        have he : ENNReal.ofReal (η/2) ≤ ENNReal.ofReal η :=
          ENNReal.ofReal_le_ofReal (by linarith)
        calc
          interiorPhysicalTollCost d g m α ≤ (∑i, A' i) + (∑i, J' i) + ENNReal.ofReal η :=
            hαc.trans (add_le_add le_rfl he)
          _ ≤ ((∑i, A' i) + A (Fin.last (n+1))) +
              ((∑i, J' i) + J (Fin.last n)) + ENNReal.ofReal η :=
            add_le_add (add_le_add (le_add_right le_rfl) (le_add_right le_rfl)) le_rfl
          _ = (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
            rw [hsA, hsJ]
      · obtain ⟨β, θβ, hβ, hβ0, hβ1, hβc⟩ := hstep (Fin.last n) heq (η/2) hh
        obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := exists_allowed_joined_junction_cost
          d hU ν N (α, θα) (β, θβ) hα hβ (hα1.trans hβ0.symm) g hg m hpoint
        refine ⟨ρ, θ, hρ, hρ0.symm ▸ hα0, hρ1.trans hβ1, ?_⟩
        have herr : ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add hh.le hh.le]
          congr 1
          ring
        calc
          interiorPhysicalTollCost d g m ρ =
              interiorPhysicalTollCost d g m α + interiorPhysicalTollCost d g m β + m (p' (Fin.last n)) := by
            rw [hc, hα1]
          _ ≤ ((∑i, A' i) + (∑i, J' i) + ENNReal.ofReal (η/2)) +
              (A (Fin.last (n+1)) + ENNReal.ofReal (η/2)) + J (Fin.last n) :=
            add_le_add (add_le_add hαc hβc) (hpaid (Fin.last n))
          _ = (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
            rw [hsA, hsJ, ← herr]
            dsimp [A', J']
            ac_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AnchoredJunctionChain ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace C(PathTime, X)]
theorem exists_allowed_anchored_junction_prefix
    (d : PathCodeData X Y) (hU : IsOpen d.quotientDomain)
    (ν : Measure X) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (g : Y → ℝ≥0∞) (hg : Measurable g) (m : X → ℝ≥0∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (F : Set X) (hfront : frontier F ⊆ d.quotientDomain) (n : ℕ) (p : Fin (n+1) → X)
    (A : Fin (n+1) → ℝ≥0∞) (J : Fin n → ℝ≥0∞)
    (hpaid : ∀i : Fin n, m (p i.castSucc) ≤ J i)
    (hfirst : p 0 ∈ interior F ∨ ∀ε : ℝ, 0 < ε →
      ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∩ d.quotientDomain ∧ ρ.val ⊤ = p 0 ∧
        interiorPhysicalTollCost d g m ρ ≤ A 0 + ENNReal.ofReal ε)
    (hstep : ∀i : Fin n, p i.castSucc ≠ p i.succ → ∀ε : ℝ, 0 < ε →
      ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
        AllowedTaggedPath d ν N (ρ.val, θ) ∧
        ρ.val ⊥ = p i.castSucc ∧ ρ.val ⊤ = p i.succ ∧
        interiorPhysicalTollCost d g m ρ ≤ A i.succ + ENNReal.ofReal ε)
    {η : ℝ} (hη : 0 < η) :
    p (Fin.last n) ∈ interior F ∨
    ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∩ d.quotientDomain ∧ ρ.val ⊤ = p (Fin.last n) ∧
      interiorPhysicalTollCost d g m ρ ≤ (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
  classical
  induction n generalizing η with
  | zero =>
      rcases hfirst with hin | hfirst
      · exact Or.inl hin
      · obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := hfirst η hη
        exact Or.inr ⟨ρ, θ, hρ, hρ0, hρ1, by simpa using hc⟩
  | succ n ih =>
      have hh : 0 < η/2 := by positivity
      let p' : Fin (n+1) → X := fun i => p i.castSucc
      let A' : Fin (n+1) → ℝ≥0∞ := fun i => A i.castSucc
      let J' : Fin n → ℝ≥0∞ := fun i => J i.castSucc
      have hp' (i : Fin n) : m (p' i.castSucc) ≤ J' i := hpaid i.castSucc
      have hf' : p' 0 ∈ interior F ∨ ∀ε : ℝ, 0 < ε →
          ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
            AllowedTaggedPath d ν N (ρ.val, θ) ∧ ρ.val ⊥ ∈ F ∩ d.quotientDomain ∧ ρ.val ⊤ = p' 0 ∧
            interiorPhysicalTollCost d g m ρ ≤ A' 0 + ENNReal.ofReal ε := hfirst
      have hs' (i : Fin n) (hne : p' i.castSucc ≠ p' i.succ) (ε : ℝ) (hε : 0 < ε) :
          ∃ (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
            AllowedTaggedPath d ν N (ρ.val, θ) ∧
            ρ.val ⊥ = p' i.castSucc ∧ ρ.val ⊤ = p' i.succ ∧
            interiorPhysicalTollCost d g m ρ ≤ A' i.succ + ENNReal.ofReal ε :=
        hstep i.castSucc hne ε hε
      rcases ih p' A' J' hp' hf' hs' hh with hin | ⟨α, θα, hα, hα0, hα1, hαc⟩
      · by_cases hn : p (Fin.last (n+1)) ∈ interior F
        · exact Or.inl hn
        · right
          have hne : p (Fin.last n).castSucc ≠ p (Fin.last (n+1)) := by
            intro heq
            exact hn (heq ▸ hin)
          obtain ⟨β, θβ, hβ, hβ0, hβ1, hβc⟩ := hstep (Fin.last n) hne η hη
          obtain ⟨ρ, hρ, hρ0, hρ1, hρc⟩ := exists_allowed_suffix_from_anchor
            d hU ν N (β, θβ) hβ hfront (hβ0.symm ▸ hin) (hβ1.symm ▸ hn)
            g hg m hpoint
          refine ⟨ρ.1, ρ.2, hρ, ⟨interior_subset hρ0.1, hρ0.2⟩, hρ1.trans hβ1, ?_⟩
          have hA : A (Fin.last (n+1)) ≤ ∑i, A i :=
            Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
          exact (hρc.trans hβc).trans (add_le_add (le_add_right hA) le_rfl)
      · right
        have hsA := Fin.sum_univ_castSucc A
        have hsJ := Fin.sum_univ_castSucc J
        by_cases heq : p (Fin.last n).castSucc = p (Fin.last (n+1))
        · refine ⟨α, θα, hα, hα0, hα1.trans heq, ?_⟩
          have he : ENNReal.ofReal (η/2) ≤ ENNReal.ofReal η :=
            ENNReal.ofReal_le_ofReal (by linarith)
          calc
            interiorPhysicalTollCost d g m α ≤ (∑i, A' i) + (∑i, J' i) + ENNReal.ofReal η :=
              hαc.trans (add_le_add le_rfl he)
            _ ≤ ((∑i, A' i) + A (Fin.last (n+1))) +
                ((∑i, J' i) + J (Fin.last n)) + ENNReal.ofReal η :=
              add_le_add (add_le_add (le_add_right le_rfl) (le_add_right le_rfl)) le_rfl
            _ = (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
              rw [hsA, hsJ]
        · obtain ⟨β, θβ, hβ, hβ0, hβ1, hβc⟩ := hstep (Fin.last n) heq (η/2) hh
          obtain ⟨ρ, θ, hρ, hρ0, hρ1, hc⟩ := exists_allowed_joined_junction_cost
            d hU ν N (α, θα) (β, θβ) hα hβ (hα1.trans hβ0.symm) g hg m hpoint
          refine ⟨ρ, θ, hρ, hρ0.symm ▸ hα0, hρ1.trans hβ1, ?_⟩
          have herr : ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add hh.le hh.le]
            congr 1
            ring
          calc
            interiorPhysicalTollCost d g m ρ =
                interiorPhysicalTollCost d g m α + interiorPhysicalTollCost d g m β + m (p' (Fin.last n)) := by
              rw [hc, hα1]
            _ ≤ ((∑i, A' i) + (∑i, J' i) + ENNReal.ofReal (η/2)) +
                (A (Fin.last (n+1)) + ENNReal.ofReal (η/2)) + J (Fin.last n) :=
              add_le_add (add_le_add hαc hβc) (hpaid (Fin.last n))
            _ = (∑i, A i) + (∑i, J i) + ENNReal.ofReal η := by
              rw [hsA, hsJ, ← herr]
              dsimp [A', J']
              ac_rfl
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m12 : Prop := Function.Injective OAI.CircleDomainRigidity.unitCircleCut
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m12
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
