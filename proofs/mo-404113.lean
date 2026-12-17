import OMAStatements.S_mo_404113

namespace MO404113

open OMA.S_mo_404113 MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal

noncomputable section

-- === Kernel ===
abbrev μI : Measure ℝ := volume.restrict interval
abbrev L2I := Lp ℝ 2 μI

instance instIsFiniteMeasure_μI : IsFiniteMeasure μI := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, interval, Real.volume_Icc]
  norm_num

lemma volume_interval_eq_one : μI Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, interval, Real.volume_Icc]
  norm_num

lemma spectralWeight_pos {nu rho : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (ξ : ℝ) :
    0 < spectralWeight nu rho ξ := by
  unfold spectralWeight
  have hκ : 0 < Real.sqrt (2 * nu) / rho := by positivity
  have hbase : 0 < (Real.sqrt (2 * nu) / rho) ^ 2 + ξ ^ 2 := by positivity
  exact Real.rpow_pos_of_pos hbase _

lemma spectralWeight_nonneg {nu rho : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (ξ : ℝ) :
    0 ≤ spectralWeight nu rho ξ :=
  (spectralWeight_pos hnu hrho ξ).le

lemma spectralWeight_continuous {nu rho : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) :
    Continuous (spectralWeight nu rho) := by
  unfold spectralWeight
  have hκ : 0 < Real.sqrt (2 * nu) / rho := by positivity
  refine Continuous.rpow_const ?_ fun ξ => Or.inl ?_
  · exact continuous_const.add (continuous_id.pow 2)
  · positivity

lemma spectralWeight_even (nu rho ξ : ℝ) :
    spectralWeight nu rho (-ξ) = spectralWeight nu rho ξ := by
  unfold spectralWeight
  simp

lemma spectralWeight_le_rpow_inv {nu rho : ℝ} (hnu : 0 < nu) {ξ : ℝ} (hξ : 0 < |ξ|) :
    spectralWeight nu rho ξ ≤ |ξ| ^ (-(2 * nu + 1)) := by
  unfold spectralWeight
  have hbase_le : |ξ| ^ 2 ≤ (Real.sqrt (2 * nu) / rho) ^ 2 + ξ ^ 2 := by
    rw [sq_abs]
    linarith [sq_nonneg (Real.sqrt (2 * nu) / rho)]
  have hpos : 0 < |ξ| ^ 2 := by positivity
  calc
    ((Real.sqrt (2 * nu) / rho) ^ 2 + ξ ^ 2) ^ (-(nu + 1 / 2))
      ≤ (|ξ| ^ 2) ^ (-(nu + 1 / 2)) :=
        Real.rpow_le_rpow_of_nonpos hpos hbase_le (by linarith)
    _ = |ξ| ^ (-(2 * nu + 1)) := by
        rw [← Real.rpow_natCast |ξ| 2, ← Real.rpow_mul (abs_nonneg ξ)]
        congr 1; push_cast; ring

lemma integrable_spectralWeight {nu rho : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) :
    Integrable (spectralWeight nu rho) := by
  have hcont := spectralWeight_continuous hnu hrho
  have hIoi : IntegrableOn (spectralWeight nu rho) (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun ξ : ℝ => ξ ^ (-(2 * nu + 1))) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ0 : 0 < ξ := by linarith [show (1 : ℝ) < ξ from hξ]
    rw [Real.norm_of_nonneg (spectralWeight_nonneg hnu hrho ξ)]
    have hle := spectralWeight_le_rpow_inv (rho := rho) hnu (by rwa [abs_of_pos hξ0])
    rwa [abs_of_pos hξ0] at hle
  have hIio : IntegrableOn (spectralWeight nu rho) (Iio (-1 : ℝ)) := by
    have hneg : IntegrableOn (fun ξ : ℝ => spectralWeight nu rho (-ξ)) (Iio (-1 : ℝ)) := by
      have himg : Neg.neg '' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
        ext x; simp only [mem_image, mem_Ioi, mem_Iio]
        exact ⟨fun ⟨y, hy, h⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      rw [← himg]
      refine (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (1 : ℝ))
        measurableSet_Ioi
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
        (fun _ _ _ _ h => neg_injective h)
        (fun y => spectralWeight nu rho (-y))).mpr ?_
      simpa [abs_neg, abs_one, neg_neg] using hIoi
    refine hneg.congr_fun (fun ξ _ => spectralWeight_even nu rho ξ) measurableSet_Iio
  have hIcc : IntegrableOn (spectralWeight nu rho) (Icc (-1 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_Icc
  have hunion : (Set.univ : Set ℝ) = Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext x
    simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : x < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← integrableOn_univ, hunion]
  exact (hIio.union hIcc).union hIoi

lemma integral_spectralWeight_pos {nu rho : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) :
    0 < ∫ ξ, spectralWeight nu rho ξ :=
  integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) (spectralWeight_continuous hnu hrho)
    (integrable_spectralWeight hnu hrho) (spectralWeight_nonneg hnu hrho)
    (spectralWeight_pos hnu hrho 0).ne'

lemma matern_symm (nu rho variance x y : ℝ) :
    matern nu rho variance x y = matern nu rho variance y x := by
  unfold matern
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [show ξ * (x - y) = -(ξ * (y - x)) by ring, Real.cos_neg]

lemma matern_diag {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (x : ℝ) :
    matern nu rho variance x x = variance := by
  unfold matern
  have hZ : (∫ ξ, spectralWeight nu rho ξ) ≠ 0 := (integral_spectralWeight_pos hnu hrho).ne'
  simp [sub_self, mul_zero, Real.cos_zero, mul_div_cancel_right₀ _ hZ]

lemma abs_matern_le {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (hvar : 0 < variance)
    (x y : ℝ) : |matern nu rho variance x y| ≤ variance := by
  unfold matern
  have hZpos : 0 < ∫ ξ, spectralWeight nu rho ξ := integral_spectralWeight_pos hnu hrho
  have hint := integrable_spectralWeight hnu hrho
  have hbound : |∫ ξ, Real.cos (ξ * (x - y)) * spectralWeight nu rho ξ| ≤
      ∫ ξ, spectralWeight nu rho ξ := by
    calc
      |∫ ξ, Real.cos (ξ * (x - y)) * spectralWeight nu rho ξ|
        = ‖∫ ξ, Real.cos (ξ * (x - y)) * spectralWeight nu rho ξ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ξ, ‖Real.cos (ξ * (x - y)) * spectralWeight nu rho ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, spectralWeight nu rho ξ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint
            (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (spectralWeight_nonneg hnu hrho ξ)]
          calc |Real.cos (ξ * (x - y))| * spectralWeight nu rho ξ
            ≤ 1 * spectralWeight nu rho ξ :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (spectralWeight_nonneg hnu hrho ξ)
            _ = spectralWeight nu rho ξ := one_mul _
  rw [abs_div, abs_mul, abs_of_pos hvar, abs_of_pos hZpos, div_le_iff₀ hZpos]
  nlinarith

lemma continuous_matern {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) :
    Continuous (fun p : ℝ × ℝ => matern nu rho variance p.1 p.2) := by
  unfold matern
  refine (continuous_const.mul ?_).div_const _
  refine MeasureTheory.continuous_of_dominated (bound := spectralWeight nu rho) ?_ ?_
    (integrable_spectralWeight hnu hrho) ?_
  · intro p
    exact ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
      (spectralWeight_continuous hnu hrho)).aestronglyMeasurable
  · intro p
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (spectralWeight_nonneg hnu hrho ξ)]
    calc |Real.cos (ξ * (p.1 - p.2))| * spectralWeight nu rho ξ
      ≤ 1 * spectralWeight nu rho ξ :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (spectralWeight_nonneg hnu hrho ξ)
      _ = spectralWeight nu rho ξ := one_mul _
  · refine Filter.Eventually.of_forall fun ξ => ?_
    exact (Real.continuous_cos.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd))).mul continuous_const

/-- Fourier transform of a real function supported on `interval = [0, 1]`. -/
def fourierHat (f : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x in interval, (f x : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))

lemma fourierHat_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[μI] g) (ξ : ℝ) :
    fourierHat f ξ = fourierHat g ξ := by
  unfold fourierHat
  refine integral_congr_ae ?_
  filter_upwards [hfg] with x hx
  rw [hx]

lemma continuous_fourierHat {f : ℝ → ℝ} (hf : IntegrableOn f interval) :
    Continuous (fourierHat f) := by
  unfold fourierHat
  refine MeasureTheory.continuous_of_dominated (bound := fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · intro ξ
    have h1 : AEStronglyMeasurable (fun x : ℝ => (f x : ℂ)) μI :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
    have h2 : Continuous (fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact h1.mul h2.aestronglyMeasurable
  · intro ξ
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_real]
    have hre : (-Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  · refine Filter.Eventually.of_forall fun x => ?_
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))

lemma norm_sq_fourierHat_eq {f : ℝ → ℝ} (hf : IntegrableOn f interval) (ξ : ℝ) :
    ‖fourierHat f ξ‖ ^ 2 =
      (∫ x in interval, f x * Real.cos (ξ * x)) ^ 2 +
      (∫ x in interval, f x * Real.sin (ξ * x)) ^ 2 := by
  have hint_cos : IntegrableOn (fun x => f x * Real.cos (ξ * x)) interval := by
    refine hf.norm.mono' ?_ ?_
    · exact hf.aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |f x| * |Real.cos (ξ * x)| ≤ |f x| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = ‖f x‖ := by rw [mul_one, Real.norm_eq_abs]
  have hint_sin : IntegrableOn (fun x => f x * Real.sin (ξ * x)) interval := by
    refine hf.norm.mono' ?_ ?_
    · exact hf.aestronglyMeasurable.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |f x| * |Real.sin (ξ * x)| ≤ |f x| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = ‖f x‖ := by rw [mul_one, Real.norm_eq_abs]
  have hsplit : fourierHat f ξ =
      ((∫ x in interval, f x * Real.cos (ξ * x) : ℝ) : ℂ) -
        ((∫ x in interval, f x * Real.sin (ξ * x) : ℝ) : ℂ) * Complex.I := by
    unfold fourierHat
    have hpt : ∀ x : ℝ, (f x : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) =
        ((f x * Real.cos (ξ * x) : ℝ) : ℂ) - ((f x * Real.sin (ξ * x) : ℝ) : ℂ) * Complex.I := by
      intro x
      have harg : -Complex.I * (ξ : ℂ) * (x : ℂ) = ((-(ξ * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp_rw [hpt]
    have hC1 : Integrable (fun x => ((f x * Real.cos (ξ * x) : ℝ) : ℂ)) μI :=
      Complex.ofRealCLM.integrable_comp hint_cos
    have hC2 : Integrable (fun x => ((f x * Real.sin (ξ * x) : ℝ) : ℂ)) μI :=
      Complex.ofRealCLM.integrable_comp hint_sin
    have he1 : ∫ x in interval, ((f x * Real.cos (ξ * x) : ℝ) : ℂ) =
        ((∫ x in interval, f x * Real.cos (ξ * x) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_cos
    have he2 : ∫ x in interval, ((f x * Real.sin (ξ * x) : ℝ) : ℂ) =
        ((∫ x in interval, f x * Real.sin (ξ * x) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_sin
    rw [integral_sub hC1 (hC2.mul_const Complex.I), integral_mul_const, he1, he2]
  rw [hsplit, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im, zero_sub]
  ring

/-- Shifted Parseval identity on `[0, 1]` via `AddCircle 1` Fourier basis. -/
lemma hasSum_sq_fourierHat_shift {f : ℝ → ℝ} (hf : MemLp f 2 μI) (θ : ℝ) :
    HasSum (fun k : ℤ => ‖fourierHat f (2 * Real.pi * (k : ℝ) + θ)‖ ^ 2)
      (∫ x in interval, (f x) ^ 2) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f₀ : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : f =ᵐ[μI] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_memLp : MemLp f₀ 2 μI := hf.ae_eq hf₀_ae
  let φ : ℝ → ℂ := fun x => (f₀ x : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (x : ℂ))
  let G : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco 1 0 φ
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hmp : MeasurePreserving (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc (0 : ℝ) 1)) volume := by
    simpa [zero_add] using AddCircle.measurePreserving_mk 1 0
  have hG_ae : (fun x : ℝ => G (x : AddCircle (1 : ℝ))) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] φ := by
    have hmem : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hdiff : volume (Ioc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1) = 0 := by
        have hsub : Ioc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 ⊆ {(1 : ℝ)} := by
          intro x hx; simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
          rcases hx.2 with h | h <;> simp [le_antisymm hx.1.2 (by linarith)]
        exact measure_mono_null hsub (measure_singleton 1)
      filter_upwards [compl_mem_ae_iff.mpr hdiff] with x hx hxIoc
      by_contra hnot
      exact hx ⟨hxIoc, hnot⟩
    filter_upwards [hmem] with x hx
    have hx' : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨hx.1.le, by linarith [hx.2]⟩
    exact AddCircle.liftIco_coe_apply hx'
  have hφ_meas : Measurable φ :=
    (Complex.continuous_ofReal.measurable.comp hf₀_sm.measurable).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))
  have hφ_memLp_Icc : MemLp φ 2 μI := by
    refine hf₀_memLp.norm.mono' hφ_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [φ]
    rw [norm_mul, Complex.norm_real]
    have hre : (-Complex.I * (θ : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hφ_memLp_Ioc : MemLp φ 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hmeas_eq : volume.restrict (Ioc (0 : ℝ) 1) = μI := Measure.restrict_congr_set Ioc_ae_eq_Icc
    rw [hmeas_eq]
    exact hφ_memLp_Icc
  have hG_meas : Measurable G := by
    let e := AddCircle.measurableEquivIco (1 : ℝ) 0
    have hG_eq : G = (fun y : Ico (0 : ℝ) (0 + 1) => φ y.val) ∘ e := by
      ext t
      have hcoe : ((e t).val : AddCircle (1 : ℝ)) = t :=
        AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)) (y := t)
      dsimp only [Function.comp]
      conv_lhs => rw [← hcoe]
      exact AddCircle.liftIco_coe_apply (e t).property
    rw [hG_eq]
    exact (hφ_meas.comp measurable_subtype_coe).comp e.measurable
  have hG_memLp : MemLp G 2 AddCircle.haarAddCircle := by
    rw [← hvol, ← hmp.map_eq]
    rw [memLp_map_measure_iff hG_meas.aestronglyMeasurable hmp.measurable.aemeasurable]
    exact hφ_memLp_Ioc.ae_eq hG_ae.symm
  let gLp : Lp ℂ 2 AddCircle.haarAddCircle := hG_memLp.toLp G
  have hpar := hasSum_sq_fourierCoeff gLp
  have hcoeff : ∀ k : ℤ, fourierCoeff (gLp : AddCircle (1 : ℝ) → ℂ) k =
      fourierHat f (2 * Real.pi * (k : ℝ) + θ) := by
    intro k
    have hcoe : (gLp : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] G :=
      hG_memLp.coeFn_toLp
    have hfc_eq : fourierCoeff (gLp : AddCircle (1 : ℝ) → ℂ) k = fourierCoeff G k := by
      unfold fourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with t ht
      rw [ht]
    rw [hfc_eq, fourierCoeff_eq_intervalIntegral G k 0]
    simp only [one_div, inv_one, one_smul, zero_add]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hint_eq : ∫ x in Ioc (0 : ℝ) 1, (fourier (-k) (x : AddCircle (1 : ℝ)) : ℂ) • G (x : AddCircle (1 : ℝ)) =
        ∫ x in Ioc (0 : ℝ) 1, (f₀ x : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) + θ : ℝ) : ℂ) * (x : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [hG_ae] with x hx
      rw [hx, fourier_coe_apply, smul_eq_mul]
      dsimp only [φ]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hint_eq, setIntegral_congr_set Ioc_ae_eq_Icc]
    exact (fourierHat_congr_ae hf₀_ae _).symm
  have hrhs : ∫ t : AddCircle (1 : ℝ), ‖(gLp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∫ x in interval, (f x) ^ 2 := by
    have hcoe : (gLp : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] G :=
      hG_memLp.coeFn_toLp
    have h1 : ∫ t : AddCircle (1 : ℝ), ‖(gLp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∫ t : AddCircle (1 : ℝ), ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with t ht
      rw [ht]
    rw [h1, ← hvol, ← AddCircle.integral_preimage 1 0 (fun t => ‖G t‖ ^ 2)]
    simp only [zero_add]
    have h2 : ∫ x in Ioc (0 : ℝ) 1, ‖G (x : AddCircle (1 : ℝ))‖ ^ 2 =
        ∫ x in Ioc (0 : ℝ) 1, (f₀ x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hG_ae] with x hx
      rw [hx]
      dsimp only [φ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-Complex.I * (θ : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero, mul_one, sq_abs]
    rw [h2, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hf₀_ae] with x hx
    rw [hx]
  simp_rw [hcoeff] at hpar
  rw [hrhs] at hpar
  exact hpar

/-- Exact Plancherel identity on `ℝ` for functions supported on `interval = [0, 1]`. -/
lemma plancherel_interval {f : ℝ → ℝ} (hf : MemLp f 2 μI) :
    Integrable (fun ξ : ℝ => ‖fourierHat f ξ‖ ^ 2) ∧
      ∫ ξ : ℝ, ‖fourierHat f ξ‖ ^ 2 = 2 * Real.pi * ∫ x in interval, (f x) ^ 2 := by
  have hf1 : IntegrableOn f interval := hf.integrable one_le_two
  have hcont : Continuous (fun ξ : ℝ => ‖fourierHat f ξ‖ ^ 2) :=
    ((continuous_fourierHat hf1).norm).pow 2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let I : ℤ → Set ℝ := fun k => Ico (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k + 1 : ℤ) : ℝ))
  have hunion : (Set.univ : Set ℝ) = ⋃ k : ℤ, I k := by
    ext ξ
    simp only [mem_univ, mem_iUnion, I, mem_Ico, true_iff]
    refine ⟨⌊ξ / (2 * Real.pi)⌋, ?_, ?_⟩
    · have h1 := Int.floor_le (ξ / (2 * Real.pi))
      have := (le_div_iff₀ h2pi).mp h1
      linarith
    · have h2 := Int.lt_floor_add_one (ξ / (2 * Real.pi))
      have := (div_lt_iff₀ h2pi).mp h2
      push_cast; linarith
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro k₁ k₂ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro ξ h1 h2
    simp only [I, mem_Ico] at h1 h2
    have hlt1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by
      have : 2 * Real.pi * (k₁ : ℝ) < 2 * Real.pi * ((k₂ + 1 : ℤ) : ℝ) := lt_of_le_of_lt h1.1 h2.2
      push_cast at this
      nlinarith
    have hlt2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by
      have : 2 * Real.pi * (k₂ : ℝ) < 2 * Real.pi * ((k₁ + 1 : ℤ) : ℝ) := lt_of_le_of_lt h2.1 h1.2
      push_cast at this
      nlinarith
    have h1' : k₁ < k₂ + 1 := by exact_mod_cast hlt1
    have h2' : k₂ < k₁ + 1 := by exact_mod_cast hlt2
    omega
  have hshift : ∀ k : ℤ,
      (∫⁻ ξ in I k, ENNReal.ofReal (‖fourierHat f ξ‖ ^ 2)) =
        ∫⁻ θ in Ico (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (‖fourierHat f (2 * Real.pi * (k : ℝ) + θ)‖ ^ 2) := by
    intro k
    have hpre : (fun θ : ℝ => 2 * Real.pi * (k : ℝ) + θ) ⁻¹' I k = Ico (0 : ℝ) (2 * Real.pi) := by
      ext θ
      simp only [mem_preimage, I, mem_Ico]
      push_cast
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp : MeasurePreserving (fun θ : ℝ => 2 * Real.pi * (k : ℝ) + θ) volume volume :=
      measurePreserving_add_left volume (2 * Real.pi * (k : ℝ))
    rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft _)
      (fun ξ => ENNReal.ofReal (‖fourierHat f ξ‖ ^ 2)) (I k), hpre]
  have hlint : (∫⁻ ξ : ℝ, ENNReal.ofReal (‖fourierHat f ξ‖ ^ 2)) =
      ENNReal.ofReal (2 * Real.pi * ∫ x in interval, (f x) ^ 2) := by
    rw [← setLIntegral_univ, hunion, lintegral_iUnion (fun _ => measurableSet_Ico) hdisj,
      tsum_congr hshift]
    have hmeas_k : ∀ k : ℤ,
        AEMeasurable (fun θ : ℝ => ENNReal.ofReal (‖fourierHat f (2 * Real.pi * (k : ℝ) + θ)‖ ^ 2))
          (volume.restrict (Ico (0 : ℝ) (2 * Real.pi))) := fun k =>
      (ENNReal.continuous_ofReal.comp (hcont.comp (continuous_const.add continuous_id))).measurable.aemeasurable
    rw [← lintegral_tsum hmeas_k]
    have hpt : ∀ θ : ℝ,
        (∑' k : ℤ, ENNReal.ofReal (‖fourierHat f (2 * Real.pi * (k : ℝ) + θ)‖ ^ 2)) =
          ENNReal.ofReal (∫ x in interval, (f x) ^ 2) := by
      intro θ
      have hpar := hasSum_sq_fourierHat_shift hf θ
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hpar.summable, hpar.tsum_eq]
    refine (setLIntegral_congr_fun measurableSet_Ico fun θ _ => hpt θ).trans ?_
    rw [setLIntegral_const, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _), mul_comm]
  have hint : Integrable (fun ξ : ℝ => ‖fourierHat f ξ‖ ^ 2) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  rw [hlint] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg h2pi.le (integral_nonneg fun _ => sq_nonneg _))).mp h1

lemma norm_L2I_eq (u : L2I) : ‖u‖ ^ 2 = ∫ x in interval, (u x) ^ 2 := by
  have h : inner ℝ u u = ∫ x in interval, inner ℝ (u x) (u x) := L2.inner_def u u
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change u x * u x = (u x) ^ 2
  ring

lemma l1_le_l2_interval (u : L2I) : ∫ x in interval, |u x| ≤ ‖u‖ := by
  have hmem1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μI := memLp_const 1
  have hmem2 : MemLp (fun x : ℝ => |u x|) 2 μI := (Lp.memLp u).abs
  have hi := abs_real_inner_le_norm (hmem1.toLp (fun _ => (1 : ℝ))) (hmem2.toLp (fun x => |u x|))
  have hinner : inner ℝ (hmem1.toLp (fun _ => (1 : ℝ))) (hmem2.toLp (fun x => |u x|)) =
      ∫ x in interval, |u x| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem1.coeFn_toLp, hmem2.coeFn_toLp] with x hx1 hx2
    change (hmem2.toLp (fun x => |u x|)) x * (hmem1.toLp (fun _ => (1 : ℝ))) x = |u x|
    rw [hx1, hx2, mul_one]
  have hn1 : ‖hmem1.toLp (fun _ => (1 : ℝ))‖ = 1 := by
    have hsq : ‖hmem1.toLp (fun _ => (1 : ℝ))‖ ^ 2 = 1 := by
      rw [norm_L2I_eq]
      have heq : ∫ x in interval, ((hmem1.toLp (fun _ => (1 : ℝ))) x) ^ 2 =
          ∫ _x in interval, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [hmem1.coeFn_toLp] with x hx
        rw [hx]; norm_num
      rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, interval, Real.volume_Icc]
      norm_num
    nlinarith [norm_nonneg (hmem1.toLp (fun _ => (1 : ℝ)))]
  have hn2 : ‖hmem2.toLp (fun x => |u x|)‖ = ‖u‖ := by
    have hsq : ‖hmem2.toLp (fun x => |u x|)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_L2I_eq, norm_L2I_eq]
      refine integral_congr_ae ?_
      filter_upwards [hmem2.coeFn_toLp] with x hx
      rw [hx, sq_abs]
    nlinarith [norm_nonneg (hmem2.toLp (fun x => |u x|)), norm_nonneg u]
  rw [hinner, hn1, hn2, one_mul, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hi
  exact hi

/-- Pointwise integral action of the Matérn kernel on `L²([0, 1])`. -/
def maternApply (nu rho variance : ℝ) (u : L2I) (x : ℝ) : ℝ :=
  ∫ y in interval, matern nu rho variance x y * u y

lemma abs_maternApply_le {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (hvar : 0 < variance)
    (u : L2I) (x : ℝ) : |maternApply nu rho variance u x| ≤ variance * ‖u‖ := by
  unfold maternApply
  have hu1 : IntegrableOn (fun y => |u y|) interval := ((Lp.memLp u).integrable one_le_two).abs
  calc
    |∫ y in interval, matern nu rho variance x y * u y|
      = ‖∫ y in interval, matern nu rho variance x y * u y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in interval, ‖matern nu rho variance x y * u y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in interval, variance * |u y| := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hu1.const_mul variance) (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_matern_le hnu hrho hvar x y) (abs_nonneg _)
    _ = variance * ∫ y in interval, |u y| := integral_const_mul _ _
    _ ≤ variance * ‖u‖ := mul_le_mul_of_nonneg_left (l1_le_l2_interval u) hvar.le

lemma continuous_maternApply {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (u : L2I) : Continuous (maternApply nu rho variance u) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => matern nu rho variance p.1 p.2)
      (Icc (x - 1) (x + 1) ×ˢ interval) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_matern hnu hrho).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hden_pos : 0 < ‖u‖ + 1 := by positivity
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / (‖u‖ + 1)) (div_pos hε hden_pos)
  refine ⟨min δ 1, lt_min hδpos zero_lt_one, fun x' hx' => ?_⟩
  have hx'1 : |x' - x| < 1 := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hx' (min_le_right δ 1)
  have hx'δ : |x' - x| < δ := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hx' (min_le_left δ 1)
  have hu_int : ∀ t : ℝ, IntegrableOn (fun y => matern nu rho variance t y * u y) interval := by
    intro t
    refine ((((Lp.memLp u).integrable one_le_two).abs).const_mul variance).mono' ?_ ?_
    · exact ((continuous_matern hnu hrho).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        (Lp.memLp u).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_matern_le hnu hrho hvar t y) (abs_nonneg _)
  rw [Real.dist_eq]
  unfold maternApply
  rw [← integral_sub (hu_int x') (hu_int x)]
  have hbound : |∫ y in interval, (matern nu rho variance x' y * u y - matern nu rho variance x y * u y)| ≤
      (ε / (‖u‖ + 1)) * ‖u‖ := by
    calc
      |∫ y in interval, (matern nu rho variance x' y * u y - matern nu rho variance x y * u y)|
        = ‖∫ y in interval, (matern nu rho variance x' y - matern nu rho variance x y) * u y‖ := by
            rw [Real.norm_eq_abs]; congr 1
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      _ ≤ ∫ y in interval, ‖(matern nu rho variance x' y - matern nu rho variance x y) * u y‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y in interval, (ε / (‖u‖ + 1)) * |u y| := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((((Lp.memLp u).integrable one_le_two).abs).const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            have hp1 : (x', y) ∈ Icc (x - 1) (x + 1) ×ˢ interval :=
              ⟨⟨by linarith [(abs_lt.mp hx'1).1], by linarith [(abs_lt.mp hx'1).2]⟩, hy⟩
            have hp2 : (x, y) ∈ Icc (x - 1) (x + 1) ×ˢ interval :=
              ⟨⟨by linarith, by linarith⟩, hy⟩
            have hpd : dist (x', y) (x, y) < δ := by
              rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq]
              exact ⟨hx'δ, hδpos⟩
            have hKdiff : |matern nu rho variance x' y - matern nu rho variance x y| < ε / (‖u‖ + 1) := by
              simpa [Real.dist_eq] using hδ (x', y) hp1 (x, y) hp2 hpd
            exact mul_le_mul_of_nonneg_right hKdiff.le (abs_nonneg _)
      _ = (ε / (‖u‖ + 1)) * ∫ y in interval, |u y| := integral_const_mul _ _
      _ ≤ (ε / (‖u‖ + 1)) * ‖u‖ :=
            mul_le_mul_of_nonneg_left (l1_le_l2_interval u) (div_pos hε hden_pos).le
  have hlt : (ε / (‖u‖ + 1)) * ‖u‖ < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    nlinarith
  exact lt_of_le_of_lt hbound hlt

lemma memLp_maternApply {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (u : L2I) : MemLp (maternApply nu rho variance u) 2 μI := by
  refine (memLp_const (variance * ‖u‖)).mono' (continuous_maternApply hnu hrho hvar u).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs]
  exact abs_maternApply_le hnu hrho hvar u x

/-- The bounded integral operator `T : L²([0, 1]) →L[ℝ] L²([0, 1])` with Matérn kernel. -/
def maternOp {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (hvar : 0 < variance) :
    L2I →L[ℝ] L2I :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_maternApply hnu hrho hvar u).toLp (maternApply nu rho variance u)
      map_add' := fun u v => by
        refine Lp.ext ?_
        filter_upwards [(memLp_maternApply hnu hrho hvar (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_maternApply hnu hrho hvar u).toLp _)
            ((memLp_maternApply hnu hrho hvar v).toLp _),
          (memLp_maternApply hnu hrho hvar u).coeFn_toLp,
          (memLp_maternApply hnu hrho hvar v).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold maternApply
        have hint_u : IntegrableOn (fun y => matern nu rho variance x y * u y) interval := by
          refine ((((Lp.memLp u).integrable one_le_two).abs).const_mul variance).mono' ?_ ?_
          · exact ((continuous_matern hnu hrho).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
              (Lp.memLp u).aestronglyMeasurable
          · refine Filter.Eventually.of_forall fun y => ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_matern_le hnu hrho hvar x y) (abs_nonneg _)
        have hint_v : IntegrableOn (fun y => matern nu rho variance x y * v y) interval := by
          refine ((((Lp.memLp v).integrable one_le_two).abs).const_mul variance).mono' ?_ ?_
          · exact ((continuous_matern hnu hrho).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
              (Lp.memLp v).aestronglyMeasurable
          · refine Filter.Eventually.of_forall fun y => ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_matern_le hnu hrho hvar x y) (abs_nonneg _)
        rw [← integral_add hint_u hint_v]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        refine Lp.ext ?_
        filter_upwards [(memLp_maternApply hnu hrho hvar (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_maternApply hnu hrho hvar u).toLp _),
          (memLp_maternApply hnu hrho hvar u).coeFn_toLp] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
        unfold maternApply
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    variance
    fun u => by
      have hsq : ‖(memLp_maternApply hnu hrho hvar u).toLp (maternApply nu rho variance u)‖ ^ 2 ≤
          (variance * ‖u‖) ^ 2 := by
        rw [norm_L2I_eq]
        have heq : ∫ x in interval,
            (((memLp_maternApply hnu hrho hvar u).toLp (maternApply nu rho variance u)) x) ^ 2 =
            ∫ x in interval, (maternApply nu rho variance u x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_maternApply hnu hrho hvar u).coeFn_toLp] with x hx
          rw [hx]
        rw [heq]
        have hpt : ∀ x : ℝ, (maternApply nu rho variance u x) ^ 2 ≤ (variance * ‖u‖) ^ 2 := by
          intro x
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_maternApply_le hnu hrho hvar u x) 2
        calc
          ∫ x in interval, (maternApply nu rho variance u x) ^ 2
            ≤ ∫ _x in interval, (variance * ‖u‖) ^ 2 := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                  (integrable_const _) (Filter.Eventually.of_forall hpt)
          _ = (variance * ‖u‖) ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, interval, Real.volume_Icc]
                norm_num
      change ‖(memLp_maternApply hnu hrho hvar u).toLp (maternApply nu rho variance u)‖ ≤ variance * ‖u‖
      nlinarith [norm_nonneg ((memLp_maternApply hnu hrho hvar u).toLp (maternApply nu rho variance u)),
        mul_nonneg hvar.le (norm_nonneg u)]

lemma maternOp_coe_ae {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (hvar : 0 < variance)
    (u : L2I) : (maternOp hnu hrho hvar u : ℝ → ℝ) =ᵐ[μI] maternApply nu rho variance u :=
  (memLp_maternApply hnu hrho hvar u).coeFn_toLp

lemma inner_maternOp {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (hvar : 0 < variance)
    (u v : L2I) :
    inner ℝ (maternOp hnu hrho hvar u) v =
      ∫ x in interval, v x * ∫ y in interval, matern nu rho variance x y * u y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [maternOp_coe_ae hnu hrho hvar u] with x hx
  change v x * (maternOp hnu hrho hvar u) x = v x * maternApply nu rho variance u x
  rw [hx]

lemma maternOp_isSymmetric {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (hvar : 0 < variance) :
    (maternOp hnu hrho hvar).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (maternOp hnu hrho hvar u) v = inner ℝ u (maternOp hnu hrho hvar v)
  conv_rhs => rw [real_inner_comm]
  rw [inner_maternOp hnu hrho hvar u v, inner_maternOp hnu hrho hvar v u]
  have hint_prod : Integrable (fun p : ℝ × ℝ => v p.1 * (matern nu rho variance p.1 p.2 * u p.2))
      (μI.prod μI) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (variance * |v p.1|) * |u p.2|) (μI.prod μI) :=
      ((((Lp.memLp v).integrable one_le_two).abs).const_mul variance).mul_prod
        (((Lp.memLp u).integrable one_le_two).abs)
    refine hdom.mono' ?_ ?_
    · have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => matern nu rho variance p.1 p.2) (μI.prod μI) :=
        (continuous_matern hnu hrho).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun p : ℝ × ℝ => v p.1) (μI.prod μI) :=
        (Lp.memLp v).aestronglyMeasurable.comp_fst
      have hu : AEStronglyMeasurable (fun p : ℝ × ℝ => u p.2) (μI.prod μI) :=
        (Lp.memLp u).aestronglyMeasurable.comp_snd
      exact hv.mul (hm.mul hu)
    · refine Filter.Eventually.of_forall fun p => ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hK := abs_matern_le hnu hrho hvar p.1 p.2
      calc |v p.1| * (|matern nu rho variance p.1 p.2| * |u p.2|)
        ≤ |v p.1| * (variance * |u p.2|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (abs_nonneg _)) (abs_nonneg _)
        _ = variance * |v p.1| * |u p.2| := by ring
  have h1 : (∫ x in interval, v x * ∫ y in interval, matern nu rho variance x y * u y) =
      ∫ x in interval, ∫ y in interval, v x * (matern nu rho variance x y * u y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_const_mul]
  rw [h1, integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [matern_symm]; ring

/-- Spectral quadratic form of the Matérn operator via Fubini. -/
lemma inner_maternOp_self {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (u : L2I) :
    inner ℝ u (maternOp hnu hrho hvar u) =
      (variance / ∫ ξ, spectralWeight nu rho ξ) *
        ∫ ξ, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 := by
  rw [real_inner_comm, inner_maternOp hnu hrho hvar u u]
  let Z : ℝ := ∫ ξ, spectralWeight nu rho ξ
  have hu1 : IntegrableOn (u : ℝ → ℝ) interval := (Lp.memLp u).integrable one_le_two
  -- Express double integral as (variance / Z) * ∫∫∫ u(x) u(y) cos(ξ(x-y)) w(ξ)
  have htriple : Integrable
      (fun q : (ℝ × ℝ) × ℝ => (u q.1.1 * u q.1.2) * (Real.cos (q.2 * (q.1.1 - q.1.2)) * spectralWeight nu rho q.2))
      ((μI.prod μI).prod volume) := by
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ => (|u q.1.1| * |u q.1.2|) * spectralWeight nu rho q.2)
        ((μI.prod μI).prod volume) :=
      (hu1.abs.mul_prod hu1.abs).mul_prod (integrable_spectralWeight hnu hrho)
    refine hdom.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => u q.1.1 * u q.1.2) ((μI.prod μI).prod volume) :=
        ((Lp.memLp u).aestronglyMeasurable.comp_fst.mul (Lp.memLp u).aestronglyMeasurable.comp_snd).comp_fst
      have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          Real.cos (q.2 * (q.1.1 - q.1.2)) * spectralWeight nu rho q.2) :=
        (Real.continuous_cos.comp (continuous_snd.mul
          ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))).mul
          ((spectralWeight_continuous hnu hrho).comp continuous_snd)
      exact h1.mul h2.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun q => ?_
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg (spectralWeight_nonneg hnu hrho q.2)]
      calc |u q.1.1| * |u q.1.2| * (|Real.cos (q.2 * (q.1.1 - q.1.2))| * spectralWeight nu rho q.2)
        ≤ |u q.1.1| * |u q.1.2| * (1 * spectralWeight nu rho q.2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (spectralWeight_nonneg hnu hrho q.2))
            (by positivity)
        _ = |u q.1.1| * |u q.1.2| * spectralWeight nu rho q.2 := by rw [one_mul]
  have hL : (∫ x in interval, u x * ∫ y in interval, matern nu rho variance x y * u y) =
      (variance / Z) * ∫ p : ℝ × ℝ,
        ∫ ξ : ℝ, (u p.1 * u p.2) * (Real.cos (ξ * (p.1 - p.2)) * spectralWeight nu rho ξ)
        ∂volume ∂(μI.prod μI) := by
    have h1 : (∫ x in interval, u x * ∫ y in interval, matern nu rho variance x y * u y) =
        ∫ p : ℝ × ℝ, u p.1 * (matern nu rho variance p.1 p.2 * u p.2) ∂(μI.prod μI) := by
      have hint_p : Integrable (fun p : ℝ × ℝ => u p.1 * (matern nu rho variance p.1 p.2 * u p.2))
          (μI.prod μI) := by
        have hdom : Integrable (fun p : ℝ × ℝ => (variance * |u p.1|) * |u p.2|) (μI.prod μI) :=
          (hu1.abs.const_mul variance).mul_prod hu1.abs
        refine hdom.mono' ?_ ?_
        · exact (Lp.memLp u).aestronglyMeasurable.comp_fst.mul
            ((continuous_matern hnu hrho).aestronglyMeasurable.mul
              (Lp.memLp u).aestronglyMeasurable.comp_snd)
        · refine Filter.Eventually.of_forall fun p => ?_
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |u p.1| * (|matern nu rho variance p.1 p.2| * |u p.2|)
            ≤ |u p.1| * (variance * |u p.2|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (abs_matern_le hnu hrho hvar p.1 p.2) (abs_nonneg _))
                (abs_nonneg _)
            _ = variance * |u p.1| * |u p.2| := by ring
      rw [integral_prod _ hint_p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [integral_const_mul]
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [integral_const_mul]
    unfold matern
    change u p.1 * (variance * (∫ ξ, Real.cos (ξ * (p.1 - p.2)) * spectralWeight nu rho ξ) / Z * u p.2) = _
    ring
  rw [hL, integral_integral_swap htriple]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hcos_int : IntegrableOn (fun x => u x * Real.cos (ξ * x)) interval := by
    refine hu1.abs.mono' ?_ ?_
    · exact (Lp.memLp u).aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |u x| * |Real.cos (ξ * x)| ≤ |u x| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |u x| := mul_one _
  have hsin_int : IntegrableOn (fun x => u x * Real.sin (ξ * x)) interval := by
    refine hu1.abs.mono' ?_ ?_
    · exact (Lp.memLp u).aestronglyMeasurable.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |u x| * |Real.sin (ξ * x)| ≤ |u x| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |u x| := mul_one _
  have hpt : ∀ p : ℝ × ℝ,
      (u p.1 * u p.2) * (Real.cos (ξ * (p.1 - p.2)) * spectralWeight nu rho ξ) =
        spectralWeight nu rho ξ *
          ((u p.1 * Real.cos (ξ * p.1)) * (u p.2 * Real.cos (ξ * p.2)) +
           (u p.1 * Real.sin (ξ * p.1)) * (u p.2 * Real.sin (ξ * p.2))) := by
    intro p
    rw [mul_sub, Real.cos_sub]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_add (hcos_int.mul_prod hcos_int) (hsin_int.mul_prod hsin_int)]
  have hpc : (∫ p : ℝ × ℝ, (u p.1 * Real.cos (ξ * p.1)) * (u p.2 * Real.cos (ξ * p.2)) ∂(μI.prod μI)) =
      (∫ x in interval, u x * Real.cos (ξ * x)) ^ 2 := by
    rw [integral_prod_mul (f := fun x => u x * Real.cos (ξ * x)) (g := fun y => u y * Real.cos (ξ * y)), sq]
  have hps : (∫ p : ℝ × ℝ, (u p.1 * Real.sin (ξ * p.1)) * (u p.2 * Real.sin (ξ * p.2)) ∂(μI.prod μI)) =
      (∫ x in interval, u x * Real.sin (ξ * x)) ^ 2 := by
    rw [integral_prod_mul (f := fun x => u x * Real.sin (ξ * x)) (g := fun y => u y * Real.sin (ξ * y)), sq]
  rw [hpc, hps, norm_sq_fourierHat_eq hu1 ξ]

lemma inner_maternOp_self_nonneg {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (u : L2I) :
    0 ≤ inner ℝ u (maternOp hnu hrho hvar u) := by
  rw [inner_maternOp_self hnu hrho hvar u]
  have hZ := integral_spectralWeight_pos hnu hrho
  exact mul_nonneg (by positivity)
    (integral_nonneg fun ξ => mul_nonneg (spectralWeight_nonneg hnu hrho ξ) (sq_nonneg _))

lemma inner_maternOp_self_pos {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) {u : L2I} (hu : u ≠ 0) :
    0 < inner ℝ u (maternOp hnu hrho hvar u) := by
  have hnn := inner_maternOp_self_nonneg hnu hrho hvar u
  rcases hnn.lt_or_eq with hpos | heq
  · exact hpos
  · exfalso
    rw [inner_maternOp_self hnu hrho hvar u] at heq
    have hZ := integral_spectralWeight_pos hnu hrho
    have hc : 0 < variance / ∫ ξ, spectralWeight nu rho ξ := by positivity
    have hint0 : ∫ ξ, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 = 0 := by
      have := mul_eq_zero.mp heq.symm
      rcases this with h1 | h2
      · linarith
      · exact h2
    have hu1 : IntegrableOn (u : ℝ → ℝ) interval := (Lp.memLp u).integrable one_le_two
    have hcont : Continuous (fun ξ => spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) :=
      (spectralWeight_continuous hnu hrho).mul (((continuous_fourierHat hu1).norm).pow 2)
    have hint : Integrable (fun ξ => spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) := by
      have hbd : ∀ ξ, ‖fourierHat (u : ℝ → ℝ) ξ‖ ≤ ‖u‖ := fun ξ => by
        unfold fourierHat
        calc
          ‖∫ x in interval, ((u x : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))‖
            ≤ ∫ x in interval, ‖((u x : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ x in interval, |u x| := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hre : (-Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
              rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
          _ ≤ ‖u‖ := l1_le_l2_interval u
      refine ((integrable_spectralWeight hnu hrho).mul_const (‖u‖ ^ 2)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (spectralWeight_nonneg hnu hrho ξ) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd ξ) 2)
        (spectralWeight_nonneg hnu hrho ξ)
    have hall0 : ∀ ξ : ℝ, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨ξ₀, hξ₀⟩ := hne
      have hpos := integral_pos_of_integrable_nonneg_nonzero (x := ξ₀) hcont hint
        (fun ξ => mul_nonneg (spectralWeight_nonneg hnu hrho ξ) (sq_nonneg _)) hξ₀
      linarith
    have hhat0 : ∀ ξ : ℝ, fourierHat (u : ℝ → ℝ) ξ = 0 := by
      intro ξ
      have h1 := hall0 ξ
      rcases mul_eq_zero.mp h1 with hw | hf
      · exact absurd hw (spectralWeight_pos hnu hrho ξ).ne'
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hf)
    have hpar := hasSum_sq_fourierHat_shift (Lp.memLp u) 0
    have hzero_sum : ∫ x in interval, (u x) ^ 2 = 0 := by
      have heq0 : (fun k : ℤ => ‖fourierHat (u : ℝ → ℝ) (2 * Real.pi * (k : ℝ) + 0)‖ ^ 2) =
          fun _ => 0 := by
        ext k; simp [hhat0]
      rw [heq0] at hpar
      exact hpar.unique hasSum_zero
    have hnorm0 : ‖u‖ ^ 2 = 0 := by rw [norm_L2I_eq, hzero_sum]
    exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

private lemma isCompactOperator_rankOne (L : L2I →L[ℝ] ℝ) (v : L2I) :
    IsCompactOperator (L.smulRight v) := by
  let K : Set L2I := (fun c : ℝ => c • v) '' Metric.closedBall (0 : ℝ) ‖L‖
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℝ) ‖L‖).image (continuous_id.smul continuous_const)
  have hsub : (L.smulRight v) '' Metric.closedBall (0 : L2I) 1 ⊆ K := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨L u, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    calc ‖L u‖ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg L)
      _ = ‖L‖ := mul_one _
  have hcomp_lin : IsCompactOperator ((L.smulRight v).toLinearMap) := by
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  exact hcomp_lin

private lemma isCompactOperator_sum {ι : Type*} (s : Finset ι) (F : ι → L2I →L[ℝ] L2I)
    (h : ∀ i ∈ s, IsCompactOperator (F i)) :
    IsCompactOperator (⇑(∑ i ∈ s, F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [FunLike.coe_add] using h1

/-- Compactness of `maternOp` via uniform piecewise-constant finite-rank approximation. -/
lemma isCompactOperator_maternOp {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) : IsCompactOperator (maternOp hnu hrho hvar) := by
  let cell (N : ℕ) (i : Fin N) : Set ℝ :=
    Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ))
  let ind (N : ℕ) (i : Fin N) : L2I :=
    indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (cell N i)) (measure_ne_top μI _) (1 : ℝ)
  let gridOp (N : ℕ) : L2I →L[ℝ] L2I :=
    ∑ i : Fin N, ∑ j : Fin N,
      (matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ))) •
        ((innerSL ℝ (ind N j)).smulRight (ind N i))
  have hgrid_compact : ∀ N : ℕ, IsCompactOperator (gridOp N) := by
    intro N
    refine isCompactOperator_sum Finset.univ _ fun i _ =>
      isCompactOperator_sum Finset.univ _ fun j _ => ?_
    have h1 := isCompactOperator_rankOne (innerSL ℝ (ind N j)) (ind N i)
    let c : ℝ := matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ))
    have h2 : IsCompactOperator (c • ((innerSL ℝ (ind N j)).smulRight (ind N i) : L2I → L2I)) :=
      h1.smul c
    exact h2
  have htend : Tendsto (fun N : ℕ => gridOp (N + 1)) atTop (𝓝 (maternOp hnu hrho hvar)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc : UniformContinuousOn (fun p : ℝ × ℝ => matern nu rho variance p.1 p.2)
        (interval ×ˢ interval) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (continuous_matern hnu hrho).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (by linarith)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    refine ⟨M, fun n hn => ?_⟩
    let N := n + 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1N_lt : (1 : ℝ) / (N : ℝ) < δ := by
      have hMn : (M : ℝ) < (N : ℝ) := by
        dsimp [N]; exact_mod_cast (by omega : M < n + 1)
      have h1 : 1 / δ < (N : ℝ) := hM.trans hMn
      exact (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ hδpos).mp h1 |>.trans_eq (mul_comm _ _))
    rw [dist_eq_norm, norm_sub_rev]
    have hop_le : ‖maternOp hnu hrho hvar - gridOp N‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => ?_
      have hinner_ind : ∀ j : Fin N, inner ℝ (ind N j) u = ∫ y in cell N j, u y := by
        intro j
        rw [L2.inner_def]
        have hind_ae : (ind N j : ℝ → ℝ) =ᵐ[μI] (cell N j).indicator (fun _ => (1 : ℝ)) :=
          indicatorConstLp_coeFn
        have h1 : ∫ y, inner ℝ ((ind N j) y) (u y) ∂μI =
            ∫ y, (cell N j).indicator (fun _ => (1 : ℝ)) y * u y ∂μI := by
          refine integral_congr_ae ?_
          filter_upwards [hind_ae] with y hy
          change u y * (ind N j) y = (cell N j).indicator (fun _ => (1 : ℝ)) y * u y
          rw [hy, mul_comm]
        rw [h1]
        have h2 : (fun y => (cell N j).indicator (fun _ => (1 : ℝ)) y * u y) =
            (cell N j).indicator (fun y => u y) := by
          ext y; by_cases hy : y ∈ cell N j <;> simp [hy]
        rw [h2, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
        have hsub : cell N j ∩ interval = cell N j := by
          refine inter_eq_left.mpr fun y hy => ?_
          simp only [cell, mem_Ico] at hy
          simp only [interval, mem_Icc]
          have h1 : (0 : ℝ) ≤ (j.val : ℝ) / (N : ℝ) := by positivity
          have h2 : ((j.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
            rw [div_le_one hNpos]
            exact_mod_cast j.isLt
          exact ⟨by linarith, by linarith⟩
        rw [hsub]
      have hcells_union : ⋃ j : Fin N, cell N j = Ico (0 : ℝ) 1 := by
        ext y
        simp only [mem_iUnion, cell, mem_Ico]
        constructor
        · rintro ⟨j, hj1, hj2⟩
          have h0 : (0 : ℝ) ≤ (j.val : ℝ) / (N : ℝ) := by positivity
          have h1 : ((j.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
            rw [div_le_one hNpos]; exact_mod_cast j.isLt
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨hy0, hy1⟩
          let idx : ℕ := Nat.floor ((N : ℝ) * y)
          have hidx_lt : idx < N := by
            rw [Nat.floor_lt (by positivity)]
            nlinarith
          refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
          · rw [div_le_iff₀ hNpos]
            dsimp only [idx]
            simpa [mul_comm] using Nat.floor_le (by positivity : 0 ≤ (N : ℝ) * y)
          · rw [lt_div_iff₀ hNpos]
            dsimp only [idx]
            simpa [mul_comm] using Nat.lt_floor_add_one ((N : ℝ) * y)
      have hcells_disj : Pairwise (Function.onFun Disjoint (cell N)) := by
        intro i j hij
        dsimp [Function.onFun]
        rw [Set.disjoint_left]
        intro y hi hj
        simp only [cell, mem_Ico] at hi hj
        have h1 : (i.val : ℝ) < (j.val : ℝ) + 1 := by
          have := lt_of_le_of_lt hi.1 hj.2
          exact (div_lt_div_iff_of_pos_right hNpos).mp this
        have h2 : (j.val : ℝ) < (i.val : ℝ) + 1 := by
          have := lt_of_le_of_lt hj.1 hi.2
          exact (div_lt_div_iff_of_pos_right hNpos).mp this
        have h1' : i.val < j.val + 1 := by exact_mod_cast h1
        have h2' : j.val < i.val + 1 := by exact_mod_cast h2
        exact hij (Fin.ext (by omega))
      -- Bound pointwise on each cell N i for x ∈ Ico 0 1
      have hgrid_ae : (gridOp N u : ℝ → ℝ) =ᵐ[μI]
          fun x => ∑ i : Fin N, (cell N i).indicator
            (fun _ => ∑ j : Fin N,
              matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ)) *
                ∫ y in cell N j, u y) x := by
        -- Expand gridOp N u via finite sums of indicatorConstLp
        have hsum_ae : ∀ (s : Finset (Fin N)) (c : Fin N → ℝ),
            ((∑ i ∈ s, c i • ind N i : L2I) : ℝ → ℝ) =ᵐ[μI]
              fun x => ∑ i ∈ s, (cell N i).indicator (fun _ => c i) x := by
          intro s c
          classical
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact Lp.coeFn_zero ℝ 2 μI
          | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            have hind_a : (ind N a : ℝ → ℝ) =ᵐ[μI] (cell N a).indicator (fun _ => (1 : ℝ)) :=
              indicatorConstLp_coeFn
            filter_upwards [Lp.coeFn_add (c a • ind N a) (∑ i ∈ s, c i • ind N i),
              Lp.coeFn_smul (c a) (ind N a), hind_a, ih] with x hadd hsm hind hih
            rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hind, hih]
            by_cases hx : x ∈ cell N a
            · simp only [cell] at hx ⊢; simp [hx]
            · simp only [cell] at hx ⊢; simp [hx]
        have hgrid_eq : gridOp N u =
            ∑ i : Fin N, (∑ j : Fin N,
              matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ)) *
                ∫ y in cell N j, u y) • ind N i := by
          dsimp [gridOp]
          simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
            Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hinner_ind,
            smul_smul, ← Finset.sum_smul]
        rw [hgrid_eq]
        exact hsum_ae Finset.univ _
      have hdiff_pt : ∀ᵐ x ∂μI, |((maternOp hnu hrho hvar - gridOp N) u) x| ≤ (ε / 2) * ‖u‖ := by
        have hxIco : ∀ᵐ x ∂μI, x ∈ Ico (0 : ℝ) 1 := by
          change ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ∈ Ico (0 : ℝ) 1
          rw [ae_restrict_iff' measurableSet_Icc]
          have hdiff : volume (interval \ Ico (0 : ℝ) 1) = 0 := by
            have hsub : interval \ Ico (0 : ℝ) 1 ⊆ {(1 : ℝ)} := by
              intro x hx; simp only [Set.mem_sdiff, interval, mem_Icc, mem_Ico, not_and_or, not_lt] at hx
              rcases hx.2 with h | h
              · linarith
              · simp [le_antisymm hx.1.2 h]
            exact measure_mono_null hsub (measure_singleton 1)
          filter_upwards [compl_mem_ae_iff.mpr hdiff] with x hx hxI
          by_contra hnot
          exact hx ⟨hxI, hnot⟩
        filter_upwards [Lp.coeFn_sub (maternOp hnu hrho hvar u) (gridOp N u),
          maternOp_coe_ae hnu hrho hvar u, hgrid_ae, hxIco] with x hsub hT hG hx
        rw [sub_apply, hsub, Pi.sub_apply, hT, hG]
        rw [← hcells_union] at hx
        rcases mem_iUnion.mp hx with ⟨i, hxi⟩
        have hGx : (∑ i' : Fin N, (cell N i').indicator
            (fun _ => ∑ j : Fin N,
              matern nu rho variance ((i'.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ)) *
                ∫ y in cell N j, u y) x) =
            ∑ j : Fin N, matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ)) *
              ∫ y in cell N j, u y := by
          rw [Finset.sum_eq_single i]
          · simp [hxi]
          · intro i' _ hi'
            have hnot : x ∉ cell N i' := Set.disjoint_left.mp (hcells_disj hi'.symm) hxi
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hGx]
        have hu_int_I : IntegrableOn (u : ℝ → ℝ) interval := (Lp.memLp u).integrable one_le_two
        have hu_abs_I : IntegrableOn (fun y => |u y|) interval := hu_int_I.abs
        have hu_int : IntegrableOn (fun y => matern nu rho variance x y * u y) interval := by
          refine (hu_abs_I.const_mul variance).mono' ?_ ?_
          · exact ((continuous_matern hnu hrho).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
              (Lp.memLp u).aestronglyMeasurable
          · refine Filter.Eventually.of_forall fun y => ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_matern_le hnu hrho hvar x y) (abs_nonneg _)
        have hbi : (⋃ j ∈ (Finset.univ : Finset (Fin N)), cell N j) = Ico (0 : ℝ) 1 := by
          simpa using hcells_union
        have hTx : maternApply nu rho variance u x =
            ∑ j : Fin N, ∫ y in cell N j, matern nu rho variance x y * u y := by
          unfold maternApply interval
          rw [← setIntegral_congr_set Ico_ae_eq_Icc, ← hbi,
            integral_biUnion_finset Finset.univ (fun _ _ => measurableSet_Ico)
              (fun j₁ _ j₂ _ h => hcells_disj h)]
          intro j _
          refine hu_int.mono_set fun y hy => ?_
          simp only [mem_Ico] at hy
          simp only [interval, mem_Icc]
          have h0 : (0 : ℝ) ≤ (j.val : ℝ) / (N : ℝ) := by positivity
          have h1 : ((j.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
            rw [div_le_one hNpos]; exact_mod_cast j.isLt
          exact ⟨by linarith, by linarith⟩
        rw [hTx, ← Finset.sum_sub_distrib]
        have hcell_bound : ∀ j : Fin N,
            |(∫ y in cell N j, matern nu rho variance x y * u y) -
              matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ)) *
                ∫ y in cell N j, u y| ≤ (ε / 2) * ∫ y in cell N j, |u y| := by
          intro j
          rw [← integral_const_mul]
          have hu_j : IntegrableOn (u : ℝ → ℝ) (cell N j) :=
            hu_int_I.mono_set fun y hy => by
              simp only [cell, mem_Ico] at hy; simp only [interval, mem_Icc]
              have h0 : (0 : ℝ) ≤ (j.val : ℝ) / (N : ℝ) := by positivity
              have h1 : ((j.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
                rw [div_le_one hNpos]; exact_mod_cast j.isLt
              exact ⟨by linarith, by linarith⟩
          have hku_j : IntegrableOn (fun y => matern nu rho variance x y * u y) (cell N j) :=
            hu_int.mono_set fun y hy => by
              simp only [cell, mem_Ico] at hy; simp only [interval, mem_Icc]
              have h0 : (0 : ℝ) ≤ (j.val : ℝ) / (N : ℝ) := by positivity
              have h1 : ((j.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
                rw [div_le_one hNpos]; exact_mod_cast j.isLt
              exact ⟨by linarith, by linarith⟩
          rw [← integral_sub hku_j (hu_j.const_mul _)]
          calc
            |∫ y in cell N j, (matern nu rho variance x y * u y -
                matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ)) * u y)|
              = ‖∫ y in cell N j, (matern nu rho variance x y -
                  matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ))) * u y‖ := by
                rw [Real.norm_eq_abs]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
            _ ≤ ∫ y in cell N j, ‖(matern nu rho variance x y -
                  matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ))) * u y‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ y in cell N j, (ε / 2) * |u y| := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                  (hu_j.abs.const_mul _) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
                rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                have hp1 : (x, y) ∈ interval ×ˢ interval := by
                  simp only [cell, mem_Ico] at hxi hy
                  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) / (N : ℝ) := by positivity
                  have hi1 : ((i.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
                    rw [div_le_one hNpos]; exact_mod_cast i.isLt
                  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) / (N : ℝ) := by positivity
                  have hj1 : ((j.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
                    rw [div_le_one hNpos]; exact_mod_cast j.isLt
                  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
                have hp2 : (((i.val : ℝ) / (N : ℝ)), ((j.val : ℝ) / (N : ℝ))) ∈ interval ×ˢ interval := by
                  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) / (N : ℝ) := by positivity
                  have hi1 : (i.val : ℝ) / (N : ℝ) ≤ 1 := by
                    rw [div_le_one hNpos]; exact_mod_cast (le_of_lt i.isLt)
                  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) / (N : ℝ) := by positivity
                  have hj1 : (j.val : ℝ) / (N : ℝ) ≤ 1 := by
                    rw [div_le_one hNpos]; exact_mod_cast (le_of_lt j.isLt)
                  exact ⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩
                have hdist : dist (x, y) (((i.val : ℝ) / (N : ℝ)), ((j.val : ℝ) / (N : ℝ))) < δ := by
                  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
                  simp only [cell, mem_Ico] at hxi hy
                  have hd1 : |x - (i.val : ℝ) / (N : ℝ)| < 1 / (N : ℝ) := by
                    rw [abs_of_nonneg (by linarith)]
                    have : (((i.val : ℝ) + 1) / (N : ℝ)) - (i.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
                      field_simp [hNpos.ne']; ring
                    linarith
                  have hd2 : |y - (j.val : ℝ) / (N : ℝ)| < 1 / (N : ℝ) := by
                    rw [abs_of_nonneg (by linarith)]
                    have : (((j.val : ℝ) + 1) / (N : ℝ)) - (j.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
                      field_simp [hNpos.ne']; ring
                    linarith
                  exact ⟨hd1.trans h1N_lt, hd2.trans h1N_lt⟩
                have hKdiff : |matern nu rho variance x y -
                    matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ))| < ε / 2 := by
                  simpa [Real.dist_eq] using hδ (x, y) hp1 _ hp2 hdist
                exact mul_le_mul_of_nonneg_right hKdiff.le (abs_nonneg _)
            _ = (ε / 2) * ∫ y in cell N j, |u y| := integral_const_mul _ _
        calc
          |∑ j : Fin N, ((∫ y in cell N j, matern nu rho variance x y * u y) -
              matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ)) *
                ∫ y in cell N j, u y)|
            ≤ ∑ j : Fin N, |(∫ y in cell N j, matern nu rho variance x y * u y) -
                matern nu rho variance ((i.val : ℝ) / (N : ℝ)) ((j.val : ℝ) / (N : ℝ)) *
                  ∫ y in cell N j, u y| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin N, (ε / 2) * ∫ y in cell N j, |u y| :=
              Finset.sum_le_sum fun j _ => hcell_bound j
          _ = (ε / 2) * ∑ j : Fin N, ∫ y in cell N j, |u y| := (Finset.mul_sum _ _ _).symm
          _ = (ε / 2) * ∫ y in interval, |u y| := by
              congr 1
              rw [← integral_biUnion_finset Finset.univ (fun _ _ => measurableSet_Ico)
                (fun j₁ _ j₂ _ h => hcells_disj h) (fun j _ =>
                  hu_abs_I.mono_set fun y hy => by
                    simp only [mem_Ico] at hy; simp only [interval, mem_Icc]
                    have h0 : (0 : ℝ) ≤ (j.val : ℝ) / (N : ℝ) := by positivity
                    have h1 : ((j.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
                      rw [div_le_one hNpos]; exact_mod_cast j.isLt
                    exact ⟨by linarith, by linarith⟩),
                hbi]
              unfold interval
              exact setIntegral_congr_set Ico_ae_eq_Icc
          _ ≤ (ε / 2) * ‖u‖ := mul_le_mul_of_nonneg_left (l1_le_l2_interval u) (by linarith)
      have hsq : ‖(maternOp hnu hrho hvar - gridOp N) u‖ ^ 2 ≤ ((ε / 2) * ‖u‖) ^ 2 := by
        rw [norm_L2I_eq]
        calc
          ∫ x in interval, (((maternOp hnu hrho hvar - gridOp N) u) x) ^ 2
            ≤ ∫ _x in interval, ((ε / 2) * ‖u‖) ^ 2 := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                  (integrable_const _) ?_
                filter_upwards [hdiff_pt] with x hx
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hx 2
          _ = ((ε / 2) * ‖u‖) ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, interval, Real.volume_Icc]
                norm_num
      nlinarith [norm_nonneg ((maternOp hnu hrho hvar - gridOp N) u),
        mul_nonneg (by linarith : (0 : ℝ) ≤ ε / 2) (norm_nonneg u)]
    linarith
  exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall fun N => hgrid_compact (N + 1))

-- === SpectralMercer ===
/-- Disjoint step-function basis of size `N` on `[0, 1]`, proving `L2I` is infinite-dimensional
and serving as the lower-bound test subspace. -/
def stepCell (N : ℕ) (i : Fin N) : Set ℝ :=
  Ico ((i.val : ℝ) / (N : ℝ)) (((i.val : ℝ) + 1) / (N : ℝ))

def stepInd (N : ℕ) (i : Fin N) : L2I :=
  indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (stepCell N i))
    (measure_ne_top μI _) (Real.sqrt (N : ℝ))

lemma stepCell_disjoint {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Disjoint (stepCell N i) (stepCell N j) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    positivity
  rw [Set.disjoint_left]
  intro y hi hj
  simp only [stepCell, mem_Ico] at hi hj
  have h1 : (i.val : ℝ) < (j.val : ℝ) + 1 :=
    (div_lt_div_iff_of_pos_right hNpos).mp (lt_of_le_of_lt hi.1 hj.2)
  have h2 : (j.val : ℝ) < (i.val : ℝ) + 1 :=
    (div_lt_div_iff_of_pos_right hNpos).mp (lt_of_le_of_lt hj.1 hi.2)
  have h1' : i.val < j.val + 1 := by exact_mod_cast h1
  have h2' : j.val < i.val + 1 := by exact_mod_cast h2
  exact hij (Fin.ext (by omega))

lemma stepCell_subset_interval {N : ℕ} (i : Fin N) : stepCell N i ⊆ interval := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    positivity
  intro y hy
  simp only [stepCell, mem_Ico] at hy
  simp only [interval, mem_Icc]
  have h0 : (0 : ℝ) ≤ (i.val : ℝ) / (N : ℝ) := by positivity
  have h1 : ((i.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast i.isLt
  exact ⟨by linarith, by linarith⟩

lemma orthonormal_stepInd {N : ℕ} (hN : 0 < N) : Orthonormal ℝ (stepInd N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [orthonormal_iff_ite]
  intro i j
  have hi : (stepInd N i : ℝ → ℝ) =ᵐ[μI] (stepCell N i).indicator (fun _ => Real.sqrt (N : ℝ)) :=
    indicatorConstLp_coeFn
  have hj : (stepInd N j : ℝ → ℝ) =ᵐ[μI] (stepCell N j).indicator (fun _ => Real.sqrt (N : ℝ)) :=
    indicatorConstLp_coeFn
  rw [L2.inner_def]
  have heq : ∫ x in interval, inner ℝ ((stepInd N i) x) ((stepInd N j) x) =
      ∫ x in interval,
        (stepCell N i).indicator (fun _ => Real.sqrt (N : ℝ)) x *
        (stepCell N j).indicator (fun _ => Real.sqrt (N : ℝ)) x := by
    refine integral_congr_ae ?_
    filter_upwards [hi, hj] with x hxi hxj
    change (stepInd N j) x * (stepInd N i) x = _
    rw [hxi, hxj, mul_comm]
  rw [heq]
  split_ifs with hij
  · subst hij
    have hpt : (fun x => (stepCell N i).indicator (fun _ => Real.sqrt (N : ℝ)) x *
        (stepCell N i).indicator (fun _ => Real.sqrt (N : ℝ)) x) =
        (stepCell N i).indicator (fun _ => (N : ℝ)) := by
      ext x
      by_cases hx : x ∈ stepCell N i
      · simp [hx, Real.mul_self_sqrt hNpos.le]
      · simp [hx]
    rw [hpt]
    have hmeas : MeasurableSet (stepCell N i) := measurableSet_Ico
    change (∫ x in interval, (stepCell N i).indicator (fun _ => (N : ℝ)) x) = 1
    rw [integral_indicator hmeas, Measure.restrict_restrict hmeas,
      inter_eq_left.mpr (stepCell_subset_interval i)]
    unfold stepCell
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico]
    have hsub : (((i.val : ℝ) + 1) / (N : ℝ)) - (i.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      field_simp [hNpos.ne']; ring
    rw [hsub, ENNReal.toReal_ofReal (by positivity)]
    field_simp [hNpos.ne']
  · have hzero : (fun x => (stepCell N i).indicator (fun _ => Real.sqrt (N : ℝ)) x *
        (stepCell N j).indicator (fun _ => Real.sqrt (N : ℝ)) x) = fun _ => 0 := by
      ext x
      by_cases hxi : x ∈ stepCell N i
      · have hxj : x ∉ stepCell N j := Set.disjoint_left.mp (stepCell_disjoint hij) hxi
        simp [hxi, hxj]
      · simp [hxi]
    rw [hzero, integral_zero]

/-- For any finite family `v : Fin n → L2I`, there is a unit vector orthogonal to all `v k`. -/
lemma exists_unit_orthogonal_fin {n : ℕ} (v : Fin n → L2I) :
    ∃ u : L2I, ‖u‖ = 1 ∧ ∀ k : Fin n, inner ℝ u (v k) = 0 := by
  let b := stepInd (n + 1)
  have hb : Orthonormal ℝ b := orthonormal_stepInd (Nat.succ_pos n)
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c k => inner ℝ (∑ i : Fin (n + 1), c i • b i) (v k)
      map_add' := fun c d => by
        ext k; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_left]
      map_smul' := fun r c => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, inner_smul_left,
          conj_trivial, RingHom.id_apply] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let w : L2I := ∑ i : Fin (n + 1), c i • b i
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hc_ne
    ext i
    have hi : inner ℝ (b i) w = 0 := by rw [hw0, inner_zero_right]
    have hcalc : inner ℝ (b i) w = c i := by
      dsimp only [w]
      rw [inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, orthonormal_iff_ite.mp hb i i, if_pos rfl, mul_one]
      · intro j _ hji
        rw [inner_smul_right, orthonormal_iff_ite.mp hb i j, if_neg hji.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hcalc] at hi
    exact hi
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm.le), inv_mul_cancel₀ hwnorm.ne']
  · intro k
    rw [inner_smul_left, conj_trivial]
    have hLk : L c k = 0 := congrFun (LinearMap.mem_ker.mp hc_mem) k
    change ‖w‖⁻¹ * L c k = 0
    rw [hLk, mul_zero]

/-- Cauchy–Schwarz for a symmetric positive semidefinite operator on a real Hilbert space. -/
private lemma sq_inner_op_le {T : L2I →L[ℝ] L2I}
    (hsym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ u : L2I, 0 ≤ inner ℝ u (T u))
    (x y : L2I) :
    (inner ℝ x (T y)) ^ 2 ≤ inner ℝ x (T x) * inner ℝ y (T y) := by
  have hsym' : ∀ a b : L2I, inner ℝ (T a) b = inner ℝ a (T b) := fun a b => hsym a b
  have hquad : ∀ t : ℝ, 0 ≤ inner ℝ x (T x) + 2 * t * inner ℝ x (T y) + t ^ 2 * inner ℝ y (T y) := by
    intro t
    have h := hpos (x + t • y)
    have hxy : inner ℝ y (T x) = inner ℝ x (T y) := by
      rw [real_inner_comm, hsym' x y, real_inner_comm]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      conj_trivial, hxy] at h
    linarith
  by_cases hy : inner ℝ y (T y) = 0
  · have hlin : ∀ t : ℝ, 0 ≤ inner ℝ x (T x) + 2 * t * inner ℝ x (T y) := fun t => by
      have := hquad t; rw [hy, mul_zero, add_zero] at this; exact this
    have hxy0 : inner ℝ x (T y) = 0 := by
      by_contra hne
      let t := -(inner ℝ x (T x) + 1) / (2 * inner ℝ x (T y))
      have h := hlin t
      have hcalc : 2 * t * inner ℝ x (T y) = -(inner ℝ x (T x) + 1) := by
        dsimp [t]; field_simp [hne]
      linarith
    rw [hxy0, hy, mul_zero, sq, mul_zero]
  · have hypos : 0 < inner ℝ y (T y) := lt_of_le_of_ne (hpos y) (Ne.symm hy)
    have h := hquad (-(inner ℝ x (T y)) / inner ℝ y (T y))
    have hmul := mul_nonneg h hypos.le
    have halg : (inner ℝ x (T x) + 2 * (-(inner ℝ x (T y)) / inner ℝ y (T y)) * inner ℝ x (T y) +
        (-(inner ℝ x (T y)) / inner ℝ y (T y)) ^ 2 * inner ℝ y (T y)) * inner ℝ y (T y) =
        inner ℝ x (T x) * inner ℝ y (T y) - (inner ℝ x (T y)) ^ 2 := by
      field_simp [hypos.ne']; ring
    linarith

/-- Riesz–Schauder Rayleigh-quotient attainment on any closed `T`-invariant subspace `K`
without weak compactness: maximizing sequences satisfy `T u_k - μ u_k → 0` in norm! -/
private lemma exists_max_eigenvector {T : L2I →L[ℝ] L2I}
    (hsym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ u : L2I, u ≠ 0 → 0 < inner ℝ u (T u))
    (hcomp : IsCompactOperator T)
    (K : Submodule ℝ L2I) (hK_closed : IsClosed (K : Set L2I))
    (hK_inv : ∀ x ∈ K, T x ∈ K)
    (hK_nontriv : ∃ u ∈ K, ‖u‖ = 1) :
    ∃ (μ : ℝ) (e : L2I), 0 < μ ∧ e ∈ K ∧ ‖e‖ = 1 ∧ T e = μ • e ∧
      ∀ u ∈ K, inner ℝ u (T u) ≤ μ * ‖u‖ ^ 2 := by
  have hnn : ∀ u : L2I, 0 ≤ inner ℝ u (T u) := fun u => by
    by_cases hu : u = 0
    · rw [hu, inner_zero_left]
    · exact (hpos u hu).le
  let S : Set ℝ := {a : ℝ | ∃ u ∈ K, ‖u‖ = 1 ∧ a = inner ℝ u (T u)}
  have hS_ne : S.Nonempty := by
    obtain ⟨u, huK, hu1⟩ := hK_nontriv
    exact ⟨inner ℝ u (T u), u, huK, hu1, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖T‖, ?_⟩
    rintro a ⟨u, _, hu1, rfl⟩
    calc inner ℝ u (T u) ≤ |inner ℝ u (T u)| := le_abs_self _
      _ ≤ ‖u‖ * ‖T u‖ := abs_real_inner_le_norm u (T u)
      _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg u)
      _ = ‖T‖ := by rw [hu1]; ring
  let μ : ℝ := sSup S
  have hle_mu : ∀ u ∈ K, inner ℝ u (T u) ≤ μ * ‖u‖ ^ 2 := by
    intro u huK
    by_cases hu0 : u = 0
    · rw [hu0, inner_zero_left, norm_zero]; norm_num
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let v : L2I := ‖u‖⁻¹ • u
      have hvK : v ∈ K := K.smul_mem _ huK
      have hv1 : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      have hmem : inner ℝ v (T v) ∈ S := ⟨v, hvK, hv1, rfl⟩
      have h1 : inner ℝ v (T v) ≤ μ := le_csSup hS_bdd hmem
      have hscale : inner ℝ v (T v) = (‖u‖ ^ 2)⁻¹ * inner ℝ u (T u) := by
        dsimp only [v]
        rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        field_simp [hn.ne']
      rw [hscale] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)
      have hcancel : (‖u‖ ^ 2)⁻¹ * inner ℝ u (T u) * ‖u‖ ^ 2 = inner ℝ u (T u) := by
        field_simp [hn.ne']
      linarith
  have hμ_pos : 0 < μ := by
    obtain ⟨u, huK, hu1⟩ := hK_nontriv
    have hu_ne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu1; norm_num at hu1
    exact lt_of_lt_of_le (hpos u hu_ne) (le_csSup hS_bdd ⟨u, huK, hu1, rfl⟩)
  -- Key norm bound on K: ‖T x‖ ≤ μ ‖x‖ for all x ∈ K
  have hsym' : ∀ a b : L2I, inner ℝ (T a) b = inner ℝ a (T b) := fun a b => hsym a b
  have hTx_le : ∀ x ∈ K, ‖T x‖ ≤ μ * ‖x‖ := by
    intro x hxK
    by_cases hTx0 : T x = 0
    · rw [hTx0, norm_zero]; exact mul_nonneg hμ_pos.le (norm_nonneg x)
    · have hTxK : T x ∈ K := hK_inv x hxK
      have hcs := sq_inner_op_le hsym hnn x (T x)
      have hLHS : inner ℝ x (T (T x)) = ‖T x‖ ^ 2 := by
        rw [← hsym' x (T x), real_inner_self_eq_norm_sq]
      rw [hLHS] at hcs
      have h1 := hle_mu x hxK
      have h2 := hle_mu (T x) hTxK
      have h4 : ‖T x‖ ^ 4 ≤ (μ * ‖x‖ ^ 2) * (μ * ‖T x‖ ^ 2) := by
        calc ‖T x‖ ^ 4 = (‖T x‖ ^ 2) ^ 2 := by ring
          _ ≤ inner ℝ x (T x) * inner ℝ (T x) (T (T x)) := hcs
          _ ≤ (μ * ‖x‖ ^ 2) * (μ * ‖T x‖ ^ 2) :=
              mul_le_mul h1 h2 (hnn (T x)) (mul_nonneg hμ_pos.le (sq_nonneg ‖x‖))
      have hTx2_pos : 0 < ‖T x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTx0)
      have hsq : ‖T x‖ ^ 2 ≤ (μ * ‖x‖) ^ 2 := by
        nlinarith [h4, hTx2_pos]
      nlinarith [norm_nonneg (T x), mul_nonneg hμ_pos.le (norm_nonneg x)]
  -- Pick maximizing sequence u : ℕ → L2I in K with ‖u k‖ = 1 and μ - 1/(k+1) < ⟨u k, T (u k)⟩
  have hex : ∀ k : ℕ, ∃ u ∈ K, ‖u‖ = 1 ∧ μ - 1 / ((k : ℝ) + 1) < inner ℝ u (T u) := by
    intro k
    have hlt : μ - 1 / ((k : ℝ) + 1) < μ := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨a, haS, hlt'⟩ := exists_lt_of_lt_csSup hS_ne hlt
    rcases haS with ⟨u, huK, hu1, rfl⟩
    exact ⟨u, huK, hu1, hlt'⟩
  choose u huK hu1 hu_gt using hex
  -- Show ‖T (u k) - μ • u k‖ → 0
  have hdiff_zero : Tendsto (fun k : ℕ => T (u k) - μ • u k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_bound : ∀ k : ℕ, ‖T (u k) - μ • u k‖ ^ 2 ≤ 2 * μ / ((k : ℝ) + 1) := by
      intro k
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ_pos.le, hu1 k, mul_one,
        inner_smul_right, real_inner_comm]
      have hTu : ‖T (u k)‖ ^ 2 ≤ μ ^ 2 := by
        have h1 := hTx_le (u k) (huK k)
        rw [hu1 k, mul_one] at h1
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hgt := hu_gt k
      have h2mu : 2 * μ * (μ - 1 / ((k : ℝ) + 1)) ≤ 2 * μ * inner ℝ (u k) (T (u k)) :=
        mul_le_mul_of_nonneg_left hgt.le (by linarith)
      linarith [show 2 * μ * (μ - 1 / ((k : ℝ) + 1)) = 2 * μ ^ 2 - 2 * μ / ((k : ℝ) + 1) by ring]
    have hnorm_bound : ∀ k : ℕ, ‖T (u k) - μ • u k‖ ≤ Real.sqrt (2 * μ / ((k : ℝ) + 1)) := fun k => by
      have := Real.sqrt_le_sqrt (hsq_bound k)
      rwa [Real.sqrt_sq (norm_nonneg _)] at this
    have hlim : Tendsto (fun k : ℕ => Real.sqrt (2 * μ / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => 2 * μ / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Real.sqrt_zero] at h1
      exact h1
    exact squeeze_zero (fun _ => norm_nonneg _) hnorm_bound hlim
  -- Compactness gives convergent subsequence of T (u k)
  have hC : IsCompact (closure (T '' Metric.closedBall (0 : L2I) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mp hcomp
  have hmemC : ∀ k : ℕ, T (u k) ∈ closure (T '' Metric.closedBall (0 : L2I) 1) := fun k =>
    subset_closure ⟨u k, by rw [Metric.mem_closedBall, dist_zero_right, hu1 k], rfl⟩
  obtain ⟨w, _, φ, hφ_mono, hTw_lim⟩ := hC.tendsto_subseq hmemC
  let e : L2I := μ⁻¹ • w
  have hu_lim : Tendsto (fun k => u (φ k)) atTop (𝓝 e) := by
    have hsub_lim : Tendsto (fun k => T (u (φ k)) - μ • u (φ k)) atTop (𝓝 0) :=
      hdiff_zero.comp hφ_mono.tendsto_atTop
    have hmu_lim : Tendsto (fun k => μ • u (φ k)) atTop (𝓝 w) := by
      have h := hTw_lim.sub hsub_lim
      rw [sub_zero] at h
      exact h.congr fun k => by dsimp only [Function.comp]; abel
    have h1 := hmu_lim.const_smul μ⁻¹
    refine h1.congr fun k => ?_
    rw [smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
  have heK : e ∈ K := hK_closed.mem_of_tendsto hu_lim (Filter.Eventually.of_forall fun k => huK (φ k))
  have he1 : ‖e‖ = 1 := by
    have h : Tendsto (fun k => ‖u (φ k)‖) atTop (𝓝 ‖e‖) := (continuous_norm.tendsto e).comp hu_lim
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hcongr : (fun k => ‖u (φ k)‖) = fun _ => (1 : ℝ) := funext fun k => hu1 (φ k)
    rw [hcongr] at h
    exact tendsto_nhds_unique h hconst
  have hTe : T e = μ • e := by
    have h1 : Tendsto (fun k => T (u (φ k))) atTop (𝓝 (T e)) :=
      (T.continuous.tendsto e).comp hu_lim
    have hw_eq : T e = w := tendsto_nhds_unique h1 hTw_lim
    rw [hw_eq]
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]
  exact ⟨μ, e, hμ_pos, heK, he1, hTe, hle_mu⟩

/-- Inductive spectral decomposition of a compact, symmetric, strictly positive operator on `L2I`. -/
structure SpectralData (T : L2I →L[ℝ] L2I) where
  val : ℕ → ℝ
  vec : ℕ → L2I
  val_pos : ∀ j, 0 < val j
  val_antitone : Antitone val
  orthonormal : Orthonormal ℝ vec
  eig : ∀ j, T (vec j) = val j • vec j
  rayleigh_le : ∀ j (u : L2I), (∀ k < j, inner ℝ u (vec k) = 0) →
    inner ℝ u (T u) ≤ val j * ‖u‖ ^ 2

private def spectralStep {T : L2I →L[ℝ] L2I}
    (hsym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ u : L2I, u ≠ 0 → 0 < inner ℝ u (T u))
    (hcomp : IsCompactOperator T)
    (n : ℕ)
    (prev : {p : (Fin n → ℝ) × (Fin n → L2I) //
      (∀ i, 0 < p.1 i) ∧
      (∀ i j : Fin n, i ≤ j → p.1 j ≤ p.1 i) ∧
      Orthonormal ℝ p.2 ∧
      (∀ i, T (p.2 i) = p.1 i • p.2 i) ∧
      (∀ (i : Fin n) (u : L2I), (∀ k : Fin n, k < i → inner ℝ u (p.2 k) = 0) →
        inner ℝ u (T u) ≤ p.1 i * ‖u‖ ^ 2)}) :
    {p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → L2I) //
      (∀ i, 0 < p.1 i) ∧
      (∀ i j : Fin (n + 1), i ≤ j → p.1 j ≤ p.1 i) ∧
      Orthonormal ℝ p.2 ∧
      (∀ i, T (p.2 i) = p.1 i • p.2 i) ∧
      (∀ (i : Fin (n + 1)) (u : L2I), (∀ k : Fin (n + 1), k < i → inner ℝ u (p.2 k) = 0) →
        inner ℝ u (T u) ≤ p.1 i * ‖u‖ ^ 2)} :=
  let vals : Fin n → ℝ := prev.val.1
  let vecs : Fin n → L2I := prev.val.2
  let K : Submodule ℝ L2I :=
    { carrier := {u : L2I | ∀ k : Fin n, inner ℝ u (vecs k) = 0}
      add_mem' := fun {a b} ha hb k => by rw [inner_add_left, ha k, hb k, add_zero]
      zero_mem' := fun k => inner_zero_left _
      smul_mem' := fun c {a} ha k => by rw [inner_smul_left, conj_trivial, ha k, mul_zero] }
  have hK_closed : IsClosed (K : Set L2I) := by
    have heq : (K : Set L2I) = ⋂ k : Fin n, (fun u : L2I => inner ℝ u (vecs k)) ⁻¹' {0} := by
      ext u; simp [K]
    rw [heq]
    refine isClosed_iInter fun k => isClosed_singleton.preimage ?_
    exact continuous_id.inner continuous_const
  have hsym' : ∀ a b : L2I, inner ℝ (T a) b = inner ℝ a (T b) := fun a b => hsym a b
  have hK_inv : ∀ x ∈ K, T x ∈ K := by
    intro x hx k
    rw [hsym' x (vecs k), prev.prop.2.2.2.1 k, inner_smul_right, hx k, mul_zero]
  have hK_nontriv : ∃ u ∈ K, ‖u‖ = 1 := by
    obtain ⟨u, hu1, huorth⟩ := exists_unit_orthogonal_fin vecs
    exact ⟨u, huorth, hu1⟩
  have hstep := exists_max_eigenvector hsym hpos hcomp K hK_closed hK_inv hK_nontriv
  let μ : ℝ := Classical.choose hstep
  let e : L2I := Classical.choose (Classical.choose_spec hstep)
  ⟨⟨Fin.snoc vals μ, Fin.snoc vecs e⟩, by
    rcases prev.prop with ⟨hpos_v, hanti_v, horth_v, heig_v, hray_v⟩
    have hspec : 0 < μ ∧ e ∈ K ∧ ‖e‖ = 1 ∧ T e = μ • e ∧
        ∀ u ∈ K, inner ℝ u (T u) ≤ μ * ‖u‖ ^ 2 :=
      Classical.choose_spec (Classical.choose_spec hstep)
    rcases hspec with ⟨hμ_pos, heK, he1, hTe, hle_mu⟩
    let vals' : Fin (n + 1) → ℝ := Fin.snoc vals μ
    let vecs' : Fin (n + 1) → L2I := Fin.snoc vecs e
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [vals'] using hμ_pos
      · simpa [vals'] using hpos_v j
    · intro i j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases (fun _ => le_rfl) (fun i' _ => ?_) i
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have he_ray : inner ℝ e (T e) ≤ vals i' * ‖e‖ ^ 2 :=
          hray_v i' e fun k _ => heK k
        rw [hTe, inner_smul_right, real_inner_self_eq_norm_sq, he1] at he_ray
        linarith
      · refine Fin.lastCases (fun hij => absurd (Fin.castSucc_lt_last j') (not_lt_of_ge hij))
          (fun i' hij => ?_) i
        simp only [Fin.snoc_castSucc]
        exact hanti_v i' j' (by simpa using hij)
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc_last, real_inner_self_eq_norm_sq]
        rw [he1]; norm_num
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last j').ne']
        exact heK j'
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last i').ne]
        rw [real_inner_comm]
        exact heK i'
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        exact orthonormal_iff_ite.mp horth_v i' j'
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [vals', vecs'] using hTe
      · simpa [vals', vecs'] using heig_v i'
    · intro i u
      refine Fin.lastCases (fun hu => ?_) (fun i' hu => ?_) i
      · simp only [Fin.snoc_last]
        refine hle_mu u fun k => ?_
        have := hu k.castSucc (Fin.castSucc_lt_last k)
        simpa [vecs'] using this
      · simp only [Fin.snoc_castSucc]
        refine hray_v i' u fun k hk => ?_
        have := hu k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk)
        simpa [vecs'] using this⟩

private lemma spectralStep_castSucc {T : L2I →L[ℝ] L2I}
    (hsym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ u : L2I, u ≠ 0 → 0 < inner ℝ u (T u))
    (hcomp : IsCompactOperator T)
    (n : ℕ)
    (prev : {p : (Fin n → ℝ) × (Fin n → L2I) //
      (∀ i, 0 < p.1 i) ∧
      (∀ i j : Fin n, i ≤ j → p.1 j ≤ p.1 i) ∧
      Orthonormal ℝ p.2 ∧
      (∀ i, T (p.2 i) = p.1 i • p.2 i) ∧
      (∀ (i : Fin n) (u : L2I), (∀ k : Fin n, k < i → inner ℝ u (p.2 k) = 0) →
        inner ℝ u (T u) ≤ p.1 i * ‖u‖ ^ 2)})
    (i : Fin n) :
    (spectralStep hsym hpos hcomp n prev).val.1 i.castSucc = prev.val.1 i ∧
    (spectralStep hsym hpos hcomp n prev).val.2 i.castSucc = prev.val.2 i := by
  dsimp only [spectralStep]
  exact ⟨Fin.snoc_castSucc _ _ _, Fin.snoc_castSucc _ _ _⟩

private def spectralSeq {T : L2I →L[ℝ] L2I}
    (hsym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ u : L2I, u ≠ 0 → 0 < inner ℝ u (T u))
    (hcomp : IsCompactOperator T) : (n : ℕ) →
      {p : (Fin n → ℝ) × (Fin n → L2I) //
        (∀ i, 0 < p.1 i) ∧
        (∀ i j : Fin n, i ≤ j → p.1 j ≤ p.1 i) ∧
        Orthonormal ℝ p.2 ∧
        (∀ i, T (p.2 i) = p.1 i • p.2 i) ∧
        (∀ (i : Fin n) (u : L2I), (∀ k : Fin n, k < i → inner ℝ u (p.2 k) = 0) →
          inner ℝ u (T u) ≤ p.1 i * ‖u‖ ^ 2)}
  | 0 => ⟨⟨Fin.elim0, Fin.elim0⟩, fun i => i.elim0, fun i => i.elim0,
      by rw [orthonormal_iff_ite]; intro i; exact i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | n + 1 => spectralStep hsym hpos hcomp n (spectralSeq hsym hpos hcomp n)

lemma exists_spectralData {T : L2I →L[ℝ] L2I}
    (hsym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ u : L2I, u ≠ 0 → 0 < inner ℝ u (T u))
    (hcomp : IsCompactOperator T) :
    Nonempty (SpectralData T) := by
  let seq := spectralSeq hsym hpos hcomp
  have hstep_eq : ∀ (k : ℕ) (i : Fin k),
      (seq (k + 1)).val.1 i.castSucc = (seq k).val.1 i ∧
      (seq (k + 1)).val.2 i.castSucc = (seq k).val.2 i :=
    fun k i => spectralStep_castSucc hsym hpos hcomp k (seq k) i
  have hcompat : ∀ n m : ℕ, ∀ (hnm : n ≤ m) (i : Fin n),
      (seq m).val.1 ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ = (seq n).val.1 i ∧
      (seq m).val.2 ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ = (seq n).val.2 i := by
    intro n m hnm
    induction hnm with
    | refl => intro i; exact ⟨rfl, rfl⟩
    | @step k hnk ih =>
      intro i
      have hs := hstep_eq k ⟨i.val, lt_of_lt_of_le i.isLt hnk⟩
      exact ⟨hs.1.trans (ih i).1, hs.2.trans (ih i).2⟩
  refine ⟨{
    val := fun j => (seq (j + 1)).val.1 ⟨j, Nat.lt_succ_self j⟩
    vec := fun j => (seq (j + 1)).val.2 ⟨j, Nat.lt_succ_self j⟩
    val_pos := fun j => (seq (j + 1)).property.1 ⟨j, Nat.lt_succ_self j⟩
    val_antitone := fun i j hij => by
      dsimp only
      have hi := (hcompat (i + 1) (j + 1) (Nat.succ_le_succ hij) ⟨i, Nat.lt_succ_self i⟩).1
      rw [← hi]
      exact (seq (j + 1)).property.2.1 ⟨i, Nat.lt_succ_of_le hij⟩ ⟨j, Nat.lt_succ_self j⟩ hij
    orthonormal := by
      rw [orthonormal_iff_ite]
      intro i j
      let m := max i j + 1
      have him : i + 1 ≤ m := by omega
      have hjm : j + 1 ≤ m := by omega
      have hi := (hcompat (i + 1) m him ⟨i, Nat.lt_succ_self i⟩).2
      have hj := (hcompat (j + 1) m hjm ⟨j, Nat.lt_succ_self j⟩).2
      rw [← hi, ← hj]
      have ho := orthonormal_iff_ite.mp (seq m).property.2.2.1
        ⟨i, by omega⟩ ⟨j, by omega⟩
      simpa [Fin.ext_iff] using ho
    eig := fun j => (seq (j + 1)).property.2.2.2.1 ⟨j, Nat.lt_succ_self j⟩
    rayleigh_le := fun j u hu => by
      refine (seq (j + 1)).property.2.2.2.2 ⟨j, Nat.lt_succ_self j⟩ u fun k hk => ?_
      have hkm : k.val + 1 ≤ j + 1 := by omega
      have hk_eq := (hcompat (k.val + 1) (j + 1) hkm ⟨k.val, Nat.lt_succ_self k.val⟩).2
      rw [show k = ⟨k.val, lt_of_lt_of_le (Nat.lt_succ_self k.val) hkm⟩ from Fin.ext rfl, hk_eq]
      exact hu k.val hk }⟩

lemma spectralData_tendsto_zero {T : L2I →L[ℝ] L2I} (hcomp : IsCompactOperator T)
    (sd : SpectralData T) : Tendsto sd.val atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδpos, hinf⟩ := hnot
  have hge : ∀ n : ℕ, δ ≤ sd.val n := by
    intro n
    obtain ⟨m, hmn, hdm⟩ := hinf n
    rw [Real.dist_eq, sub_zero, abs_of_pos (sd.val_pos m)] at hdm
    exact hdm.trans (sd.val_antitone hmn)
  have hC : IsCompact (closure (T '' Metric.closedBall (0 : L2I) 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mp hcomp
  have hmem : ∀ n : ℕ, T (sd.vec n) ∈ closure (T '' Metric.closedBall (0 : L2I) 1) := fun n =>
    subset_closure ⟨sd.vec n, by rw [Metric.mem_closedBall, dist_zero_right, sd.orthonormal.1 n], rfl⟩
  obtain ⟨w, _, φ, hφ_mono, hlim⟩ := hC.tendsto_subseq hmem
  have hcauchy := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy δ hδpos
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
  have hdist_sq : dist (T (sd.vec (φ N))) (T (sd.vec (φ (N + 1)))) ^ 2 =
      (sd.val (φ N)) ^ 2 + (sd.val (φ (N + 1))) ^ 2 := by
    rw [dist_eq_norm, sd.eig, sd.eig, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (sd.val_pos _).le, Real.norm_of_nonneg (sd.val_pos _).le,
      sd.orthonormal.1, sd.orthonormal.1, mul_one, mul_one,
      inner_smul_left, inner_smul_right, conj_trivial,
      orthonormal_iff_ite.mp sd.orthonormal _ _, if_neg hne]
    ring
  have hlb : δ ^ 2 ≤ dist (T (sd.vec (φ N))) (T (sd.vec (φ (N + 1)))) ^ 2 := by
    rw [hdist_sq]
    have h1 : δ ^ 2 ≤ (sd.val (φ N)) ^ 2 := pow_le_pow_left₀ hδpos.le (hge (φ N)) 2
    nlinarith [sq_nonneg (sd.val (φ (N + 1)))]
  have hub : dist (T (sd.vec (φ N))) (T (sd.vec (φ (N + 1)))) ^ 2 < δ ^ 2 :=
    pow_lt_pow_left₀ hlt dist_nonneg (by norm_num)
  linarith

lemma spectralData_complete {T : L2I →L[ℝ] L2I}
    (hpos : ∀ u : L2I, u ≠ 0 → 0 < inner ℝ u (T u))
    (hcomp : IsCompactOperator T)
    (sd : SpectralData T) (u : L2I) (hu : ∀ j, inner ℝ u (sd.vec j) = 0) : u = 0 := by
  by_contra hne
  have h1 : 0 < inner ℝ u (T u) := hpos u hne
  have hle : ∀ j, inner ℝ u (T u) ≤ sd.val j * ‖u‖ ^ 2 := fun j =>
    sd.rayleigh_le j u fun k _ => hu k
  have hlim : Tendsto (fun j => sd.val j * ‖u‖ ^ 2) atTop (𝓝 0) := by
    simpa using (spectralData_tendsto_zero hcomp sd).mul_const (‖u‖ ^ 2)
  have h0 : inner ℝ u (T u) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hle)
  linarith

/-- Courant–Fischer lower bound: any `(j + 1)`-tuple of orthonormal vectors with Rayleigh
quotient `≥ μ` forces `μ ≤ sd.val j`. -/
lemma courant_fischer_lower {T : L2I →L[ℝ] L2I} (sd : SpectralData T)
    (j : ℕ) (b : Fin (j + 1) → L2I) (hb : Orthonormal ℝ b) (μ : ℝ)
    (hμ : ∀ c : Fin (j + 1) → ℝ,
      μ * ‖∑ i : Fin (j + 1), c i • b i‖ ^ 2 ≤
        inner ℝ (∑ i : Fin (j + 1), c i • b i) (T (∑ i : Fin (j + 1), c i • b i))) :
    μ ≤ sd.val j := by
  let L : (Fin (j + 1) → ℝ) →ₗ[ℝ] (Fin j → ℝ) :=
    { toFun := fun c k => inner ℝ (∑ i : Fin (j + 1), c i • b i) (sd.vec k.val)
      map_add' := fun c d => by
        ext k; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_left]
      map_smul' := fun r c => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, inner_smul_left,
          conj_trivial, RingHom.id_apply] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let v : L2I := ∑ i : Fin (j + 1), c i • b i
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hc_ne; ext i
    have hi : inner ℝ (b i) v = 0 := by rw [hv0, inner_zero_right]
    have hcalc : inner ℝ (b i) v = c i := by
      dsimp only [v]
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, orthonormal_iff_ite.mp hb i i, if_pos rfl, mul_one]
      · intro l _ hli
        rw [inner_smul_right, orthonormal_iff_ite.mp hb i l, if_neg hli.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hcalc] at hi; exact hi
  have hv_orth : ∀ k < j, inner ℝ v (sd.vec k) = 0 := fun k hk =>
    congrFun (LinearMap.mem_ker.mp hc_mem) ⟨k, hk⟩
  have h1 := hμ c
  have h2 := sd.rayleigh_le j v hv_orth
  have hvn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  nlinarith

/-- Courant–Fischer upper bound: any `m ≤ j` linear functionals whose common kernel has Rayleigh
quotient `≤ μ` forces `sd.val j ≤ μ`. -/
lemma courant_fischer_upper {T : L2I →L[ℝ] L2I} (sd : SpectralData T)
    (j m : ℕ) (hm : m ≤ j) (w : Fin m → L2I) (μ : ℝ)
    (hμ : ∀ u : L2I, (∀ r : Fin m, inner ℝ u (w r) = 0) → inner ℝ u (T u) ≤ μ * ‖u‖ ^ 2) :
    sd.val j ≤ μ := by
  let L : (Fin (j + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun c r => inner ℝ (∑ i : Fin (j + 1), c i • sd.vec i.val) (w r)
      map_add' := fun c d => by
        ext r; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_left]
      map_smul' := fun t c => by
        ext r
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, inner_smul_left,
          conj_trivial, RingHom.id_apply] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let v : L2I := ∑ i : Fin (j + 1), c i • sd.vec i.val
  have hv_norm : ‖v‖ ^ 2 = ∑ i : Fin (j + 1), (c i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, conj_trivial, inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, orthonormal_iff_ite.mp sd.orthonormal i.val i.val, if_pos rfl, mul_one, sq]
    · intro k _ hki
      rw [inner_smul_right, orthonormal_iff_ite.mp sd.orthonormal i.val k.val,
        if_neg (fun h => hki (Fin.ext h).symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hv_T : inner ℝ v (T v) = ∑ i : Fin (j + 1), sd.val i.val * (c i) ^ 2 := by
    dsimp only [v]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, conj_trivial, inner_sum, Finset.sum_eq_single i]
    · rw [map_smul, sd.eig, inner_smul_right, inner_smul_right,
        orthonormal_iff_ite.mp sd.orthonormal i.val i.val, if_pos rfl]
      ring
    · intro k _ hki
      rw [map_smul, sd.eig, inner_smul_right, inner_smul_right,
        orthonormal_iff_ite.mp sd.orthonormal i.val k.val,
        if_neg (fun h => hki (Fin.ext h).symm), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hv_lb : sd.val j * ‖v‖ ^ 2 ≤ inner ℝ v (T v) := by
    rw [hv_norm, hv_T, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (sd.val_antitone (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
  have hv_ne : ‖v‖ ^ 2 ≠ 0 := by
    rw [hv_norm]
    intro h0
    apply hc_ne; ext i
    have hi : (c i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (c k)).mp h0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hv_pos : 0 < ‖v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg ‖v‖) (Ne.symm hv_ne)
  have hv_ub := hμ v fun r => congrFun (LinearMap.mem_ker.mp hc_mem) r
  nlinarith

/-- Continuous eigenfunction representative `φ_j(x) = λ_j⁻¹ * (T e_j)(x)` and Mercer expansion! -/
def contEigenfun {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (hvar : 0 < variance)
    (sd : SpectralData (maternOp hnu hrho hvar)) (j : ℕ) (x : ℝ) : ℝ :=
  (sd.val j)⁻¹ * maternApply nu rho variance (sd.vec j) x

lemma contEigenfun_continuous {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (sd : SpectralData (maternOp hnu hrho hvar)) (j : ℕ) :
    Continuous (contEigenfun hnu hrho hvar sd j) :=
  continuous_const.mul (continuous_maternApply hnu hrho hvar (sd.vec j))

lemma contEigenfun_ae_eq {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (sd : SpectralData (maternOp hnu hrho hvar)) (j : ℕ) :
    contEigenfun hnu hrho hvar sd j =ᵐ[μI] (sd.vec j : ℝ → ℝ) := by
  have h1 := maternOp_coe_ae hnu hrho hvar (sd.vec j)
  have h2 := sd.eig j
  have h3 := Lp.coeFn_smul (sd.val j) (sd.vec j)
  rw [h2] at h1
  filter_upwards [h1, h3] with x hx1 hx3
  unfold contEigenfun
  rw [← hx1, hx3, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (sd.val_pos j).ne']

lemma contEigenfun_orthonormal {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (sd : SpectralData (maternOp hnu hrho hvar)) (j k : ℕ) :
    (∫ x in interval, contEigenfun hnu hrho hvar sd j x * contEigenfun hnu hrho hvar sd k x) =
      if j = k then 1 else 0 := by
  have h1 : (∫ x in interval, contEigenfun hnu hrho hvar sd j x * contEigenfun hnu hrho hvar sd k x) =
      inner ℝ (sd.vec j) (sd.vec k) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [contEigenfun_ae_eq hnu hrho hvar sd j, contEigenfun_ae_eq hnu hrho hvar sd k]
      with x hxj hxk
    change contEigenfun hnu hrho hvar sd j x * contEigenfun hnu hrho hvar sd k x =
      (sd.vec k) x * (sd.vec j) x
    rw [hxj, hxk, mul_comm]
  rw [h1, orthonormal_iff_ite.mp sd.orthonormal j k]

lemma contEigenfun_eq {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (sd : SpectralData (maternOp hnu hrho hvar)) (j : ℕ) (x : ℝ) :
    (∫ y in interval, matern nu rho variance x y * contEigenfun hnu hrho hvar sd j y) =
      sd.val j * contEigenfun hnu hrho hvar sd j x := by
  have h1 : (∫ y in interval, matern nu rho variance x y * contEigenfun hnu hrho hvar sd j y) =
      maternApply nu rho variance (sd.vec j) x := by
    unfold maternApply
    refine integral_congr_ae ?_
    filter_upwards [contEigenfun_ae_eq hnu hrho hvar sd j] with y hy
    rw [hy]
  rw [h1]
  unfold contEigenfun
  rw [mul_inv_cancel_left₀ (sd.val_pos j).ne']

/-- Mercer's theorem for the Matérn kernel on `interval = [0, 1]`. -/
lemma mercer_hasSum {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho) (hvar : 0 < variance)
    (sd : SpectralData (maternOp hnu hrho hvar)) :
    ∀ x ∈ interval, ∀ y ∈ interval,
      HasSum (fun j : ℕ => sd.val j * contEigenfun hnu hrho hvar sd j x *
          contEigenfun hnu hrho hvar sd j y)
        (matern nu rho variance x y) := by
  let T := maternOp hnu hrho hvar
  let φ := contEigenfun hnu hrho hvar sd
  -- Step 1: Parseval tail bound: for any N and any u : L2I, ∑_{j < N} λ_j ⟨u, e_j⟩^2 ≤ ⟨u, T u⟩
  have htail_psd : ∀ (N : ℕ) (u : L2I),
      0 ≤ inner ℝ u (T u) - ∑ j ∈ Finset.range N, sd.val j * (inner ℝ u (sd.vec j)) ^ 2 := by
    intro N u
    let w : L2I := u - ∑ j ∈ Finset.range N, (inner ℝ u (sd.vec j)) • sd.vec j
    have hw_orth : ∀ k ∈ Finset.range N, inner ℝ w (sd.vec k) = 0 := by
      intro k hk
      dsimp only [w]
      rw [inner_sub_left, sum_inner, Finset.sum_eq_single k]
      · rw [inner_smul_left, conj_trivial, orthonormal_iff_ite.mp sd.orthonormal k k,
          if_pos rfl, mul_one, sub_self]
      · intro j _ hjk
        rw [inner_smul_left, conj_trivial, orthonormal_iff_ite.mp sd.orthonormal j k,
          if_neg hjk, mul_zero]
      · intro h; exact absurd hk h
    have hw_nn : 0 ≤ inner ℝ w (T w) := inner_maternOp_self_nonneg hnu hrho hvar w
    have hTu : inner ℝ u (T u) = inner ℝ w (T w) +
        ∑ j ∈ Finset.range N, sd.val j * (inner ℝ u (sd.vec j)) ^ 2 := by
      let p : L2I := ∑ j ∈ Finset.range N, (inner ℝ u (sd.vec j)) • sd.vec j
      have hu_eq : u = w + p := by dsimp only [w, p]; abel
      have hTp : T p = ∑ j ∈ Finset.range N, (sd.val j * inner ℝ u (sd.vec j)) • sd.vec j := by
        dsimp only [p]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, sd.eig, smul_smul, mul_comm]
      have hwp : inner ℝ w (T p) = 0 := by
        rw [hTp, inner_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [inner_smul_right, hw_orth j hj, mul_zero]
      have hpw : inner ℝ p (T w) = 0 := by
        have hsym' : inner ℝ (T p) w = inner ℝ p (T w) := maternOp_isSymmetric hnu hrho hvar p w
        rw [← hsym', real_inner_comm, hwp]
      have hpp : inner ℝ p (T p) = ∑ j ∈ Finset.range N, sd.val j * (inner ℝ u (sd.vec j)) ^ 2 := by
        dsimp only [p]
        rw [hTp, sum_inner]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [inner_smul_left, conj_trivial, inner_sum, Finset.sum_eq_single j]
        · rw [inner_smul_right, orthonormal_iff_ite.mp sd.orthonormal j j, if_pos rfl, mul_one]; ring
        · intro k _ hkj
          rw [inner_smul_right, orthonormal_iff_ite.mp sd.orthonormal j k, if_neg hkj.symm, mul_zero]
        · intro h; exact absurd hj h
      conv_lhs => rw [hu_eq]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hwp, hpw, hpp]
      ring
    linarith
  -- Step 2: Pointwise diagonal bound ∑_{j < N} λ_j φ_j(x)^2 ≤ variance for all x ∈ [0, 1]
  have hdiag_le : ∀ (N : ℕ) (x : ℝ), x ∈ interval →
      ∑ j ∈ Finset.range N, sd.val j * (φ j x) ^ 2 ≤ variance := by
    intro N x hx
    let R : ℝ × ℝ → ℝ := fun p =>
      matern nu rho variance p.1 p.2 - ∑ j ∈ Finset.range N, sd.val j * φ j p.1 * φ j p.2
    have hR_cont : Continuous R := by
      refine (continuous_matern hnu hrho).sub ?_
      refine continuous_finsetSum _ fun j _ => ?_
      exact (continuous_const.mul ((contEigenfun_continuous hnu hrho hvar sd j).comp continuous_fst)).mul
        ((contEigenfun_continuous hnu hrho hvar sd j).comp continuous_snd)
    have hR_nn : 0 ≤ R (x, x) := by
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen {p : ℝ × ℝ | R p < 0} := isOpen_lt hR_cont continuous_const
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen (x, x) hlt
      -- Pick a subinterval J ⊆ interval of positive length contained in (x - δ, x + δ)
      let a : ℝ := max 0 (x - δ / 2)
      let b : ℝ := min 1 (x + δ / 2)
      have hab : a < b := by
        simp only [interval, mem_Icc] at hx
        dsimp only [a, b]
        rw [lt_min_iff, max_lt_iff, max_lt_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      let u : L2I := indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc a b))
        (measure_ne_top μI _) (1 : ℝ)
      have hu_ae : (u : ℝ → ℝ) =ᵐ[μI] (Icc a b).indicator (fun _ => (1 : ℝ)) :=
        indicatorConstLp_coeFn
      have hJsub : Icc a b ⊆ interval := fun t ht => by
        simp only [mem_Icc] at ht; simp only [interval, mem_Icc]
        exact ⟨le_trans (le_max_left 0 _) ht.1, le_trans ht.2 (min_le_left 1 _)⟩
      let μJ : Measure ℝ := volume.restrict (Icc a b)
      have hμJ_fin : IsFiniteMeasure μJ := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top⟩
      have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μJ.prod μJ), p ∈ Icc a b ×ˢ Icc a b := by
        rw [ae_iff]
        have hsub : {p : ℝ × ℝ | ¬ p ∈ Icc a b ×ˢ Icc a b} =
            ((Icc a b)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Icc a b)ᶜ) := by
          ext ⟨x, y⟩
          simp only [mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and,
            not_and_or]
        have hnull : μJ (Icc a b)ᶜ = 0 := by
          rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
        rw [hsub]
        exact measure_union_null (by rw [Measure.prod_prod, hnull, zero_mul])
          (by rw [Measure.prod_prod, hnull, mul_zero])
      have hbox_int : ∀ (F : ℝ × ℝ → ℝ), Continuous F → Integrable F (μJ.prod μJ) := by
        intro F hF
        obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
        refine (integrable_const (max B 0)).mono' hF.aestronglyMeasurable ?_
        filter_upwards [hae_prod] with p hp
        exact (hB p hp).trans (le_max_left B 0)
      have hinner_eval :
          inner ℝ u (T u) - ∑ j ∈ Finset.range N, sd.val j * (inner ℝ u (sd.vec j)) ^ 2 =
            ∫ p : ℝ × ℝ, R p ∂(μJ.prod μJ) := by
        have hK_box : Integrable (fun p : ℝ × ℝ => matern nu rho variance p.1 p.2) (μJ.prod μJ) :=
          hbox_int _ (continuous_matern hnu hrho)
        have hTu_eq : inner ℝ u (T u) =
            ∫ p : ℝ × ℝ, matern nu rho variance p.1 p.2 ∂(μJ.prod μJ) := by
          rw [real_inner_comm, inner_maternOp hnu hrho hvar u u]
          have hstep1 : (∫ t in interval, u t * ∫ s in interval, matern nu rho variance t s * u s) =
              ∫ t in Icc a b, ∫ s in Icc a b, matern nu rho variance t s := by
            have hinner_s : ∀ t : ℝ, (∫ s in interval, matern nu rho variance t s * u s) =
                ∫ s in Icc a b, matern nu rho variance t s := by
              intro t
              have h1 : (∫ s in interval, matern nu rho variance t s * u s) =
                  ∫ s in interval, (Icc a b).indicator (fun s => matern nu rho variance t s) s := by
                refine integral_congr_ae ?_
                filter_upwards [hu_ae] with s hs
                rw [hs]; by_cases hmem : s ∈ Icc a b <;> simp [hmem]
              rw [h1, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
                inter_eq_left.mpr hJsub]
            simp_rw [hinner_s]
            have h2 : (∫ t in interval, u t * ∫ s in Icc a b, matern nu rho variance t s) =
                ∫ t in interval, (Icc a b).indicator (fun t => ∫ s in Icc a b, matern nu rho variance t s) t := by
              refine integral_congr_ae ?_
              filter_upwards [hu_ae] with t ht
              rw [ht]; by_cases hmem : t ∈ Icc a b <;> simp [hmem]
            rw [h2, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
              inter_eq_left.mpr hJsub]
          rw [hstep1, ← integral_prod _ hK_box]
        have hproj_int : ∀ j : ℕ, Integrable (fun p : ℝ × ℝ => sd.val j * φ j p.1 * φ j p.2) (μJ.prod μJ) :=
          fun j => hbox_int _ ((continuous_const.mul
            ((contEigenfun_continuous hnu hrho hvar sd j).comp continuous_fst)).mul
            ((contEigenfun_continuous hnu hrho hvar sd j).comp continuous_snd))
        have hproj_eq : ∀ j : ℕ, sd.val j * (inner ℝ u (sd.vec j)) ^ 2 =
            ∫ p : ℝ × ℝ, sd.val j * φ j p.1 * φ j p.2 ∂(μJ.prod μJ) := by
          intro j
          have hin : inner ℝ u (sd.vec j) = ∫ t in Icc a b, φ j t := by
            rw [L2.inner_def]
            have h1 : (∫ t in interval, inner ℝ (u t) ((sd.vec j) t)) =
                ∫ t in interval, (Icc a b).indicator (fun t => φ j t) t := by
              refine integral_congr_ae ?_
              filter_upwards [hu_ae, contEigenfun_ae_eq hnu hrho hvar sd j] with t ht1 ht2
              change (sd.vec j) t * u t = _
              rw [ht1, ← ht2]; by_cases hmem : t ∈ Icc a b <;> simp [hmem, φ]
            rw [h1, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
              inter_eq_left.mpr hJsub]
          rw [hin, sq, ← integral_prod_mul (f := fun t => φ j t) (g := fun s => φ j s),
            ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
        rw [hTu_eq]
        simp_rw [hproj_eq]
        rw [← integral_finsetSum _ (fun j _ => hproj_int j),
          ← integral_sub hK_box (integrable_finsetSum _ fun j _ => hproj_int j)]
      have hneg_int : ∫ p : ℝ × ℝ, R p ∂(μJ.prod μJ) < 0 := by
        have hball_sub : ∀ p ∈ Icc a b ×ˢ Icc a b, R p < 0 := by
          intro p hp
          apply hball
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          have ha1 : x - δ / 2 ≤ a := le_max_right _ _
          have hb1 : b ≤ x + δ / 2 := min_le_right _ _
          exact ⟨by rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2],
                 by rw [abs_lt]; constructor <;> linarith [hp.2.1, hp.2.2]⟩
        have hcomp_box : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
        have hne_box : (Icc a b ×ˢ Icc a b).Nonempty := ⟨(a, a), ⟨left_mem_Icc.mpr hab.le, left_mem_Icc.mpr hab.le⟩⟩
        obtain ⟨p₀, hp₀, hp₀_max⟩ := hcomp_box.exists_isMaxOn hne_box hR_cont.continuousOn
        have hmax_neg : R p₀ < 0 := hball_sub p₀ hp₀
        have hle_const : ∫ p : ℝ × ℝ, R p ∂(μJ.prod μJ) ≤ ∫ _p : ℝ × ℝ, R p₀ ∂(μJ.prod μJ) := by
          refine integral_mono_ae (hbox_int R hR_cont) (integrable_const _) ?_
          filter_upwards [hae_prod] with p hp
          exact hp₀_max hp
        rw [integral_const, smul_eq_mul, Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod,
          Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by linarith)] at hle_const
        have hvol_pos : 0 < (b - a) * (b - a) := by positivity
        nlinarith
      have hpsd := htail_psd N u
      linarith
    have hdiag_eq : R (x, x) = variance - ∑ j ∈ Finset.range N, sd.val j * (φ j x) ^ 2 := by
      dsimp only [R]
      rw [matern_diag hnu hrho x]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Step 3: Summability of ∑ λ_j φ_j(x)^2 ≤ variance
  have hdiag_sum : ∀ x ∈ interval, Summable (fun j : ℕ => sd.val j * (φ j x) ^ 2) := fun x hx =>
    summable_of_sum_range_le (fun j => mul_nonneg (sd.val_pos j).le (sq_nonneg _))
      (fun N => hdiag_le N x hx)
  have hdiag_tsum_le : ∀ x ∈ interval, (∑' j : ℕ, sd.val j * (φ j x) ^ 2) ≤ variance := fun x hx =>
    le_of_tendsto (hdiag_sum x hx).hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N => hdiag_le N x hx)
  -- Step 4: Fix x ∈ interval; prove uniform convergence in y ∈ interval to a continuous g_x, then L² equality
  intro x hx y hy
  have habs_sum : ∀ y' ∈ interval, Summable (fun j : ℕ => |sd.val j * φ j x * φ j y'|) := by
    intro y' hy'
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
      (((hdiag_sum x hx).add (hdiag_sum y' hy')).mul_left (1 / 2 : ℝ))
    have hpos_l := (sd.val_pos j).le
    rw [abs_mul, abs_mul, abs_of_nonneg hpos_l]
    have h1 : |φ j x| ^ 2 = (φ j x) ^ 2 := sq_abs _
    have h2 : |φ j y'| ^ 2 = (φ j y') ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|φ j x| - |φ j y'|)]
  have hsum_y : Summable (fun j : ℕ => sd.val j * φ j x * φ j y) := (habs_sum y hy).of_abs
  -- Define g(y') = ∑' j, λ_j φ_j(x) φ_j(y') and show g is continuous on interval
  let g : ℝ → ℝ := fun y' => ∑' j : ℕ, sd.val j * φ j x * φ j y'
  let S_N : ℕ → ℝ → ℝ := fun N y' => ∑ j ∈ Finset.range N, sd.val j * φ j x * φ j y'
  have hunif : TendstoUniformlyOn S_N g atTop interval := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail_lim : Tendsto (fun N : ℕ =>
        (∑' j : ℕ, sd.val j * (φ j x) ^ 2) - ∑ j ∈ Finset.range N, sd.val j * (φ j x) ^ 2)
        atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := ∑' j : ℕ, sd.val j * (φ j x) ^ 2)).sub
        (hdiag_sum x hx).hasSum.tendsto_sum_nat
      simpa using h
    have hev := (Metric.tendsto_atTop.mp htail_lim) (ε ^ 2 / (4 * variance)) (by positivity)
    obtain ⟨M, hM⟩ := hev
    refine Filter.eventually_atTop.mpr ⟨M, fun N hN y' hy' => ?_⟩
    rw [Real.dist_eq]
    have hrem : g y' - S_N N y' = ∑' k : ℕ, sd.val (k + N) * φ (k + N) x * φ (k + N) y' := by
      dsimp only [g, S_N]
      have h := ((habs_sum y' hy').of_abs).sum_add_tsum_nat_add N
      linarith
    have hrem_abs_sum : Summable (fun k : ℕ => |sd.val (k + N) * φ (k + N) x * φ (k + N) y'|) :=
      (habs_sum y' hy').comp_injective (add_left_injective N)
    have htail_x_sum : Summable (fun k : ℕ => sd.val (k + N) * (φ (k + N) x) ^ 2) :=
      (hdiag_sum x hx).comp_injective (add_left_injective N)
    have htail_y_sum : Summable (fun k : ℕ => sd.val (k + N) * (φ (k + N) y') ^ 2) :=
      (hdiag_sum y' hy').comp_injective (add_left_injective N)
    have htail_x_eq : (∑' k : ℕ, sd.val (k + N) * (φ (k + N) x) ^ 2) =
        (∑' j : ℕ, sd.val j * (φ j x) ^ 2) - ∑ j ∈ Finset.range N, sd.val j * (φ j x) ^ 2 := by
      have h := (hdiag_sum x hx).sum_add_tsum_nat_add N
      linarith
    have htail_x_lt : (∑' k : ℕ, sd.val (k + N) * (φ (k + N) x) ^ 2) < ε ^ 2 / (4 * variance) := by
      have h1 := hM N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        rw [← htail_x_eq]; exact tsum_nonneg fun k => mul_nonneg (sd.val_pos _).le (sq_nonneg _))] at h1
      linarith
    have htail_y_le : (∑' k : ℕ, sd.val (k + N) * (φ (k + N) y') ^ 2) ≤ variance := by
      have h1 := (hdiag_sum y' hy').sum_add_tsum_nat_add N
      have hnn_pre : 0 ≤ ∑ j ∈ Finset.range N, sd.val j * (φ j y') ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (sd.val_pos j).le (sq_nonneg _)
      linarith [hdiag_tsum_le y' hy']
    -- Cauchy-Schwarz via AM-GM with scaling t = √(variance / (ε² / (4 * variance))) = 2 * variance / ε
    let t : ℝ := 2 * variance / ε
    have ht_pos : 0 < t := by positivity
    have hpt_amgm : ∀ k : ℕ,
        |sd.val (k + N) * φ (k + N) x * φ (k + N) y'| ≤
          (t / 2) * (sd.val (k + N) * (φ (k + N) x) ^ 2) +
          (1 / (2 * t)) * (sd.val (k + N) * (φ (k + N) y') ^ 2) := by
      intro k
      have hl := (sd.val_pos (k + N)).le
      rw [abs_mul, abs_mul, abs_of_nonneg hl]
      have hsq : 0 ≤ (t * |φ (k + N) x| - |φ (k + N) y'|) ^ 2 := sq_nonneg _
      have h1 : |φ (k + N) x| * |φ (k + N) y'| ≤
          (t / 2) * (φ (k + N) x) ^ 2 + (1 / (2 * t)) * (φ (k + N) y') ^ 2 := by
        rw [← sq_abs (φ (k + N) x), ← sq_abs (φ (k + N) y')]
        have h2 : 0 ≤ (t * |φ (k + N) x| - |φ (k + N) y'|) ^ 2 / (2 * t) := by positivity
        have halg : (t * |φ (k + N) x| - |φ (k + N) y'|) ^ 2 / (2 * t) =
            (t / 2) * |φ (k + N) x| ^ 2 + (1 / (2 * t)) * |φ (k + N) y'| ^ 2 -
              |φ (k + N) x| * |φ (k + N) y'| := by
          field_simp [ht_pos.ne']; ring
        linarith
      nlinarith
    have hbound : |g y' - S_N N y'| ≤
        (t / 2) * (∑' k : ℕ, sd.val (k + N) * (φ (k + N) x) ^ 2) +
        (1 / (2 * t)) * (∑' k : ℕ, sd.val (k + N) * (φ (k + N) y') ^ 2) := by
      rw [hrem]
      calc
        |∑' k : ℕ, sd.val (k + N) * φ (k + N) x * φ (k + N) y'|
          = ‖∑' k : ℕ, sd.val (k + N) * φ (k + N) x * φ (k + N) y'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖sd.val (k + N) * φ (k + N) x * φ (k + N) y'‖ :=
            norm_tsum_le_tsum_norm hrem_abs_sum
        _ ≤ ∑' k : ℕ, ((t / 2) * (sd.val (k + N) * (φ (k + N) x) ^ 2) +
              (1 / (2 * t)) * (sd.val (k + N) * (φ (k + N) y') ^ 2)) :=
            Summable.tsum_le_tsum hpt_amgm hrem_abs_sum
              ((htail_x_sum.mul_left _).add (htail_y_sum.mul_left _))
        _ = (t / 2) * (∑' k : ℕ, sd.val (k + N) * (φ (k + N) x) ^ 2) +
              (1 / (2 * t)) * (∑' k : ℕ, sd.val (k + N) * (φ (k + N) y') ^ 2) := by
            rw [Summable.tsum_add (htail_x_sum.mul_left _) (htail_y_sum.mul_left _),
              tsum_mul_left, tsum_mul_left]
    have hlt_eps : (t / 2) * (∑' k : ℕ, sd.val (k + N) * (φ (k + N) x) ^ 2) +
        (1 / (2 * t)) * (∑' k : ℕ, sd.val (k + N) * (φ (k + N) y') ^ 2) < ε := by
      have h1 : (t / 2) * (∑' k : ℕ, sd.val (k + N) * (φ (k + N) x) ^ 2) <
          (t / 2) * (ε ^ 2 / (4 * variance)) :=
        mul_lt_mul_of_pos_left htail_x_lt (by positivity)
      have h2 : (1 / (2 * t)) * (∑' k : ℕ, sd.val (k + N) * (φ (k + N) y') ^ 2) ≤
          (1 / (2 * t)) * variance :=
        mul_le_mul_of_nonneg_left htail_y_le (by positivity)
      have halg : (t / 2) * (ε ^ 2 / (4 * variance)) + (1 / (2 * t)) * variance = ε / 2 := by
        dsimp only [t]; field_simp [hvar.ne', hε.ne']; ring
      linarith
    exact lt_of_le_of_lt hbound hlt_eps
  have hg_cont : ContinuousOn g interval :=
    hunif.continuousOn ((Filter.Eventually.of_forall fun N =>
      (continuous_finsetSum (Finset.range N) fun j _ =>
        continuous_const.mul (contEigenfun_continuous hnu hrho hvar sd j)).continuousOn).frequently)
  -- Compare g and matern nu rho variance x · against every eigenfunction φ k
  have hdiff_cont : ContinuousOn (fun y' => g y' - matern nu rho variance x y') interval :=
    hg_cont.sub ((continuous_matern hnu hrho).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hdiff_memLp : MemLp (fun y' => g y' - matern nu rho variance x y') 2 μI := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff_cont
    refine (memLp_const (max B 0)).mono' (hdiff_cont.aestronglyMeasurable measurableSet_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
    exact (hB y' hy').trans (le_max_left B 0)
  let dLp : L2I := hdiff_memLp.toLp _
  have hd_orth : ∀ k : ℕ, inner ℝ dLp (sd.vec k) = 0 := by
    intro k
    have hinner_d : inner ℝ dLp (sd.vec k) =
        (∫ y' in interval, g y' * φ k y') - ∫ y' in interval, matern nu rho variance x y' * φ k y' := by
      rw [L2.inner_def]
      have h1 : (∫ y' in interval, inner ℝ (dLp y') ((sd.vec k) y')) =
          ∫ y' in interval, (g y' * φ k y' - matern nu rho variance x y' * φ k y') := by
        refine integral_congr_ae ?_
        filter_upwards [hdiff_memLp.coeFn_toLp, contEigenfun_ae_eq hnu hrho hvar sd k] with y' hy1 hy2
        change (sd.vec k) y' * dLp y' = _
        rw [hy1, ← hy2]; ring
      rw [h1]
      have hg_int : IntegrableOn (fun y' => g y' * φ k y') interval :=
        (hg_cont.mul (contEigenfun_continuous hnu hrho hvar sd k).continuousOn).integrableOn_Icc
      have hK_int : IntegrableOn (fun y' => matern nu rho variance x y' * φ k y') interval :=
        (((continuous_matern hnu hrho).comp (continuous_const.prodMk continuous_id)).continuousOn.mul
          (contEigenfun_continuous hnu hrho hvar sd k).continuousOn).integrableOn_Icc
      exact integral_sub hg_int hK_int
    rw [hinner_d, contEigenfun_eq hnu hrho hvar sd k x]
    -- Compute ∫ y' in interval, g y' * φ k y' = lim_N ∫ S_N y' * φ k y' = sd.val k * φ k x
    have hlim_int : Tendsto (fun N : ℕ => ∫ y' in interval, S_N N y' * φ k y') atTop
        (𝓝 (∫ y' in interval, g y' * φ k y')) := by
      have hunif_mul : TendstoUniformlyOn (fun N y' => S_N N y' * φ k y')
          (fun y' => g y' * φ k y') atTop interval := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (contEigenfun_continuous hnu hrho hvar sd k).continuousOn
        rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
        intro ε hε
        have hBpos : 0 < max B 0 + 1 := by positivity
        filter_upwards [hunif (ε / (max B 0 + 1)) (div_pos hε hBpos)] with N hN y' hy'
        rw [Real.dist_eq, ← sub_mul, abs_mul]
        have h1 : |g y' - S_N N y'| < ε / (max B 0 + 1) := by
          simpa [Real.dist_eq] using hN y' hy'
        have h2 : |φ k y'| ≤ max B 0 := (by simpa [Real.norm_eq_abs] using hB y' hy' : |φ k y'| ≤ B).trans (le_max_left B 0)
        calc |g y' - S_N N y'| * |φ k y'|
          ≤ (ε / (max B 0 + 1)) * max B 0 :=
            mul_le_mul h1.le h2 (abs_nonneg _) (div_pos hε hBpos).le
          _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hBpos]; nlinarith
      -- Uniform convergence on [0, 1] implies convergence of integrals
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif_mul) (ε / 2) (by linarith))
      refine ⟨M, fun N hN => ?_⟩
      rw [Real.dist_eq]
      have hS_int : IntegrableOn (fun y' => S_N N y' * φ k y') interval :=
        ((continuousOn_finsetSum _ fun j _ =>
          continuousOn_const.mul (contEigenfun_continuous hnu hrho hvar sd j).continuousOn).mul
          (contEigenfun_continuous hnu hrho hvar sd k).continuousOn).integrableOn_Icc
      have hg_int : IntegrableOn (fun y' => g y' * φ k y') interval :=
        (hg_cont.mul (contEigenfun_continuous hnu hrho hvar sd k).continuousOn).integrableOn_Icc
      rw [← integral_sub hS_int hg_int]
      calc
        |∫ y' in interval, (S_N N y' * φ k y' - g y' * φ k y')|
          = ‖∫ y' in interval, (S_N N y' * φ k y' - g y' * φ k y')‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y' in interval, ‖S_N N y' * φ k y' - g y' * φ k y'‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _y' in interval, ε / 2 := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact (by simpa [Real.dist_eq] using hM N hN y' hy' : |g y' * φ k y' - S_N N y' * φ k y'| < ε / 2).le
        _ = ε / 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, interval, Real.volume_Icc]; norm_num
        _ < ε := by linarith
    have hev_const : ∀ᶠ N : ℕ in atTop,
        (∫ y' in interval, S_N N y' * φ k y') = sd.val k * φ k x := by
      refine Filter.eventually_atTop.mpr ⟨k + 1, fun N hN => ?_⟩
      dsimp only [S_N]
      simp_rw [Finset.sum_mul, mul_assoc]
      have hterm_int : ∀ j ∈ Finset.range N,
          Integrable (fun y' => sd.val j * (φ j x * (φ j y' * φ k y'))) μI := fun j _ =>
        ((continuous_const.mul (continuous_const.mul
          ((contEigenfun_continuous hnu hrho hvar sd j).mul
            (contEigenfun_continuous hnu hrho hvar sd k)))).continuousOn).integrableOn_Icc
      rw [integral_finsetSum (Finset.range N) hterm_int]
      have hterm : ∀ j ∈ Finset.range N,
          (∫ y' in interval, sd.val j * (φ j x * (φ j y' * φ k y'))) =
            if j = k then sd.val k * φ k x else 0 := by
        intro j _
        rw [integral_const_mul, integral_const_mul, contEigenfun_orthonormal hnu hrho hvar sd j k]
        split_ifs with hjk
        · subst hjk; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) k,
        if_pos (Finset.mem_range.mpr (by omega))]
    have hg_eq_val : (∫ y' in interval, g y' * φ k y') = sd.val k * φ k x :=
      tendsto_nhds_unique hlim_int (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm))
    linarith
  have hd0 : dLp = 0 := spectralData_complete (fun u hu => inner_maternOp_self_pos hnu hrho hvar hu)
    (isCompactOperator_maternOp hnu hrho hvar) sd dLp hd_orth
  have hdiff_ae0 : (fun y' => g y' - matern nu rho variance x y') =ᵐ[μI] 0 := by
    have h1 := hdiff_memLp.coeFn_toLp
    have h2 : (dLp : ℝ → ℝ) =ᵐ[μI] 0 := by rw [hd0]; exact Lp.coeFn_zero ℝ 2 μI
    exact h1.symm.trans h2
  -- Continuous function on [0, 1] that is 0 a.e. is 0 everywhere on [0, 1]
  have hgy : g y = matern nu rho variance x y := by
    by_contra hne
    have hpos_abs : 0 < |g y - matern nu rho variance x y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hdiff_cont.abs y hy
      (|g y - matern nu rho variance x y| / 2) (by linarith)
    let a : ℝ := max 0 (y - δ / 2)
    let b : ℝ := min 1 (y + δ / 2)
    have hab : a < b := by
      simp only [interval, mem_Icc] at hy
      dsimp only [a, b]
      rw [lt_min_iff, max_lt_iff, max_lt_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsubI : Icc a b ⊆ interval := fun t ht =>
      ⟨le_trans (le_max_left 0 _) ht.1, le_trans ht.2 (min_le_left 1 _)⟩
    have hIcc_pos : 0 < μI (Icc a b) := by
      rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsubI, Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hnull : μI {y' : ℝ | g y' - matern nu rho variance x y' ≠ 0} = 0 := by
      rw [← ae_iff]
      filter_upwards [hdiff_ae0] with y' hy'
      exact hy'
    have hsub : Icc a b ⊆ {y' : ℝ | g y' - matern nu rho variance x y' ≠ 0} := by
      intro t ht
      have htI : t ∈ interval := hsubI ht
      have hdist : dist t y < δ := by
        rw [Real.dist_eq, abs_lt]
        have ha1 : y - δ / 2 ≤ a := le_max_right _ _
        have hb1 : b ≤ y + δ / 2 := min_le_right _ _
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd := hδ t htI hdist
      rw [Real.dist_eq, abs_lt] at hd
      intro h0
      rw [h0, abs_zero] at hd
      linarith
    have hle0 : μI (Icc a b) ≤ 0 := (measure_mono hsub).trans hnull.le
    exact not_lt_of_ge hle0 hIcc_pos
  rw [← hgy]
  exact hsum_y.hasSum

-- === DecayBounds ===
private lemma measurableSet_stepCell {N : ℕ} (k : Fin N) : MeasurableSet (stepCell N k) :=
  measurableSet_Ico

/-- Orthogonality of `cos (m * θ)` on `[-π, π]` for integer `m`. -/
private lemma integral_cos_int_mul_pi (m : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ)) =
      if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    ring
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => Real.sin ((m : ℝ) * t) / (m : ℝ))
        (Real.cos ((m : ℝ) * θ)) θ := by
      intro θ
      have h1 := ((hasDerivAt_id θ).const_mul (m : ℝ)).sin.div_const (m : ℝ)
      refine h1.congr_deriv ?_
      field_simp [hmR]
      rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h1 : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi m
    have h2 : Real.sin ((m : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, Real.sin_int_mul_pi m, neg_zero]
    rw [h1, h2]
    ring

/-- Parseval on `[-π, π]` for a finite real trigonometric polynomial `∑_{k < N} c_k e^{-i k θ}`. -/
private lemma integral_norm_sq_trigPoly {N : ℕ} (c : Fin N → ℝ) :
    (∫ θ in (-Real.pi)..Real.pi,
        ‖∑ k : Fin N, (c k : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (k.val : ℂ))‖ ^ 2) =
      2 * Real.pi * ∑ k : Fin N, (c k) ^ 2 := by
  have hpt : ∀ θ : ℝ,
      ‖∑ k : Fin N, (c k : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (k.val : ℂ))‖ ^ 2 =
        ∑ k : Fin N, ∑ l : Fin N,
          c k * c l * Real.cos ((((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    let z : ℂ := ∑ k : Fin N, (c k : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (k.val : ℂ))
    have hsq : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [hsq]
    have hconj : starRingEnd ℂ z =
        ∑ l : Fin N, (c l : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (l.val : ℂ)) := by
      dsimp only [z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 1
      simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    have hprod : z * starRingEnd ℂ z =
        ∑ k : Fin N, ∑ l : Fin N,
          ((c k * c l : ℝ) : ℂ) *
            Complex.exp (((((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [hconj]
      dsimp only [z]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hexp : Complex.exp (-Complex.I * (θ : ℂ) * (k.val : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ) * (l.val : ℂ)) =
          Complex.exp (((((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      calc
        (c k : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (k.val : ℂ)) *
            ((c l : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (l.val : ℂ)))
          = ((c k : ℂ) * (c l : ℂ)) *
              (Complex.exp (-Complex.I * (θ : ℂ) * (k.val : ℂ)) *
                Complex.exp (Complex.I * (θ : ℂ) * (l.val : ℂ))) := by ring
        _ = ((c k * c l : ℝ) : ℂ) *
              Complex.exp (((((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
            rw [hexp, ← Complex.ofReal_mul]
    rw [hprod, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum
    (f := fun k θ => ∑ l : Fin N, c k * c l * Real.cos ((((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ))
    (fun k _ => Continuous.intervalIntegrable (continuous_finsetSum _ fun l _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _ _)]
  have hrow : ∀ k : Fin N,
      (∫ θ in (-Real.pi)..Real.pi, ∑ l : Fin N,
          c k * c l * Real.cos ((((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ)) =
        2 * Real.pi * (c k) ^ 2 := by
    intro k
    rw [intervalIntegral.integral_finsetSum
      (f := fun l θ => c k * c l * Real.cos ((((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ))
      (fun l _ => Continuous.intervalIntegrable
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _ _)]
    have hterm : ∀ l : Fin N,
        (∫ θ in (-Real.pi)..Real.pi,
            c k * c l * Real.cos ((((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * θ)) =
          if l = k then 2 * Real.pi * (c k) ^ 2 else 0 := by
      intro l
      rw [intervalIntegral.integral_const_mul, integral_cos_int_mul_pi]
      split_ifs with h1 h2 h3
      · subst h2; ring
      · exfalso; exact h2 (Fin.ext (by omega))
      · exfalso; subst h3; simp at h1
      · ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
  simp_rw [hrow]
  rw [← Finset.mul_sum]

/-- Lower bound `‖∫_0^1 exp(-i θ t) dt‖^2 ≥ 4 / π^2` for `|θ| ≤ π`. -/
private lemma sinc_sq_lower {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    4 / Real.pi ^ 2 ≤ ‖∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ))‖ ^ 2 := by
  by_cases h0 : θ = 0
  · subst h0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_one,
      one_mul, norm_one, one_pow]
    have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_one (by positivity)]
    nlinarith
  · have hθ_ne : (-Complex.I * (θ : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr h0)
    have hint : (∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ))) =
        (Complex.exp (-Complex.I * (θ : ℂ)) - 1) / (-Complex.I * (θ : ℂ)) := by
      have hd : ∀ t : ℝ, HasDerivAt
          (fun s : ℝ => Complex.exp (-Complex.I * (θ : ℂ) * (s : ℂ)) / (-Complex.I * (θ : ℂ)))
          (Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ))) t := by
        intro t
        have h1 : HasDerivAt (fun s : ℝ => -Complex.I * (θ : ℂ) * (s : ℂ)) (-Complex.I * (θ : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (θ : ℂ))
        have h2 := h1.cexp.div_const (-Complex.I * (θ : ℂ))
        refine h2.congr_deriv ?_
        have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        field_simp [hθ_ne, hθC]
      have hcont : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (θ : ℂ) * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hcont.intervalIntegrable 0 1)]
      simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    rw [hint, norm_div, div_pow]
    have hnum : ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
        Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add,
        Complex.one_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, neg_zero, add_zero]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      have hpyth := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hden : ‖-Complex.I * (θ : ℂ)‖ ^ 2 = θ ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnum, hden]
    have hu_nn : 0 ≤ |θ / 2| := abs_nonneg _
    have hu_le : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsin : (2 / Real.pi) * |θ / 2| ≤ Real.sin |θ / 2| := Real.mul_le_sin hu_nn hu_le
    have hsin_abs : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
      rcases le_total 0 (θ / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_le.mp hθ]))]
      · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
        have h1 : 0 ≤ -(θ / 2) := by linarith
        have h2 : -(θ / 2) ≤ Real.pi := by linarith [abs_le.mp hθ]
        have h3 := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
        rw [Real.sin_neg] at h3
        linarith
    rw [hsin_abs] at hsin
    have hsq : ((2 / Real.pi) * |θ / 2|) ^ 2 ≤ |Real.sin (θ / 2)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin 2
    rw [sq_abs] at hsq
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero h0
    rw [div_le_div_iff₀ (by positivity) hθ2]
    have hsq' : (1 / Real.pi ^ 2) * θ ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      have halg : ((2 / Real.pi) * |θ / 2|) ^ 2 = (1 / Real.pi ^ 2) * θ ^ 2 := by
        rw [mul_pow, sq_abs]; field_simp [Real.pi_pos.ne']
      linarith
    have := mul_le_mul_of_nonneg_left hsq' (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)
    have halg2 : 4 * Real.pi ^ 2 * (1 / Real.pi ^ 2 * θ ^ 2) = 4 * θ ^ 2 := by
      field_simp [Real.pi_pos.ne']
    linarith

/-- Lower bound `c * (j + 1)^(-(2ν + 1)) ≤ λ_j` for all `j : ℕ`. -/
lemma eigenvalue_lower_bound {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (sd : SpectralData (maternOp hnu hrho hvar)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c ≤ sd.val j * ((j : ℝ) + 1) ^ (2 * nu + 1) := by
  let Z : ℝ := ∫ ξ, spectralWeight nu rho ξ
  have hZpos : 0 < Z := integral_spectralWeight_pos hnu hrho
  let κ : ℝ := Real.sqrt (2 * nu) / rho
  have hκpos : 0 < κ := by positivity
  let c : ℝ := (8 * variance / (Real.pi * Z)) * (κ ^ 2 + Real.pi ^ 2) ^ (-(nu + 1 / 2))
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hbase : 0 < κ ^ 2 + Real.pi ^ 2 := by positivity
    have hpow : 0 < (κ ^ 2 + Real.pi ^ 2) ^ (-(nu + 1 / 2)) := Real.rpow_pos_of_pos hbase _
    positivity
  refine ⟨c, hc_pos, fun j => ?_⟩
  let N : ℕ := j + 1
  have hNpos : 0 < N := Nat.succ_pos j
  have hNRpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_eq : (N : ℝ) = (j : ℝ) + 1 := by dsimp [N]; push_cast; ring
  have hpow_pos : 0 < (N : ℝ) ^ (2 * nu + 1) := by positivity
  -- Apply Courant–Fischer lower bound with the orthonormal Haar step basis stepInd N
  have hcf : c / (N : ℝ) ^ (2 * nu + 1) ≤ sd.val j := by
    refine courant_fischer_lower sd j (stepInd N) (orthonormal_stepInd hNpos)
      (c / (N : ℝ) ^ (2 * nu + 1)) fun a => ?_
    let v : L2I := ∑ k : Fin N, a k • stepInd N k
    have hv_norm : ‖v‖ ^ 2 = ∑ k : Fin N, (a k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [v]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_left, conj_trivial, inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_right, orthonormal_iff_ite.mp (orthonormal_stepInd hNpos) k k,
          if_pos rfl, mul_one, sq]
      · intro l _ hlk
        rw [inner_smul_right, orthonormal_iff_ite.mp (orthonormal_stepInd hNpos) k l,
          if_neg hlk.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    -- Express v pointwise a.e. on interval as ∑ k, (stepCell N k).indicator (a k * √N)
    have hv_ae : (v : ℝ → ℝ) =ᵐ[μI]
        fun x => ∑ k : Fin N, (stepCell N k).indicator (fun _ => a k * Real.sqrt (N : ℝ)) x := by
      have hsum : ∀ (s : Finset (Fin N)),
          ((∑ k ∈ s, a k • stepInd N k : L2I) : ℝ → ℝ) =ᵐ[μI]
            fun x => ∑ k ∈ s, (stepCell N k).indicator (fun _ => a k * Real.sqrt (N : ℝ)) x := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℝ 2 μI
        | @insert b s hb ih =>
          simp only [Finset.sum_insert hb]
          have hind_b : (stepInd N b : ℝ → ℝ) =ᵐ[μI]
              (stepCell N b).indicator (fun _ => Real.sqrt (N : ℝ)) := indicatorConstLp_coeFn
          filter_upwards [Lp.coeFn_add (a b • stepInd N b) (∑ k ∈ s, a k • stepInd N k),
            Lp.coeFn_smul (a b) (stepInd N b), hind_b, ih] with x hadd hsm hind hih
          rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hind, hih]
          by_cases hx : x ∈ stepCell N b
          · simp only [stepCell] at hx ⊢; simp [hx]
          · simp only [stepCell] at hx ⊢; simp [hx]
      exact hsum Finset.univ
    -- Compute fourierHat v ξ explicitly
    have hcells_union : (⋃ k : Fin N, stepCell N k) = Ico (0 : ℝ) 1 := by
      ext y
      simp only [mem_iUnion, stepCell, mem_Ico]
      constructor
      · rintro ⟨k, hk1, hk2⟩
        have h0 : (0 : ℝ) ≤ (k.val : ℝ) / (N : ℝ) := by positivity
        have h1 : ((k.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
          rw [div_le_one hNRpos]; exact_mod_cast k.isLt
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy0, hy1⟩
        let idx : ℕ := Nat.floor ((N : ℝ) * y)
        have hidx_lt : idx < N := by rw [Nat.floor_lt (by positivity)]; nlinarith
        refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
        · rw [div_le_iff₀ hNRpos]; dsimp only [idx]
          simpa [mul_comm] using Nat.floor_le (by positivity : 0 ≤ (N : ℝ) * y)
        · rw [lt_div_iff₀ hNRpos]; dsimp only [idx]
          simpa [mul_comm] using Nat.lt_floor_add_one ((N : ℝ) * y)
    have hhat : ∀ ξ : ℝ, fourierHat (v : ℝ → ℝ) ξ =
        ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          (∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (t : ℂ))) *
          (∑ k : Fin N, (a k : ℂ) * Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ))) := by
      intro ξ
      rw [fourierHat_congr_ae hv_ae ξ]
      unfold fourierHat interval
      have hdisj_cells : Pairwise fun i j : Fin N => Disjoint (stepCell N i) (stepCell N j) :=
        fun _ _ hij => stepCell_disjoint hij
      have hint_all : IntegrableOn (fun x : ℝ =>
          ((∑ l : Fin N, (stepCell N l).indicator (fun _ => a l * Real.sqrt (N : ℝ)) x : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) (⋃ k : Fin N, stepCell N k) := by
        rw [hcells_union]
        have hfun_eq : (fun x : ℝ =>
            ((∑ l : Fin N, (stepCell N l).indicator (fun _ => a l * Real.sqrt (N : ℝ)) x : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) =
            fun x => ∑ l : Fin N, (stepCell N l).indicator
              (fun t => ((a l * Real.sqrt (N : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) x := by
          ext x
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hx : x ∈ stepCell N l <;> simp [hx]
        rw [hfun_eq]
        refine integrable_finsetSum Finset.univ fun l _ => ?_
        change IntegrableOn ((stepCell N l).indicator _) (Ico (0 : ℝ) 1)
        rw [integrableOn_indicator_iff (measurableSet_stepCell l)]
        have hcont_l : Continuous (fun t : ℝ =>
            ((a l * Real.sqrt (N : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) :=
          continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        exact hcont_l.continuousOn.integrableOn_Icc.mono_set (inter_subset_left.trans Ico_subset_Icc_self)
      rw [← setIntegral_congr_set Ico_ae_eq_Icc, ← hcells_union,
        integral_iUnion (fun k => measurableSet_stepCell k) hdisj_cells hint_all, tsum_fintype]
      have hcell_eval : ∀ k : Fin N,
          (∫ x in stepCell N k,
              ((∑ l : Fin N, (stepCell N l).indicator (fun _ => a l * Real.sqrt (N : ℝ)) x : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) =
            ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
              (∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (t : ℂ))) *
              ((a k : ℂ) * Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ))) := by
        intro k
        have hcongr : (∫ x in stepCell N k,
            ((∑ l : Fin N, (stepCell N l).indicator (fun _ => a l * Real.sqrt (N : ℝ)) x : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) =
            ((a k * Real.sqrt (N : ℝ) : ℝ) : ℂ) *
              ∫ x in ((k.val : ℝ) / (N : ℝ))..(((k.val : ℝ) + 1) / (N : ℝ)),
                Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := by
          have hle : (k.val : ℝ) / (N : ℝ) ≤ ((k.val : ℝ) + 1) / (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ hNRpos.le; linarith
          rw [intervalIntegral.integral_of_le hle, ← setIntegral_congr_set Ico_ae_eq_Ioc,
            ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
          have hsum_k : (∑ l : Fin N, (stepCell N l).indicator (fun _ => a l * Real.sqrt (N : ℝ)) x) =
              a k * Real.sqrt (N : ℝ) := by
            rw [Finset.sum_eq_single k]
            · simp [hx]
            · intro l _ hlk
              have hnot : x ∉ stepCell N l := Set.disjoint_left.mp (stepCell_disjoint hlk.symm) hx
              simp [hnot]
            · intro h; exact absurd (Finset.mem_univ k) h
          rw [hsum_k]
        rw [hcongr]
        -- Substitute x = (k/N) + (1/N) * t
        have hsub := intervalIntegral.integral_comp_mul_add
          (f := fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)))
          (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (1 / (N : ℝ))) (d := (k.val : ℝ) / (N : ℝ))
          (by positivity : (1 / (N : ℝ)) ≠ 0)
        have hlo : 1 / (N : ℝ) * 0 + (k.val : ℝ) / (N : ℝ) = (k.val : ℝ) / (N : ℝ) := by ring
        have hhi : 1 / (N : ℝ) * 1 + (k.val : ℝ) / (N : ℝ) = ((k.val : ℝ) + 1) / (N : ℝ) := by
          field_simp [hNRpos.ne']; ring
        rw [hlo, hhi, Complex.real_smul, inv_div, div_one] at hsub
        have hsub' : (∫ x in ((k.val : ℝ) / (N : ℝ))..(((k.val : ℝ) + 1) / (N : ℝ)),
              Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) =
            ((1 / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ)) *
              ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
          have hinv := congrArg (fun z : ℂ => ((1 / (N : ℝ) : ℝ) : ℂ) * z) hsub
          have hL : ((1 / (N : ℝ) : ℝ) : ℂ) *
              (((N : ℝ) : ℂ) * ∫ x in ((k.val : ℝ) / (N : ℝ))..(((k.val : ℝ) + 1) / (N : ℝ)),
                Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) =
              ∫ x in ((k.val : ℝ) / (N : ℝ))..(((k.val : ℝ) + 1) / (N : ℝ)),
                Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hNRpos.ne',
              Complex.ofReal_one, one_mul]
          rw [← hL, ← hinv, mul_assoc]
          congr 1
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [← Complex.exp_add]
          congr 1; push_cast; field_simp [hNRpos.ne']; ring
        rw [hsub']
        have hsqrt : (Real.sqrt (N : ℝ) : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) =
            ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNRpos
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNRpos.le
          field_simp [hs.ne', hNRpos.ne']
          linarith
        rw [Complex.ofReal_mul, ← hsqrt]
        ring
      simp_rw [hcell_eval]
      rw [← Finset.mul_sum]
    -- Restrict the frequency integral to [-π N, π N]
    rw [inner_maternOp_self hnu hrho hvar v]
    have hcont_int : Continuous (fun ξ : ℝ => spectralWeight nu rho ξ * ‖fourierHat (v : ℝ → ℝ) ξ‖ ^ 2) :=
      (spectralWeight_continuous hnu hrho).mul (((continuous_fourierHat ((Lp.memLp v).integrable one_le_two)).norm).pow 2)
    have hint_full : Integrable (fun ξ : ℝ => spectralWeight nu rho ξ * ‖fourierHat (v : ℝ → ℝ) ξ‖ ^ 2) := by
      have hbd : ∀ ξ, ‖fourierHat (v : ℝ → ℝ) ξ‖ ≤ ‖v‖ := fun ξ => by
        unfold fourierHat
        calc
          ‖∫ x in interval, ((v x : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))‖
            ≤ ∫ x in interval, ‖((v x : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ x in interval, |v x| := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hre : (-Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
              rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
          _ ≤ ‖v‖ := l1_le_l2_interval v
      refine ((integrable_spectralWeight hnu hrho).mul_const (‖v‖ ^ 2)).mono'
        hcont_int.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (spectralWeight_nonneg hnu hrho ξ) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd ξ) 2)
        (spectralWeight_nonneg hnu hrho ξ)
    have hrestrict :
        (∫ ξ in Icc (-Real.pi * (N : ℝ)) (Real.pi * (N : ℝ)),
            spectralWeight nu rho ξ * ‖fourierHat (v : ℝ → ℝ) ξ‖ ^ 2) ≤
          ∫ ξ, spectralWeight nu rho ξ * ‖fourierHat (v : ℝ → ℝ) ξ‖ ^ 2 :=
      setIntegral_le_integral hint_full
        (Filter.Eventually.of_forall fun ξ => mul_nonneg (spectralWeight_nonneg hnu hrho ξ) (sq_nonneg _))
    have hsw_min : ∀ ξ ∈ Icc (-Real.pi * (N : ℝ)) (Real.pi * (N : ℝ)),
        spectralWeight nu rho (Real.pi * (N : ℝ)) ≤ spectralWeight nu rho ξ := by
      intro ξ hξ
      unfold spectralWeight
      have hsq_le : ξ ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 := by
        rw [← sq_abs ξ]
        have habs : |ξ| ≤ Real.pi * (N : ℝ) := abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩
        exact pow_le_pow_left₀ (abs_nonneg ξ) habs 2
      have hbase_le : (Real.sqrt (2 * nu) / rho) ^ 2 + ξ ^ 2 ≤
          (Real.sqrt (2 * nu) / rho) ^ 2 + (Real.pi * (N : ℝ)) ^ 2 := by linarith
      have hpos : 0 < (Real.sqrt (2 * nu) / rho) ^ 2 + ξ ^ 2 := by positivity
      exact Real.rpow_le_rpow_of_nonpos hpos hbase_le (by linarith)
    have hsw_N : (κ ^ 2 + Real.pi ^ 2) ^ (-(nu + 1 / 2)) / (N : ℝ) ^ (2 * nu + 1) ≤
        spectralWeight nu rho (Real.pi * (N : ℝ)) := by
      unfold spectralWeight
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      have hbase_le : κ ^ 2 + (Real.pi * (N : ℝ)) ^ 2 ≤ (κ ^ 2 + Real.pi ^ 2) * (N : ℝ) ^ 2 := by
        have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have h1 : κ ^ 2 ≤ κ ^ 2 * (N : ℝ) ^ 2 := le_mul_of_one_le_right (sq_nonneg κ) hNsq
        linarith [show (Real.pi * (N : ℝ)) ^ 2 = Real.pi ^ 2 * (N : ℝ) ^ 2 by ring]
      have hpos : 0 < κ ^ 2 + (Real.pi * (N : ℝ)) ^ 2 := by positivity
      have h1 := Real.rpow_le_rpow_of_nonpos hpos hbase_le (by linarith : -(nu + 1 / 2) ≤ 0)
      have h2 : ((κ ^ 2 + Real.pi ^ 2) * (N : ℝ) ^ 2) ^ (-(nu + 1 / 2)) =
          (κ ^ 2 + Real.pi ^ 2) ^ (-(nu + 1 / 2)) / (N : ℝ) ^ (2 * nu + 1) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (N : ℝ) 2,
          ← Real.rpow_mul hNRpos.le, show ((2 : ℕ) : ℝ) * -(nu + 1 / 2) = -(2 * nu + 1) by push_cast; ring,
          Real.rpow_neg hNRpos.le, ← div_eq_mul_inv]
      rw [← h2]
      exact h1
    have hlow_box :
        spectralWeight nu rho (Real.pi * (N : ℝ)) * ((8 / Real.pi) * ‖v‖ ^ 2) ≤
          ∫ ξ in Icc (-Real.pi * (N : ℝ)) (Real.pi * (N : ℝ)),
            spectralWeight nu rho ξ * ‖fourierHat (v : ℝ → ℝ) ξ‖ ^ 2 := by
      have hpt_low : ∀ ξ ∈ Icc (-Real.pi * (N : ℝ)) (Real.pi * (N : ℝ)),
          spectralWeight nu rho (Real.pi * (N : ℝ)) * ((1 / (N : ℝ)) * (4 / Real.pi ^ 2) *
            ‖∑ k : Fin N, (a k : ℂ) * Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ))‖ ^ 2) ≤
            spectralWeight nu rho ξ * ‖fourierHat (v : ℝ → ℝ) ξ‖ ^ 2 := by
        intro ξ hξ
        have hθ_le : |ξ / (N : ℝ)| ≤ Real.pi := by
          rw [abs_div, abs_of_pos hNRpos, div_le_iff₀ hNRpos, abs_le]
          exact ⟨by linarith [hξ.1], hξ.2⟩
        have hsinc := sinc_sq_lower hθ_le
        have hnorm_hat : ‖fourierHat (v : ℝ → ℝ) ξ‖ ^ 2 =
            (1 / (N : ℝ)) *
              ‖∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 *
              ‖∑ k : Fin N, (a k : ℂ) * Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ))‖ ^ 2 := by
          rw [hhat ξ, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), one_div, inv_pow, Real.sq_sqrt hNRpos.le, one_div]
        rw [hnorm_hat]
        have h1 : (1 / (N : ℝ)) * (4 / Real.pi ^ 2) *
            ‖∑ k : Fin N, (a k : ℂ) * Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ))‖ ^ 2 ≤
            (1 / (N : ℝ)) *
              ‖∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 *
              ‖∑ k : Fin N, (a k : ℂ) * Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ))‖ ^ 2 := by
          gcongr
        exact mul_le_mul (hsw_min ξ hξ) h1 (by positivity) (spectralWeight_nonneg hnu hrho ξ)
      have hcont_low : Continuous (fun ξ : ℝ =>
          spectralWeight nu rho (Real.pi * (N : ℝ)) * ((1 / (N : ℝ)) * (4 / Real.pi ^ 2) *
            ‖∑ k : Fin N, (a k : ℂ) * Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ))‖ ^ 2)) := by
        refine continuous_const.mul (continuous_const.mul ?_)
        refine (Continuous.norm ?_).pow 2
        refine continuous_finsetSum _ fun k _ => continuous_const.mul (Complex.continuous_exp.comp ?_)
        exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _))).mul continuous_const
      have hmono : (∫ ξ in Icc (-Real.pi * (N : ℝ)) (Real.pi * (N : ℝ)),
            spectralWeight nu rho (Real.pi * (N : ℝ)) * ((1 / (N : ℝ)) * (4 / Real.pi ^ 2) *
              ‖∑ k : Fin N, (a k : ℂ) * Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ))‖ ^ 2)) ≤
          ∫ ξ in Icc (-Real.pi * (N : ℝ)) (Real.pi * (N : ℝ)),
            spectralWeight nu rho ξ * ‖fourierHat (v : ℝ → ℝ) ξ‖ ^ 2 := by
        refine setIntegral_mono_on hcont_low.continuousOn.integrableOn_Icc
          hcont_int.continuousOn.integrableOn_Icc measurableSet_Icc hpt_low
      have heval_low : (∫ ξ in Icc (-Real.pi * (N : ℝ)) (Real.pi * (N : ℝ)),
            spectralWeight nu rho (Real.pi * (N : ℝ)) * ((1 / (N : ℝ)) * (4 / Real.pi ^ 2) *
              ‖∑ k : Fin N, (a k : ℂ) * Complex.exp (-Complex.I * ((ξ / (N : ℝ) : ℝ) : ℂ) * (k.val : ℂ))‖ ^ 2)) =
          spectralWeight nu rho (Real.pi * (N : ℝ)) * ((8 / Real.pi) * ‖v‖ ^ 2) := by
        rw [integral_const_mul, integral_const_mul, ← setIntegral_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos] : -Real.pi * (N : ℝ) ≤ Real.pi * (N : ℝ))]
        have hsub := intervalIntegral.integral_comp_div
          (f := fun θ : ℝ => ‖∑ k : Fin N, (a k : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (k.val : ℂ))‖ ^ 2)
          (a := -Real.pi * (N : ℝ)) (b := Real.pi * (N : ℝ)) hNRpos.ne'
        have hlo : (-Real.pi * (N : ℝ)) / (N : ℝ) = -Real.pi := by field_simp [hNRpos.ne']
        have hhi : (Real.pi * (N : ℝ)) / (N : ℝ) = Real.pi := by field_simp [hNRpos.ne']
        rw [hlo, hhi, smul_eq_mul, integral_norm_sq_trigPoly a] at hsub
        rw [hsub, hv_norm]
        field_simp [hNRpos.ne', Real.pi_pos.ne']
        ring
      linarith
    have hfinal : (c / (N : ℝ) ^ (2 * nu + 1)) * ‖v‖ ^ 2 ≤
        (variance / Z) * (spectralWeight nu rho (Real.pi * (N : ℝ)) * ((8 / Real.pi) * ‖v‖ ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_right hsw_N (by positivity : 0 ≤ (8 * variance / (Real.pi * Z)) * ‖v‖ ^ 2)
      have halgL : (κ ^ 2 + Real.pi ^ 2) ^ (-(nu + 1 / 2)) / (N : ℝ) ^ (2 * nu + 1) *
          (8 * variance / (Real.pi * Z) * ‖v‖ ^ 2) =
          (c / (N : ℝ) ^ (2 * nu + 1)) * ‖v‖ ^ 2 := by
        dsimp only [c]; ring
      have halgR : spectralWeight nu rho (Real.pi * (N : ℝ)) *
          (8 * variance / (Real.pi * Z) * ‖v‖ ^ 2) =
          (variance / Z) * (spectralWeight nu rho (Real.pi * (N : ℝ)) * ((8 / Real.pi) * ‖v‖ ^ 2)) := by
        ring
      linarith
    have h2 : (variance / Z) * (spectralWeight nu rho (Real.pi * (N : ℝ)) * ((8 / Real.pi) * ‖v‖ ^ 2)) ≤
        (variance / Z) * ∫ ξ, spectralWeight nu rho ξ * ‖fourierHat (v : ℝ → ℝ) ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hlow_box.trans hrestrict) (by positivity)
    linarith
  rw [← hN_eq]
  exact (div_le_iff₀ hpow_pos).mp hcf

/-- Exact integral Taylor remainder for `Complex.exp (z * a)`. -/
private lemma exp_taylor_remainder (z : ℂ) (a : ℝ) (m : ℕ) :
    Complex.exp (z * (a : ℂ)) - ∑ r ∈ Finset.range (m + 1), (z * (a : ℂ)) ^ r / (r.factorial : ℂ) =
      (z ^ (m + 1) / (m.factorial : ℂ)) *
        ∫ t in (0 : ℝ)..a, Complex.exp (z * (t : ℂ)) * (((a - t) ^ m : ℝ) : ℂ) := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Complex.ofReal_one, mul_one]
    by_cases hz : z = 0
    · subst hz; simp
    · have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (z * (s : ℂ)) / z)
          (Complex.exp (z * (t : ℂ))) t := by
        intro t
        have h1 : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
        refine (h1.cexp.div_const z).congr_deriv ?_
        field_simp [hz]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp [hz]
  | succ m ih =>
    by_cases hz : z = 0
    · subst hz
      simp only [zero_mul, Complex.exp_zero, zero_pow (Nat.succ_ne_zero _), zero_div, zero_mul]
      rw [Finset.sum_range_succ']
      simp [zero_pow (Nat.succ_ne_zero _)]
    · -- Integrate by parts: d/dt [(exp(z t) / z) * (a - t)^(m+1)]
      let F : ℝ → ℂ := fun t => (Complex.exp (z * (t : ℂ)) / z) * (((a - t) ^ (m + 1) : ℝ) : ℂ)
      let G1 : ℝ → ℂ := fun t => Complex.exp (z * (t : ℂ)) * (((a - t) ^ (m + 1) : ℝ) : ℂ)
      let G2 : ℝ → ℂ := fun t =>
        (((m + 1 : ℕ) : ℂ) / z) * (Complex.exp (z * (t : ℂ)) * (((a - t) ^ m : ℝ) : ℂ))
      have hderiv : ∀ t : ℝ, HasDerivAt F (G1 t - G2 t) t := by
        intro t
        have h1 : HasDerivAt (fun s : ℝ => Complex.exp (z * (s : ℂ)) / z)
            (Complex.exp (z * (t : ℂ))) t := by
          have h : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
          refine (h.cexp.div_const z).congr_deriv ?_
          field_simp [hz]
        have h2 : HasDerivAt (fun s : ℝ => (((a - s) ^ (m + 1) : ℝ) : ℂ))
            (-(((m + 1 : ℕ) : ℂ) * (((a - t) ^ m : ℝ) : ℂ))) t := by
          have hr : HasDerivAt (fun s : ℝ => (a - s) ^ (m + 1))
              (-((m + 1 : ℕ) : ℝ) * (a - t) ^ m) t := by
            have hsub : HasDerivAt (fun s : ℝ => a - s) (-1) t := by
              simpa using (hasDerivAt_id t).const_sub a
            have hp := hsub.pow (m + 1)
            refine hp.congr_deriv ?_
            simp; ring
          have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
          refine hc.congr_deriv ?_
          simp only [Complex.ofRealCLM_apply]
          push_cast; ring
        have hprod := h1.mul h2
        refine hprod.congr_deriv ?_
        dsimp only [G1, G2]
        field_simp [hz]; ring
      have hc1 : Continuous G1 :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow _))
      have hc2 : Continuous G2 :=
        continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow _)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := a)
        (fun t _ => hderiv t) ((hc1.sub hc2).intervalIntegrable 0 a)
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 a) (hc2.intervalIntegrable 0 a)] at hftc
      have hFa : F a = 0 := by simp [F]
      have hF0 : F 0 = (((a : ℂ) ^ (m + 1)) / z) := by
        simp [F]
        ring
      rw [hFa, hF0, zero_sub] at hftc
      have hG2_int : (∫ t in (0 : ℝ)..a, G2 t) =
          (((m + 1 : ℕ) : ℂ) / z) * ∫ t in (0 : ℝ)..a, Complex.exp (z * (t : ℂ)) * (((a - t) ^ m : ℝ) : ℂ) :=
        intervalIntegral.integral_const_mul _ _
      have hG1_eq : (∫ t in (0 : ℝ)..a, G1 t) =
          -(((a : ℂ) ^ (m + 1)) / z) +
            (((m + 1 : ℕ) : ℂ) / z) * ∫ t in (0 : ℝ)..a, Complex.exp (z * (t : ℂ)) * (((a - t) ^ m : ℝ) : ℂ) := by
        linear_combination hftc + hG2_int
      change Complex.exp (z * (a : ℂ)) - ∑ r ∈ Finset.range (m + 2), (z * (a : ℂ)) ^ r / (r.factorial : ℂ) =
        (z ^ (m + 2) / ((m + 1).factorial : ℂ)) * ∫ t in (0 : ℝ)..a, G1 t
      rw [hG1_eq, Finset.sum_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
      have hcalc : (z ^ (m + 2) / (((m : ℂ) + 1) * (m.factorial : ℂ))) *
          (-((a : ℂ) ^ (m + 1) / z) + (((m : ℂ) + 1) / z) *
            ∫ t in (0 : ℝ)..a, Complex.exp (z * (t : ℂ)) * (((a - t) ^ m : ℝ) : ℂ)) =
          -(z * (a : ℂ)) ^ (m + 1) / (((m : ℂ) + 1) * (m.factorial : ℂ)) +
            (z ^ (m + 1) / (m.factorial : ℂ)) *
              ∫ t in (0 : ℝ)..a, Complex.exp (z * (t : ℂ)) * (((a - t) ^ m : ℝ) : ℂ) := by
        field_simp [hz, hmf, hm1]
        ring
      rw [hcalc, ← ih]
      ring

/-- Upper bound `λ_j * (j + 1)^(2ν + 1) ≤ C` for all `j : ℕ` via piecewise polynomial moments. -/
lemma eigenvalue_upper_bound {nu rho variance : ℝ} (hnu : 0 < nu) (hrho : 0 < rho)
    (hvar : 0 < variance) (sd : SpectralData (maternOp hnu hrho hvar)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, sd.val j * ((j : ℝ) + 1) ^ (2 * nu + 1) ≤ C := by
  let Z : ℝ := ∫ ξ, spectralWeight nu rho ξ
  have hZpos : 0 < Z := integral_spectralWeight_pos hnu hrho
  let p : ℕ := Nat.ceil (nu + 1)
  have hp_ge1 : 1 ≤ p := by
    have : (1 : ℝ) < nu + 1 := by linarith
    have hceil : (1 : ℝ) < (p : ℝ) := lt_of_lt_of_le this (Nat.le_ceil _)
    have : 1 < p := by exact_mod_cast hceil
    omega
  have hp_gt : nu + 1 / 2 < (p : ℝ) := by
    have h1 : nu + 1 ≤ (p : ℝ) := Nat.le_ceil (nu + 1)
    linarith
  -- Step 1: For any N ≥ 1, prove sd.val (p * N) ≤ (4 * π * variance / Z) * N^(-(2ν + 1))
  have hstep : ∀ (N j : ℕ), 0 < N → p * N ≤ j →
      sd.val j ≤ (4 * Real.pi * variance / Z) * (N : ℝ) ^ (-(2 * nu + 1)) := by
    intro N j hNpos hle
    have hNRpos : (0 : ℝ) < (N : ℝ) := by positivity
    -- Build the (p * N) piecewise-monomial test vectors w : Fin (p * N) → L2I
    let wFun : Fin N × Fin p → ℝ → ℝ := fun kr x =>
      (stepCell N kr.1).indicator (fun t => (t - (kr.1.val : ℝ) / (N : ℝ)) ^ kr.2.val) x
    have hw_memLp : ∀ kr : Fin N × Fin p, MemLp (wFun kr) 2 μI := by
      intro kr
      have hcont : Continuous (fun t : ℝ => (t - (kr.1.val : ℝ) / (N : ℝ)) ^ kr.2.val) :=
        (continuous_id.sub continuous_const).pow kr.2.val
      have hbdd : MemLp (fun t : ℝ => (t - (kr.1.val : ℝ) / (N : ℝ)) ^ kr.2.val) 2 μI := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
        refine (memLp_const (max B 0)).mono' hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (hB t ht).trans (le_max_left B 0)
      exact hbdd.indicator (measurableSet_stepCell kr.1)
    let w : Fin (p * N) → L2I := fun idx =>
      let kr := (finProdFinEquiv (m := N) (n := p)).symm (Fin.cast (mul_comm p N) idx)
      (hw_memLp kr).toLp (wFun kr)
    refine courant_fischer_upper sd j (p * N) hle w
      ((4 * Real.pi * variance / Z) * (N : ℝ) ^ (-(2 * nu + 1))) fun u hu_orth => ?_
    have hmom0 : ∀ (k : Fin N) (r : Fin p),
        (∫ x in stepCell N k, u x * (x - (k.val : ℝ) / (N : ℝ)) ^ r.val) = 0 := by
      intro k r
      let idx : Fin (p * N) := Fin.cast (mul_comm N p) (finProdFinEquiv (k, r))
      have h0 := hu_orth idx
      have hw_idx : w idx = (hw_memLp (k, r)).toLp (wFun (k, r)) := by
        dsimp only [w, idx]
        have heq : Fin.cast (mul_comm p N) (Fin.cast (mul_comm N p) (finProdFinEquiv (k, r))) =
            finProdFinEquiv (k, r) := by ext; rfl
        rw [heq, Equiv.symm_apply_apply]
      rw [hw_idx, L2.inner_def] at h0
      have h1 : (∫ x in interval, inner ℝ (u x) (((hw_memLp (k, r)).toLp (wFun (k, r))) x)) =
          ∫ x in stepCell N k, u x * (x - (k.val : ℝ) / (N : ℝ)) ^ r.val := by
        have h2 : (∫ x in interval, inner ℝ (u x) (((hw_memLp (k, r)).toLp (wFun (k, r))) x)) =
            ∫ x in interval, (stepCell N k).indicator
              (fun t => u t * (t - (k.val : ℝ) / (N : ℝ)) ^ r.val) x := by
          refine integral_congr_ae ?_
          filter_upwards [(hw_memLp (k, r)).coeFn_toLp] with x hx
          change ((hw_memLp (k, r)).toLp (wFun (k, r))) x * u x = _
          rw [hx]; dsimp only [wFun]
          by_cases hmem : x ∈ stepCell N k <;> simp [hmem, mul_comm]
        rw [h2, integral_indicator (measurableSet_stepCell k),
          Measure.restrict_restrict (measurableSet_stepCell k),
          inter_eq_left.mpr (stepCell_subset_interval k)]
      linarith
    -- Define the piecewise p-fold repeated antiderivative g
    let gCell : Fin N → ℝ → ℝ := fun k y =>
      ∫ x in stepCell N k, if y < x then u x * (x - y) ^ (p - 1) else 0
    let g : ℝ → ℝ := fun y =>
      ∑ k : Fin N, (stepCell N k).indicator (gCell k) y
    have hu_int_I : IntegrableOn (u : ℝ → ℝ) interval := (Lp.memLp u).integrable one_le_two
    have hu_sq_I : IntegrableOn (fun x => (u x) ^ 2) interval := (Lp.memLp u).integrable_sq
    have hcell_vol : ∀ k : Fin N, volume (stepCell N k) = ENNReal.ofReal (1 / (N : ℝ)) := by
      intro k
      unfold stepCell
      rw [Real.volume_Ico]
      congr 1; field_simp [hNRpos.ne']; ring
    have hcell_real : ∀ k : Fin N, volume.real (stepCell N k) = 1 / (N : ℝ) := by
      intro k
      rw [Measure.real_def, hcell_vol k, ENNReal.toReal_ofReal (by positivity)]
    have hcell_fin : ∀ k : Fin N, IsFiniteMeasure (volume.restrict (stepCell N k)) := fun k =>
      ⟨by rw [Measure.restrict_apply_univ, hcell_vol k]; exact ENNReal.ofReal_lt_top⟩
    -- Step 1a: Pointwise bound on gCell k y via Cauchy-Schwarz on stepCell N k
    have hgCell_bound : ∀ (k : Fin N) (y : ℝ), y ∈ stepCell N k →
        (gCell k y) ^ 2 ≤ ((1 / (N : ℝ)) ^ (2 * p - 1)) * ∫ x in stepCell N k, (u x) ^ 2 := by
      intro k y hy
      have hu_int_k : IntegrableOn (u : ℝ → ℝ) (stepCell N k) :=
        hu_int_I.mono_set (stepCell_subset_interval k)
      have hu_sq_k : IntegrableOn (fun x => (u x) ^ 2) (stepCell N k) :=
        hu_sq_I.mono_set (stepCell_subset_interval k)
      have hcell_len : ∀ x ∈ stepCell N k, y < x → 0 ≤ x - y ∧ x - y ≤ 1 / (N : ℝ) := by
        intro x hx hyx
        refine ⟨by linarith, ?_⟩
        have h1 : ((k.val : ℝ) + 1) / (N : ℝ) - (k.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          field_simp [hNRpos.ne']; ring
        linarith [hy.1, hx.2]
      have habs_g : |gCell k y| ≤ ((1 / (N : ℝ)) ^ (p - 1)) * ∫ x in stepCell N k, |u x| := by
        calc
          |gCell k y| = ‖gCell k y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x in stepCell N k, ‖if y < x then u x * (x - y) ^ (p - 1) else 0‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ x in stepCell N k, ((1 / (N : ℝ)) ^ (p - 1)) * |u x| := by
                have hmeas_lt : MeasurableSet {x : ℝ | y < x} := isOpen_lt continuous_const continuous_id |>.measurableSet
                have hdom : IntegrableOn (fun x => ((1 / (N : ℝ)) ^ (p - 1)) * |u x|) (stepCell N k) :=
                  hu_int_k.abs.const_mul _
                have hmeas_if : AEStronglyMeasurable (fun x => ‖if y < x then u x * (x - y) ^ (p - 1) else 0‖)
                    (volume.restrict (stepCell N k)) := by
                  refine AEStronglyMeasurable.norm ?_
                  have heq : (fun x => if y < x then u x * (x - y) ^ (p - 1) else 0) =
                      ({x : ℝ | y < x}).indicator (fun x => u x * (x - y) ^ (p - 1)) := by
                    ext x; simp [Set.indicator]
                  rw [heq]
                  exact (hu_int_k.aestronglyMeasurable.mul
                    ((continuous_id.sub continuous_const).pow _).aestronglyMeasurable).indicator hmeas_lt
                have hint_if : IntegrableOn (fun x => ‖if y < x then u x * (x - y) ^ (p - 1) else 0‖)
                    (stepCell N k) := by
                  refine hdom.mono' hmeas_if ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
                  rw [norm_norm]
                  split_ifs with hyx
                  · rw [Real.norm_eq_abs, abs_mul, abs_pow]
                    have hlen := hcell_len x hx hyx
                    rw [abs_of_nonneg hlen.1, mul_comm]
                    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlen.1 hlen.2 _) (abs_nonneg _)
                  · simp; positivity
                refine integral_mono_ae hint_if hdom ?_
                filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
                split_ifs with hyx
                · rw [Real.norm_eq_abs, abs_mul, abs_pow]
                  have hlen := hcell_len x hx hyx
                  rw [abs_of_nonneg hlen.1, mul_comm]
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlen.1 hlen.2 _) (abs_nonneg _)
                · simp; positivity
          _ = ((1 / (N : ℝ)) ^ (p - 1)) * ∫ x in stepCell N k, |u x| := integral_const_mul _ _
      -- Cauchy-Schwarz via discriminant 0 ≤ ∫ (|u x| - c)^2
      have hcs : (∫ x in stepCell N k, |u x|) ^ 2 ≤ (1 / (N : ℝ)) * ∫ x in stepCell N k, (u x) ^ 2 := by
        let M : ℝ := ∫ x in stepCell N k, |u x|
        let c : ℝ := (N : ℝ) * M
        have _ := hcell_fin k
        have hnonneg : 0 ≤ ∫ x in stepCell N k, (|u x| - c) ^ 2 :=
          integral_nonneg fun x => sq_nonneg _
        have hexp : (fun x : ℝ => (|u x| - c) ^ 2) =
            fun x => ((u x) ^ 2 - (2 * c) * |u x|) + c ^ 2 := by
          ext x; rw [sub_sq, sq_abs]; ring
        have hint_sub : IntegrableOn (fun x : ℝ => (u x) ^ 2 - (2 * c) * |u x|) (stepCell N k) :=
          hu_sq_k.sub (hu_int_k.abs.const_mul (2 * c))
        rw [hexp, integral_add hint_sub (integrable_const (c ^ 2)),
          integral_sub hu_sq_k (hu_int_k.abs.const_mul (2 * c)), integral_const_mul,
          setIntegral_const, smul_eq_mul, hcell_real k] at hnonneg
        have hcalc : (2 * c) * M - c ^ 2 * (1 / (N : ℝ)) = (N : ℝ) * M ^ 2 := by
          dsimp only [c]; field_simp [hNRpos.ne']; ring
        have hN_M2 : (N : ℝ) * M ^ 2 ≤ ∫ x in stepCell N k, (u x) ^ 2 := by linarith
        calc
          M ^ 2 = (1 / (N : ℝ)) * ((N : ℝ) * M ^ 2) := by field_simp [hNRpos.ne']
          _ ≤ (1 / (N : ℝ)) * ∫ x in stepCell N k, (u x) ^ 2 :=
                mul_le_mul_of_nonneg_left hN_M2 (by positivity)
      have hsq : (gCell k y) ^ 2 ≤ (((1 / (N : ℝ)) ^ (p - 1)) * ∫ x in stepCell N k, |u x|) ^ 2 := by
        rw [← sq_abs (gCell k y)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_g 2
      have hexp_nat : 2 * (p - 1) + 1 = 2 * p - 1 := by omega
      calc
        (gCell k y) ^ 2
          ≤ (((1 / (N : ℝ)) ^ (p - 1)) ^ 2) * (∫ x in stepCell N k, |u x|) ^ 2 := by
              simpa [mul_pow] using hsq
        _ ≤ (((1 / (N : ℝ)) ^ (p - 1)) ^ 2) * ((1 / (N : ℝ)) * ∫ x in stepCell N k, (u x) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((1 / (N : ℝ)) ^ (2 * p - 1)) * ∫ x in stepCell N k, (u x) ^ 2 := by
              rw [← mul_assoc, ← pow_mul, mul_comm (p - 1) 2, ← pow_succ, hexp_nat]
    -- Step 1b: Measurability, MemLp 2, and L² norm bound for g
    have hgCell_aesm : ∀ k : Fin N, AEStronglyMeasurable (gCell k) (volume.restrict (stepCell N k)) := by
      intro k
      let μk := volume.restrict (stepCell N k)
      have _ := hcell_fin k
      have hu_int_k : IntegrableOn (u : ℝ → ℝ) (stepCell N k) :=
        hu_int_I.mono_set (stepCell_subset_interval k)
      have hmeas_lt : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
        (isOpen_lt continuous_fst continuous_snd).measurableSet
      let G : ℝ × ℝ → ℝ := fun q => if q.1 < q.2 then u q.2 * (q.2 - q.1) ^ (p - 1) else 0
      have hG_aesm : AEStronglyMeasurable G (μk.prod μk) := by
        have heq : G = ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q => u q.2 * (q.2 - q.1) ^ (p - 1)) := by
          ext q; dsimp only [G]; simp [Set.indicator]
        rw [heq]
        exact ((hu_int_k.aestronglyMeasurable.comp_snd).mul
          ((continuous_snd.sub continuous_fst).pow _).aestronglyMeasurable).indicator hmeas_lt
      have hG_int : Integrable G (μk.prod μk) := by
        have hdom : Integrable (fun q : ℝ × ℝ => (1 : ℝ) * |u q.2|) (μk.prod μk) :=
          (integrable_const (1 : ℝ)).mul_prod (hu_int_k.abs)
        refine hdom.mono' hG_aesm ?_
        have hae_prod : ∀ᵐ q : ℝ × ℝ ∂(μk.prod μk), q ∈ stepCell N k ×ˢ stepCell N k := by
          rw [ae_iff]
          have hsub : {q : ℝ × ℝ | ¬ q ∈ stepCell N k ×ˢ stepCell N k} =
              ((stepCell N k)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (stepCell N k)ᶜ) := by
            ext ⟨x, y⟩
            simp only [mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and,
              not_and_or]
          have hnull : μk (stepCell N k)ᶜ = 0 := by
            rw [Measure.restrict_apply (measurableSet_stepCell k).compl, compl_inter_self, measure_empty]
          rw [hsub]
          exact measure_union_null (by rw [Measure.prod_prod, hnull, zero_mul])
            (by rw [Measure.prod_prod, hnull, mul_zero])
        filter_upwards [hae_prod] with q ⟨hq1, hq2⟩
        dsimp only [G]
        split_ifs with hlt
        · rw [Real.norm_eq_abs, abs_mul, abs_pow, one_mul]
          have hd0 : 0 ≤ q.2 - q.1 := by linarith
          have hd1 : q.2 - q.1 ≤ 1 := by
            have hlen : ((k.val : ℝ) + 1) / (N : ℝ) - (k.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
              field_simp [hNRpos.ne']; ring
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
            have h2' : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN1 hNRpos.le
            linarith [hq1.1, hq2.2]
          rw [abs_of_nonneg hd0]
          calc |u q.2| * (q.2 - q.1) ^ (p - 1) ≤ |u q.2| * 1 ^ (p - 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd1 _) (abs_nonneg _)
            _ = |u q.2| := by simp
        · simp
      exact hG_int.integral_prod_left.aestronglyMeasurable
    have hg_memLp : MemLp g 2 μI := by
      have hterm : ∀ k : Fin N, MemLp ((stepCell N k).indicator (gCell k)) 2 μI := by
        intro k
        let Ck : ℝ := Real.sqrt (((1 / (N : ℝ)) ^ (2 * p - 1)) * ∫ x in stepCell N k, (u x) ^ 2)
        have hsub_memLp : MemLp (gCell k) 2 (volume.restrict (stepCell N k)) := by
          have _ := hcell_fin k
          refine MemLp.of_bound (hgCell_aesm k) Ck ?_
          filter_upwards [ae_restrict_mem (measurableSet_stepCell k)] with y hy
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (hgCell_bound k y hy)
        have hμI_restr : μI.restrict (stepCell N k) = volume.restrict (stepCell N k) := by
          rw [Measure.restrict_restrict (measurableSet_stepCell k), inter_eq_left.mpr (stepCell_subset_interval k)]
        rw [memLp_indicator_iff_restrict (measurableSet_stepCell k), hμI_restr]
        exact hsub_memLp
      exact memLp_finsetSum Finset.univ fun k _ => hterm k
    have hg_l2 : (∫ y in interval, (g y) ^ 2) ≤ ((1 / (N : ℝ)) ^ (2 * p)) * ‖u‖ ^ 2 := by
      have hg_sq_eq : ∀ y ∈ interval, (g y) ^ 2 =
          ∑ k : Fin N, (stepCell N k).indicator (fun t => (gCell k t) ^ 2) y := by
        intro y _
        by_cases hmem : ∃ k : Fin N, y ∈ stepCell N k
        · obtain ⟨k₀, hk₀⟩ := hmem
          have h1 : g y = gCell k₀ y := by
            dsimp only [g]
            rw [Finset.sum_eq_single k₀]
            · simp [hk₀]
            · intro k _ hk; simp [Set.disjoint_left.mp (stepCell_disjoint hk.symm) hk₀]
            · intro h; exact absurd (Finset.mem_univ k₀) h
          rw [h1, Finset.sum_eq_single k₀]
          · simp [hk₀]
          · intro k _ hk; simp [Set.disjoint_left.mp (stepCell_disjoint hk.symm) hk₀]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        · push Not at hmem
          have h1 : g y = 0 := by
            dsimp only [g]
            exact Finset.sum_eq_zero fun k _ => by simp [hmem k]
          rw [h1, zero_pow two_ne_zero]
          symm
          exact Finset.sum_eq_zero fun k _ => by simp [hmem k]
      have hg_sq_int : ∀ k : Fin N, IntegrableOn (fun t => (gCell k t) ^ 2) (stepCell N k) := by
        intro k
        have _ := hcell_fin k
        refine (integrable_const (((1 / (N : ℝ)) ^ (2 * p - 1)) * ∫ x in stepCell N k, (u x) ^ 2)).mono'
          ((hgCell_aesm k).pow 2) ?_
        filter_upwards [ae_restrict_mem (measurableSet_stepCell k)] with y hy
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hgCell_bound k y hy
      have hsplit_g : (∫ y in interval, (g y) ^ 2) = ∑ k : Fin N, ∫ y in stepCell N k, (gCell k y) ^ 2 := by
        have h1 : (∫ y in interval, (g y) ^ 2) =
            ∫ y in interval, ∑ k : Fin N, (stepCell N k).indicator (fun t => (gCell k t) ^ 2) y :=
          setIntegral_congr_fun measurableSet_Icc hg_sq_eq
        rw [h1, integral_finsetSum Finset.univ (fun k _ => by
          change IntegrableOn ((stepCell N k).indicator (fun t => (gCell k t) ^ 2)) interval
          rw [integrableOn_indicator_iff (measurableSet_stepCell k)]
          exact (hg_sq_int k).mono_set inter_subset_left)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_indicator (measurableSet_stepCell k),
          Measure.restrict_restrict (measurableSet_stepCell k),
          inter_eq_left.mpr (stepCell_subset_interval k)]
      have hterm_le : ∀ k : Fin N,
          (∫ y in stepCell N k, (gCell k y) ^ 2) ≤
            ((1 / (N : ℝ)) ^ (2 * p)) * ∫ x in stepCell N k, (u x) ^ 2 := by
        intro k
        have _ := hcell_fin k
        have hle1 : (∫ y in stepCell N k, (gCell k y) ^ 2) ≤
            ∫ _y in stepCell N k, ((1 / (N : ℝ)) ^ (2 * p - 1)) * ∫ x in stepCell N k, (u x) ^ 2 := by
          refine integral_mono_ae (hg_sq_int k) (integrable_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
          exact hgCell_bound k y hy
        rw [setIntegral_const, smul_eq_mul, hcell_real k] at hle1
        have hexp : 2 * p - 1 + 1 = 2 * p := by omega
        calc
          ∫ y in stepCell N k, (gCell k y) ^ 2
            ≤ (1 / (N : ℝ)) * (((1 / (N : ℝ)) ^ (2 * p - 1)) * ∫ x in stepCell N k, (u x) ^ 2) := hle1
          _ = ((1 / (N : ℝ)) ^ (2 * p)) * ∫ x in stepCell N k, (u x) ^ 2 := by
                rw [← mul_assoc, mul_comm (1 / (N : ℝ)), ← pow_succ, hexp]
      have hsplit_u : (∑ k : Fin N, ∫ x in stepCell N k, (u x) ^ 2) = ‖u‖ ^ 2 := by
        have hcell_union : (⋃ k : Fin N, stepCell N k) = Ico (0 : ℝ) 1 := by
          ext x
          simp only [mem_iUnion, stepCell, mem_Ico]
          constructor
          · rintro ⟨k, hk1, hk2⟩
            refine ⟨le_trans (by positivity) hk1, ?_⟩
            have hk_le : ((k.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
              rw [div_le_one hNRpos]; exact_mod_cast k.isLt
            exact lt_of_lt_of_le hk2 hk_le
          · rintro ⟨hx0, hx1⟩
            let m : ℕ := Nat.floor (x * (N : ℝ))
            have hm_lt : m < N := by
              have h1 : (m : ℝ) ≤ x * (N : ℝ) := Nat.floor_le (by positivity)
              have h2 : x * (N : ℝ) < (N : ℝ) := by nlinarith
              exact_mod_cast lt_of_le_of_lt h1 h2
            refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
            · rw [div_le_iff₀ hNRpos]; exact Nat.floor_le (by positivity)
            · rw [lt_div_iff₀ hNRpos]; exact Nat.lt_floor_add_one (x * (N : ℝ))
        have hdisj : Pairwise fun i j : Fin N => Disjoint (stepCell N i) (stepCell N j) :=
          fun _ _ hij => stepCell_disjoint hij
        have hsum_eq : (∑ k : Fin N, ∫ x in stepCell N k, (u x) ^ 2) =
            ∫ x in Ico (0 : ℝ) 1, (u x) ^ 2 := by
          rw [← hcell_union, integral_iUnion (fun k => measurableSet_stepCell k) hdisj
            (by rw [hcell_union]; exact hu_sq_I.mono_set Ico_subset_Icc_self)]
          rw [tsum_fintype]
        rw [hsum_eq, setIntegral_congr_set Ico_ae_eq_Icc, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change (u x) ^ 2 = u x * u x; ring
      rw [hsplit_g]
      calc
        ∑ k : Fin N, ∫ y in stepCell N k, (gCell k y) ^ 2
          ≤ ∑ k : Fin N, ((1 / (N : ℝ)) ^ (2 * p)) * ∫ x in stepCell N k, (u x) ^ 2 :=
              Finset.sum_le_sum fun k _ => hterm_le k
        _ = ((1 / (N : ℝ)) ^ (2 * p)) * ∑ k : Fin N, ∫ x in stepCell N k, (u x) ^ 2 := by
              rw [← Finset.mul_sum]
        _ = ((1 / (N : ℝ)) ^ (2 * p)) * ‖u‖ ^ 2 := by rw [hsplit_u]
    -- Step 1c: Integration-by-parts Fourier identity fourierHat u ξ = ((-I * ξ)^p / (p-1)!) * fourierHat g ξ
    have hhat_eq : ∀ ξ : ℝ,
        fourierHat (u : ℝ → ℝ) ξ =
          ((-Complex.I * (ξ : ℂ)) ^ p / ((p - 1).factorial : ℂ)) * fourierHat g ξ := by
      intro ξ
      let z : ℂ := -Complex.I * (ξ : ℂ)
      have hcell_union : (⋃ k : Fin N, stepCell N k) = Ico (0 : ℝ) 1 := by
        ext x
        simp only [mem_iUnion, stepCell, mem_Ico]
        constructor
        · rintro ⟨k, hk1, hk2⟩
          refine ⟨le_trans (by positivity) hk1, ?_⟩
          have hk_le : ((k.val : ℝ) + 1) / (N : ℝ) ≤ 1 := by
            rw [div_le_one hNRpos]; exact_mod_cast k.isLt
          exact lt_of_lt_of_le hk2 hk_le
        · rintro ⟨hx0, hx1⟩
          let m : ℕ := Nat.floor (x * (N : ℝ))
          have hm_lt : m < N := by
            have h1 : (m : ℝ) ≤ x * (N : ℝ) := Nat.floor_le (by positivity)
            have h2 : x * (N : ℝ) < (N : ℝ) := by nlinarith
            exact_mod_cast lt_of_le_of_lt h1 h2
          refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
          · rw [div_le_iff₀ hNRpos]; exact Nat.floor_le (by positivity)
          · rw [lt_div_iff₀ hNRpos]; exact Nat.lt_floor_add_one (x * (N : ℝ))
      have hdisj : Pairwise fun i j : Fin N => Disjoint (stepCell N i) (stepCell N j) :=
        fun _ _ hij => stepCell_disjoint hij
      have hhat_split_u : fourierHat (u : ℝ → ℝ) ξ =
          ∑ k : Fin N, ∫ x in stepCell N k, ((u x : ℝ) : ℂ) * Complex.exp (z * (x : ℂ)) := by
        unfold fourierHat interval
        have hint : IntegrableOn (fun x : ℝ => ((u x : ℝ) : ℂ) * Complex.exp (z * (x : ℂ))) interval := by
          refine (hu_int_I.abs).mono'
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable hu_int_I.aestronglyMeasurable).mul
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hre : (z * (x : ℂ)).re = 0 := by dsimp only [z]; simp [Complex.mul_re]
          rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
        rw [← setIntegral_congr_set Ico_ae_eq_Icc, ← hcell_union,
          integral_iUnion (fun k => measurableSet_stepCell k) hdisj
            (by rw [hcell_union]; exact hint.mono_set Ico_subset_Icc_self),
          tsum_fintype]
      have hhat_split_g : fourierHat g ξ =
          ∑ k : Fin N, ∫ y in stepCell N k, ((gCell k y : ℝ) : ℂ) * Complex.exp (z * (y : ℂ)) := by
        unfold fourierHat interval
        have hg_int_I : IntegrableOn g interval := hg_memLp.integrable one_le_two
        have hint : IntegrableOn (fun y : ℝ => ((g y : ℝ) : ℂ) * Complex.exp (z * (y : ℂ))) interval := by
          refine (hg_int_I.abs).mono'
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable hg_int_I.aestronglyMeasurable).mul
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hre : (z * (y : ℂ)).re = 0 := by dsimp only [z]; simp [Complex.mul_re]
          rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
        rw [← setIntegral_congr_set Ico_ae_eq_Icc, ← hcell_union,
          integral_iUnion (fun k => measurableSet_stepCell k) hdisj
            (by rw [hcell_union]; exact hint.mono_set Ico_subset_Icc_self),
          tsum_fintype]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine setIntegral_congr_fun (measurableSet_stepCell k) fun y hy => ?_
        have hgy : g y = gCell k y := by
          dsimp only [g]
          rw [Finset.sum_eq_single k]
          · simp [hy]
          · intro j _ hjk; simp [Set.disjoint_left.mp (stepCell_disjoint hjk.symm) hy]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hgy]
      have hcell_eq : ∀ k : Fin N,
          (∫ x in stepCell N k, ((u x : ℝ) : ℂ) * Complex.exp (z * (x : ℂ))) =
            (z ^ p / ((p - 1).factorial : ℂ)) *
              ∫ y in stepCell N k, ((gCell k y : ℝ) : ℂ) * Complex.exp (z * (y : ℂ)) := by
        intro k
        let a : ℝ := (k.val : ℝ) / (N : ℝ)
        let μk := volume.restrict (stepCell N k)
        have _ := hcell_fin k
        have hu_int_k : IntegrableOn (u : ℝ → ℝ) (stepCell N k) :=
          hu_int_I.mono_set (stepCell_subset_interval k)
        -- Expand exp(z * x) = exp(z * a) * [poly + integral remainder] for x ∈ stepCell N k
        have hexp_pt : ∀ x ∈ stepCell N k,
            ((u x : ℝ) : ℂ) * Complex.exp (z * (x : ℂ)) =
              (∑ r ∈ Finset.range p,
                (Complex.exp (z * (a : ℂ)) * (z ^ r / (r.factorial : ℂ))) *
                  (((u x * (x - a) ^ r : ℝ) : ℂ))) +
              (z ^ p / ((p - 1).factorial : ℂ)) *
                ∫ y in stepCell N k,
                  if y < x then ((u x * (x - y) ^ (p - 1) : ℝ) : ℂ) * Complex.exp (z * (y : ℂ)) else 0 := by
          intro x hx
          have hax : a ≤ x := hx.1
          have htay := exp_taylor_remainder z (x - a) (p - 1)
          have hp_eq : p - 1 + 1 = p := by omega
          rw [hp_eq] at htay
          have hexp_split : Complex.exp (z * (x : ℂ)) =
              Complex.exp (z * (a : ℂ)) * Complex.exp (z * ((x - a : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have htay' : Complex.exp (z * ((x - a : ℝ) : ℂ)) =
              (∑ r ∈ Finset.range p, (z * ((x - a : ℝ) : ℂ)) ^ r / (r.factorial : ℂ)) +
              (z ^ p / ((p - 1).factorial : ℂ)) *
                ∫ t in (0 : ℝ)..(x - a), Complex.exp (z * (t : ℂ)) * ((((x - a) - t) ^ (p - 1) : ℝ) : ℂ) := by
            linear_combination htay
          have hshift : Complex.exp (z * (a : ℂ)) *
              (∫ t in (0 : ℝ)..(x - a), Complex.exp (z * (t : ℂ)) * ((((x - a) - t) ^ (p - 1) : ℝ) : ℂ)) =
              ∫ y in stepCell N k,
                if y < x then Complex.exp (z * (y : ℂ)) * (((x - y) ^ (p - 1) : ℝ) : ℂ) else 0 := by
            rw [← intervalIntegral.integral_const_mul]
            have hsub := intervalIntegral.integral_comp_sub_right
              (f := fun y : ℝ => Complex.exp (z * (y : ℂ)) * (((x - y) ^ (p - 1) : ℝ) : ℂ))
              a (a := a) (b := x)
            have hsub' : (∫ t in (0 : ℝ)..(x - a),
                Complex.exp (z * (a : ℂ)) * (Complex.exp (z * (t : ℂ)) * ((((x - a) - t) ^ (p - 1) : ℝ) : ℂ))) =
                ∫ y in a..x, Complex.exp (z * (y : ℂ)) * (((x - y) ^ (p - 1) : ℝ) : ℂ) := by
              have h1 : (∫ t in (0 : ℝ)..(x - a),
                  Complex.exp (z * (a : ℂ)) * (Complex.exp (z * (t : ℂ)) * ((((x - a) - t) ^ (p - 1) : ℝ) : ℂ))) =
                  ∫ t in (0 : ℝ)..(x - a), Complex.exp (z * ((t + a : ℝ) : ℂ)) * (((x - (t + a)) ^ (p - 1) : ℝ) : ℂ) := by
                refine intervalIntegral.integral_congr fun t _ => ?_
                rw [← mul_assoc, ← Complex.exp_add]
                congr 2
                · push_cast; ring
                · ring
              rw [h1]
              simpa [zero_add, sub_add_cancel] using
                (intervalIntegral.integral_comp_add_right
                  (f := fun y : ℝ => Complex.exp (z * (y : ℂ)) * (((x - y) ^ (p - 1) : ℝ) : ℂ))
                  a (a := (0 : ℝ)) (b := x - a))
            rw [hsub', intervalIntegral.integral_of_le hax]
            have hset_eq : (stepCell N k ∩ {y : ℝ | y < x}) = Ico a x := by
              ext y; simp only [stepCell, mem_inter_iff, mem_Ico, mem_ofPred_eq]
              exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 hx.2⟩, h2⟩⟩
            have hmeas_lt : MeasurableSet {y : ℝ | y < x} :=
              (isOpen_lt continuous_id continuous_const).measurableSet
            have hind : (∫ y in stepCell N k,
                if y < x then Complex.exp (z * (y : ℂ)) * (((x - y) ^ (p - 1) : ℝ) : ℂ) else 0) =
                ∫ y in Ico a x, Complex.exp (z * (y : ℂ)) * (((x - y) ^ (p - 1) : ℝ) : ℂ) := by
              have heq : (fun y : ℝ => if y < x then Complex.exp (z * (y : ℂ)) * (((x - y) ^ (p - 1) : ℝ) : ℂ) else 0) =
                  ({y : ℝ | y < x}).indicator (fun y => Complex.exp (z * (y : ℂ)) * (((x - y) ^ (p - 1) : ℝ) : ℂ)) := by
                ext y; simp [Set.indicator]
              rw [heq, integral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt,
                inter_comm, hset_eq]
            rw [hind, setIntegral_congr_set Ico_ae_eq_Ioc.symm]
          rw [hexp_split, htay', mul_add, mul_add]
          congr 1
          · rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [mul_pow]; push_cast; ring
          · calc
              ((u x : ℝ) : ℂ) * (Complex.exp (z * (a : ℂ)) * ((z ^ p / ((p - 1).factorial : ℂ)) *
                  ∫ t in (0 : ℝ)..(x - a), Complex.exp (z * (t : ℂ)) * ((((x - a) - t) ^ (p - 1) : ℝ) : ℂ)))
                = (z ^ p / ((p - 1).factorial : ℂ)) * (((u x : ℝ) : ℂ) *
                    (Complex.exp (z * (a : ℂ)) *
                      ∫ t in (0 : ℝ)..(x - a), Complex.exp (z * (t : ℂ)) * ((((x - a) - t) ^ (p - 1) : ℝ) : ℂ))) := by
                    ring
              _ = (z ^ p / ((p - 1).factorial : ℂ)) * (((u x : ℝ) : ℂ) *
                    ∫ y in stepCell N k,
                      if y < x then Complex.exp (z * (y : ℂ)) * (((x - y) ^ (p - 1) : ℝ) : ℂ) else 0) := by
                    rw [hshift]
              _ = (z ^ p / ((p - 1).factorial : ℂ)) *
                    ∫ y in stepCell N k,
                      if y < x then ((u x * (x - y) ^ (p - 1) : ℝ) : ℂ) * Complex.exp (z * (y : ℂ)) else 0 := by
                    rw [← integral_const_mul]
                    congr 1
                    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
                    dsimp only
                    split_ifs
                    · push_cast; ring
                    · simp
        -- Integrate the identity over x ∈ stepCell N k
        have hpoly_int : ∀ r ∈ Finset.range p,
            IntegrableOn (fun x : ℝ => (Complex.exp (z * (a : ℂ)) * (z ^ r / (r.factorial : ℂ))) *
              (((u x * (x - a) ^ r : ℝ) : ℂ))) (stepCell N k) := by
          intro r _
          refine Integrable.const_mul ?_ _
          refine (hu_int_k.abs).mono'
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              (hu_int_k.aestronglyMeasurable.mul ((continuous_id.sub continuous_const).pow r).aestronglyMeasurable)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
          have hxa0 : 0 ≤ x - a := by linarith [hx.1]
          have hxa1 : x - a ≤ 1 := by
            have h1 : ((k.val : ℝ) + 1) / (N : ℝ) - a = 1 / (N : ℝ) := by
              dsimp only [a]; field_simp [hNRpos.ne']; ring
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
            have h2 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN1 hNRpos.le
            linarith [hx.2]
          rw [abs_of_nonneg hxa0]
          calc |u x| * (x - a) ^ r ≤ |u x| * 1 ^ r :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxa0 hxa1 r) (abs_nonneg _)
            _ = |u x| := by simp
        have hpoly_zero : (∫ x in stepCell N k, ∑ r ∈ Finset.range p,
            (Complex.exp (z * (a : ℂ)) * (z ^ r / (r.factorial : ℂ))) *
              (((u x * (x - a) ^ r : ℝ) : ℂ))) = 0 := by
          rw [integral_finsetSum _ hpoly_int]
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [integral_const_mul]
          have hreal_int : Integrable (fun x : ℝ => u x * (x - a) ^ r) μk := by
            refine (hu_int_k.abs).mono'
              (hu_int_k.aestronglyMeasurable.mul ((continuous_id.sub continuous_const).pow r).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem (measurableSet_stepCell k)] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            have hxa0 : 0 ≤ x - a := by linarith [hx.1]
            have hxa1 : x - a ≤ 1 := by
              have h1 : ((k.val : ℝ) + 1) / (N : ℝ) - a = 1 / (N : ℝ) := by
                dsimp only [a]; field_simp [hNRpos.ne']; ring
              have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
              have h2 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN1 hNRpos.le
              linarith [hx.2]
            rw [abs_of_nonneg hxa0]
            calc |u x| * (x - a) ^ r ≤ |u x| * 1 ^ r :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxa0 hxa1 r) (abs_nonneg _)
              _ = |u x| := by simp
          have hreal : (∫ x in stepCell N k, ((u x * (x - a) ^ r : ℝ) : ℂ)) =
              ((∫ x in stepCell N k, u x * (x - a) ^ r : ℝ) : ℂ) := by
            simpa using (Complex.ofRealCLM.integral_comp_comm hreal_int)
          rw [hreal, hmom0 k ⟨r, Finset.mem_range.mp hr⟩, Complex.ofReal_zero, mul_zero]
        -- Product integrability for Fubini on stepCell N k × stepCell N k
        let H : ℝ × ℝ → ℂ := fun q =>
          if q.2 < q.1 then ((u q.1 * (q.1 - q.2) ^ (p - 1) : ℝ) : ℂ) * Complex.exp (z * (q.2 : ℂ)) else 0
        have hH_int : Integrable H (μk.prod μk) := by
          have hmeas_lt : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
            (isOpen_lt continuous_snd continuous_fst).measurableSet
          have hH_aesm : AEStronglyMeasurable H (μk.prod μk) := by
            have heq : H = ({q : ℝ × ℝ | q.2 < q.1}).indicator
                (fun q => ((u q.1 : ℝ) : ℂ) * (((q.1 - q.2) ^ (p - 1) : ℝ) : ℂ) * Complex.exp (z * (q.2 : ℂ))) := by
              ext q; dsimp only [H]; split_ifs <;> simp [Set.indicator, *, mul_assoc]
            rw [heq]
            exact (((Complex.continuous_ofReal.comp_aestronglyMeasurable
                hu_int_k.aestronglyMeasurable.comp_fst).mul
                (Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).pow _)).aestronglyMeasurable).mul
                (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).aestronglyMeasurable).indicator hmeas_lt
          have hdom : Integrable (fun q : ℝ × ℝ => |u q.1| * (1 : ℝ)) (μk.prod μk) :=
            (hu_int_k.abs).mul_prod (integrable_const (1 : ℝ))
          refine hdom.mono' hH_aesm ?_
          have hae_prod : ∀ᵐ q : ℝ × ℝ ∂(μk.prod μk), q ∈ stepCell N k ×ˢ stepCell N k := by
            rw [ae_iff]
            have hsub : {q : ℝ × ℝ | ¬ q ∈ stepCell N k ×ˢ stepCell N k} =
                ((stepCell N k)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (stepCell N k)ᶜ) := by
              ext ⟨x, y⟩
              simp only [mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and,
                not_and_or]
            have hnull : μk (stepCell N k)ᶜ = 0 := by
              rw [Measure.restrict_apply (measurableSet_stepCell k).compl, compl_inter_self, measure_empty]
            rw [hsub]
            exact measure_union_null (by rw [Measure.prod_prod, hnull, zero_mul])
              (by rw [Measure.prod_prod, hnull, mul_zero])
          filter_upwards [hae_prod] with q ⟨hq1, hq2⟩
          dsimp only [H]
          split_ifs with hlt
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, mul_one]
            have hre : (z * (q.2 : ℂ)).re = 0 := by dsimp only [z]; simp [Complex.mul_re]
            rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
            have hd0 : 0 ≤ q.1 - q.2 := by linarith
            have hd1 : q.1 - q.2 ≤ 1 := by
              have hlen : ((k.val : ℝ) + 1) / (N : ℝ) - (k.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
                field_simp [hNRpos.ne']; ring
              have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
              have h2' : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN1 hNRpos.le
              linarith [hq1.2, hq2.1]
            rw [abs_of_nonneg hd0]
            calc |u q.1| * (q.1 - q.2) ^ (p - 1) ≤ |u q.1| * 1 ^ (p - 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd1 _) (abs_nonneg _)
              _ = |u q.1| := by simp
          · simp
        have hrem_int : Integrable (fun x : ℝ => (z ^ p / ((p - 1).factorial : ℂ)) * ∫ y, H (x, y) ∂μk) μk :=
          (hH_int.integral_prod_left).const_mul _
        rw [setIntegral_congr_fun (measurableSet_stepCell k) hexp_pt,
          integral_add (integrable_finsetSum _ hpoly_int) hrem_int, hpoly_zero, zero_add,
          integral_const_mul]
        congr 1
        rw [integral_integral_swap hH_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        have hpull : (∫ x in stepCell N k, H (x, y)) =
            (∫ x in stepCell N k, ((if y < x then u x * (x - y) ^ (p - 1) else 0 : ℝ) : ℂ)) *
              Complex.exp (z * (y : ℂ)) := by
          rw [← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only [H]
          split_ifs <;> simp
        rw [hpull]
        congr 1
        have hreal_g : (∫ x in stepCell N k, ((if y < x then u x * (x - y) ^ (p - 1) else 0 : ℝ) : ℂ)) =
            ((gCell k y : ℝ) : ℂ) := by
          dsimp only [gCell]
          have hint_y : IntegrableOn (fun x : ℝ => if y < x then u x * (x - y) ^ (p - 1) else 0) (stepCell N k) := by
            have hmeas_lt : MeasurableSet {x : ℝ | y < x} :=
              (isOpen_lt continuous_const continuous_id).measurableSet
            have haesm_y : AEStronglyMeasurable (fun x : ℝ => if y < x then u x * (x - y) ^ (p - 1) else 0) μk := by
              have heq : (fun x : ℝ => if y < x then u x * (x - y) ^ (p - 1) else 0) =
                  ({x : ℝ | y < x}).indicator (fun x => u x * (x - y) ^ (p - 1)) := by
                ext x; simp [Set.indicator]
              rw [heq]
              exact (hu_int_k.aestronglyMeasurable.mul
                ((continuous_id.sub continuous_const).pow _).aestronglyMeasurable).indicator hmeas_lt
            have hdom_y : IntegrableOn (fun x => |u x| * (max |((k.val : ℝ) + 1) / (N : ℝ) - y| 1) ^ (p - 1))
                (stepCell N k) := hu_int_k.abs.mul_const _
            refine hdom_y.mono' haesm_y ?_
            filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
            split_ifs with hyx
            · rw [Real.norm_eq_abs, abs_mul, abs_pow]
              have hd0 : 0 ≤ x - y := by linarith
              have hd1 : x - y ≤ max |((k.val : ℝ) + 1) / (N : ℝ) - y| 1 := by
                have h1 : x - y ≤ ((k.val : ℝ) + 1) / (N : ℝ) - y := by linarith [hx.2]
                exact (h1.trans (le_abs_self _)).trans (le_max_left _ _)
              rw [abs_of_nonneg hd0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd1 _) (abs_nonneg _)
            · simp
          simpa using (Complex.ofRealCLM.integral_comp_comm hint_y)
        exact hreal_g
      rw [hhat_split_u, hhat_split_g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hcell_eq k
    -- Step 1d: Frequency split at |ξ| ≤ N vs |ξ| > N and Plancherel
    rw [inner_maternOp_self hnu hrho hvar u]
    let S : Set ℝ := Icc (-(N : ℝ)) (N : ℝ)
    have hcont_u : Continuous (fun ξ : ℝ => spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) :=
      (spectralWeight_continuous hnu hrho).mul
        (((continuous_fourierHat hu_int_I).norm).pow 2)
    have hint_full : Integrable (fun ξ : ℝ => spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) := by
      have hbd : ∀ ξ, ‖fourierHat (u : ℝ → ℝ) ξ‖ ≤ ‖u‖ := fun ξ => by
        unfold fourierHat
        calc
          ‖∫ x in interval, ((u x : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))‖
            ≤ ∫ x in interval, ‖((u x : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ x in interval, |u x| := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hre : (-Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
              rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
          _ ≤ ‖u‖ := l1_le_l2_interval u
      refine ((integrable_spectralWeight hnu hrho).mul_const (‖u‖ ^ 2)).mono'
        hcont_u.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (spectralWeight_nonneg hnu hrho ξ) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd ξ) 2)
        (spectralWeight_nonneg hnu hrho ξ)
    have hplanch_u := plancherel_interval (Lp.memLp u)
    have hplanch_g := plancherel_interval hg_memLp
    have hsplit_freq :
        (∫ ξ, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) =
          (∫ ξ in S, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) +
          (∫ ξ in Sᶜ, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) :=
      (integral_add_compl measurableSet_Icc hint_full).symm
    have hnorm_hat_le : ∀ ξ : ℝ,
        ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 ≤ |ξ| ^ (2 * p) * ‖fourierHat g ξ‖ ^ 2 := by
      intro ξ
      rw [hhat_eq ξ, norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have hfac : (1 : ℝ) ≤ ((p - 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (p - 1)
      have hdiv_le : |ξ| ^ p / ((p - 1).factorial : ℝ) ≤ |ξ| ^ p :=
        div_le_self (by positivity) hfac
      have hmul_le : (|ξ| ^ p / ((p - 1).factorial : ℝ)) * ‖fourierHat g ξ‖ ≤
          |ξ| ^ p * ‖fourierHat g ξ‖ :=
        mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
      calc
        ((|ξ| ^ p / ((p - 1).factorial : ℝ)) * ‖fourierHat g ξ‖) ^ 2
          ≤ (|ξ| ^ p * ‖fourierHat g ξ‖) ^ 2 := pow_le_pow_left₀ (by positivity) hmul_le 2
        _ = |ξ| ^ (2 * p) * ‖fourierHat g ξ‖ ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm p 2]
    have hlow_freq :
        (∫ ξ in S, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) ≤
          2 * Real.pi * (N : ℝ) ^ (-(2 * nu + 1)) * ‖u‖ ^ 2 := by
      have hpt : ∀ ξ ∈ S,
          spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 ≤
            (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * ‖fourierHat g ξ‖ ^ 2 := by
        intro ξ hξ
        have habs_le : |ξ| ≤ (N : ℝ) := abs_le.mpr hξ
        have hw_pow : spectralWeight nu rho ξ * |ξ| ^ (2 * p) ≤
            (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) := by
          by_cases hξ0 : ξ = 0
          · subst hξ0
            rw [abs_zero, zero_pow (by omega : 2 * p ≠ 0), mul_zero]
            positivity
          · have habs_pos : 0 < |ξ| := abs_pos.mpr hξ0
            have hw1 := spectralWeight_le_rpow_inv (rho := rho) hnu habs_pos
            calc
              spectralWeight nu rho ξ * |ξ| ^ (2 * p)
                ≤ |ξ| ^ (-(2 * nu + 1)) * |ξ| ^ (2 * p) :=
                    mul_le_mul_of_nonneg_right hw1 (by positivity)
              _ = |ξ| ^ (-(2 * nu + 1)) * |ξ| ^ ((2 * p : ℕ) : ℝ) := by
                    rw [Real.rpow_natCast]
              _ = |ξ| ^ ((2 * (p : ℝ)) - (2 * nu + 1)) := by
                    rw [← Real.rpow_add habs_pos]; congr 1; push_cast; ring
              _ ≤ (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) :=
                    Real.rpow_le_rpow habs_pos.le habs_le (by linarith)
        calc
          spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2
            ≤ spectralWeight nu rho ξ * (|ξ| ^ (2 * p) * ‖fourierHat g ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hnorm_hat_le ξ) (spectralWeight_nonneg hnu hrho ξ)
          _ = (spectralWeight nu rho ξ * |ξ| ^ (2 * p)) * ‖fourierHat g ξ‖ ^ 2 := by ring
          _ ≤ (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * ‖fourierHat g ξ‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hw_pow (sq_nonneg _)
      have h1 : (∫ ξ in S, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) ≤
          ∫ ξ in S, (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * ‖fourierHat g ξ‖ ^ 2 :=
        setIntegral_mono_on hint_full.integrableOn (hplanch_g.1.const_mul _).integrableOn
          measurableSet_Icc hpt
      have h2 : (∫ ξ in S, (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * ‖fourierHat g ξ‖ ^ 2) ≤
          (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * (2 * Real.pi * ∫ y in interval, (g y) ^ 2) := by
        calc
          ∫ ξ in S, (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * ‖fourierHat g ξ‖ ^ 2
            ≤ ∫ ξ, (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * ‖fourierHat g ξ‖ ^ 2 :=
                setIntegral_le_integral (hplanch_g.1.const_mul _)
                  (Filter.Eventually.of_forall fun ξ => by positivity)
          _ = (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * ∫ ξ, ‖fourierHat g ξ‖ ^ 2 :=
                integral_const_mul _ _
          _ = (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * (2 * Real.pi * ∫ y in interval, (g y) ^ 2) := by
                rw [hplanch_g.2]
      have h3 : (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * (2 * Real.pi * ∫ y in interval, (g y) ^ 2) ≤
          (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * (2 * Real.pi * (((1 / (N : ℝ)) ^ (2 * p)) * ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_l2 (by positivity)) (by positivity)
      have hpow_alg : (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * ((1 / (N : ℝ)) ^ (2 * p)) =
          (N : ℝ) ^ (-(2 * nu + 1)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (N : ℝ) (2 * p), ← Real.rpow_neg hNRpos.le,
          ← Real.rpow_add hNRpos]
        congr 1; push_cast; ring
      have h4 : (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * (2 * Real.pi * (((1 / (N : ℝ)) ^ (2 * p)) * ‖u‖ ^ 2)) =
          2 * Real.pi * (N : ℝ) ^ (-(2 * nu + 1)) * ‖u‖ ^ 2 := by
        calc
          (N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * (2 * Real.pi * (((1 / (N : ℝ)) ^ (2 * p)) * ‖u‖ ^ 2))
            = 2 * Real.pi * ((N : ℝ) ^ ((2 * (p : ℝ)) - (2 * nu + 1)) * ((1 / (N : ℝ)) ^ (2 * p))) * ‖u‖ ^ 2 := by
                ring
          _ = 2 * Real.pi * (N : ℝ) ^ (-(2 * nu + 1)) * ‖u‖ ^ 2 := by rw [hpow_alg]
      linarith
    have hhigh_freq :
        (∫ ξ in Sᶜ, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) ≤
          2 * Real.pi * (N : ℝ) ^ (-(2 * nu + 1)) * ‖u‖ ^ 2 := by
      have hpt : ∀ ξ ∈ Sᶜ,
          spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 ≤
            (N : ℝ) ^ (-(2 * nu + 1)) * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 := by
        intro ξ hξ
        have habs_gt : (N : ℝ) < |ξ| := by
          rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hξ
          rcases hξ with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hw1 := spectralWeight_le_rpow_inv (rho := rho) hnu (lt_trans hNRpos habs_gt)
        have hw2 : |ξ| ^ (-(2 * nu + 1)) ≤ (N : ℝ) ^ (-(2 * nu + 1)) :=
          Real.rpow_le_rpow_of_nonpos hNRpos habs_gt.le (by linarith)
        exact mul_le_mul_of_nonneg_right (hw1.trans hw2) (sq_nonneg _)
      have h1 : (∫ ξ in Sᶜ, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) ≤
          ∫ ξ in Sᶜ, (N : ℝ) ^ (-(2 * nu + 1)) * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 :=
        setIntegral_mono_on hint_full.integrableOn (hplanch_u.1.const_mul _).integrableOn
          measurableSet_Icc.compl hpt
      have h2 : (∫ ξ in Sᶜ, (N : ℝ) ^ (-(2 * nu + 1)) * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) ≤
          (N : ℝ) ^ (-(2 * nu + 1)) * (2 * Real.pi * ∫ x in interval, (u x) ^ 2) := by
        calc
          ∫ ξ in Sᶜ, (N : ℝ) ^ (-(2 * nu + 1)) * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2
            ≤ ∫ ξ, (N : ℝ) ^ (-(2 * nu + 1)) * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 :=
                setIntegral_le_integral (hplanch_u.1.const_mul _)
                  (Filter.Eventually.of_forall fun ξ => by positivity)
          _ = (N : ℝ) ^ (-(2 * nu + 1)) * ∫ ξ, ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2 :=
                integral_const_mul _ _
          _ = (N : ℝ) ^ (-(2 * nu + 1)) * (2 * Real.pi * ∫ x in interval, (u x) ^ 2) := by
                rw [hplanch_u.2]
      have hu_norm_sq : (∫ x in interval, (u x) ^ 2) = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change (u x) ^ 2 = u x * u x; ring
      rw [hu_norm_sq] at h2
      linarith
    have htotal : (∫ ξ, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2) ≤
        4 * Real.pi * (N : ℝ) ^ (-(2 * nu + 1)) * ‖u‖ ^ 2 := by
      linarith
    calc
      (variance / Z) * ∫ ξ, spectralWeight nu rho ξ * ‖fourierHat (u : ℝ → ℝ) ξ‖ ^ 2
        ≤ (variance / Z) * (4 * Real.pi * (N : ℝ) ^ (-(2 * nu + 1)) * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left htotal (by positivity)
      _ = (4 * Real.pi * variance / Z) * (N : ℝ) ^ (-(2 * nu + 1)) * ‖u‖ ^ 2 := by ring
  -- Deduce global bound for all j : ℕ
  let C1 : ℝ := variance * ((p : ℝ) + 1) ^ (2 * nu + 1)
  let C2 : ℝ := (4 * Real.pi * variance / Z) * (2 * (p : ℝ)) ^ (2 * nu + 1)
  let C : ℝ := max C1 C2
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity : 0 < C1) (le_max_left C1 C2)
  refine ⟨C, hCpos, fun j => ?_⟩
  by_cases hj : j < p
  · have hval_le : sd.val j ≤ variance := by
      have h0 := sd.val_antitone (Nat.zero_le j)
      have he0 := sd.eig 0
      have hray : sd.val 0 = inner ℝ (sd.vec 0) (maternOp hnu hrho hvar (sd.vec 0)) := by
        rw [he0, inner_smul_right, real_inner_self_eq_norm_sq, sd.orthonormal.1 0]; ring
      have hle_op : inner ℝ (sd.vec 0) (maternOp hnu hrho hvar (sd.vec 0)) ≤ variance := by
        rw [real_inner_comm, inner_maternOp hnu hrho hvar (sd.vec 0) (sd.vec 0)]
        have hu1 : IntegrableOn (fun x => (sd.vec 0) x) interval := (Lp.memLp (sd.vec 0)).integrable one_le_two
        have hdom : IntegrableOn (fun x => |(sd.vec 0) x| * (variance * ‖sd.vec 0‖)) interval :=
          hu1.abs.mul_const _
        have hpt_le : ∀ x : ℝ, (sd.vec 0) x * (∫ y in interval, matern nu rho variance x y * (sd.vec 0) y) ≤
            |(sd.vec 0) x| * (variance * ‖sd.vec 0‖) := by
          intro x
          calc
            (sd.vec 0) x * (∫ y in interval, matern nu rho variance x y * (sd.vec 0) y)
              ≤ |(sd.vec 0) x * maternApply nu rho variance (sd.vec 0) x| := le_abs_self _
            _ = |(sd.vec 0) x| * |maternApply nu rho variance (sd.vec 0) x| := abs_mul _ _
            _ ≤ |(sd.vec 0) x| * (variance * ‖sd.vec 0‖) :=
                  mul_le_mul_of_nonneg_left (abs_maternApply_le hnu hrho hvar (sd.vec 0) x) (abs_nonneg _)
        have hint_lhs : IntegrableOn
            (fun x => (sd.vec 0) x * ∫ y in interval, matern nu rho variance x y * (sd.vec 0) y) interval := by
          refine hdom.mono' (hu1.aestronglyMeasurable.mul
            (continuous_maternApply hnu hrho hvar (sd.vec 0)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_maternApply_le hnu hrho hvar (sd.vec 0) x) (abs_nonneg _)
        calc
          ∫ x in interval, (sd.vec 0) x * ∫ y in interval, matern nu rho variance x y * (sd.vec 0) y
            ≤ ∫ x in interval, |(sd.vec 0) x| * (variance * ‖sd.vec 0‖) :=
                integral_mono_ae hint_lhs hdom (Filter.Eventually.of_forall hpt_le)
          _ = (∫ x in interval, |(sd.vec 0) x|) * (variance * ‖sd.vec 0‖) := integral_mul_const _ _
          _ ≤ ‖sd.vec 0‖ * (variance * ‖sd.vec 0‖) :=
                mul_le_mul_of_nonneg_right (l1_le_l2_interval (sd.vec 0)) (by positivity)
          _ = variance := by rw [sd.orthonormal.1 0]; ring
      linarith
    have hpow_le : ((j : ℝ) + 1) ^ (2 * nu + 1) ≤ ((p : ℝ) + 1) ^ (2 * nu + 1) := by
      have hjR : (j : ℝ) + 1 ≤ (p : ℝ) + 1 := by exact_mod_cast (by omega : j + 1 ≤ p + 1)
      exact Real.rpow_le_rpow (by positivity) hjR (by linarith)
    calc
      sd.val j * ((j : ℝ) + 1) ^ (2 * nu + 1)
        ≤ variance * ((p : ℝ) + 1) ^ (2 * nu + 1) :=
          mul_le_mul hval_le hpow_le (by positivity) hvar.le
      _ ≤ C := le_max_left C1 C2
  · have hge : p ≤ j := Nat.le_of_not_lt hj
    let N : ℕ := j / p
    have hNpos : 0 < N := Nat.div_pos hge (by omega)
    have hle : p * N ≤ j := Nat.mul_div_le j p
    have hstep_j := hstep N j hNpos hle
    have hj_le : (j : ℝ) + 1 ≤ 2 * (p : ℝ) * (N : ℝ) := by
      have h1 : j < p * (N + 1) := by
        have := Nat.lt_mul_div_succ j (by omega : 0 < p)
        simpa [N] using this
      have h2 : j + 1 ≤ p * (N + 1) := h1
      have h3 : p * (N + 1) ≤ 2 * p * N := by
        have : N + 1 ≤ 2 * N := by omega
        calc p * (N + 1) ≤ p * (2 * N) := Nat.mul_le_mul_left p this
          _ = 2 * p * N := by ring
      exact_mod_cast h2.trans h3
    have hpow_le : ((j : ℝ) + 1) ^ (2 * nu + 1) ≤ (2 * (p : ℝ)) ^ (2 * nu + 1) * (N : ℝ) ^ (2 * nu + 1) := by
      calc ((j : ℝ) + 1) ^ (2 * nu + 1)
        ≤ (2 * (p : ℝ) * (N : ℝ)) ^ (2 * nu + 1) :=
          Real.rpow_le_rpow (by positivity) hj_le (by linarith)
        _ = (2 * (p : ℝ)) ^ (2 * nu + 1) * (N : ℝ) ^ (2 * nu + 1) :=
          Real.mul_rpow (by positivity) (by positivity)
    have hNRpos : (0 : ℝ) < (N : ℝ) := by positivity
    calc
      sd.val j * ((j : ℝ) + 1) ^ (2 * nu + 1)
        ≤ ((4 * Real.pi * variance / Z) * (N : ℝ) ^ (-(2 * nu + 1))) *
            ((2 * (p : ℝ)) ^ (2 * nu + 1) * (N : ℝ) ^ (2 * nu + 1)) :=
          mul_le_mul hstep_j hpow_le (by positivity) (by positivity)
      _ = (4 * Real.pi * variance / Z) * (2 * (p : ℝ)) ^ (2 * nu + 1) *
            ((N : ℝ) ^ (-(2 * nu + 1)) * (N : ℝ) ^ (2 * nu + 1)) := by ring
      _ = C2 := by
          rw [← Real.rpow_add hNRpos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ C := le_max_right C1 C2

-- === Main ===
lemma main_proof :
    ∀ nu rho variance : ℝ, 0 < nu → 0 < rho → 0 < variance →
      ∃ (eigenvalue : ℕ → ℝ) (eigenfunction : ℕ → ℝ → ℝ) (c C : ℝ),
        0 < c ∧ 0 < C ∧ Antitone eigenvalue ∧
        (∀ j, c ≤ eigenvalue j * ((j : ℝ) + 1) ^ (2 * nu + 1) ∧
          eigenvalue j * ((j : ℝ) + 1) ^ (2 * nu + 1) ≤ C) ∧
        (∀ j, ContinuousOn (eigenfunction j) interval) ∧
        (∀ j k, (∫ x in interval, eigenfunction j x * eigenfunction k x) =
          if j = k then 1 else 0) ∧
        (∀ j, ∀ x ∈ interval,
          (∫ y in interval, matern nu rho variance x y * eigenfunction j y) =
            eigenvalue j * eigenfunction j x) ∧
        (∀ x ∈ interval, ∀ y ∈ interval,
          HasSum (fun j => eigenvalue j * eigenfunction j x * eigenfunction j y)
            (matern nu rho variance x y)) ∧
        (∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict interval) →
          (∀ j, (∫ x in interval, f x * eigenfunction j x) = 0) →
          ∀ᵐ x ∂(volume.restrict interval), f x = 0) := by
  intro nu rho variance hnu hrho hvar
  obtain ⟨sd⟩ := exists_spectralData
    (maternOp_isSymmetric hnu hrho hvar)
    (fun _ hu => inner_maternOp_self_pos hnu hrho hvar hu)
    (isCompactOperator_maternOp hnu hrho hvar)
  obtain ⟨c, hc_pos, hlow⟩ := eigenvalue_lower_bound hnu hrho hvar sd
  obtain ⟨C, hC_pos, hup⟩ := eigenvalue_upper_bound hnu hrho hvar sd
  refine ⟨sd.val, contEigenfun hnu hrho hvar sd, c, C, hc_pos, hC_pos, sd.val_antitone,
    fun j => ⟨hlow j, hup j⟩,
    fun j => (contEigenfun_continuous hnu hrho hvar sd j).continuousOn,
    fun j k => contEigenfun_orthonormal hnu hrho hvar sd j k,
    fun j x _ => contEigenfun_eq hnu hrho hvar sd j x,
    mercer_hasSum hnu hrho hvar sd, ?_⟩
  intro f hf hforth
  let fLp : L2I := hf.toLp f
  have hf_orth : ∀ j : ℕ, inner ℝ fLp (sd.vec j) = 0 := by
    intro j
    rw [L2.inner_def]
    have h1 : (∫ x in interval, inner ℝ (fLp x) ((sd.vec j) x)) =
        ∫ x in interval, f x * contEigenfun hnu hrho hvar sd j x := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, contEigenfun_ae_eq hnu hrho hvar sd j] with x hx1 hx2
      change (sd.vec j) x * fLp x = _
      rw [hx1, ← hx2, mul_comm]
    rw [h1]
    exact hforth j
  have hf0 : fLp = 0 := spectralData_complete
    (fun _ hu => inner_maternOp_self_pos hnu hrho hvar hu)
    (isCompactOperator_maternOp hnu hrho hvar) sd fLp hf_orth
  have h1 : (fLp : ℝ → ℝ) =ᵐ[μI] f := hf.coeFn_toLp
  have h2 : (fLp : ℝ → ℝ) =ᵐ[μI] 0 := by rw [hf0]; exact Lp.coeFn_zero ℝ 2 μI
  exact h1.symm.trans h2

end

end MO404113

theorem OMA.solution : type_of% @OMA.S_mo_404113.main :=
  MO404113.main_proof
