import OMAStatements.S_mo_166272
import Mathlib


namespace MO166272

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open scoped ENNReal NNReal

/-- The n-fold i.i.d. sum pushforward of a measure `ν` on `ℝ`. -/
noncomputable def sumMeasure (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  Measure.map (fun x : Fin n → ℝ => ∑ i : Fin n, x i) (Measure.pi (fun _ : Fin n => ν))

/-- Symmetrization `X - X'` of a measure `ν` on `ℝ`. -/
noncomputable def symmMeasure (ν : Measure ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ => p.1 - p.2) (ν.prod ν)

lemma measurable_finSum (n : ℕ) : Measurable (fun x : Fin n → ℝ => ∑ i : Fin n, x i) := by
  fun_prop

lemma measurable_prodAdd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
  measurable_fst.add measurable_snd

lemma measurable_prodSub : Measurable (fun p : ℝ × ℝ => p.1 - p.2) :=
  measurable_fst.sub measurable_snd

lemma isProbabilityMeasure_sumMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (sumMeasure ν n) := by
  unfold sumMeasure
  exact Measure.isProbabilityMeasure_map (measurable_finSum n).aemeasurable

lemma isProbabilityMeasure_symmMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (symmMeasure ν) := by
  unfold symmMeasure
  exact Measure.isProbabilityMeasure_map measurable_prodSub.aemeasurable

lemma sumMeasure_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    sumMeasure ν 0 = Measure.dirac 0 := by
  unfold sumMeasure
  have hconst : (fun x : Fin 0 → ℝ => ∑ i : Fin 0, x i) = fun _ => (0 : ℝ) := by
    ext x; simp
  rw [hconst, Measure.map_const]
  simp

lemma sumMeasure_succ (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    sumMeasure ν (n + 1) =
      Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (ν.prod (sumMeasure ν n)) := by
  unfold sumMeasure
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      (Measure.pi (fun _ : Fin (n + 1) => ν))
      (ν.prod (Measure.pi (fun _ : Fin n => ν))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
  have hprod :
      ν.prod (Measure.map (fun x : Fin n → ℝ => ∑ i : Fin n, x i) (Measure.pi (fun _ : Fin n => ν))) =
      Measure.map (Prod.map id (fun x : Fin n → ℝ => ∑ i : Fin n, x i))
        (ν.prod (Measure.pi (fun _ : Fin n => ν))) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_finSum n), Measure.map_id]
  rw [hprod, Measure.map_map measurable_prodAdd (measurable_id.prodMap (measurable_finSum n))]
  rw [← hmp.map_eq, Measure.map_map
    (measurable_prodAdd.comp (measurable_id.prodMap (measurable_finSum n)))
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurable]
  congr 1
  ext x
  simp [Fin.sum_univ_succ, Fin.tail]

lemma charFun_map_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    charFun (Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)) t =
      charFun μ t * charFun ν t := by
  rw [charFun_apply_real, charFun_apply_real, charFun_apply_real]
  rw [integral_map measurable_prodAdd.aemeasurable
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)).aestronglyMeasurable]
  have hfn : (fun p : ℝ × ℝ => Complex.exp (↑t * ↑(p.1 + p.2) * Complex.I)) =
      fun p : ℝ × ℝ => Complex.exp (↑t * ↑p.1 * Complex.I) * Complex.exp (↑t * ↑p.2 * Complex.I) := by
    ext p
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfn]
  have hint : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (↑t * ↑p.1 * Complex.I) * Complex.exp (↑t * ↑p.2 * Complex.I)) (μ.prod ν) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
    · exact ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (↑t * ↑p.1 * Complex.I) * Complex.exp (↑t * ↑p.2 * Complex.I)).aestronglyMeasurable)
    · rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [integral_prod _ hint]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]

lemma charFun_map_neg (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    charFun (Measure.map Neg.neg μ) t = charFun μ (-t) := by
  rw [charFun_apply_real, charFun_apply_real]
  rw [integral_map measurable_neg.aemeasurable
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)).aestronglyMeasurable]
  congr 1
  ext x
  congr 1
  push_cast
  ring

lemma charFun_sumMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (t : ℝ) :
    charFun (sumMeasure ν n) t = (charFun ν t) ^ n := by
  induction n with
  | zero =>
    rw [sumMeasure_zero, charFun_apply_real, integral_dirac]
    simp
  | succ n ih =>
    have := isProbabilityMeasure_sumMeasure ν n
    rw [sumMeasure_succ, charFun_map_add, ih, pow_succ']

lemma symmMeasure_eq_map_add_neg (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    symmMeasure ν =
      Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (ν.prod (Measure.map Neg.neg ν)) := by
  unfold symmMeasure
  have hprod : ν.prod (Measure.map Neg.neg ν) = Measure.map (Prod.map id Neg.neg) (ν.prod ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id]
  rw [hprod, Measure.map_map measurable_prodAdd (measurable_id.prodMap measurable_neg)]
  rfl

lemma charFun_symmMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    charFun (symmMeasure ν) t = charFun ν t * charFun ν (-t) := by
  have : IsProbabilityMeasure (Measure.map Neg.neg ν) :=
    Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  rw [symmMeasure_eq_map_add_neg, charFun_map_add, charFun_map_neg]

lemma symmMeasure_neg_map (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.map Neg.neg (symmMeasure ν) = symmMeasure ν := by
  have := isProbabilityMeasure_symmMeasure ν
  have : IsProbabilityMeasure (Measure.map Neg.neg (symmMeasure ν)) :=
    Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_neg, charFun_symmMeasure, charFun_symmMeasure, neg_neg, mul_comm]

lemma sumMeasure_symmMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    sumMeasure (symmMeasure ν) n = symmMeasure (sumMeasure ν n) := by
  have := isProbabilityMeasure_symmMeasure ν
  have := isProbabilityMeasure_sumMeasure ν n
  have := isProbabilityMeasure_sumMeasure (symmMeasure ν) n
  have := isProbabilityMeasure_symmMeasure (sumMeasure ν n)
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_sumMeasure, charFun_symmMeasure, charFun_symmMeasure, charFun_sumMeasure,
    charFun_sumMeasure, mul_pow]

lemma lintegral_exp_map_add (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x))
        ∂(Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂μ) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂ν) := by
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (lam * x))) := by fun_prop
  rw [lintegral_map hmeas measurable_prodAdd]
  have hfn : (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (lam * (p.1 + p.2)))) =
      fun p : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (lam * p.1)) * ENNReal.ofReal (Real.exp (lam * p.2)) := by
    ext p
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hfn, lintegral_prod _ (by fun_prop)]
  simp_rw [lintegral_const_mul _ hmeas]
  rw [lintegral_mul_const _ hmeas]

lemma lintegral_exp_sumMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂(sumMeasure ν n) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂ν) ^ n := by
  induction n with
  | zero =>
    rw [sumMeasure_zero, lintegral_dirac]
    simp
  | succ n ih =>
    have := isProbabilityMeasure_sumMeasure ν n
    rw [sumMeasure_succ, lintegral_exp_map_add, ih, pow_succ']

lemma lintegral_exp_symmMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : Measure.map Neg.neg μ = μ) (lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂(symmMeasure μ) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂μ) ^ 2 := by
  rw [symmMeasure_eq_map_add_neg, hsym, lintegral_exp_map_add, sq]

lemma integral_id_eq_zero_of_symm (σ : Measure ℝ) (hsym : Measure.map Neg.neg σ = σ) :
    ∫ x, x ∂σ = 0 := by
  have h1 : ∫ x, x ∂σ = ∫ x, (-x) ∂σ := by
    conv_lhs => rw [← hsym]
    rw [integral_map measurable_neg.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => x).aestronglyMeasurable]
  rw [integral_neg] at h1
  linarith

lemma integral_sq_map_add_of_symm (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (_hμ : Measure.map Neg.neg μ = μ) (hν : Measure.map Neg.neg ν = ν)
    (hμ2 : Integrable (fun x : ℝ => x ^ 2) μ) (hν2 : Integrable (fun x : ℝ => x ^ 2) ν) :
    Integrable (fun x : ℝ => x ^ 2) (Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)) ∧
    ∫ x, x ^ 2 ∂(Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)) =
      (∫ x, x ^ 2 ∂μ) + (∫ x, x ^ 2 ∂ν) := by
  have hμ1 : Integrable (fun x : ℝ => x) μ := by
    refine Integrable.mono' (hμ2.add (integrable_const (1 : ℝ)))
      (by fun_prop : Continuous fun x : ℝ => x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hν1 : Integrable (fun x : ℝ => x) ν := by
    refine Integrable.mono' (hν2.add (integrable_const (1 : ℝ)))
      (by fun_prop : Continuous fun x : ℝ => x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hcomp_int : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (μ.prod ν) := by
    have hp1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (μ.prod ν) := hμ2.comp_fst ν
    have hp2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) (μ.prod ν) := hν2.comp_snd μ
    refine Integrable.mono' ((hp1.add hp2).const_mul 2)
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + p.2) ^ 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (p.1 - p.2)]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
      measurable_prodAdd.aemeasurable]
    exact hcomp_int
  · rw [integral_map measurable_prodAdd.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable]
    have hmul : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (μ.prod ν) := hμ1.mul_prod hν1
    have hp1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (μ.prod ν) := hμ2.comp_fst ν
    have hp2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) (μ.prod ν) := hν2.comp_snd μ
    have hexp : (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) =
        fun p : ℝ × ℝ => (p.1 ^ 2 + 2 * (p.1 * p.2)) + p.2 ^ 2 := by
      ext p; ring
    have hp12 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 + 2 * (p.1 * p.2)) (μ.prod ν) :=
      hp1.add (hmul.const_mul 2)
    rw [hexp, integral_add hp12 hp2,
      integral_add hp1 (hmul.const_mul 2), integral_const_mul]
    rw [integral_prod _ hp1, integral_prod _ hp2, integral_prod _ hmul]
    have hν0 := integral_id_eq_zero_of_symm ν hν
    have hcross : ∀ x : ℝ, ∫ y : ℝ, x * y ∂ν = 0 := fun x => by
      rw [integral_const_mul, hν0, mul_zero]
    simp [hcross]

lemma sumMeasure_neg_map (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hsym : Measure.map Neg.neg σ = σ) (n : ℕ) :
    Measure.map Neg.neg (sumMeasure σ n) = sumMeasure σ n := by
  have := isProbabilityMeasure_sumMeasure σ n
  have : IsProbabilityMeasure (Measure.map Neg.neg (sumMeasure σ n)) :=
    Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_neg, charFun_sumMeasure, charFun_sumMeasure]
  have hcf : charFun σ (-t) = charFun σ t := by
    rw [← charFun_map_neg, hsym]
  rw [hcf]

lemma integral_sq_sumMeasure_of_symm (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hsym : Measure.map Neg.neg σ = σ) (h2 : Integrable (fun x : ℝ => x ^ 2) σ) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ 2) (sumMeasure σ n) ∧
    ∫ x, x ^ 2 ∂(sumMeasure σ n) = (n : ℝ) * ∫ x, x ^ 2 ∂σ := by
  induction n with
  | zero =>
    rw [sumMeasure_zero]
    refine ⟨integrable_dirac (by norm_num), ?_⟩
    rw [integral_dirac]
    simp
  | succ n ih =>
    have := isProbabilityMeasure_sumMeasure σ n
    rw [sumMeasure_succ]
    have hstep := integral_sq_map_add_of_symm σ (sumMeasure σ n) hsym
      (sumMeasure_neg_map σ hsym n) h2 ih.1
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2, ih.2]
    push_cast
    ring

/-! ### Normalization and Gaussian (`p = 2`) properties of `OMA.S_mo_166272.law` -/

/-- Normalization constant `Z(p) = ∫ exp(-|x|^p) dx`. -/
noncomputable def Z (p : ℝ) : ℝ := ∫ x : ℝ, Real.exp (-(|x| ^ p))

lemma continuous_exp_neg_abs_rpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun x : ℝ => Real.exp (-(|x| ^ p))) :=
  Real.continuous_exp.comp ((continuous_abs.rpow_const fun _ => Or.inr hp.le).neg)

lemma exp_neg_rpow_le_inv_sq {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ |x| → Real.exp (-(|x| ^ p)) ≤ C / (x ^ 2) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / p)
  have hm_pos : (2 : ℝ) < (m : ℝ) * p := (div_lt_iff₀ hp).mp hm
  refine ⟨(m.factorial : ℝ), Nat.cast_nonneg _, fun x hx => ?_⟩
  have hxp_pos : 0 < |x| ^ p := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx) p
  have h1 : (|x| ^ p) ^ m / (m.factorial : ℝ) ≤ Real.exp (|x| ^ p) :=
    Real.pow_div_factorial_le_exp (|x| ^ p) hxp_pos.le m
  have h2 : Real.exp (-(|x| ^ p)) = (Real.exp (|x| ^ p))⁻¹ := Real.exp_neg _
  rw [h2]
  have hmp_ge : (|x| : ℝ) ^ (2 : ℝ) ≤ (|x| ^ p) ^ m := by
    rw [← Real.rpow_natCast (|x| ^ p) m, ← Real.rpow_mul (abs_nonneg x)]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith
  have hx2 : x ^ 2 = |x| ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hx2]
  have hx2_pos : 0 < |x| ^ (2 : ℝ) := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx) 2
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [le_div_iff₀ hx2_pos]
  calc (Real.exp (|x| ^ p))⁻¹ * |x| ^ (2 : ℝ)
      ≤ (Real.exp (|x| ^ p))⁻¹ * (|x| ^ p) ^ m :=
        mul_le_mul_of_nonneg_left hmp_ge (inv_nonneg.mpr (Real.exp_pos _).le)
    _ ≤ (m.factorial : ℝ) := by
        rw [inv_mul_le_iff₀ (Real.exp_pos _)]
        have := (div_le_iff₀ hfac_pos).mp h1
        linarith

lemma integrable_exp_neg_rpow {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ => Real.exp (-(|x| ^ p))) volume := by
  obtain ⟨C, hC0, hC⟩ := exp_neg_rpow_le_inv_sq hp
  have hdom : Integrable (fun x : ℝ => (C + 1) / (1 + x ^ 2)) volume := by
    have h0 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    simpa [div_eq_mul_inv] using h0.const_mul (C + 1)
  refine Integrable.mono' (hdom.const_mul 2)
    (continuous_exp_neg_abs_rpow hp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : 1 ≤ |x|
  · have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
    have h1 : Real.exp (-(|x| ^ p)) ≤ C / x ^ 2 := hC x hx
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hx2pos : 0 < x ^ 2 := by positivity
    calc Real.exp (-(|x| ^ p)) ≤ C / x ^ 2 := h1
      _ ≤ 2 * ((C + 1) / (1 + x ^ 2)) := by
          rw [div_le_iff₀ hx2pos]
          have : C * (1 + x ^ 2) ≤ 2 * (C + 1) * x ^ 2 := by nlinarith
          have hgoal : C ≤ 2 * ((C + 1) / (1 + x ^ 2)) * x ^ 2 := by
            rw [show 2 * ((C + 1) / (1 + x ^ 2)) * x ^ 2 = (2 * (C + 1) * x ^ 2) / (1 + x ^ 2) by ring]
            rw [le_div_iff₀ hpos]
            exact this
          exact hgoal
  · push Not at hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have h1 : Real.exp (-(|x| ^ p)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg (abs_nonneg x) p])
    have hpos : 0 < 1 + x ^ 2 := by positivity
    calc Real.exp (-(|x| ^ p)) ≤ 1 := h1
      _ ≤ 2 * ((C + 1) / (1 + x ^ 2)) := by
          rw [show 2 * ((C + 1) / (1 + x ^ 2)) = (2 * (C + 1)) / (1 + x ^ 2) by ring,
            le_div_iff₀ hpos]
          linarith

lemma Z_pos {p : ℝ} (hp : 0 < p) : 0 < Z p := by
  unfold Z
  have h1 : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-1) ≤ ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(|x| ^ p)) := by
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_exp_neg_rpow hp).integrableOn measurableSet_Icc
    intro x hx
    apply Real.exp_le_exp.mpr
    have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
    have hrp : |x| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg x) habs hp.le
    linarith
  have h2 : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(|x| ^ p)) ≤ ∫ x : ℝ, Real.exp (-(|x| ^ p)) :=
    setIntegral_le_integral (integrable_exp_neg_rpow hp)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have h3 : (0 : ℝ) < ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-1) := by
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Icc, Real.exp_pos]
  linarith

lemma lintegral_kernel_eq {p : ℝ} (hp : 0 < p) :
    ∫⁻ x : ℝ, OMA.S_mo_166272.kernel p x = ENNReal.ofReal (Z p) := by
  unfold OMA.S_mo_166272.kernel Z
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_rpow hp)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm

lemma measurable_kernel {p : ℝ} (hp : 0 < p) : Measurable (OMA.S_mo_166272.kernel p) := by
  unfold OMA.S_mo_166272.kernel
  exact ENNReal.continuous_ofReal.measurable.comp (continuous_exp_neg_abs_rpow hp).measurable

lemma isProbabilityMeasure_law {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (OMA.S_mo_166272.law p) := by
  constructor
  unfold OMA.S_mo_166272.law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ : ∫⁻ x, OMA.S_mo_166272.kernel p x = ENNReal.ofReal (Z p) := lintegral_kernel_eq hp
  have hZpos : 0 < Z p := Z_pos hp
  have hne0 : ∫⁻ x, OMA.S_mo_166272.kernel p x ≠ 0 := by
    rw [hZ]; exact (ENNReal.ofReal_pos.mpr hZpos).ne'
  have hneTop : ∫⁻ x, OMA.S_mo_166272.kernel p x ≠ ⊤ := by
    rw [hZ]; exact ENNReal.ofReal_ne_top
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_kernel hp), ← div_eq_mul_inv]
  exact ENNReal.div_self hne0 hneTop

lemma law_eq_withDensity_ofReal {p : ℝ} (hp : 0 < p) :
    OMA.S_mo_166272.law p =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-(|x| ^ p)) / Z p)) := by
  unfold OMA.S_mo_166272.law
  rw [lintegral_kernel_eq hp]
  congr 1
  ext x
  unfold OMA.S_mo_166272.kernel
  rw [ENNReal.ofReal_div_of_pos (Z_pos hp)]
  rfl

lemma law_neg_map {p : ℝ} (hp : 0 < p) :
    Measure.map Neg.neg (OMA.S_mo_166272.law p) = OMA.S_mo_166272.law p := by
  rw [law_eq_withDensity_ofReal hp]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume := Measure.measurePreserving_neg volume
  have hpre : ∫⁻ x in Neg.neg ⁻¹' s, ENNReal.ofReal (Real.exp (-(|x| ^ p)) / Z p) =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (-(|-x| ^ p)) / Z p) := by
    have h1 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x => ENNReal.ofReal (Real.exp (-(|-x| ^ p)) / Z p)) s
    simpa only [Function.comp_def, neg_neg] using h1
  rw [hpre]
  simp_rw [abs_neg]

lemma Z_two : Z 2 = Real.sqrt Real.pi := by
  unfold Z
  have h : (fun x : ℝ => Real.exp (-(|x| ^ (2 : ℝ)))) = fun x : ℝ => Real.exp (-1 * x ^ 2) := by
    ext x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    ring_nf
  rw [h, integral_gaussian 1, div_one]

lemma law_two_eq_gaussianReal :
    OMA.S_mo_166272.law 2 = ProbabilityTheory.gaussianReal 0 (1 / 2 : ℝ≥0) := by
  rw [law_eq_withDensity_ofReal (by norm_num : (0 : ℝ) < 2), Z_two]
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv]
  congr 1
  ext x
  unfold ProbabilityTheory.gaussianPDF ProbabilityTheory.gaussianPDFReal
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
  congr 1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  norm_num [div_eq_mul_inv, mul_comm]

theorem infinitelyDivisible_law_two :
    OMA.S_mo_166272.infinitelyDivisible (OMA.S_mo_166272.law 2) := by
  refine ⟨isProbabilityMeasure_law (by norm_num), fun n hn => ?_⟩
  let v : ℝ≥0 := ⟨1 / (2 * (n : ℝ)), by positivity⟩
  refine ⟨ProbabilityTheory.gaussianReal 0 v, inferInstance, ?_⟩
  change sumMeasure (ProbabilityTheory.gaussianReal 0 v) n = OMA.S_mo_166272.law 2
  rw [law_two_eq_gaussianReal]
  have := isProbabilityMeasure_sumMeasure (ProbabilityTheory.gaussianReal 0 v) n
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_sumMeasure, ProbabilityTheory.charFun_gaussianReal,
    ProbabilityTheory.charFun_gaussianReal]
  rw [← Complex.exp_nat_mul]
  congr 1
  have hv_coe : (v : ℝ) = 1 / (2 * (n : ℝ)) := rfl
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [hv_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Complex.ofReal_zero,
    mul_zero, zero_mul, zero_sub]
  push_cast
  field_simp [hn0]

/-! ### Moment generating function bounds and necessity (`1 < p → ID → p = 2`) -/

/-- Moment generating function of `law p`. -/
noncomputable def mgf (p lam : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (lam * x) ∂(OMA.S_mo_166272.law p)

lemma continuous_exp_mul_sub_rpow {p : ℝ} (hp : 0 < p) (lam : ℝ) :
    Continuous (fun x : ℝ => Real.exp (lam * x - |x| ^ p)) :=
  Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
    (continuous_abs.rpow_const fun _ => Or.inr hp.le))

lemma integrable_exp_mul_exp_neg_rpow_clean {p : ℝ} (hp : 1 < p) (lam : ℝ) :
    Integrable (fun x : ℝ => Real.exp (lam * x - |x| ^ p)) volume := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let R : ℝ := max 1 ((|lam| + 1) ^ ((p - 1)⁻¹))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hdom : Integrable (fun x : ℝ => Real.exp ((|lam| + 1) * R) * Real.exp (-|x|)) volume := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-|x|)) volume := by
      simpa using integrable_exp_neg_rpow (show (0 : ℝ) < 1 by norm_num)
    exact h1.const_mul _
  refine Integrable.mono' hdom
    (continuous_exp_mul_sub_rpow hp0 lam).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : lam * x ≤ |lam| * |x| := le_trans (le_abs_self _) (abs_mul lam x).le
  by_cases hx : |x| ≤ R
  · have h2 : |lam| * |x| ≤ |lam| * R := mul_le_mul_of_nonneg_left hx (abs_nonneg lam)
    linarith [Real.rpow_nonneg (abs_nonneg x) p]
  · push Not at hx
    have hpow : |lam| + 1 ≤ |x| ^ (p - 1) := by
      have hge : (|lam| + 1) ^ ((p - 1)⁻¹) ≤ |x| := le_trans (le_max_right _ _) hx.le
      calc |lam| + 1 = ((|lam| + 1) ^ ((p - 1)⁻¹)) ^ (p - 1) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1.ne', Real.rpow_one]
        _ ≤ |x| ^ (p - 1) := Real.rpow_le_rpow (by positivity) hge hp1.le
    have hxp : (|lam| + 1) * |x| ≤ |x| ^ p := by
      have hx0 : 0 < |x| := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hR1) hx.le
      calc (|lam| + 1) * |x| ≤ |x| ^ (p - 1) * |x| := mul_le_mul_of_nonneg_right hpow hx0.le
        _ = |x| ^ (p - 1) * |x| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = |x| ^ p := by rw [← Real.rpow_add hx0]; ring_nf
    have hR0 : 0 ≤ (|lam| + 1) * R := by positivity
    linarith

lemma measurable_density_ofReal {p : ℝ} (hp : 0 < p) :
    Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(|x| ^ p)) / Z p)) :=
  ENNReal.continuous_ofReal.measurable.comp
    ((continuous_exp_neg_abs_rpow hp).div_const (Z p)).measurable

lemma integrable_exp_mul_law {p : ℝ} (hp : 1 < p) (lam : ℝ) :
    Integrable (fun x : ℝ => Real.exp (lam * x)) (OMA.S_mo_166272.law p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  rw [law_eq_withDensity_ofReal hp0,
    integrable_withDensity_iff (measurable_density_ofReal hp0)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfn : (fun x : ℝ => Real.exp (lam * x) * (ENNReal.ofReal (Real.exp (-(|x| ^ p)) / Z p)).toReal) =
      fun x : ℝ => (Z p)⁻¹ * Real.exp (lam * x - |x| ^ p) := by
    ext x
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (Z_pos hp0).le),
      sub_eq_add_neg, Real.exp_add]
    ring
  rw [hfn]
  exact (integrable_exp_mul_exp_neg_rpow_clean hp lam).const_mul _

lemma mgf_eq_integral {p : ℝ} (hp : 1 < p) (lam : ℝ) :
    mgf p lam = (Z p)⁻¹ * ∫ x : ℝ, Real.exp (lam * x - |x| ^ p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  unfold mgf
  rw [law_eq_withDensity_ofReal hp0,
    integral_withDensity_eq_integral_toReal_smul (measurable_density_ofReal hp0)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfn : (fun x : ℝ => (ENNReal.ofReal (Real.exp (-(|x| ^ p)) / Z p)).toReal • Real.exp (lam * x)) =
      fun x : ℝ => (Z p)⁻¹ * Real.exp (lam * x - |x| ^ p) := by
    ext x
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (Z_pos hp0).le), smul_eq_mul,
      sub_eq_add_neg, Real.exp_add]
    ring
  rw [hfn, integral_const_mul]

lemma mgf_pos {p : ℝ} (hp : 1 < p) (lam : ℝ) : 0 < mgf p lam := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  rw [mgf_eq_integral hp lam]
  refine mul_pos (inv_pos.mpr (Z_pos hp0)) ?_
  have h1 : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-|lam| - 1) ≤
      ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (lam * x - |x| ^ p) := by
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_exp_mul_exp_neg_rpow_clean hp lam).integrableOn measurableSet_Icc
    intro x hx
    apply Real.exp_le_exp.mpr
    have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
    have hmul : -|lam| ≤ lam * x := by
      have : |lam * x| ≤ |lam| := by rw [abs_mul]; nlinarith [abs_nonneg lam]
      linarith [neg_abs_le (lam * x)]
    have hrp : |x| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg x) habs hp0.le
    linarith
  have h2 : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (lam * x - |x| ^ p) ≤
      ∫ x : ℝ, Real.exp (lam * x - |x| ^ p) :=
    setIntegral_le_integral (integrable_exp_mul_exp_neg_rpow_clean hp lam)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have h3 : (0 : ℝ) < ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-|lam| - 1) := by
    rw [setIntegral_const]; simp [Measure.real, Real.volume_Icc, Real.exp_pos]
  linarith

lemma lintegral_exp_law_eq_ofReal_mgf {p : ℝ} (hp : 1 < p) (lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂(OMA.S_mo_166272.law p) =
      ENNReal.ofReal (mgf p lam) := by
  unfold mgf
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_law hp lam)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm

/-- Upper bound `log (mgf p λ) ≤ C1 * λ^(p/(p-1)) + C0` for all `λ ≥ 0`. -/
lemma log_mgf_le_rpow {p : ℝ} (hp : 1 < p) :
    ∃ C1 C0 : ℝ, ∀ lam : ℝ, 0 ≤ lam →
      Real.log (mgf p lam) ≤ C1 * lam ^ (p / (p - 1)) + C0 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring
  let C1 : ℝ := (2 / p) ^ (q / p) / q
  have hhalf_int : Integrable (fun x : ℝ => Real.exp (-(1 / 2) * |x| ^ p)) volume := by
    have hsub : (fun x : ℝ => Real.exp (-(1 / 2) * |x| ^ p)) =
        fun x : ℝ => Real.exp (-(|(2 : ℝ) ^ (-p⁻¹) * x| ^ p)) := by
      ext x
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
        Real.mul_rpow (Real.rpow_pos_of_pos (by norm_num) _).le (abs_nonneg x),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hinv : -p⁻¹ * p = -1 := by field_simp [hp0.ne']
      rw [hinv, Real.rpow_neg_one]
      ring_nf
    rw [hsub]
    exact (integrable_exp_neg_rpow hp0).comp_mul_left' (Real.rpow_pos_of_pos (by norm_num) _).ne'
  let K : ℝ := (Z p)⁻¹ * ∫ x : ℝ, Real.exp (-(1 / 2) * |x| ^ p)
  have hKpos : 0 < K := by
    refine mul_pos (inv_pos.mpr (Z_pos hp0)) ?_
    have h1 : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(1 / 2)) ≤
        ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(1 / 2) * |x| ^ p) := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) hhalf_int.integrableOn measurableSet_Icc
      intro x hx
      apply Real.exp_le_exp.mpr
      have hrp : |x| ^ p ≤ 1 :=
        Real.rpow_le_one (abs_nonneg x) (by rw [abs_of_nonneg hx.1]; exact hx.2) hp0.le
      linarith
    have h2 : ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(1 / 2) * |x| ^ p) ≤
        ∫ x : ℝ, Real.exp (-(1 / 2) * |x| ^ p) :=
      setIntegral_le_integral hhalf_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have h3 : (0 : ℝ) < ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-(1 / 2)) := by
      rw [setIntegral_const]; simp [Measure.real, Real.volume_Icc, Real.exp_pos]
    linarith
  refine ⟨C1, Real.log K, fun lam hlam => ?_⟩
  have hyoung : ∀ x : ℝ, lam * x - |x| ^ p ≤ C1 * lam ^ q - (1 / 2) * |x| ^ p := by
    intro x
    have hmul : lam * x ≤ lam * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) hlam
    let a : ℝ := (p / 2) ^ (p⁻¹) * |x|
    let b : ℝ := (2 / p) ^ (p⁻¹) * lam
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hab : a * b = lam * |x| := by
      dsimp [a, b]
      have h1 : (p / 2) ^ (p⁻¹) * (2 / p) ^ (p⁻¹) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have : (p / 2) * (2 / p) = 1 := by field_simp [hp0.ne']
        rw [this, Real.one_rpow]
      calc (p / 2) ^ p⁻¹ * |x| * ((2 / p) ^ p⁻¹ * lam)
          = ((p / 2) ^ p⁻¹ * (2 / p) ^ p⁻¹) * (lam * |x|) := by ring
        _ = lam * |x| := by rw [h1, one_mul]
    have hy := Real.geom_mean_le_arith_mean2_weighted (by positivity : (0 : ℝ) ≤ 1 / p)
      (by positivity : (0 : ℝ) ≤ 1 / q) (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb q) hpq
    rw [← Real.rpow_mul ha, mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hb, mul_one_div_cancel hq0.ne', Real.rpow_one, hab] at hy
    have hap : a ^ p / p = (1 / 2) * |x| ^ p := by
      dsimp [a]
      rw [Real.mul_rpow (by positivity) (abs_nonneg x),
        ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
      field_simp [hp0.ne']
    have hbq : b ^ q / q = C1 * lam ^ q := by
      dsimp [b, C1]
      rw [Real.mul_rpow (by positivity) hlam, ← Real.rpow_mul (by positivity),
        show p⁻¹ * q = q / p by ring]
      ring
    have hle : lam * |x| ≤ (1 / 2) * |x| ^ p + C1 * lam ^ q := by
      calc lam * |x| ≤ 1 / p * a ^ p + 1 / q * b ^ q := hy
        _ = a ^ p / p + b ^ q / q := by ring
        _ = (1 / 2) * |x| ^ p + C1 * lam ^ q := by rw [hap, hbq]
    linarith
  have hmgf_le : mgf p lam ≤ Real.exp (C1 * lam ^ q) * K := by
    rw [mgf_eq_integral hp lam]
    dsimp [K]
    rw [show Real.exp (C1 * lam ^ q) * ((Z p)⁻¹ * ∫ x, Real.exp (-(1 / 2) * |x| ^ p)) =
        (Z p)⁻¹ * ∫ x, Real.exp (C1 * lam ^ q) * Real.exp (-(1 / 2) * |x| ^ p) by
      rw [integral_const_mul]; ring]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Z_pos hp0).le)
    apply integral_mono (integrable_exp_mul_exp_neg_rpow_clean hp lam) (hhalf_int.const_mul _)
    intro x
    dsimp only
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hyoung x]
  calc Real.log (mgf p lam)
      ≤ Real.log (Real.exp (C1 * lam ^ q) * K) := Real.log_le_log (mgf_pos hp lam) hmgf_le
    _ = C1 * lam ^ q + Real.log K := by
        rw [Real.log_mul (Real.exp_pos _).ne' hKpos.ne', Real.log_exp]

/-- Lower bound `c1 * λ^(p/(p-1)) - c0 ≤ log (mgf p λ)` for all `λ ≥ p`. -/
lemma log_mgf_ge_rpow {p : ℝ} (hp : 1 < p) :
    ∃ c1 c0 : ℝ, 0 < c1 ∧ ∀ lam : ℝ, p ≤ lam →
      c1 * lam ^ (p / (p - 1)) - c0 ≤ Real.log (mgf p lam) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  let c1 : ℝ := ((p - 1) / (2 * p)) * p ^ (-(p - 1)⁻¹)
  have hc1 : 0 < c1 := by positivity
  refine ⟨c1, Real.log (2 * Z p), hc1, fun lam hlam => ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hp0 hlam
  let xs : ℝ := (lam / p) ^ ((p - 1)⁻¹)
  have hxs_ge1 : 1 ≤ xs := Real.one_le_rpow ((one_le_div hp0).mpr hlam) (by positivity)
  have hxs_pos : 0 < xs := lt_of_lt_of_le zero_lt_one hxs_ge1
  have hxs_pow : xs ^ (p - 1) = lam / p := by
    dsimp [xs]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1.ne', Real.rpow_one]
  have hval : c1 * lam ^ q = ((p - 1) / (2 * p)) * lam * xs := by
    dsimp [c1, xs, q]
    rw [Real.div_rpow hlam_pos.le hp0.le]
    have hq_split : lam ^ (p / (p - 1)) = lam * lam ^ (p - 1)⁻¹ := by
      have : p / (p - 1) = 1 + (p - 1)⁻¹ := by field_simp [hp1.ne']; ring
      rw [this, Real.rpow_add hlam_pos, Real.rpow_one]
    rw [hq_split, Real.rpow_neg hp0.le]
    ring
  have hlow : ∀ x ∈ Set.Icc (xs / 2) xs, c1 * lam ^ q ≤ lam * x - |x| ^ p := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
    rw [abs_of_pos hx0]
    have hxp : x ^ p ≤ (lam / p) * x := by
      have h1 : x ^ (p - 1) ≤ xs ^ (p - 1) := Real.rpow_le_rpow hx0.le hx.2 hp1.le
      rw [hxs_pow] at h1
      calc x ^ p = x ^ (p - 1) * x ^ (1 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
        _ = x ^ (p - 1) * x := by rw [Real.rpow_one]
        _ ≤ (lam / p) * x := mul_le_mul_of_nonneg_right h1 hx0.le
    rw [hval]
    have hcoeff : 0 ≤ (p - 1) / p * lam := by positivity
    have hxge : xs / 2 ≤ x := hx.1
    have hdiff : (p - 1) / p * lam * x ≤ lam * x - x ^ p := by
      have : lam * x - (lam / p) * x = (p - 1) / p * lam * x := by field_simp [hp0.ne']
      linarith
    have hhalf : (p - 1) / (2 * p) * lam * xs = (p - 1) / p * lam * (xs / 2) := by ring
    nlinarith
  have hmgf_ge : Real.exp (c1 * lam ^ q) / (2 * Z p) ≤ mgf p lam := by
    rw [mgf_eq_integral hp lam]
    have h1 : ∫ x in Set.Icc (xs / 2) xs, Real.exp (c1 * lam ^ q) ≤
        ∫ x in Set.Icc (xs / 2) xs, Real.exp (lam * x - |x| ^ p) := by
      apply setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_exp_mul_exp_neg_rpow_clean hp lam).integrableOn measurableSet_Icc
      intro x hx
      exact Real.exp_le_exp.mpr (hlow x hx)
    have h2 : ∫ x in Set.Icc (xs / 2) xs, Real.exp (lam * x - |x| ^ p) ≤
        ∫ x : ℝ, Real.exp (lam * x - |x| ^ p) :=
      setIntegral_le_integral (integrable_exp_mul_exp_neg_rpow_clean hp lam)
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have h3 : ∫ x in Set.Icc (xs / 2) xs, Real.exp (c1 * lam ^ q) = (xs / 2) * Real.exp (c1 * lam ^ q) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    have h4 : (1 / 2 : ℝ) * Real.exp (c1 * lam ^ q) ≤ ∫ x, Real.exp (lam * x - |x| ^ p) := by
      have : (1 / 2 : ℝ) * Real.exp (c1 * lam ^ q) ≤ (xs / 2) * Real.exp (c1 * lam ^ q) := by
        nlinarith [Real.exp_pos (c1 * lam ^ q)]
      linarith
    have hZpos : 0 < Z p := Z_pos hp0
    calc Real.exp (c1 * lam ^ q) / (2 * Z p)
        = (Z p)⁻¹ * ((1 / 2 : ℝ) * Real.exp (c1 * lam ^ q)) := by field_simp [hZpos.ne']
      _ ≤ (Z p)⁻¹ * ∫ x, Real.exp (lam * x - |x| ^ p) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hZpos.le)
  have h2Zpos : 0 < 2 * Z p := by linarith [Z_pos hp0]
  calc c1 * lam ^ q - Real.log (2 * Z p)
      = Real.log (Real.exp (c1 * lam ^ q) / (2 * Z p)) := by
          rw [Real.log_div (Real.exp_pos _).ne' h2Zpos.ne', Real.log_exp]
    _ ≤ Real.log (mgf p lam) :=
        Real.log_le_log (div_pos (Real.exp_pos _) h2Zpos) hmgf_ge

lemma integrable_sq_law {p : ℝ} (hp : 1 < p) :
    Integrable (fun x : ℝ => x ^ 2) (OMA.S_mo_166272.law p) := by
  have h1 := integrable_exp_mul_law hp 1
  have h2 := integrable_exp_mul_law hp (-1)
  refine Integrable.mono' ((h1.add h2).const_mul 2)
    (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg x)]
  have hexp : x ^ 2 / 2 ≤ Real.exp |x| := by
    have := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 2
    simpa [Nat.factorial, sq_abs] using this
  have hsum : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  dsimp only [Pi.add_apply]
  simp only [one_mul, neg_mul]
  linarith

lemma secondMoment_law_pos {p : ℝ} (hp : 1 < p) :
    0 < ∫ x : ℝ, x ^ 2 ∂(OMA.S_mo_166272.law p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  rw [law_eq_withDensity_ofReal hp0,
    integral_withDensity_eq_integral_toReal_smul (measurable_density_ofReal hp0)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfn : (fun x : ℝ => (ENNReal.ofReal (Real.exp (-(|x| ^ p)) / Z p)).toReal • x ^ 2) =
      fun x : ℝ => (Z p)⁻¹ * (x ^ 2 * Real.exp (-(|x| ^ p))) := by
    ext x
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (Z_pos hp0).le), smul_eq_mul]
    ring
  rw [hfn, integral_const_mul]
  refine mul_pos (inv_pos.mpr (Z_pos hp0)) ?_
  have hint : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(|x| ^ p))) volume := by
    have hsq := integrable_sq_law hp
    rw [law_eq_withDensity_ofReal hp0,
      integrable_withDensity_iff (measurable_density_ofReal hp0)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hsq
    have hfn2 : (fun x : ℝ => x ^ 2 * (ENNReal.ofReal (Real.exp (-(|x| ^ p)) / Z p)).toReal) =
        fun x : ℝ => (Z p)⁻¹ * (x ^ 2 * Real.exp (-(|x| ^ p))) := by
      ext x
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (Z_pos hp0).le)]
      ring
    rw [hfn2] at hsq
    exact (hsq.const_mul (Z p)).congr (Filter.Eventually.of_forall fun x => by
      dsimp only; rw [mul_inv_cancel_left₀ (Z_pos hp0).ne'])
  have h1 : ∫ x in Set.Icc (1 : ℝ) 2, Real.exp (-(2 ^ p)) ≤
      ∫ x in Set.Icc (1 : ℝ) 2, x ^ 2 * Real.exp (-(|x| ^ p)) := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
    intro x hx
    have hx1 : 1 ≤ x ^ 2 := by nlinarith [hx.1]
    have hxabs : |x| ≤ 2 := by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2
    have hexp : Real.exp (-(2 ^ p)) ≤ Real.exp (-(|x| ^ p)) := by
      apply Real.exp_le_exp.mpr
      linarith [Real.rpow_le_rpow (abs_nonneg x) hxabs hp0.le]
    nlinarith [Real.exp_pos (-(2 ^ p))]
  have h2 : ∫ x in Set.Icc (1 : ℝ) 2, x ^ 2 * Real.exp (-(|x| ^ p)) ≤
      ∫ x : ℝ, x ^ 2 * Real.exp (-(|x| ^ p)) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => by positivity)
  have h3 : (0 : ℝ) < ∫ x in Set.Icc (1 : ℝ) 2, Real.exp (-(2 ^ p)) := by
    rw [setIntegral_const]; simp [Measure.real, Real.volume_Icc, Real.exp_pos]
  linarith

lemma cosh_sub_one_ge_half_sq (u : ℝ) : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
  have hge : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.cosh t - 1 := by
    intro t ht
    have hdiff : ∀ s : ℝ, HasDerivAt (fun x => Real.cosh x - 1 - x ^ 2 / 2) (Real.sinh s - s) s := by
      intro s
      have h1 := (Real.hasDerivAt_cosh s).sub_const 1
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        simpa using (hasDerivAt_pow 2 s).div_const 2
      exact h1.sub h2
    have hsinh : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sinh s - s := by
      intro s hs
      have hd : ∀ r : ℝ, HasDerivAt (fun x => Real.sinh x - x) (Real.cosh r - 1) r := fun r =>
        (Real.hasDerivAt_sinh r).sub (hasDerivAt_id r)
      have hmono : MonotoneOn (fun x => Real.sinh x - x) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun r _ => (hd r).continuousAt.continuousWithinAt)
          (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
          (fun r _ => by rw [(hd r).deriv]; linarith [Real.one_le_cosh r])
      have := hmono (Set.mem_Ici.mpr le_rfl) hs hs
      simpa using this
    have hmono : MonotoneOn (fun x => Real.cosh x - 1 - x ^ 2 / 2) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun r _ => (hdiff r).continuousAt.continuousWithinAt)
        (fun r _ => (hdiff r).differentiableAt.differentiableWithinAt)
        (fun r hr => by rw [(hdiff r).deriv]; exact hsinh r (le_of_lt (by simpa using hr)))
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp at this
    linarith
  have := hge |u| (abs_nonneg u)
  rwa [Real.cosh_abs, sq_abs] at this

lemma cosh_sub_one_le_sq_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    Real.cosh u - 1 ≤ u ^ 2 := by
  have h1 : Real.exp u ≤ 1 + u + u ^ 2 := by
    have := Real.exp_bound (x := u) hu (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at this
    have hle := (abs_le.mp this).2
    nlinarith [sq_abs u]
  have h2 : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
    have hu' : |-u| ≤ 1 := by rwa [abs_neg]
    have := Real.exp_bound (x := -u) hu' (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at this
    have hle := (abs_le.mp this).2
    nlinarith [sq_abs u]
  rw [Real.cosh_eq]
  linarith

lemma cosh_sub_one_pointwise_bound {lam A y : ℝ} (hlam : 1 ≤ lam) (hA : 2 ≤ A) :
    Real.cosh (lam * y) - 1 ≤
      lam ^ 2 * y ^ 2 + 4 * Real.exp (-(A - 1)) * (Real.cosh (A * lam * y) - 1) := by
  have hnonneg1 : 0 ≤ lam ^ 2 * y ^ 2 := by positivity
  have hnonneg2 : 0 ≤ 4 * Real.exp (-(A - 1)) * (Real.cosh (A * lam * y) - 1) := by
    have := Real.one_le_cosh (A * lam * y)
    have := Real.exp_pos (-(A - 1))
    nlinarith
  by_cases h : |lam * y| ≤ 1
  · have h1 := cosh_sub_one_le_sq_of_abs_le_one h
    have hsq : (lam * y) ^ 2 = lam ^ 2 * y ^ 2 := by ring
    linarith
  · push Not at h
    set u := |lam * y| with hu_def
    have hu1 : 1 < u := h
    have hAu2 : 2 ≤ A * u := by nlinarith
    have he2 : (4 : ℝ) ≤ Real.exp (A * u) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (A * u) := Real.exp_le_exp.mpr hAu2
    have hcosh_Au : Real.exp (A * u) ≤ 4 * (Real.cosh (A * u) - 1) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(A * u))]
    have hcosh_u : Real.cosh u - 1 ≤ Real.exp u := by
      rw [Real.cosh_eq]
      have hneg : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [Real.exp_pos u]
    have hdiff : Real.exp u ≤ Real.exp (-(A - 1)) * Real.exp (A * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have habs_eq : Real.cosh (A * lam * y) = Real.cosh (A * u) := by
      have hA0 : 0 ≤ A := by linarith
      rw [← Real.cosh_abs (A * lam * y), mul_assoc, abs_mul, abs_of_nonneg hA0, ← hu_def]
    have habs_u : Real.cosh (lam * y) = Real.cosh u := by rw [← Real.cosh_abs, ← hu_def]
    rw [habs_u, habs_eq]
    have hcomb : Real.cosh u - 1 ≤ 4 * Real.exp (-(A - 1)) * (Real.cosh (A * u) - 1) := by
      calc Real.cosh u - 1 ≤ Real.exp u := hcosh_u
        _ ≤ Real.exp (-(A - 1)) * Real.exp (A * u) := hdiff
        _ ≤ Real.exp (-(A - 1)) * (4 * (Real.cosh (A * u) - 1)) :=
            mul_le_mul_of_nonneg_left hcosh_Au (Real.exp_pos _).le
        _ = 4 * Real.exp (-(A - 1)) * (Real.cosh (A * u) - 1) := by ring
    linarith

lemma tendsto_nat_mul_rpow_sub_one {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) * (a ^ ((2 : ℝ) / (n : ℝ)) - 1)) atTop (𝓝 (2 * Real.log a)) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp (x * (2 * Real.log a))) (2 * Real.log a) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * Real.log a)).exp
    simpa using h1
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * (Real.exp (t * (2 * Real.log a)) - 1)) (𝓝[≠] 0)
      (𝓝 (2 * Real.log a)) := by
    simpa [hasDerivAt_iff_tendsto_slope_zero, slope_def_field] using hd
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hcomp := hlim.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def, inv_inv]
  rw [Real.rpow_def_of_pos ha]
  congr 2
  ring

theorem eq_two_of_gt_one_of_infinitelyDivisible {p : ℝ} (hp : 1 < p)
    (hid : OMA.S_mo_166272.infinitelyDivisible (OMA.S_mo_166272.law p)) : p = 2 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have : IsProbabilityMeasure (OMA.S_mo_166272.law p) := isProbabilityMeasure_law hp0
  let V : ℝ := 2 * ∫ x : ℝ, x ^ 2 ∂(OMA.S_mo_166272.law p)
  have hVpos : 0 < V := by linarith [secondMoment_law_pos hp]
  have hstep : ∀ n : ℕ, 0 < n →
      ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧
        Measure.map Neg.neg σ = σ ∧
        (∀ lam : ℝ, Integrable (fun x => Real.exp (lam * x)) σ ∧
          ∫ x, Real.exp (lam * x) ∂σ = (mgf p lam) ^ ((2 : ℝ) / (n : ℝ))) ∧
        Integrable (fun x : ℝ => x ^ 2) σ ∧
        (n : ℝ) * ∫ x : ℝ, x ^ 2 ∂σ = V := by
    intro n hn
    obtain ⟨ν, hνP, hνsum⟩ := hid.2 n hn
    have : IsProbabilityMeasure ν := hνP
    let σ := symmMeasure ν
    have : IsProbabilityMeasure σ := isProbabilityMeasure_symmMeasure ν
    have hσ_sym : Measure.map Neg.neg σ = σ := symmMeasure_neg_map ν
    have hσ_sum : sumMeasure σ n = symmMeasure (OMA.S_mo_166272.law p) := by
      dsimp [σ]
      rw [sumMeasure_symmMeasure ν n]
      exact congrArg symmMeasure hνsum
    have hexp_all : ∀ lam : ℝ, Integrable (fun x => Real.exp (lam * x)) σ ∧
        ∫ x, Real.exp (lam * x) ∂σ = (mgf p lam) ^ ((2 : ℝ) / (n : ℝ)) := by
      intro lam
      have hlint : (∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂σ) ^ n =
          (ENNReal.ofReal (mgf p lam)) ^ 2 := by
        rw [← lintegral_exp_sumMeasure σ n lam, hσ_sum,
          lintegral_exp_symmMeasure _ (law_neg_map hp0) lam,
          lintegral_exp_law_eq_ofReal_mgf hp lam]
      have hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂σ ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.top_pow hn.ne'] at hlint
        exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top hlint.symm
      have hint : Integrable (fun x => Real.exp (lam * x)) σ := by
        refine ⟨(by fun_prop : Continuous fun x : ℝ => Real.exp (lam * x)).aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        have heq : (fun x : ℝ => ‖Real.exp (lam * x)‖ₑ) =
            fun x : ℝ => ENNReal.ofReal (Real.exp (lam * x)) := by
          ext x
          rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
        rw [heq]
        exact hfin.lt_top
      refine ⟨hint, ?_⟩
      have hof : ENNReal.ofReal (∫ x, Real.exp (lam * x) ∂σ) =
          ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂σ :=
        ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      rw [← hof] at hlint
      have hnonneg : 0 ≤ ∫ x, Real.exp (lam * x) ∂σ :=
        integral_nonneg fun _ => (Real.exp_pos _).le
      have hpow_eq : (∫ x, Real.exp (lam * x) ∂σ) ^ n = (mgf p lam) ^ 2 := by
        have h1 : ENNReal.ofReal ((∫ x, Real.exp (lam * x) ∂σ) ^ n) =
            ENNReal.ofReal ((mgf p lam) ^ 2) := by
          rw [ENNReal.ofReal_pow hnonneg, ENNReal.ofReal_pow (mgf_pos hp lam).le]
          exact hlint
        exact (ENNReal.ofReal_eq_ofReal_iff (pow_nonneg hnonneg n) (pow_nonneg (mgf_pos hp lam).le 2)).mp h1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc ∫ x, Real.exp (lam * x) ∂σ
          = ((∫ x, Real.exp (lam * x) ∂σ) ^ n) ^ ((n : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
                mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
        _ = ((mgf p lam) ^ 2) ^ ((n : ℝ)⁻¹) := by rw [hpow_eq]
        _ = (mgf p lam) ^ ((2 : ℝ) / (n : ℝ)) := by
              rw [← Real.rpow_natCast (mgf p lam) 2, ← Real.rpow_mul (mgf_pos hp lam).le]
              congr 1
    have hsq_int : Integrable (fun x : ℝ => x ^ 2) σ := by
      refine Integrable.mono' (((hexp_all 1).1.add (hexp_all (-1)).1).const_mul 2)
        (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg x)]
      have hexp : x ^ 2 / 2 ≤ Real.exp |x| := by
        simpa [Nat.factorial, sq_abs] using Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 2
      have hsum : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
        · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
      dsimp only [Pi.add_apply]
      simp only [one_mul, neg_mul]
      linarith
    have hVeq : (n : ℝ) * ∫ x : ℝ, x ^ 2 ∂σ = V := by
      have h1 := (integral_sq_sumMeasure_of_symm σ hσ_sym hsq_int n).2
      rw [hσ_sum, symmMeasure_eq_map_add_neg, law_neg_map hp0] at h1
      have h2 := (integral_sq_map_add_of_symm (OMA.S_mo_166272.law p) (OMA.S_mo_166272.law p)
        (law_neg_map hp0) (law_neg_map hp0) (integrable_sq_law hp) (integrable_sq_law hp)).2
      rw [h2] at h1
      dsimp [V]
      linarith
    exact ⟨σ, inferInstance, hσ_sym, hexp_all, hsq_int, hVeq⟩
  have hcosh_eval : ∀ (n : ℕ) (σ : Measure ℝ) [IsProbabilityMeasure σ],
      Measure.map Neg.neg σ = σ →
      (∀ lam : ℝ, Integrable (fun x => Real.exp (lam * x)) σ ∧
        ∫ x, Real.exp (lam * x) ∂σ = (mgf p lam) ^ ((2 : ℝ) / (n : ℝ))) →
      ∀ μlam : ℝ,
        Integrable (fun x => Real.cosh (μlam * x) - 1) σ ∧
        ∫ x, (Real.cosh (μlam * x) - 1) ∂σ = (mgf p μlam) ^ ((2 : ℝ) / (n : ℝ)) - 1 := by
    intro n σ hσP hσ_sym hexp μlam
    have hsum_int : Integrable (fun x => Real.exp (μlam * x) + Real.exp ((-μlam) * x)) σ :=
      (hexp μlam).1.add (hexp (-μlam)).1
    have hdiv_int : Integrable (fun x => (Real.exp (μlam * x) + Real.exp ((-μlam) * x)) / 2) σ :=
      hsum_int.div_const 2
    have h1 : (fun x => Real.cosh (μlam * x) - 1) =
        fun x => (Real.exp (μlam * x) + Real.exp ((-μlam) * x)) / 2 - 1 := by
      ext x; rw [Real.cosh_eq, neg_mul]
    refine ⟨by rw [h1]; exact hdiv_int.sub (integrable_const 1), ?_⟩
    rw [h1, integral_sub hdiv_int (integrable_const 1), integral_div,
      integral_add (hexp μlam).1 (hexp (-μlam)).1, integral_const]
    have hneg_eq : ∫ x, Real.exp ((-μlam) * x) ∂σ = ∫ x, Real.exp (μlam * x) ∂σ := by
      conv_lhs => rw [← hσ_sym]
      rw [integral_map measurable_neg.aemeasurable
        (by fun_prop : Continuous fun x : ℝ => Real.exp ((-μlam) * x)).aestronglyMeasurable]
      congr 1; ext x; congr 1; ring
    rw [hneg_eq, (hexp μlam).2]
    simp
  have hlower : ∀ lam : ℝ, V * lam ^ 2 / 2 ≤ 2 * Real.log (mgf p lam) := by
    intro lam
    have hle : ∀ n : ℕ, 0 < n → V * lam ^ 2 / 2 ≤ (n : ℝ) * ((mgf p lam) ^ ((2 : ℝ) / (n : ℝ)) - 1) := by
      intro n hn
      obtain ⟨σ, hσP, hσ_sym, hexp, hsq, hVeq⟩ := hstep n hn
      have := hσP
      have hce := hcosh_eval n σ hσ_sym hexp lam
      have hineq : ∫ x, (lam * x) ^ 2 / 2 ∂σ ≤ ∫ x, (Real.cosh (lam * x) - 1) ∂σ := by
        refine integral_mono ?_ hce.1 (fun x => cosh_sub_one_ge_half_sq (lam * x))
        have : (fun x : ℝ => (lam * x) ^ 2 / 2) = fun x => (lam ^ 2 / 2) * x ^ 2 := by ext x; ring
        rw [this]
        exact hsq.const_mul _
      have hlhs : ∫ x, (lam * x) ^ 2 / 2 ∂σ = (lam ^ 2 / 2) * ∫ x, x ^ 2 ∂σ := by
        have : (fun x : ℝ => (lam * x) ^ 2 / 2) = fun x => (lam ^ 2 / 2) * x ^ 2 := by ext x; ring
        rw [this, integral_const_mul]
      rw [hlhs, hce.2] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq (Nat.cast_nonneg n)
      calc V * lam ^ 2 / 2 = (lam ^ 2 / 2) * ((n : ℝ) * ∫ x, x ^ 2 ∂σ) := by rw [hVeq]; ring
        _ = (n : ℝ) * ((lam ^ 2 / 2) * ∫ x, x ^ 2 ∂σ) := by ring
        _ ≤ (n : ℝ) * ((mgf p lam) ^ ((2 : ℝ) / (n : ℝ)) - 1) := hmul
    exact ge_of_tendsto (tendsto_nat_mul_rpow_sub_one (mgf_pos hp lam))
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => hle n hn⟩)
  have hupper_A : ∀ lam A : ℝ, 1 ≤ lam → 2 ≤ A →
      2 * Real.log (mgf p lam) ≤ V * lam ^ 2 + 8 * Real.exp (-(A - 1)) * Real.log (mgf p (A * lam)) := by
    intro lam A hlam hA
    have hle : ∀ n : ℕ, 0 < n →
        (n : ℝ) * ((mgf p lam) ^ ((2 : ℝ) / (n : ℝ)) - 1) ≤
          V * lam ^ 2 + 4 * Real.exp (-(A - 1)) * ((n : ℝ) * ((mgf p (A * lam)) ^ ((2 : ℝ) / (n : ℝ)) - 1)) := by
      intro n hn
      obtain ⟨σ, hσP, hσ_sym, hexp, hsq, hVeq⟩ := hstep n hn
      have := hσP
      have hce1 := hcosh_eval n σ hσ_sym hexp lam
      have hce2 := hcosh_eval n σ hσ_sym hexp (A * lam)
      have hineq : ∫ x, (Real.cosh (lam * x) - 1) ∂σ ≤
          ∫ x, (lam ^ 2 * x ^ 2 + 4 * Real.exp (-(A - 1)) * (Real.cosh (A * lam * x) - 1)) ∂σ := by
        refine integral_mono hce1.1
          ((hsq.const_mul (lam ^ 2)).add (hce2.1.const_mul _))
          (fun x => cosh_sub_one_pointwise_bound hlam hA)
      rw [hce1.2, integral_add (hsq.const_mul _) (hce2.1.const_mul _),
        integral_const_mul, integral_const_mul, hce2.2] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq (Nat.cast_nonneg n)
      calc (n : ℝ) * ((mgf p lam) ^ ((2 : ℝ) / (n : ℝ)) - 1)
          ≤ (n : ℝ) * (lam ^ 2 * (∫ x, x ^ 2 ∂σ) +
              4 * Real.exp (-(A - 1)) * ((mgf p (A * lam)) ^ ((2 : ℝ) / (n : ℝ)) - 1)) := hmul
        _ = V * lam ^ 2 + 4 * Real.exp (-(A - 1)) * ((n : ℝ) * ((mgf p (A * lam)) ^ ((2 : ℝ) / (n : ℝ)) - 1)) := by
            rw [← hVeq]; ring
    have htL := tendsto_nat_mul_rpow_sub_one (mgf_pos hp lam)
    have htR : Tendsto (fun n : ℕ =>
        V * lam ^ 2 + 4 * Real.exp (-(A - 1)) * ((n : ℝ) * ((mgf p (A * lam)) ^ ((2 : ℝ) / (n : ℝ)) - 1)))
        atTop (𝓝 (V * lam ^ 2 + 8 * Real.exp (-(A - 1)) * Real.log (mgf p (A * lam)))) := by
      have h1 := (tendsto_nat_mul_rpow_sub_one (mgf_pos hp (A * lam))).const_mul (4 * Real.exp (-(A - 1)))
      have h2 := h1.const_add (V * lam ^ 2)
      convert h2 using 2
      ring
    exact le_of_tendsto_of_tendsto htL htR (Filter.eventually_atTop.mpr ⟨1, fun n hn => hle n hn⟩)
  obtain ⟨C1, C0, hup_mgf⟩ := log_mgf_le_rpow hp
  obtain ⟨c1, c0, hc1_pos, hlo_mgf⟩ := log_mgf_ge_rpow hp
  let q : ℝ := p / (p - 1)
  have hupper : ∀ lam : ℝ, 1 ≤ lam → 2 * Real.log (mgf p lam) ≤ V * lam ^ 2 := by
    intro lam hlam
    have hbound : ∀ A : ℝ, 2 ≤ A →
        2 * Real.log (mgf p lam) ≤
          V * lam ^ 2 + 8 * Real.exp (-(A - 1)) * (C1 * (A * lam) ^ q + C0) := by
      intro A hA
      have h1 := hupper_A lam A hlam hA
      have h2 := hup_mgf (A * lam) (by positivity)
      have hpos : 0 ≤ 8 * Real.exp (-(A - 1)) := by positivity
      nlinarith
    have ht0 : Tendsto (fun A : ℝ => 8 * Real.exp (-(A - 1)) * (C1 * (A * lam) ^ q + C0))
        atTop (𝓝 0) := by
      have hexp1 : Tendsto (fun A : ℝ => Real.exp (-A) * A ^ q) atTop (𝓝 0) := by
        have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1 zero_lt_one
        simpa [one_mul, mul_comm] using h
      have hexp2 : Tendsto (fun A : ℝ => Real.exp (-A)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      have heq : ∀ᶠ A : ℝ in atTop,
          8 * Real.exp (-(A - 1)) * (C1 * (A * lam) ^ q + C0) =
            (8 * Real.exp 1 * C1 * lam ^ q) * (Real.exp (-A) * A ^ q) +
              (8 * Real.exp 1 * C0) * Real.exp (-A) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
        rw [Real.mul_rpow (by linarith) (by linarith)]
        have hsub : Real.exp (-(A - 1)) = Real.exp 1 * Real.exp (-A) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsub]
        ring
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      have h1 := hexp1.const_mul (8 * Real.exp 1 * C1 * lam ^ q)
      have h2 := hexp2.const_mul (8 * Real.exp 1 * C0)
      simpa using h1.add h2
    have htR : Tendsto (fun A : ℝ =>
        V * lam ^ 2 + 8 * Real.exp (-(A - 1)) * (C1 * (A * lam) ^ q + C0))
        atTop (𝓝 (V * lam ^ 2)) := by
      simpa using ht0.const_add (V * lam ^ 2)
    exact ge_of_tendsto htR (Filter.eventually_atTop.mpr ⟨2, fun A hA => hbound A hA⟩)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq_gt2 : 2 < q := by
      dsimp [q]; rw [lt_div_iff₀ hp1]; linarith
    have hcontra : ∀ lam : ℝ, max 1 p ≤ lam →
        2 * c1 * lam ^ (q - 2) - 2 * c0 / lam ^ 2 ≤ V := by
      intro lam hlam
      have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
      have hlamp : p ≤ lam := le_trans (le_max_right _ _) hlam
      have hlam_pos : 0 < lam := by linarith
      have h1 := hlo_mgf lam hlamp
      have h2 := hupper lam hlam1
      have h3 : 2 * c1 * lam ^ q - 2 * c0 ≤ V * lam ^ 2 := by linarith
      have hdiv := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ lam ^ 2)
      have hpow : lam ^ q / lam ^ 2 = lam ^ (q - 2) := by
        rw [show lam ^ 2 = lam ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hlam_pos]
      calc 2 * c1 * lam ^ (q - 2) - 2 * c0 / lam ^ 2
          = (2 * c1 * lam ^ q - 2 * c0) / lam ^ 2 := by
              rw [sub_div, mul_div_assoc (2 * c1), hpow]
        _ ≤ V * lam ^ 2 / lam ^ 2 := hdiv
        _ = V := by field_simp [hlam_pos.ne']
    have ht_inf : Tendsto (fun lam : ℝ => 2 * c1 * lam ^ (q - 2) - 2 * c0 / lam ^ 2) atTop atTop := by
      have h1 : Tendsto (fun lam : ℝ => 2 * c1 * lam ^ (q - 2)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) (tendsto_rpow_atTop (by linarith))
      have h2 : Tendsto (fun lam : ℝ => 2 * c0 / lam ^ 2) atTop (𝓝 0) := by
        have hsq : Tendsto (fun lam : ℝ => lam ^ 2) atTop atTop :=
          tendsto_pow_atTop (show 2 ≠ 0 by norm_num)
        exact tendsto_const_nhds.div_atTop hsq
      exact (h1.atTop_add h2.neg).congr (fun lam => (sub_eq_add_neg _ _).symm)
    have hev : ∀ᶠ lam : ℝ in atTop, V + 1 ≤ 2 * c1 * lam ^ (q - 2) - 2 * c0 / lam ^ 2 :=
      ht_inf.eventually_ge_atTop (V + 1)
    obtain ⟨lam, hlam1, hlam2⟩ := (hev.and (eventually_ge_atTop (max 1 p))).exists
    linarith [hcontra lam hlam2]
  · have hq_lt2 : q < 2 := by
      dsimp [q]; rw [div_lt_iff₀ hp1]; linarith
    have hcontra : ∀ lam : ℝ, 1 ≤ lam →
        V / 4 ≤ C1 * lam ^ (q - 2) + C0 / lam ^ 2 := by
      intro lam hlam
      have hlam_pos : 0 < lam := by linarith
      have h1 := hlower lam
      have h2 := hup_mgf lam hlam_pos.le
      have h3 : V / 4 * lam ^ 2 ≤ C1 * lam ^ q + C0 := by linarith
      have hdiv := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ lam ^ 2)
      have hpow : lam ^ q / lam ^ 2 = lam ^ (q - 2) := by
        rw [show lam ^ 2 = lam ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hlam_pos]
      calc V / 4 = (V / 4 * lam ^ 2) / lam ^ 2 := by field_simp [hlam_pos.ne']
        _ ≤ (C1 * lam ^ q + C0) / lam ^ 2 := hdiv
        _ = C1 * lam ^ (q - 2) + C0 / lam ^ 2 := by
            rw [add_div, mul_div_assoc C1, hpow]
    have ht_zero : Tendsto (fun lam : ℝ => C1 * lam ^ (q - 2) + C0 / lam ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun lam : ℝ => C1 * lam ^ (-(2 - q))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (show 0 < 2 - q by linarith)).const_mul C1
      have h1' : Tendsto (fun lam : ℝ => C1 * lam ^ (q - 2)) atTop (𝓝 0) :=
        h1.congr (fun lam => by congr 2; ring)
      have h2 : Tendsto (fun lam : ℝ => C0 / lam ^ 2) atTop (𝓝 0) := by
        have hsq : Tendsto (fun lam : ℝ => lam ^ 2) atTop atTop :=
          tendsto_pow_atTop (show 2 ≠ 0 by norm_num)
        exact tendsto_const_nhds.div_atTop hsq
      simpa using h1'.add h2
    have hle0 : V / 4 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht_zero
      (Filter.eventually_atTop.mpr ⟨1, hcontra⟩)
    linarith

end MO166272


namespace MO166272

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open scoped ENNReal NNReal

/-! ### Prokhorov cluster-point limits and characteristic-function tightness -/

lemma exists_clusterPt_of_isTight (μs : ℕ → ProbabilityMeasure ℝ)
    (htight : IsTightMeasureSet (Set.range (fun k => (μs k : Measure ℝ)))) :
    ∃ μ : ProbabilityMeasure ℝ, ClusterPt μ (Filter.map μs atTop) := by
  have hS : IsTightMeasureSet {x : Measure ℝ | ∃ ν ∈ Set.range μs, (ν : Measure ℝ) = x} := by
    convert htight using 1
    ext x
    simp
  have hcomp : IsCompact (closure (Set.range μs)) := isCompact_closure_of_isTightMeasureSet hS
  have hle : Filter.map μs atTop ≤ 𝓟 (closure (Set.range μs)) := by
    rw [le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun k => subset_closure ⟨k, rfl⟩
  obtain ⟨μ, _, hμ⟩ := hcomp.exists_clusterPt hle
  exact ⟨μ, hμ⟩

lemma integral_eq_of_clusterPt (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : ClusterPt μ (Filter.map μs atTop)) (f : BoundedContinuousFunction ℝ ℝ) (L : ℝ)
    (hL : Tendsto (fun k => ∫ x, f x ∂(μs k : Measure ℝ)) atTop (𝓝 L)) :
    ∫ x, f x ∂(μ : Measure ℝ) = L := by
  have hcont : Continuous (fun ν : ProbabilityMeasure ℝ => ∫ x, f x ∂(ν : Measure ℝ)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have hcl : ClusterPt (∫ x, f x ∂(μ : Measure ℝ)) (𝓝 L) :=
    hμ.map hcont.continuousAt (tendsto_map'_iff.mpr hL)
  exact eq_of_nhds_neBot hcl

lemma charFun_re_eq_integral_cos (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    (charFun ν t).re = ∫ x : ℝ, Real.cos (t * x) ∂ν := by
  rw [charFun_apply_real]
  have hint : Integrable (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)) ν := by
    refine Integrable.of_bound
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  congr 1
  ext x
  simp only [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma charFun_im_eq_integral_sin (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    (charFun ν t).im = ∫ x : ℝ, Real.sin (t * x) ∂ν := by
  rw [charFun_apply_real]
  have hint : Integrable (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)) ν := by
    refine Integrable.of_bound
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
  congr 1
  ext x
  simp only [Complex.imCLM_apply, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

lemma charFun_eq_of_clusterPt (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : ClusterPt μ (Filter.map μs atTop)) (t : ℝ) (z : ℂ)
    (hz : Tendsto (fun k => charFun (μs k : Measure ℝ) t) atTop (𝓝 z)) :
    charFun (μ : Measure ℝ) t = z := by
  let fcos : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => Real.cos (t * x), by fun_prop⟩ 2 (fun x y => by
      rw [Real.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      have h1 := abs_le.mp (Real.abs_cos_le_one (t * x))
      have h2 := abs_le.mp (Real.abs_cos_le_one (t * y))
      rw [abs_le]; constructor <;> linarith)
  let fsin : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => Real.sin (t * x), by fun_prop⟩ 2 (fun x y => by
      rw [Real.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      have h1 := abs_le.mp (Real.abs_sin_le_one (t * x))
      have h2 := abs_le.mp (Real.abs_sin_le_one (t * y))
      rw [abs_le]; constructor <;> linarith)
  have hre_t : Tendsto (fun k => ∫ x, fcos x ∂(μs k : Measure ℝ)) atTop (𝓝 z.re) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hz
    refine h1.congr fun k => ?_
    exact charFun_re_eq_integral_cos (μs k : Measure ℝ) t
  have him_t : Tendsto (fun k => ∫ x, fsin x ∂(μs k : Measure ℝ)) atTop (𝓝 z.im) := by
    have h1 := Complex.continuous_im.continuousAt.tendsto.comp hz
    refine h1.congr fun k => ?_
    exact charFun_im_eq_integral_sin (μs k : Measure ℝ) t
  have hre := integral_eq_of_clusterPt μs μ hμ fcos z.re hre_t
  have him := integral_eq_of_clusterPt μs μ hμ fsin z.im him_t
  apply Complex.ext
  · rw [charFun_re_eq_integral_cos]; exact hre
  · rw [charFun_im_eq_integral_sin]; exact him

/-- Classic characteristic-function tightness inequality:
`ν({|x| ≥ 2/u}) ≤ (1/u) ∫_{-u}^u (1 - Re charFun ν t) dt`. -/
lemma measure_abs_ge_le_integral_one_sub_re_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {u : ℝ} (hu : 0 < u) :
    (ν {x : ℝ | 2 / u ≤ |x|}).toReal ≤
      (1 / u) * ∫ t in Set.Icc (-u) u, (1 - (charFun ν t).re) := by
  have hint_cos : ∀ x : ℝ, ∫ t in Set.Icc (-u) u, (1 - Real.cos (t * x)) =
      if x = 0 then 0 else 2 * u - 2 * Real.sin (u * x) / x := by
    intro x
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hderiv : ∀ t ∈ Set.uIcc (-u) u,
          HasDerivAt (fun s : ℝ => s - Real.sin (s * x) / x) (1 - Real.cos (t * x)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => s * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        have h2 : HasDerivAt (fun s : ℝ => Real.sin (s * x)) (Real.cos (t * x) * x) t :=
          h1.sin
        have h3 : HasDerivAt (fun s : ℝ => Real.sin (s * x) / x) (Real.cos (t * x)) t := by
          have := h2.div_const x
          rwa [mul_div_cancel_right₀ _ hx] at this
        exact (hasDerivAt_id t).sub h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => 1 - Real.cos (t * x)).intervalIntegrable _ _)]
      rw [neg_mul, Real.sin_neg]
      ring
  have hpoint : ∀ x : ℝ, (Set.indicator {y : ℝ | 2 / u ≤ |y|} (fun _ => (1 : ℝ)) x) ≤
      (1 / u) * ∫ t in Set.Icc (-u) u, (1 - Real.cos (t * x)) := by
    intro x
    by_cases hx : 2 / u ≤ |x|
    · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | 2 / u ≤ |y|} from hx)]
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hx; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hu]
      rw [hint_cos x, if_neg hx0]
      have hux : 2 ≤ u * |x| := by
        have := mul_le_mul_of_nonneg_left hx hu.le
        rwa [mul_div_cancel₀ _ hu.ne'] at this
      have hsin : |Real.sin (u * x) / (u * x)| ≤ 1 / 2 := by
        rw [abs_div, abs_mul, abs_of_pos hu]
        have h1 : |Real.sin (u * x)| ≤ 1 := Real.abs_sin_le_one _
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hsin_le : Real.sin (u * x) / (u * x) ≤ 1 / 2 := (abs_le.mp hsin).2
      have hrew : (1 / u) * (2 * u - 2 * Real.sin (u * x) / x) =
          2 - 2 * (Real.sin (u * x) / (u * x)) := by
        field_simp [hu.ne', hx0]
      rw [hrew]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | 2 / u ≤ |y|} from hx)]
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun t _ => ?_)
      linarith [Real.cos_le_one (t * x)]
  have hmeas_set : MeasurableSet {y : ℝ | 2 / u ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hprod_int : Integrable (Function.uncurry fun t x : ℝ => 1 - Real.cos (t * x))
      ((volume.restrict (Set.Icc (-u) u)).prod ν) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-u) u)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound
      (by fun_prop : Continuous fun p : ℝ × ℝ => 1 - Real.cos (p.1 * p.2)).aestronglyMeasurable
      2 (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_le]
    have h := abs_le.mp (Real.abs_cos_le_one (p.1 * p.2))
    constructor <;> linarith
  have hlhs : (ν {y : ℝ | 2 / u ≤ |y|}).toReal =
      ∫ x : ℝ, Set.indicator {y : ℝ | 2 / u ≤ |y|} (fun _ => (1 : ℝ)) x ∂ν := by
    rw [integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  rw [hlhs]
  have hrhs_int : Integrable (fun x : ℝ => (1 / u) * ∫ t in Set.Icc (-u) u, (1 - Real.cos (t * x))) ν :=
    hprod_int.integral_prod_right.const_mul (1 / u)
  have hind_int : Integrable (Set.indicator {y : ℝ | 2 / u ≤ |y|} (fun _ => (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator hmeas_set
  calc ∫ x : ℝ, Set.indicator {y : ℝ | 2 / u ≤ |y|} (fun _ => (1 : ℝ)) x ∂ν
      ≤ ∫ x : ℝ, ((1 / u) * ∫ t in Set.Icc (-u) u, (1 - Real.cos (t * x))) ∂ν :=
        integral_mono hind_int hrhs_int hpoint
    _ = (1 / u) * ∫ x : ℝ, (∫ t in Set.Icc (-u) u, (1 - Real.cos (t * x))) ∂ν :=
        integral_const_mul (1 / u) (fun x => ∫ t in Set.Icc (-u) u, (1 - Real.cos (t * x)))
    _ = (1 / u) * ∫ t in Set.Icc (-u) u, (∫ x : ℝ, (1 - Real.cos (t * x)) ∂ν) := by
        congr 1
        exact (integral_integral_swap hprod_int).symm
    _ = (1 / u) * ∫ t in Set.Icc (-u) u, (1 - (charFun ν t).re) := by
        congr 1
        apply setIntegral_congr_fun measurableSet_Icc
        intro t _
        dsimp only
        rw [integral_sub (integrable_const (1 : ℝ))
          (Integrable.of_bound (by fun_prop : Continuous fun x : ℝ => Real.cos (t * x)).aestronglyMeasurable
            1 (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)),
          integral_const, charFun_re_eq_integral_cos]
        simp

lemma exists_Icc_compl_le_of_prob (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ (ν (Set.Icc (-R) R)ᶜ).toReal ≤ ε := by
  have hlim : Tendsto (fun n : ℕ => ν (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ) atTop (𝓝 0) := by
    have hcov : (⋂ n : ℕ, (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      push Not
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, (abs_le.mp hn.le).1, (abs_le.mp hn.le).2⟩
    have hanti : Antitone (fun n : ℕ => (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ) := by
      intro a b hab x hx hmem
      exact hx ⟨by linarith [hmem.1, Nat.cast_le (α := ℝ).mpr hab],
        by linarith [hmem.2, Nat.cast_le (α := ℝ).mpr hab]⟩
    have h1 := tendsto_measure_iInter_atTop
      (fun n : ℕ => (measurableSet_Icc (a := -(n : ℝ)) (b := (n : ℝ))).compl.nullMeasurableSet)
      hanti ⟨0, measure_ne_top ν _⟩
    rwa [hcov, measure_empty] at h1
  have hlimR : Tendsto (fun n : ℕ => (ν (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ).toReal) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp hlim
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h1
  obtain ⟨n, hn1, hn2⟩ := ((hlimR.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  exact ⟨(n : ℝ), Nat.cast_pos.mpr hn2, hn1.le⟩

lemma isTight_of_charFun_bound (μs : ℕ → ProbabilityMeasure ℝ) (φ : ℝ → ℝ)
    (hφ0 : φ 0 = 1) (hφc : ContinuousAt φ 0)
    (hbound : ∀ u : ℝ, 0 < u → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ k ≥ N,
      ∀ t ∈ Set.Icc (-u) u, 1 - (charFun (μs k : Measure ℝ) t).re ≤ (1 - φ t) + δ) :
    IsTightMeasureSet (Set.range (fun k => (μs k : Measure ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · refine ⟨Set.Icc (-1) 1, isCompact_Icc, fun _ _ => by simp [hεtop]⟩
  let εr : ℝ := min 1 ε.toReal
  have hεr_pos : 0 < εr := lt_min zero_lt_one (ENNReal.toReal_pos hε.ne' hεtop)
  have hεr_le : ENNReal.ofReal εr ≤ ε := by
    calc ENNReal.ofReal εr ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ε := ENNReal.ofReal_toReal hεtop
  -- Pick u > 0 so that on [-u, u], 1 - φ t ≤ εr / 4
  have hcont_sub : ContinuousAt (fun t => 1 - φ t) 0 := continuousAt_const.sub hφc
  have hsub0 : 1 - φ 0 = 0 := by rw [hφ0, sub_self]
  rw [Metric.continuousAt_iff] at hcont_sub
  obtain ⟨u, hu_pos, hu_ball⟩ := hcont_sub (εr / 4) (by linarith)
  obtain ⟨N, hN⟩ := hbound (u / 2) (by linarith) (εr / 4) (by linarith)
  -- For k ≥ N, (μs k)({|x| ≥ 4/u}) ≤ εr
  have htail_ge : ∀ k ≥ N, ((μs k : Measure ℝ) {x : ℝ | 2 / (u / 2) ≤ |x|}).toReal ≤ εr := by
    intro k hk
    have h1 := measure_abs_ge_le_integral_one_sub_re_charFun (μs k : Measure ℝ) (by linarith : 0 < u / 2)
    have h2 : ∫ t in Set.Icc (-(u / 2)) (u / 2), (1 - (charFun (μs k : Measure ℝ) t).re) ≤
        ∫ t in Set.Icc (-(u / 2)) (u / 2), (εr / 2) := by
      apply setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc
      · intro t ht
        have h3 := hN k hk t ht
        have hdist : dist t 0 < u := by
          rw [Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        have h4 := hu_ball hdist
        rw [hsub0, Real.dist_eq, sub_zero] at h4
        linarith [(abs_lt.mp h4).2]
      · exact (continuous_const.sub (Complex.continuous_re.comp continuous_charFun)).continuousOn.integrableOn_Icc
    have h3 : ∫ t in Set.Icc (-(u / 2)) (u / 2), (εr / 2) = u * (εr / 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    have h4 : (1 / (u / 2)) * (u * (εr / 2)) = εr := by field_simp [hu_pos.ne']
    have hmul : (1 / (u / 2)) * ∫ t in Set.Icc (-(u / 2)) (u / 2), (1 - (charFun (μs k : Measure ℝ) t).re) ≤ εr := by
      calc (1 / (u / 2)) * ∫ t in Set.Icc (-(u / 2)) (u / 2), (1 - (charFun (μs k : Measure ℝ) t).re)
          ≤ (1 / (u / 2)) * ∫ t in Set.Icc (-(u / 2)) (u / 2), (εr / 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / (u / 2)) * (u * (εr / 2)) := by rw [h3]
        _ = εr := h4
    linarith
  have hfin : ∀ k : Fin N, ∃ R : ℝ, 0 < R ∧ ((μs k.val : Measure ℝ) (Set.Icc (-R) R)ᶜ).toReal ≤ εr :=
    fun k => exists_Icc_compl_le_of_prob (μs k.val : Measure ℝ) hεr_pos
  choose Rf hRf using hfin
  let Rmax : ℝ := (2 / (u / 2) + 1) + ∑ k : Fin N, Rf k
  refine ⟨Set.Icc (-Rmax) Rmax, isCompact_Icc, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hsum_nonneg : 0 ≤ ∑ j : Fin N, Rf j := Finset.sum_nonneg fun j _ => (hRf j).1.le
  have hRbase : 2 / (u / 2) + 1 ≤ Rmax := by dsimp [Rmax]; linarith
  have hmeas_le : ((μs k : Measure ℝ) (Set.Icc (-Rmax) Rmax)ᶜ).toReal ≤ εr := by
    by_cases hk : k < N
    · have hRk : Rf ⟨k, hk⟩ ≤ Rmax := by
        dsimp [Rmax]
        have hle := Finset.single_le_sum (f := Rf) (fun j _ => (hRf j).1.le) (Finset.mem_univ ⟨k, hk⟩)
        have hpos_b : 0 ≤ 2 / (u / 2) + 1 := by positivity
        linarith
      have hsub : (Set.Icc (-Rmax) Rmax)ᶜ ⊆ (Set.Icc (-(Rf ⟨k, hk⟩)) (Rf ⟨k, hk⟩))ᶜ := by
        intro x hx hmem
        exact hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hmono := ENNReal.toReal_mono (measure_ne_top (μs k : Measure ℝ) _) (measure_mono hsub)
      exact le_trans hmono (hRf ⟨k, hk⟩).2
    · push Not at hk
      have hsub : (Set.Icc (-Rmax) Rmax)ᶜ ⊆ {x : ℝ | 2 / (u / 2) ≤ |x|} := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
        show 2 / (u / 2) ≤ |x|
        rcases hx with h1 | h2
        · have : Rmax < -x := by linarith
          linarith [neg_le_abs x]
        · linarith [le_abs_self x]
      have hmono := ENNReal.toReal_mono (measure_ne_top (μs k : Measure ℝ) _) (measure_mono hsub)
      exact le_trans hmono (htail_ge k hk)
  calc (μs k : Measure ℝ) (Set.Icc (-Rmax) Rmax)ᶜ
      = ENNReal.ofReal (((μs k : Measure ℝ) (Set.Icc (-Rmax) Rmax)ᶜ).toReal) :=
        (ENNReal.ofReal_toReal (measure_ne_top (μs k : Measure ℝ) _)).symm
    _ ≤ ENNReal.ofReal εr := ENNReal.ofReal_le_ofReal hmeas_le
    _ ≤ ε := hεr_le

/-! ### Universal Compound Poisson distribution -/

/-- Compound Poisson probability measure on `ℝ` with finite Lévy measure `ν`. -/
noncomputable def compoundPoisson (ν : Measure ℝ) : Measure ℝ :=
  let lam := (ν Set.univ).toReal
  if lam = 0 then Measure.dirac 0
  else
    let π := (ENNReal.ofReal lam)⁻¹ • ν
    Measure.sum (fun k : ℕ =>
      ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) • sumMeasure π k)

lemma isProbabilityMeasure_normalized (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : 0 < (ν Set.univ).toReal) :
    IsProbabilityMeasure ((ENNReal.ofReal (ν Set.univ).toReal)⁻¹ • ν) := by
  constructor
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]
  have hne0 : ν Set.univ ≠ 0 := by
    intro h0; rw [h0] at hpos; simp at hpos
  exact ENNReal.inv_mul_cancel hne0 (measure_ne_top ν Set.univ)

lemma tsum_poisson_weights {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) = 1 := by
  have hsumm : Summable (fun k : ℕ => Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) := by
    have h1 : Summable (fun k : ℕ => lam ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial lam
    simpa [mul_div_assoc] using h1.mul_left (Real.exp (-lam))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
  have hval : ∑' k : ℕ, Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) = 1 := by
    simp_rw [mul_div_assoc]
    have hexp : ∑' k : ℕ, lam ^ k / (k.factorial : ℝ) = Real.exp lam := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [tsum_mul_left, hexp, ← Real.exp_add]
    simp
  rw [hval, ENNReal.ofReal_one]

lemma isProbabilityMeasure_compoundPoisson (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (compoundPoisson ν) := by
  unfold compoundPoisson
  dsimp only
  split_ifs with h0
  · infer_instance
  · have hpos : 0 < (ν Set.univ).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    have : IsProbabilityMeasure ((ENNReal.ofReal (ν Set.univ).toReal)⁻¹ • ν) :=
      isProbabilityMeasure_normalized ν hpos
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul]
    have h1 : ∀ k : ℕ, sumMeasure ((ENNReal.ofReal (ν Set.univ).toReal)⁻¹ • ν) k Set.univ = 1 := by
      intro k
      have := isProbabilityMeasure_sumMeasure ((ENNReal.ofReal (ν Set.univ).toReal)⁻¹ • ν) k
      exact measure_univ
    simp_rw [h1, mul_one]
    exact tsum_poisson_weights hpos.le

lemma sumMeasure_Iio_zero (π : Measure ℝ) [IsProbabilityMeasure π]
    (hsupp : π (Set.Iio 0) = 0) (n : ℕ) :
    sumMeasure π n (Set.Iio 0) = 0 := by
  induction n with
  | zero =>
    rw [sumMeasure_zero, Measure.dirac_apply' _ measurableSet_Iio]
    simp
  | succ n ih =>
    have := isProbabilityMeasure_sumMeasure π n
    rw [sumMeasure_succ, Measure.map_apply measurable_prodAdd measurableSet_Iio]
    have hsub : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iio 0 ⊆
        (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0) := by
      intro p hp
      simp only [Set.mem_preimage, Set.mem_Iio] at hp
      by_cases h1 : p.1 < 0
      · exact Or.inl ⟨h1, trivial⟩
      · exact Or.inr ⟨trivial, by show p.2 < 0; linarith⟩
    refine le_antisymm ?_ bot_le
    calc (π.prod (sumMeasure π n)) ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iio 0)
        ≤ (π.prod (sumMeasure π n)) ((Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0)) :=
          measure_mono hsub
      _ ≤ (π.prod (sumMeasure π n)) (Set.Iio 0 ×ˢ Set.univ) +
            (π.prod (sumMeasure π n)) (Set.univ ×ˢ Set.Iio 0) := measure_union_le _ _
      _ = 0 := by
          rw [Measure.prod_prod, Measure.prod_prod, hsupp, ih]
          simp

lemma compoundPoisson_Iio_zero (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) :
    compoundPoisson ν (Set.Iio 0) = 0 := by
  unfold compoundPoisson
  dsimp only
  split_ifs with h0
  · rw [Measure.dirac_apply' _ measurableSet_Iio]; simp
  · have hpos : 0 < (ν Set.univ).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    have : IsProbabilityMeasure ((ENNReal.ofReal (ν Set.univ).toReal)⁻¹ • ν) :=
      isProbabilityMeasure_normalized ν hpos
    have hπsupp : ((ENNReal.ofReal (ν Set.univ).toReal)⁻¹ • ν) (Set.Iio 0) = 0 := by
      simp [hsupp]
    rw [Measure.sum_apply _ measurableSet_Iio]
    simp_rw [Measure.smul_apply, smul_eq_mul, sumMeasure_Iio_zero _ hπsupp, mul_zero]
    simp

lemma integral_exp_neg_compoundPoisson (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s : ℝ, Real.exp (-s * x) ∂(compoundPoisson ν) =
      Real.exp (∫ t : ℝ, (Real.exp (-t * x) - 1) ∂ν) := by
  have : IsProbabilityMeasure (compoundPoisson ν) := isProbabilityMeasure_compoundPoisson ν
  have hcp_supp := compoundPoisson_Iio_zero ν hsupp
  -- Integrability on [0, ∞) since exp(-s * x) ≤ 1 a.e.
  have hbound_ae : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ (Set.Iio 0) = 0 →
      Integrable (fun s : ℝ => Real.exp (-s * x)) μ := by
    intro μ hμ hm0
    refine Integrable.of_bound
      (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * x)).aestronglyMeasurable 1 ?_
    have hae : ∀ᵐ s ∂μ, 0 ≤ s := by
      rw [ae_iff]; convert hm0; ext s; simp
    filter_upwards [hae] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hint_cp := hbound_ae (compoundPoisson ν) hcp_supp
  have hint_ν := hbound_ae ν hsupp
  unfold compoundPoisson at hint_cp ⊢
  dsimp only at hint_cp ⊢
  split_ifs with h0
  · have hν0 : ν = 0 := by
      have h1 : ν Set.univ = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), h0, ENNReal.ofReal_zero]
      exact Measure.measure_univ_eq_zero.mp h1
    rw [hν0, integral_dirac, integral_zero_measure]
    simp
  · have hpos : 0 < (ν Set.univ).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    set lam := (ν Set.univ).toReal with hlam_def
    set π := (ENNReal.ofReal lam)⁻¹ • ν with hπ_def
    have hπP : IsProbabilityMeasure π := isProbabilityMeasure_normalized ν hpos
    have hπsupp : π (Set.Iio 0) = 0 := by simp [π, hsupp]
    rw [if_neg h0] at hint_cp
    have hlhs_ofReal : ENNReal.ofReal (∫ s : ℝ, Real.exp (-s * x) ∂(Measure.sum fun k : ℕ =>
        ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) • sumMeasure π k)) =
        ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-s * x)) ∂(Measure.sum fun k : ℕ =>
        ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) • sumMeasure π k) :=
      ofReal_integral_eq_lintegral_ofReal hint_cp (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [lintegral_sum_measure] at hlhs_ofReal
    have hterm : ∀ k : ℕ,
        ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-s * x))
          ∂(ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) • sumMeasure π k) =
        ENNReal.ofReal (Real.exp (-lam) * (lam * ∫ t : ℝ, Real.exp (-t * x) ∂π) ^ k / (k.factorial : ℝ)) := by
      intro k
      rw [lintegral_smul_measure, smul_eq_mul]
      have hrew : (fun s : ℝ => ENNReal.ofReal (Real.exp (-s * x))) =
          fun s : ℝ => ENNReal.ofReal (Real.exp ((-x) * s)) := by ext s; ring_nf
      rw [hrew, lintegral_exp_sumMeasure π k (-x)]
      have hπ_int : Integrable (fun t : ℝ => Real.exp (-t * x)) π := hbound_ae π hπsupp
      have hπ_eq : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp ((-x) * t)) ∂π =
          ENNReal.ofReal (∫ t : ℝ, Real.exp (-t * x) ∂π) := by
        have hr2 : (fun t : ℝ => ENNReal.ofReal (Real.exp ((-x) * t))) =
            fun t : ℝ => ENNReal.ofReal (Real.exp (-t * x)) := by ext t; ring_nf
        rw [hr2]
        exact (ofReal_integral_eq_lintegral_ofReal hπ_int
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
      rw [hπ_eq]
      have hI0 : 0 ≤ ∫ t : ℝ, Real.exp (-t * x) ∂π := integral_nonneg fun _ => (Real.exp_pos _).le
      rw [← ENNReal.ofReal_pow hI0, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      ring
    simp_rw [hterm] at hlhs_ofReal
    have hI0 : 0 ≤ ∫ t : ℝ, Real.exp (-t * x) ∂π := integral_nonneg fun _ => (Real.exp_pos _).le
    set a := lam * ∫ t : ℝ, Real.exp (-t * x) ∂π with ha_def
    have ha0 : 0 ≤ a := mul_nonneg hpos.le hI0
    have hsumm : Summable (fun k : ℕ => Real.exp (-lam) * a ^ k / (k.factorial : ℝ)) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial a).mul_left (Real.exp (-lam))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm] at hlhs_ofReal
    have htsum_val : ∑' k : ℕ, Real.exp (-lam) * a ^ k / (k.factorial : ℝ) = Real.exp (a - lam) := by
      simp_rw [mul_div_assoc]
      have hexp : ∑' k : ℕ, a ^ k / (k.factorial : ℝ) = Real.exp a := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [tsum_mul_left, hexp, ← Real.exp_add]
      congr 1; ring
    rw [htsum_val] at hlhs_ofReal
    have heq : ∫ s : ℝ, Real.exp (-s * x) ∂(Measure.sum fun k : ℕ =>
        ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) • sumMeasure π k) =
        Real.exp (a - lam) :=
      (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)
        (Real.exp_pos _).le).mp hlhs_ofReal
    rw [heq]
    congr 1
    rw [integral_sub hint_ν (integrable_const (1 : ℝ)), integral_const, smul_eq_mul, mul_one, Measure.real]
    dsimp [a, π]
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
      mul_inv_cancel_left₀ hpos.ne']

lemma charFun_compoundPoisson (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    charFun (compoundPoisson ν) t =
      Complex.exp (∫ x : ℝ, (Complex.exp (↑t * ↑x * Complex.I) - 1) ∂ν) := by
  unfold compoundPoisson
  dsimp only
  split_ifs with h0
  · have hν0 : ν = 0 := by
      have h1 : ν Set.univ = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), h0, ENNReal.ofReal_zero]
      exact Measure.measure_univ_eq_zero.mp h1
    rw [hν0, charFun_apply_real, integral_dirac, integral_zero_measure]
    simp
  · have hpos : 0 < (ν Set.univ).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    set lam := (ν Set.univ).toReal with hlam_def
    set π := (ENNReal.ofReal lam)⁻¹ • ν with hπ_def
    have hπP : IsProbabilityMeasure π := isProbabilityMeasure_normalized ν hpos
    let μk : ℕ → Measure ℝ := fun k =>
      ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) • sumMeasure π k
    let f : ℝ → ℂ := fun x => Complex.exp (↑t * ↑x * Complex.I)
    have hf_cont : Continuous f := by fun_prop
    have hf_norm : ∀ x : ℝ, ‖f x‖ = 1 := fun x => by
      dsimp [f]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    have hsum_int : Integrable f (Measure.sum μk) := by
      have : IsProbabilityMeasure (Measure.sum μk) := by
        have hcp := isProbabilityMeasure_compoundPoisson ν
        unfold compoundPoisson at hcp
        dsimp only at hcp
        rwa [if_neg h0] at hcp
      exact Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => (hf_norm x).le)
    rw [charFun_apply_real]
    change ∫ x : ℝ, f x ∂(Measure.sum μk) = _
    rw [integral_sum_measure hsum_int]
    have hterm : ∀ k : ℕ, ∫ x : ℝ, f x ∂(μk k) =
        ((Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * (charFun π t) ^ k := by
      intro k
      have := isProbabilityMeasure_sumMeasure π k
      dsimp [μk]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
      congr 1
      rw [← charFun_apply_real, charFun_sumMeasure]
    simp_rw [hterm]
    set z : ℂ := (lam : ℂ) * charFun π t with hz_def
    have heq_term : (fun k : ℕ =>
        ((Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * (charFun π t) ^ k) =
        fun k : ℕ => Complex.exp (-(lam : ℂ)) * (z ^ k / (k.factorial : ℂ)) := by
      ext k
      dsimp [z]
      rw [mul_pow, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.ofReal_natCast]
      ring
    have hexpz : ∑' k : ℕ, z ^ k / (k.factorial : ℂ) = Complex.exp z := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [heq_term, tsum_mul_left, hexpz, ← Complex.exp_add]
    congr 1
    have hcf_int : Integrable (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)) ν :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => (hf_norm x).le)
    rw [integral_sub hcf_int (integrable_const (1 : ℂ)), integral_const, Complex.real_smul, mul_one,
      Measure.real]
    dsimp [z, π]
    rw [charFun_apply_real, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
      Complex.real_smul, Complex.ofReal_inv]
    have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hmul_c : (lam : ℂ) * ((lam : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) ∂ν) =
        ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) ∂ν := mul_inv_cancel_left₀ hlam0 _
    rw [hmul_c]
    dsimp [lam]
    ring

end MO166272


namespace MO166272

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open scoped ENNReal NNReal

/-! ### Exact exponential and Laplace characteristic integrals -/

lemma integral_exp_complex_Ioi {c : ℂ} (hc : c.re < 0) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (c * (x : ℂ)) = -(1 / c) := by
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0] at hc; simp at hc
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      have hof := Complex.ofRealCLM.hasDerivAt (x := x)
      simpa using hof.const_mul c
    have h2 := h1.cexp.div_const c
    rwa [mul_div_cancel_right₀ _ hc0] at h2
  have hlim : Tendsto (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun t : ℝ => ‖Complex.exp (c * (t : ℂ))‖) atTop (𝓝 0) := by
      have hrew : (fun t : ℝ => ‖Complex.exp (c * (t : ℂ))‖) = fun t : ℝ => Real.exp (c.re * t) := by
        ext t
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hrew]
      have hneg : Tendsto (fun t : ℝ => (-c.re) * t) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) tendsto_id
      have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hneg
      refine h1.congr fun t => ?_
      simp
    have hzero : Tendsto (fun t : ℝ => Complex.exp (c * (t : ℂ))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    simpa using hzero.div_const c
  have hint : IntegrableOn (fun x : ℝ => Complex.exp (c * (x : ℂ))) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun x : ℝ => Real.exp (c.re * x)) (Set.Ioi 0) volume := by
      have h1 := integrableOn_exp_mul_Ioi hc 0
      exact h1
    refine Integrable.mono' hdom
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (c * (x : ℂ))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hcont : ContinuousWithinAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Set.Ici 0) 0 :=
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (c * (t : ℂ)) / c).continuousWithinAt
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub] at heq
  exact heq

lemma integral_ofReal_complex {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x : ℝ, ((f x : ℝ) : ℂ) ∂μ = ((∫ x : ℝ, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) = a⁻¹ := by
  have hc : (-(a : ℂ)).re < 0 := by simp [ha]
  have h := integral_exp_complex_Ioi hc
  have h1 : (fun x : ℝ => Complex.exp (-(a : ℂ) * (x : ℂ))) =
      fun x : ℝ => ((Real.exp (-a * x) : ℝ) : ℂ) := by
    ext x
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [h1, integral_ofReal_complex] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, one_div, neg_inv, neg_neg, ← Complex.ofReal_inv] at hre
  exact hre

lemma integral_exp_neg_mul_abs {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, Real.exp (-s * |x|) = 2 / s := by
  have hint : Integrable (fun x : ℝ => Real.exp (-s * |x|)) volume := by
    have hsub : (fun x : ℝ => Real.exp (-s * |x|)) = fun x : ℝ => Real.exp (-(|s * x| ^ (1 : ℝ))) := by
      ext x; rw [Real.rpow_one, abs_mul, abs_of_pos hs]; ring_nf
    rw [hsub]
    exact (integrable_exp_neg_rpow zero_lt_one).comp_mul_left' hs.ne'
  rw [← integral_add_compl measurableSet_Ioi hint]
  have hpos : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * |x|) = s⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => Real.exp (-s * x))
      (fun x hx => by dsimp only; rw [abs_of_pos hx.out])]
    exact integral_exp_neg_mul_Ioi hs
  have hneg : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, Real.exp (-s * |x|) = s⁻¹ := by
    rw [Set.compl_Ioi, ← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self]
    have heq : (fun x : ℝ => Set.indicator (Set.Iic (0 : ℝ)) (fun y => Real.exp (-s * |y|)) (-x)) =
        Set.indicator (Set.Ici (0 : ℝ)) (fun y => Real.exp (-s * |y|)) := by
      ext x
      by_cases hx : 0 ≤ x
      · rw [Set.indicator_of_mem (show -x ∈ Set.Iic (0 : ℝ) by simp [hx]),
          Set.indicator_of_mem (show x ∈ Set.Ici (0 : ℝ) from hx), abs_neg]
      · rw [Set.indicator_of_notMem (show -x ∉ Set.Iic (0 : ℝ) by simp [hx]),
          Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) from hx)]
    rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => Real.exp (-s * x))
      (fun x hx => by dsimp only; rw [abs_of_pos hx.out])]
    exact integral_exp_neg_mul_Ioi hs
  rw [hpos, hneg]
  ring

lemma integral_laplace_charFun {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) * ((Real.exp (-s * |x|) : ℝ) : ℂ) =
      (((2 * s) / (s ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  have hint_real : Integrable (fun x : ℝ => Real.exp (-s * |x|)) volume := by
    have hsub : (fun x : ℝ => Real.exp (-s * |x|)) = fun x : ℝ => Real.exp (-(|s * x| ^ (1 : ℝ))) := by
      ext x; rw [Real.rpow_one, abs_mul, abs_of_pos hs]; ring_nf
    rw [hsub]
    exact (integrable_exp_neg_rpow zero_lt_one).comp_mul_left' hs.ne'
  have hint : Integrable (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I) * ((Real.exp (-s * |x|) : ℝ) : ℂ)) volume := by
    refine Integrable.mono' hint_real
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I) * ((Real.exp (-s * |x|) : ℝ) : ℂ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← integral_add_compl measurableSet_Ioi hint]
  have hpos : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (↑t * ↑x * Complex.I) * ((Real.exp (-s * |x|) : ℝ) : ℂ) =
      1 / ((s : ℂ) - (t : ℂ) * Complex.I) := by
    have heq : Set.EqOn (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I) * ((Real.exp (-s * |x|) : ℝ) : ℂ))
        (fun x : ℝ => Complex.exp (((t : ℂ) * Complex.I - (s : ℂ)) * (x : ℂ))) (Set.Ioi 0) := by
      intro x hx
      dsimp only
      rw [abs_of_pos hx.out, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have hre : ((t : ℂ) * Complex.I - (s : ℂ)).re < 0 := by simp [hs]
    rw [integral_exp_complex_Ioi hre]
    have hne : (s : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hne' : (t : ℂ) * Complex.I - (s : ℂ) ≠ 0 := by
      intro h0; apply hne; linear_combination -h0
    rw [one_div, ← inv_neg, one_div]
    congr 1; ring
  have hneg : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, Complex.exp (↑t * ↑x * Complex.I) * ((Real.exp (-s * |x|) : ℝ) : ℂ) =
      1 / ((s : ℂ) + (t : ℂ) * Complex.I) := by
    rw [Set.compl_Ioi, ← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self]
    have heq0 : (fun x : ℝ => Set.indicator (Set.Iic (0 : ℝ))
          (fun y => Complex.exp (↑t * ↑y * Complex.I) * ((Real.exp (-s * |y|) : ℝ) : ℂ)) (-x)) =
        Set.indicator (Set.Ici (0 : ℝ))
          (fun y => Complex.exp (-(↑t * ↑y * Complex.I)) * ((Real.exp (-s * |y|) : ℝ) : ℂ)) := by
      ext x
      by_cases hx : 0 ≤ x
      · rw [Set.indicator_of_mem (show -x ∈ Set.Iic (0 : ℝ) by simp [hx]),
          Set.indicator_of_mem (show x ∈ Set.Ici (0 : ℝ) from hx), abs_neg]
        simp [Complex.ofReal_neg]
      · rw [Set.indicator_of_notMem (show -x ∉ Set.Iic (0 : ℝ) by simp [hx]),
          Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) from hx)]
    rw [heq0, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have heq : Set.EqOn (fun x : ℝ => Complex.exp (-(↑t * ↑x * Complex.I)) * ((Real.exp (-s * |x|) : ℝ) : ℂ))
        (fun x : ℝ => Complex.exp ((-(t : ℂ) * Complex.I - (s : ℂ)) * (x : ℂ))) (Set.Ioi 0) := by
      intro x hx
      dsimp only
      rw [abs_of_pos hx.out, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have hre : (-(t : ℂ) * Complex.I - (s : ℂ)).re < 0 := by simp [hs]
    rw [integral_exp_complex_Ioi hre]
    have hne : (s : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hne' : -(t : ℂ) * Complex.I - (s : ℂ) ≠ 0 := by
      intro h0; apply hne; linear_combination -h0
    rw [one_div, ← inv_neg, one_div]
    congr 1; ring
  rw [hpos, hneg]
  have hne1 : (s : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hne2 : (s : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hne3 : ((s : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by
    have hpos_r : (0 : ℝ) < s ^ 2 + t ^ 2 := by positivity
    exact_mod_cast hpos_r.ne'
  push_cast
  field_simp [hne1, hne2, hne3]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI]
  ring

lemma Z_one : Z 1 = 2 := by
  unfold Z
  have h : (fun x : ℝ => Real.exp (-(|x| ^ (1 : ℝ)))) = fun x : ℝ => Real.exp (-1 * |x|) := by
    ext x; rw [Real.rpow_one]; ring_nf
  rw [h, integral_exp_neg_mul_abs zero_lt_one]
  norm_num

/-! ### Frullani Tonelli integral for `x ^ p` (`0 < p < 1`) -/

lemma lintegral_one_sub_exp_mul_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-s * x)) * s ^ (-1 - p)) =
      ENNReal.ofReal ((Real.Gamma (1 - p) / p) * x ^ p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hGpos : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos h1p
  -- Inner FTC identity: 1 - exp(-s * x) = ∫ u in Ioo 0 x, s * exp(-s * u)
  have hftc : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal ((1 - Real.exp (-s * x)) * s ^ (-1 - p)) =
        ∫⁻ u in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (Real.exp (-s * u) * s ^ (-p)) := by
    intro s hs
    have hint_u : IntegrableOn (fun u : ℝ => Real.exp (-s * u) * s ^ (-p)) (Set.Ioo 0 x) volume :=
      (by fun_prop : Continuous fun u : ℝ => Real.exp (-s * u) * s ^ (-p)).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u
      (Filter.Eventually.of_forall fun _ => by positivity)]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun v : ℝ => -(Real.exp (-s * v) * s ^ (-1 - p)))
          (Real.exp (-s * u) * s ^ (-p)) u := by
      intro u _
      have h1 : HasDerivAt (fun v : ℝ => -s * v) (-s) u := by
        simpa using (hasDerivAt_id u).const_mul (-s)
      have h2 := (h1.exp.mul_const (s ^ (-1 - p))).neg
      have hsp : s * s ^ (-1 - p) = s ^ (-p) := by
        calc s * s ^ (-1 - p) = s ^ (1 : ℝ) * s ^ (-1 - p) := by rw [Real.rpow_one]
          _ = s ^ (1 + (-1 - p)) := (Real.rpow_add hs _ _).symm
          _ = s ^ (-p) := by congr 1; ring
      have hder : -(Real.exp (-s * u) * -s * s ^ (-1 - p)) = Real.exp (-s * u) * s ^ (-p) := by
        linear_combination Real.exp (-s * u) * hsp
      rwa [hder] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u : ℝ => Real.exp (-s * u) * s ^ (-p)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero, one_mul]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hftc]
  have hmeas_2d : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (Real.exp (-q.1 * q.2) * q.1 ^ (-p))) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact (Real.continuous_exp.measurable.comp ((measurable_fst.neg).mul measurable_snd)).mul
      (measurable_fst.pow_const (-p))
  rw [lintegral_lintegral_swap hmeas_2d.aemeasurable]
  -- Evaluate inner integral over s ∈ Ioi 0: ∫⁻ s, exp(-s * u) * s^(-p) = ofReal (Gamma(1-p) * u^(p-1))
  have hinner : ∀ u ∈ Set.Ioo (0 : ℝ) x,
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * u) * s ^ (-p)) =
        ENNReal.ofReal (Real.Gamma (1 - p) * u ^ (p - 1)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hgamma_int : IntegrableOn (fun r : ℝ => Real.exp (-r) * r ^ (-p)) (Set.Ioi 0) volume := by
      have hG := Real.Gamma_eq_integral h1p
      -- Direct integrability on (0, 1] and (1, ∞)
      have h1 : IntegrableOn (fun r : ℝ => Real.exp (-r) * r ^ (-p)) (Set.Ioc 0 1) volume := by
        have hr : IntegrableOn (fun r : ℝ => r ^ (-p)) (Set.Ioc 0 1) volume :=
          (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith : -1 < -p)).1
        refine Integrable.mono' hr
          ((Real.continuous_exp.measurable.comp measurable_neg).mul (measurable_id.pow_const (-p))).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun r hr => ?_))
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.1.le _))]
        have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr.1])
        exact mul_le_of_le_one_left (Real.rpow_nonneg hr.1.le _) hexp
      have h2 : IntegrableOn (fun r : ℝ => Real.exp (-r) * r ^ (-p)) (Set.Ioi 1) volume := by
        have hexp : IntegrableOn (fun r : ℝ => Real.exp (-1 * r)) (Set.Ioi 1) volume :=
          integrableOn_exp_mul_Ioi (by norm_num) 1
        refine Integrable.mono' hexp
          ((Real.continuous_exp.measurable.comp measurable_neg).mul (measurable_id.pow_const (-p))).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr => ?_))
        have hr1 : (1 : ℝ) < r := hr
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _))]
        have hrp : r ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1.le (by linarith)
        have heq : Real.exp (-1 * r) = Real.exp (-r) := by ring_nf
        rw [heq]
        exact mul_le_of_le_one_right (Real.exp_pos _).le hrp
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
        ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hr; by_cases hle : r ≤ 1 <;> [exact Or.inl ⟨hr, hle⟩; exact Or.inr (lt_of_not_ge hle)]
        · rintro (⟨hr, _⟩ | hr) <;> linarith
      rw [hunion]
      exact h1.union h2
    -- Change of variable s ↦ u * s on Ioi 0
    have hcomp : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * u) * s ^ (-p) =
        Real.Gamma (1 - p) * u ^ (p - 1) := by
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi (fun r : ℝ => Real.exp (-r) * r ^ (-p)) 0 hu0
      simp only [mul_zero] at hsub
      have hG : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) * r ^ (-p) = Real.Gamma (1 - p) := by
        rw [Real.Gamma_eq_integral h1p]
        congr 1; ext r; congr 2; ring
      rw [hG] at hsub
      have hrew : Set.EqOn (fun s : ℝ => Real.exp (-s * u) * s ^ (-p))
          (fun s : ℝ => u ^ p * (Real.exp (-(u * s)) * (u * s) ^ (-p))) (Set.Ioi 0) := by
        intro s hs
        dsimp only
        rw [Real.mul_rpow hu0.le hs.out.le]
        have hmul : u ^ p * u ^ (-p) = 1 := by
          rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
        have heq : Real.exp (-s * u) = Real.exp (-(u * s)) := by ring_nf
        rw [heq]
        linear_combination -(Real.exp (-(u * s)) * s ^ (-p)) * hmul
      rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, hsub, smul_eq_mul]
      have hpow : u ^ p * u⁻¹ = u ^ (p - 1) := by
        rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]; congr 1
      calc u ^ p * (u⁻¹ * Real.Gamma (1 - p))
          = Real.Gamma (1 - p) * (u ^ p * u⁻¹) := by ring
        _ = Real.Gamma (1 - p) * u ^ (p - 1) := by rw [hpow]
    have hint_s : IntegrableOn (fun s : ℝ => Real.exp (-s * u) * s ^ (-p)) (Set.Ioi 0) volume := by
      have hrew : Set.EqOn (fun s : ℝ => Real.exp (-s * u) * s ^ (-p))
          (fun s : ℝ => u ^ p * (Real.exp (-(u * s)) * (u * s) ^ (-p))) (Set.Ioi 0) := by
        intro s hs
        dsimp only
        rw [Real.mul_rpow hu0.le hs.out.le]
        have hmul : u ^ p * u ^ (-p) = 1 := by
          rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
        have heq : Real.exp (-s * u) = Real.exp (-(u * s)) := by ring_nf
        rw [heq]
        linear_combination -(Real.exp (-(u * s)) * s ^ (-p)) * hmul
      refine IntegrableOn.congr_fun ?_ hrew.symm measurableSet_Ioi
      have h2 : IntegrableOn (fun s : ℝ => Real.exp (-(u * s)) * (u * s) ^ (-p)) (Set.Ioi 0) volume := by
        have hind : Integrable (Set.indicator (Set.Ioi 0) (fun r : ℝ => Real.exp (-r) * r ^ (-p))) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr hgamma_int
        have hcomp_ind := hind.comp_mul_left' hu0.ne'
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine hcomp_ind.congr (Filter.Eventually.of_forall fun s => ?_)
        dsimp only [Function.comp_def]
        by_cases hs : 0 < s
        · rw [Set.indicator_of_mem (show u * s ∈ Set.Ioi (0 : ℝ) from mul_pos hu0 hs),
            Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs)]
        · rw [Set.indicator_of_notMem (show u * s ∉ Set.Ioi (0 : ℝ) from fun h => hs ((mul_pos_iff_of_pos_left hu0).mp h)),
            Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from hs)]
      exact h2.const_mul (u ^ p)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs =>
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.out.le _))),
      hcomp]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hint_u2 : IntegrableOn (fun u : ℝ => Real.Gamma (1 - p) * u ^ (p - 1)) (Set.Ioo 0 x) volume := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (p - 1)) (Set.Ioo 0 x) volume := by
      have hi := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := x) (by linarith : -1 < p - 1)).1
      exact hi.mono_set Set.Ioo_subset_Ioc_self
    exact h1.const_mul (Real.Gamma (1 - p))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_u2
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu =>
      mul_nonneg hGpos.le (Real.rpow_nonneg hu.1.le _)))]
  congr 1
  rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx, integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  have hp_add : p - 1 + 1 = p := by ring
  rw [hp_add, Real.zero_rpow hp0.ne', sub_zero]
  ring

lemma integral_one_sub_exp_mul_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun s : ℝ => (1 - Real.exp (-s * x)) * s ^ (-1 - p)) (Set.Ioi 0) volume ∧
    ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-s * x)) * s ^ (-1 - p) =
      (Real.Gamma (1 - p) / p) * x ^ p := by
  have hlint := lintegral_one_sub_exp_mul_rpow hp0 hp1 hx
  have hnonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-s * x)) * s ^ (-1 - p) := by
    intro s hs
    have h1 : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.out])
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hs.out.le _)
  have hint : IntegrableOn (fun s : ℝ => (1 - Real.exp (-s * x)) * s ^ (-1 - p)) (Set.Ioi 0) volume := by
    refine ⟨((continuous_const.sub (Real.continuous_exp.comp (continuous_neg.mul continuous_const))).measurable.mul
      (measurable_id.pow_const (-1 - p))).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖(1 - Real.exp (-s * x)) * s ^ (-1 - p)‖ₑ =
          ENNReal.ofReal ((1 - Real.exp (-s * x)) * s ^ (-1 - p)) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs =>
        Real.enorm_eq_ofReal (hnonneg s hs))
    rw [lintegral_congr_ae hae, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hnonneg))
  rw [hlint] at hof
  have hpos_r : 0 ≤ (Real.Gamma (1 - p) / p) * x ^ p :=
    mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hp1)).le hp0.le) (Real.rpow_nonneg hx p)
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi hnonneg) hpos_r).mp hof

/-! ### Construction of positive `p`-stable probability measure (`0 < p < 1`) -/

lemma exists_positive_stable_measure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Set.Iic 0) = 0 ∧
      ∀ x : ℝ, 0 ≤ x → ∫ s : ℝ, Real.exp (-s * x) ∂ρ = Real.exp (-(x ^ p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hGpos : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos h1p
  let c : ℝ := p / Real.Gamma (1 - p)
  have hc_pos : 0 < c := div_pos hp0 hGpos
  -- Truncated Lévy measures ν_m on [1/(m+1), ∞)
  let eps : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have heps_pos : ∀ m : ℕ, 0 < eps m := fun m => by dsimp [eps]; positivity
  let ν : ℕ → Measure ℝ := fun m =>
    (volume.restrict (Set.Ici (eps m))).withDensity (fun s => ENNReal.ofReal (c * s ^ (-1 - p)))
  have hν_fin : ∀ m : ℕ, IsFiniteMeasure (ν m) := by
    intro m
    constructor
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint_r : IntegrableOn (fun s : ℝ => c * s ^ (-1 - p)) (Set.Ici (eps m)) volume := by
      have h1 := integrableOn_Ioi_rpow_of_lt (a := -1 - p) (c := eps m) (by linarith) (heps_pos m)
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      exact h1.const_mul c
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
      ((ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall fun s hs =>
        mul_nonneg hc_pos.le (Real.rpow_nonneg (le_trans (heps_pos m).le hs) _)))]
    exact ENNReal.ofReal_lt_top
  have hν_supp : ∀ m : ℕ, ν m (Set.Iio 0) = 0 := by
    intro m
    dsimp [ν]
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hemp : Set.Iio (0 : ℝ) ∩ Set.Ici (eps m) = ∅ := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hs; linarith [heps_pos m]
    rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
  let ρm : ℕ → ProbabilityMeasure ℝ := fun m =>
    have := hν_fin m
    ⟨compoundPoisson (ν m), isProbabilityMeasure_compoundPoisson (ν m)⟩
  have hρm_supp : ∀ m : ℕ, (ρm m : Measure ℝ) (Set.Iio 0) = 0 := fun m => by
    have := hν_fin m
    exact compoundPoisson_Iio_zero (ν m) (hν_supp m)
  -- Compute Laplace transform of ρm m
  have hρm_lap : ∀ m : ℕ, ∀ x : ℝ, 0 ≤ x →
      ∫ s : ℝ, Real.exp (-s * x) ∂(ρm m : Measure ℝ) =
        Real.exp (-c * ∫ t in Set.Ioi (eps m), (1 - Real.exp (-t * x)) * t ^ (-1 - p)) := by
    intro m x hx
    have := hν_fin m
    change ∫ s : ℝ, Real.exp (-s * x) ∂(compoundPoisson (ν m)) = _
    rw [integral_exp_neg_compoundPoisson (ν m) (hν_supp m) hx]
    congr 1
    dsimp [ν]
    have hmeas_d : Measurable (fun t : ℝ => ENNReal.ofReal (c * t ^ (-1 - p))) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (measurable_id.pow_const (-1 - p)))
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hcongr : Set.EqOn
        (fun t : ℝ => (ENNReal.ofReal (c * t ^ (-1 - p))).toReal • (Real.exp (-t * x) - 1))
        (fun t : ℝ => (-c) * ((1 - Real.exp (-t * x)) * t ^ (-1 - p))) (Set.Ioi (eps m)) := by
      intro t ht
      have ht0 : 0 < t := lt_trans (heps_pos m) ht
      dsimp only
      rw [ENNReal.toReal_ofReal (mul_nonneg hc_pos.le (Real.rpow_nonneg ht0.le _)), smul_eq_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  -- Pointwise convergence of Laplace transforms to exp(-x^p)
  have hρm_tendsto : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun m : ℕ => ∫ s : ℝ, Real.exp (-s * x) ∂(ρm m : Measure ℝ))
        atTop (𝓝 (Real.exp (-(x ^ p)))) := by
    intro x hx
    have hint_all := (integral_one_sub_exp_mul_rpow hp0 hp1 hx).1
    have hval_all := (integral_one_sub_exp_mul_rpow hp0 hp1 hx).2
    have hlim_int : Tendsto
        (fun m : ℕ => ∫ t in Set.Ioi (eps m), (1 - Real.exp (-t * x)) * t ^ (-1 - p))
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * x)) * t ^ (-1 - p))) := by
      have hrew : ∀ m : ℕ, ∫ t in Set.Ioi (eps m), (1 - Real.exp (-t * x)) * t ^ (-1 - p) =
          ∫ t in Set.Ioi (0 : ℝ),
            Set.indicator (Set.Ioi (eps m)) (fun t => (1 - Real.exp (-t * x)) * t ^ (-1 - p)) t := by
        intro m
        rw [setIntegral_indicator measurableSet_Ioi]
        congr 1
        rw [Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (heps_pos m).le)]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence
        (fun t => (1 - Real.exp (-t * x)) * t ^ (-1 - p)) ?_ hint_all ?_ ?_
      · intro m
        exact (((continuous_const.sub (Real.continuous_exp.comp (continuous_neg.mul continuous_const))).measurable.mul
          (measurable_id.pow_const (-1 - p))).indicator measurableSet_Ioi).aestronglyMeasurable
      · intro m
        exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => by
          have hnn : 0 ≤ (1 - Real.exp (-t * x)) * t ^ (-1 - p) :=
            mul_nonneg (by linarith [Real.exp_le_one_iff.mpr (show -t * x ≤ 0 by nlinarith [ht.out])])
              (Real.rpow_nonneg ht.out.le _)
          by_cases hmem : t ∈ Set.Ioi (eps m)
          · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hnn]
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hnn)
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => by
          have h0 : 0 < t := ht
          obtain ⟨M, hM⟩ := exists_nat_gt (1 / t)
          refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨M, fun m hm => ?_⟩)
          have hlt : eps m < t := by
            dsimp [eps]
            rw [div_lt_iff₀ (by positivity)]
            have hm1 : 1 / t < (m : ℝ) + 1 := by
              have : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
              linarith
            have := (div_lt_iff₀ h0).mp hm1
            linarith
          dsimp only
          exact (Set.indicator_of_mem (show t ∈ Set.Ioi (eps m) from hlt)
            (fun t => (1 - Real.exp (-t * x)) * t ^ (-1 - p))).symm)
    have hlim_exp := (Real.continuous_exp.continuousAt.tendsto).comp (hlim_int.const_mul (-c))
    have hval_c : -c * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * x)) * t ^ (-1 - p) = -(x ^ p) := by
      rw [hval_all]; dsimp [c]; field_simp [hp0.ne', hGpos.ne']
    rw [hval_c] at hlim_exp
    exact hlim_exp.congr fun m => (hρm_lap m x hx).symm
  -- Tightness of ρm
  have htight : IsTightMeasureSet (Set.range (fun m => (ρm m : Measure ℝ))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεtop : ε = ⊤
    · exact ⟨Set.Icc 0 1, isCompact_Icc, fun _ _ => by simp [hεtop]⟩
    let εr : ℝ := min 1 ε.toReal
    have hεr_pos : 0 < εr := lt_min zero_lt_one (ENNReal.toReal_pos hε.ne' hεtop)
    have hεr_le : ENNReal.ofReal εr ≤ ε :=
      le_trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)) (ENNReal.ofReal_toReal hεtop).le
    -- Pick R > 0 such that (1 - exp(-R^(-p))) / (1 - exp(-1)) ≤ εr
    have he1 : (0 : ℝ) < 1 - Real.exp (-1) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hlimR : Tendsto (fun R : ℝ => (1 - Real.exp (-(R ^ (-p)))) / (1 - Real.exp (-1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => -(R ^ (-p))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hp0).neg
      have h2 : Tendsto (fun R : ℝ => 1 - Real.exp (-(R ^ (-p)))) atTop (𝓝 0) := by
        have h2' := (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.continuous_exp.continuousAt.tendsto.comp h1)
        simpa using h2'
      simpa using h2.div_const (1 - Real.exp (-1))
    obtain ⟨R, hR1, hRpos⟩ := ((hlimR.eventually (gt_mem_nhds hεr_pos)).and (eventually_gt_atTop (1 : ℝ))).exists
    refine ⟨Set.Icc 0 R, isCompact_Icc, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hcompl_eq : (ρm m : Measure ℝ) (Set.Icc 0 R)ᶜ = (ρm m : Measure ℝ) (Set.Ioi R) := by
      have hset : (Set.Icc (0 : ℝ) R)ᶜ = Set.Iio 0 ∪ Set.Ioi R := by
        ext s; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
        constructor
        · intro h; by_cases h0 : s < 0; exact Or.inl h0; exact Or.inr (lt_of_not_ge fun hle => h ⟨le_of_not_gt h0, hle⟩)
        · rintro (h0 | hR) ⟨ha, hb⟩ <;> linarith
      rw [hset, measure_union (Set.disjoint_left.mpr fun s hs1 hs2 => by
        simp only [Set.mem_Iio, Set.mem_Ioi] at hs1 hs2; linarith) measurableSet_Ioi, hρm_supp m, zero_add]
    rw [hcompl_eq]
    have hmarkov : ((ρm m : Measure ℝ) (Set.Ioi R)).toReal ≤
        (1 - Real.exp (-(R ^ (-p)))) / (1 - Real.exp (-1)) := by
      have hR0 : 0 < R := by linarith
      have hint_e : Integrable (fun s : ℝ => 1 - Real.exp (-s * R⁻¹)) (ρm m : Measure ℝ) := by
        refine (integrable_const (1 : ℝ)).sub (Integrable.of_bound
          (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * R⁻¹)).aestronglyMeasurable 1 ?_)
        have hae : ∀ᵐ s ∂(ρm m : Measure ℝ), 0 ≤ s := by
          rw [ae_iff]; convert hρm_supp m; ext s; simp
        filter_upwards [hae] with s hs
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr hR0])
      have hind_le : ∀ᵐ s ∂(ρm m : Measure ℝ),
          Set.indicator (Set.Ioi R) (fun _ => 1 - Real.exp (-1)) s ≤ 1 - Real.exp (-s * R⁻¹) := by
        have hae : ∀ᵐ s ∂(ρm m : Measure ℝ), 0 ≤ s := by
          rw [ae_iff]; convert hρm_supp m; ext s; simp
        filter_upwards [hae] with s hs
        by_cases hmem : s ∈ Set.Ioi R
        · rw [Set.indicator_of_mem hmem]
          have hsr : -s * R⁻¹ ≤ -1 := by
            have h1 : 1 ≤ s * R⁻¹ := by rw [← div_eq_mul_inv, one_le_div hR0]; exact hmem.out.le
            linarith
          linarith [Real.exp_le_exp.mpr hsr]
        · rw [Set.indicator_of_notMem hmem]
          linarith [Real.exp_le_one_iff.mpr (show -s * R⁻¹ ≤ 0 by nlinarith [inv_pos.mpr hR0])]
      have hmono := integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi) hint_e hind_le
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, Measure.real] at hmono
      have hsub_int : ∫ s : ℝ, (1 - Real.exp (-s * R⁻¹)) ∂(ρm m : Measure ℝ) =
          1 - Real.exp (-c * ∫ t in Set.Ioi (eps m), (1 - Real.exp (-t * R⁻¹)) * t ^ (-1 - p)) := by
        have hint_exp : Integrable (fun s : ℝ => Real.exp (-s * R⁻¹)) (ρm m : Measure ℝ) :=
          ((integrable_const (1 : ℝ)).sub hint_e).congr
            (Filter.Eventually.of_forall fun s => by dsimp only [Pi.sub_apply]; ring)
        rw [integral_sub (integrable_const (1 : ℝ)) hint_exp, integral_const, hρm_lap m R⁻¹ (by positivity)]
        simp
      rw [hsub_int] at hmono
      have hint_le_all : ∫ t in Set.Ioi (eps m), (1 - Real.exp (-t * R⁻¹)) * t ^ (-1 - p) ≤
          (Real.Gamma (1 - p) / p) * (R⁻¹) ^ p := by
        rw [← (integral_one_sub_exp_mul_rpow hp0 hp1 (by positivity : (0 : ℝ) ≤ R⁻¹)).2]
        exact setIntegral_mono_set (integral_one_sub_exp_mul_rpow hp0 hp1 (by positivity)).1
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
            mul_nonneg (by linarith [Real.exp_le_one_iff.mpr (show -t * R⁻¹ ≤ 0 by nlinarith [ht.out, inv_pos.mpr hR0])])
              (Real.rpow_nonneg ht.out.le _)))
          (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi (heps_pos m).le))
      have hexp_ge : Real.exp (-(R ^ (-p))) ≤
          Real.exp (-c * ∫ t in Set.Ioi (eps m), (1 - Real.exp (-t * R⁻¹)) * t ^ (-1 - p)) := by
        apply Real.exp_le_exp.mpr
        have hmul : c * ∫ t in Set.Ioi (eps m), (1 - Real.exp (-t * R⁻¹)) * t ^ (-1 - p) ≤ (R⁻¹) ^ p := by
          calc c * ∫ t in Set.Ioi (eps m), (1 - Real.exp (-t * R⁻¹)) * t ^ (-1 - p)
              ≤ c * ((Real.Gamma (1 - p) / p) * (R⁻¹) ^ p) := mul_le_mul_of_nonneg_left hint_le_all hc_pos.le
            _ = (R⁻¹) ^ p := by dsimp [c]; field_simp [hp0.ne', hGpos.ne']
        rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le] at hmul
        linarith
      rw [le_div_iff₀ he1]
      linarith
    calc (ρm m : Measure ℝ) (Set.Ioi R)
        = ENNReal.ofReal (((ρm m : Measure ℝ) (Set.Ioi R)).toReal) :=
          (ENNReal.ofReal_toReal (measure_ne_top (ρm m : Measure ℝ) _)).symm
      _ ≤ ENNReal.ofReal εr := ENNReal.ofReal_le_ofReal (le_trans hmarkov hR1.le)
      _ ≤ ε := hεr_le
  -- Extract Prokhorov cluster point ρ
  obtain ⟨ρ, hρ_cl⟩ := exists_clusterPt_of_isTight ρm htight
  -- Verify ρ (Iio 0) = 0
  have hρ_Iio : (ρ : Measure ℝ) (Set.Iio 0) = 0 := by
    let g : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun s => min 1 (max (-s) 0), by fun_prop⟩ 1 (fun a b => by
        rw [Real.dist_eq]
        dsimp only [ContinuousMap.coe_mk]
        have h1 : 0 ≤ min (1 : ℝ) (max (-a) 0) := le_min zero_le_one (le_max_right _ _)
        have h2 : min (1 : ℝ) (max (-a) 0) ≤ 1 := min_le_left _ _
        have h3 : 0 ≤ min (1 : ℝ) (max (-b) 0) := le_min zero_le_one (le_max_right _ _)
        have h4 : min (1 : ℝ) (max (-b) 0) ≤ 1 := min_le_left _ _
        rw [abs_le]; constructor <;> linarith)
    have hg_zero : ∀ m : ℕ, ∫ s : ℝ, g s ∂(ρm m : Measure ℝ) = 0 := by
      intro m
      have hae : ∀ᵐ s ∂(ρm m : Measure ℝ), g s = 0 := by
        have hnn : ∀ᵐ s ∂(ρm m : Measure ℝ), 0 ≤ s := by
          rw [ae_iff]; convert hρm_supp m; ext s; simp
        filter_upwards [hnn] with s hs
        change min (1 : ℝ) (max (-s) 0) = 0
        rw [max_eq_right (by linarith), min_eq_right zero_le_one]
      rw [integral_congr_ae hae, integral_zero]
    have hρ_g0 : ∫ s : ℝ, g s ∂(ρ : Measure ℝ) = 0 :=
      integral_eq_of_clusterPt ρm ρ hρ_cl g 0 (by simp [hg_zero])
    have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s => le_min zero_le_one (le_max_right _ _)
    have hg_int : Integrable (fun s => g s) (ρ : Measure ℝ) := g.integrable (ρ : Measure ℝ)
    have hae0 : ∀ᵐ s ∂(ρ : Measure ℝ), g s = 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hρ_g0
    have hsub : Set.Iio (0 : ℝ) ⊆ {s : ℝ | g s ≠ 0} := by
      intro s hs
      show min (1 : ℝ) (max (-s) 0) ≠ 0
      have hpos : 0 < min (1 : ℝ) (max (-s) 0) :=
        lt_min zero_lt_one (lt_of_lt_of_le (neg_pos.mpr hs) (le_max_left _ _))
      exact hpos.ne'
    exact measure_mono_null hsub (ae_iff.mp hae0)
  -- Verify Laplace transform of ρ
  have hρ_lap : ∀ x : ℝ, 0 ≤ x → ∫ s : ℝ, Real.exp (-s * x) ∂(ρ : Measure ℝ) = Real.exp (-(x ^ p)) := by
    intro x hx
    let fx : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun s => Real.exp (-(max s 0) * x), by fun_prop⟩ 1 (fun a b => by
        rw [Real.dist_eq]
        dsimp only [ContinuousMap.coe_mk]
        have h1 : 0 ≤ Real.exp (-(max a 0) * x) := (Real.exp_pos _).le
        have h2 : Real.exp (-(max a 0) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [le_max_right a 0])
        have h3 : 0 ≤ Real.exp (-(max b 0) * x) := (Real.exp_pos _).le
        have h4 : Real.exp (-(max b 0) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [le_max_right b 0])
        rw [abs_le]; constructor <;> linarith)
    have hfx_m : ∀ m : ℕ, ∫ s : ℝ, fx s ∂(ρm m : Measure ℝ) = ∫ s : ℝ, Real.exp (-s * x) ∂(ρm m : Measure ℝ) := by
      intro m
      apply integral_congr_ae
      have hnn : ∀ᵐ s ∂(ρm m : Measure ℝ), 0 ≤ s := by
        rw [ae_iff]; convert hρm_supp m; ext s; simp
      filter_upwards [hnn] with s hs
      change Real.exp (-(max s 0) * x) = Real.exp (-s * x)
      rw [max_eq_left hs]
    have hfx_lim : Tendsto (fun m : ℕ => ∫ s : ℝ, fx s ∂(ρm m : Measure ℝ)) atTop (𝓝 (Real.exp (-(x ^ p)))) :=
      (hρm_tendsto x hx).congr fun m => (hfx_m m).symm
    have hfx_ρ := integral_eq_of_clusterPt ρm ρ hρ_cl fx (Real.exp (-(x ^ p))) hfx_lim
    have hcongr : ∫ s : ℝ, fx s ∂(ρ : Measure ℝ) = ∫ s : ℝ, Real.exp (-s * x) ∂(ρ : Measure ℝ) := by
      apply integral_congr_ae
      have hnn : ∀ᵐ s ∂(ρ : Measure ℝ), 0 ≤ s := by
        rw [ae_iff]; convert hρ_Iio; ext s; simp
      filter_upwards [hnn] with s hs
      change Real.exp (-(max s 0) * x) = Real.exp (-s * x)
      rw [max_eq_left hs]
    rw [← hcongr, hfx_ρ]
  -- Verify ρ {0} = 0
  have hρ_zero : (ρ : Measure ℝ) {0} = 0 := by
    have hle : ∀ x : ℝ, 0 ≤ x → ((ρ : Measure ℝ) {0}).toReal ≤ Real.exp (-(x ^ p)) := by
      intro x hx
      have hint_e : Integrable (fun s : ℝ => Real.exp (-s * x)) (ρ : Measure ℝ) := by
        refine Integrable.of_bound (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * x)).aestronglyMeasurable 1 ?_
        have hnn : ∀ᵐ s ∂(ρ : Measure ℝ), 0 ≤ s := by
          rw [ae_iff]; convert hρ_Iio; ext s; simp
        filter_upwards [hnn] with s hs
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hind : ∫ s : ℝ, Set.indicator {0} (fun _ => (1 : ℝ)) s ∂(ρ : Measure ℝ) ≤
          ∫ s : ℝ, Real.exp (-s * x) ∂(ρ : Measure ℝ) := by
        apply integral_mono ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)) hint_e
        intro s
        by_cases hs : s = 0
        · rw [hs, Set.indicator_of_mem (Set.mem_singleton 0)]; simp
        · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hs)]; exact (Real.exp_pos _).le
      rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, hρ_lap x hx] at hind
      exact hind
    have hlim0 : Tendsto (fun x : ℝ => Real.exp (-(x ^ p))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop hp0)
    have htoReal0 : ((ρ : Measure ℝ) {0}).toReal ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Filter.eventually_atTop.mpr ⟨0, hle⟩)
    have htoReal_eq : ((ρ : Measure ℝ) {0}).toReal = 0 := le_antisymm htoReal0 ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ρ : Measure ℝ) {0}), htoReal_eq, ENNReal.ofReal_zero]
  have hρ_Iic : (ρ : Measure ℝ) (Set.Iic 0) = 0 := by
    have hunion : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := Set.Iio_union_right.symm
    rw [hunion, measure_union (by simp) (measurableSet_singleton 0), hρ_Iio, hρ_zero, add_zero]
  exact ⟨(ρ : Measure ℝ), ρ.prop, hρ_Iic, hρ_lap⟩

/-! ### Unified Laplace-mixture representation for all `0 < p ≤ 1` -/

theorem exists_laplaceMixture_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Set.Iic 0) = 0 ∧
      ∀ t : ℝ, charFun (OMA.S_mo_166272.law p) t =
        ∫ u : ℝ, (((1 / (1 + u * t ^ 2) : ℝ) : ℂ)) ∂σ := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · -- p = 1: Laplace distribution with σ = dirac 1
    refine ⟨Measure.dirac 1, inferInstance, ?_, fun t => ?_⟩
    · rw [Measure.dirac_apply' _ measurableSet_Iic]; simp
    · rw [integral_dirac, charFun_apply_real, law_eq_withDensity_ofReal zero_lt_one, Z_one,
        integral_withDensity_eq_integral_toReal_smul (by
          rw [← Z_one]; exact measurable_density_ofReal zero_lt_one)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hfn : (fun x : ℝ => (ENNReal.ofReal (Real.exp (-(|x| ^ (1 : ℝ))) / 2)).toReal •
          Complex.exp (↑t * ↑x * Complex.I)) =
          fun x : ℝ => ((1 / 2 : ℝ) : ℂ) * (Complex.exp (↑t * ↑x * Complex.I) * ((Real.exp (-1 * |x|) : ℝ) : ℂ)) := by
        ext x
        rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Real.rpow_one]
        have h1 : Real.exp (-1 * |x|) = Real.exp (-|x|) := by ring_nf
        rw [h1]
        push_cast
        ring
      rw [hfn, integral_const_mul, integral_laplace_charFun zero_lt_one t]
      push_cast
      have hne : (1 + (t : ℂ) ^ 2) ≠ 0 := by
        have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
        exact_mod_cast hpos.ne'
      field_simp [hne]
  · -- 0 < p < 1: positive p-stable mixture of Laplace distributions
    obtain ⟨ρ, hρP, hρ_Iic, hρ_lap⟩ := exists_positive_stable_measure hp0 hp_lt
    have : IsProbabilityMeasure ρ := hρP
    have hρ_pos_ae : ∀ᵐ s ∂ρ, 0 < s := by
      rw [ae_iff]; convert hρ_Iic; ext s; simp
    -- Step 1: Tonelli gives ∫⁻ s, ofReal (2 / (Z p * s)) ∂ρ = 1
    have hnorm_rho : ∫⁻ s : ℝ, ENNReal.ofReal (2 / (Z p * s)) ∂ρ = 1 := by
      have hZ_lint : ENNReal.ofReal (Z p) =
          ∫⁻ x : ℝ, (∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-s * |x|)) ∂ρ) := by
        rw [← lintegral_kernel_eq hp0]
        unfold OMA.S_mo_166272.kernel
        congr 1; ext x
        have hint_s : Integrable (fun s : ℝ => Real.exp (-s * |x|)) ρ := by
          refine Integrable.of_bound (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * |x|)).aestronglyMeasurable 1 ?_
          filter_upwards [hρ_pos_ae] with s hs
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
        rw [← ofReal_integral_eq_lintegral_ofReal hint_s (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
          hρ_lap |x| (abs_nonneg x)]
        rfl
      have hmeas2 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (Real.exp (-q.2 * |q.1|))) := by fun_prop
      rw [lintegral_lintegral_swap hmeas2.aemeasurable] at hZ_lint
      have hinner_x : ∀ᵐ s ∂ρ, ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-s * |x|)) = ENNReal.ofReal (2 / s) := by
        filter_upwards [hρ_pos_ae] with s hs
        have hint_x : Integrable (fun x : ℝ => Real.exp (-s * |x|)) volume := by
          have hsub : (fun x : ℝ => Real.exp (-s * |x|)) = fun x : ℝ => Real.exp (-(|s * x| ^ (1 : ℝ))) := by
            ext x; rw [Real.rpow_one, abs_mul, abs_of_pos hs]; ring_nf
          rw [hsub]
          exact (integrable_exp_neg_rpow zero_lt_one).comp_mul_left' hs.ne'
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
          integral_exp_neg_mul_abs hs]
      rw [lintegral_congr_ae hinner_x] at hZ_lint
      have hZpos : 0 < Z p := Z_pos hp0
      have hscale : ∫⁻ s : ℝ, ENNReal.ofReal (2 / (Z p * s)) ∂ρ =
          (ENNReal.ofReal (Z p))⁻¹ * ∫⁻ s : ℝ, ENNReal.ofReal (2 / s) ∂ρ := by
        rw [← lintegral_const_mul _ (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (2 / s))]
        apply lintegral_congr_ae
        filter_upwards [hρ_pos_ae] with s hs
        rw [← ENNReal.ofReal_inv_of_pos hZpos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [hscale, ← hZ_lint]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top
    -- Step 2: Define ρ̃ and σ = map (s ↦ s⁻¹ ^ 2) ρ̃
    let ρtilde : Measure ℝ := ρ.withDensity (fun s => ENNReal.ofReal (2 / (Z p * s)))
    have hρt_P : IsProbabilityMeasure ρtilde := by
      constructor
      dsimp [ρtilde]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hnorm_rho
    have hρt_Iic : ρtilde (Set.Iic 0) = 0 := by
      dsimp [ρtilde]
      rw [withDensity_apply _ measurableSet_Iic]
      exact setLIntegral_measure_zero _ _ hρ_Iic
    let σ : Measure ℝ := Measure.map (fun s : ℝ => s⁻¹ ^ 2) ρtilde
    have hmeas_inv2 : Measurable (fun s : ℝ => s⁻¹ ^ 2) := (measurable_id.inv).pow_const 2
    have hσP : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map hmeas_inv2.aemeasurable
    have hσ_Iic : σ (Set.Iic 0) = 0 := by
      dsimp [σ]
      rw [Measure.map_apply hmeas_inv2 measurableSet_Iic]
      have hsub : (fun s : ℝ => s⁻¹ ^ 2) ⁻¹' Set.Iic 0 ⊆ Set.Iic 0 := by
        intro s hs
        by_contra hnot
        have hpos : 0 < s := lt_of_not_ge hnot
        have : 0 < s⁻¹ ^ 2 := by positivity
        exact not_le_of_gt this hs
      exact measure_mono_null hsub hρt_Iic
    refine ⟨σ, hσP, hσ_Iic, fun t => ?_⟩
    -- Step 3: Fubini for charFun (law p) t
    have hZpos : 0 < Z p := Z_pos hp0
    let F : ℝ × ℝ → ℂ := fun q =>
      Complex.exp (↑t * ↑q.1 * Complex.I) * (((Z p)⁻¹ * Real.exp (-q.2 * |q.1|) : ℝ) : ℂ)
    have hF_int : Integrable F (volume.prod ρ) := by
      refine ⟨(by fun_prop : Continuous F).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hnorm : ∀ q : ℝ × ℝ, ‖F q‖ₑ = ENNReal.ofReal ((Z p)⁻¹ * Real.exp (-q.2 * |q.1|)) := by
        intro q
        dsimp [F]
        rw [enorm_eq_nnnorm, nnnorm_mul, ← Complex.ofReal_mul]
        have h1 : ‖Complex.exp (↑(t * q.1) * Complex.I)‖₊ = 1 := by
          rw [← NNReal.coe_inj, coe_nnnorm, Complex.norm_exp_ofReal_mul_I]; rfl
        rw [h1, one_mul, Complex.nnnorm_real, ← enorm_eq_nnnorm,
          Real.enorm_eq_ofReal (by positivity)]
      simp_rw [hnorm]
      rw [lintegral_prod _ (by fun_prop)]
      have hinner_s : ∀ x : ℝ, ∫⁻ s : ℝ, ENNReal.ofReal ((Z p)⁻¹ * Real.exp (-s * |x|)) ∂ρ =
          ENNReal.ofReal ((Z p)⁻¹ * Real.exp (-(|x| ^ p))) := by
        intro x
        have hint_s : Integrable (fun s : ℝ => (Z p)⁻¹ * Real.exp (-s * |x|)) ρ := by
          refine (Integrable.of_bound (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * |x|)).aestronglyMeasurable 1 ?_).const_mul _
          filter_upwards [hρ_pos_ae] with s hs
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
        rw [← ofReal_integral_eq_lintegral_ofReal hint_s (Filter.Eventually.of_forall fun _ => by positivity),
          integral_const_mul, hρ_lap |x| (abs_nonneg x)]
      simp_rw [hinner_s]
      have hint_x : Integrable (fun x : ℝ => (Z p)⁻¹ * Real.exp (-(|x| ^ p))) volume :=
        (integrable_exp_neg_rpow hp0).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_lt_top
    -- LHS = ∫ x, ∫ s, F (x, s) ∂ρ ∂volume
    have hlhs : charFun (OMA.S_mo_166272.law p) t = ∫ x : ℝ, (∫ s : ℝ, F (x, s) ∂ρ) := by
      rw [charFun_apply_real, law_eq_withDensity_ofReal hp0,
        integral_withDensity_eq_integral_toReal_smul (measurable_density_ofReal hp0)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), Complex.real_smul]
      have hF_x : ∫ s : ℝ, F (x, s) ∂ρ =
          Complex.exp (↑t * ↑x * Complex.I) * (((Z p)⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, ((Real.exp (-s * |x|) : ℝ) : ℂ) ∂ρ := by
        dsimp [F]
        have heq : (fun s : ℝ => Complex.exp (↑t * ↑x * Complex.I) * (((Z p)⁻¹ * Real.exp (-s * |x|) : ℝ) : ℂ)) =
            fun s : ℝ => (Complex.exp (↑t * ↑x * Complex.I) * (((Z p)⁻¹ : ℝ) : ℂ)) * ((Real.exp (-s * |x|) : ℝ) : ℂ) := by
          ext s; push_cast; ring
        rw [heq, integral_const_mul]
      rw [hF_x, integral_ofReal_complex, hρ_lap |x| (abs_nonneg x)]
      push_cast; ring
    -- Swap via Fubini: ∫ x, ∫ s, F (x, s) ∂ρ = ∫ s, ∫ x, F (x, s) ∂volume ∂ρ
    rw [hlhs, integral_integral_swap hF_int]
    -- Evaluate inner x-integral for a.e. s > 0
    have hinner_eval : ∀ᵐ s ∂ρ, (∫ x : ℝ, F (x, s)) =
        (((2 / (Z p * s)) * (1 / (1 + (s⁻¹ ^ 2) * t ^ 2)) : ℝ) : ℂ) := by
      filter_upwards [hρ_pos_ae] with s hs
      dsimp [F]
      have heq : (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I) * (((Z p)⁻¹ * Real.exp (-s * |x|) : ℝ) : ℂ)) =
          fun x : ℝ => (((Z p)⁻¹ : ℝ) : ℂ) * (Complex.exp (↑t * ↑x * Complex.I) * ((Real.exp (-s * |x|) : ℝ) : ℂ)) := by
        ext x; push_cast; ring
      rw [heq, integral_const_mul, integral_laplace_charFun hs t]
      rw [← Complex.ofReal_mul]
      congr 1
      have hden1 : s ^ 2 + t ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + s⁻¹ ^ 2 * t ^ 2 ≠ 0 := by positivity
      field_simp [hZpos.ne', hs.ne', hden1, hden2]
    rw [integral_congr_ae hinner_eval]
    -- Rewrite RHS ∫ u, (1 / (1 + u * t^2)) ∂σ via map + withDensity
    have hrhs : ∫ u : ℝ, (((1 / (1 + u * t ^ 2) : ℝ) : ℂ)) ∂σ =
        ∫ s : ℝ, (((2 / (Z p * s)) * (1 / (1 + (s⁻¹ ^ 2) * t ^ 2)) : ℝ) : ℂ) ∂ρ := by
      dsimp [σ]
      rw [integral_map hmeas_inv2.aemeasurable
        (by
          have hmeas_u : Measurable (fun u : ℝ => (((1 / (1 + u * t ^ 2) : ℝ) : ℂ))) := by fun_prop
          exact hmeas_u.aestronglyMeasurable)]
      dsimp [ρtilde]
      rw [integral_withDensity_eq_integral_toReal_smul
        (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (2 / (Z p * s)))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hρ_pos_ae] with s hs
      rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.ofReal_mul]
    rw [hrhs]

end MO166272


namespace MO166272

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open scoped ENNReal NNReal

/-! ### Frullani logarithmic integral via Tonelli -/

lemma lintegral_frullani_log {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-r * z)) * (Real.exp (-r / a) / r)) =
      ENNReal.ofReal (Real.log (1 + a * z)) := by
  have hftc : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal ((1 - Real.exp (-r * z)) * (Real.exp (-r / a) / r)) =
        ∫⁻ y in Set.Ioo (0 : ℝ) z, ENNReal.ofReal (Real.exp (-(y + a⁻¹) * r)) := by
    intro r hr
    have hint_y : IntegrableOn (fun y : ℝ => Real.exp (-(y + a⁻¹) * r)) (Set.Ioo 0 z) volume :=
      (by fun_prop : Continuous fun y : ℝ => Real.exp (-(y + a⁻¹) * r)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) z,
        HasDerivAt (fun v : ℝ => -(Real.exp (-(v + a⁻¹) * r) / r))
          (Real.exp (-(y + a⁻¹) * r)) y := by
      intro y _
      have h1 : HasDerivAt (fun v : ℝ => -(v + a⁻¹) * r) (-r) y := by
        have h0 : HasDerivAt (fun v : ℝ => v + a⁻¹) 1 y := (hasDerivAt_id y).add_const a⁻¹
        simpa using h0.neg.mul_const r
      have h2 := (h1.exp.div_const r).neg
      have hder : -(Real.exp (-(y + a⁻¹) * r) * -r / r) = Real.exp (-(y + a⁻¹) * r) := by
        field_simp [hr.ne']
      rwa [hder] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(y + a⁻¹) * r)).intervalIntegrable _ _)]
    have he1 : Real.exp (-(z + a⁻¹) * r) = Real.exp (-r * z) * Real.exp (-r / a) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(0 + a⁻¹) * r) = Real.exp (-r / a) := by congr 1; ring
    rw [he1, he2]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hftc]
  have hmeas2 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(q.2 + a⁻¹) * q.1))) := by
    fun_prop
  rw [lintegral_lintegral_swap hmeas2.aemeasurable]
  have hinner : ∀ y ∈ Set.Ioo (0 : ℝ) z,
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(y + a⁻¹) * r)) =
        ENNReal.ofReal ((y + a⁻¹)⁻¹) := by
    intro y hy
    have hypos : 0 < y + a⁻¹ := by linarith [hy.1, inv_pos.mpr ha]
    have hint_r : IntegrableOn (fun r : ℝ => Real.exp (-(y + a⁻¹) * r)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
      integral_exp_neg_mul_Ioi hypos]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hint_log : IntegrableOn (fun y : ℝ => (y + a⁻¹)⁻¹) (Set.Ioo 0 z) volume := by
    have hcont : ContinuousOn (fun y : ℝ => (y + a⁻¹)⁻¹) (Set.Icc 0 z) := by
      refine ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun y hy => ?_
      have : 0 < y + a⁻¹ := by linarith [hy.1, inv_pos.mpr ha]
      exact this.ne'
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_log
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun y hy =>
      inv_nonneg.mpr (by linarith [hy.1, inv_pos.mpr ha])))]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz]
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun v : ℝ => Real.log (v + a⁻¹)) ((y + a⁻¹)⁻¹) y := by
    intro y hy
    rw [Set.uIcc_of_le hz] at hy
    have hypos : 0 < y + a⁻¹ := by linarith [hy.1, inv_pos.mpr ha]
    have h1 : HasDerivAt (fun v : ℝ => v + a⁻¹) 1 y := (hasDerivAt_id y).add_const a⁻¹
    simpa using h1.log hypos.ne'
  have hint_iv : IntervalIntegrable (fun y : ℝ => (y + a⁻¹)⁻¹) volume 0 z := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hz]
    exact hint_log
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  rw [zero_add, ← Real.log_div (by positivity) (inv_pos.mpr ha).ne']
  congr 1
  field_simp [ha.ne']
  ring

lemma integral_frullani_log {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    IntegrableOn (fun r : ℝ => (1 - Real.exp (-r * z)) * (Real.exp (-r / a) / r)) (Set.Ioi 0) volume ∧
    ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-r * z)) * (Real.exp (-r / a) / r) =
      Real.log (1 + a * z) := by
  have hlint := lintegral_frullani_log ha hz
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-r * z)) * (Real.exp (-r / a) / r) := by
    intro r hr
    have h1 : Real.exp (-r * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.out])
    exact mul_nonneg (by linarith) (div_nonneg (Real.exp_pos _).le hr.out.le)
  have hint : IntegrableOn (fun r : ℝ => (1 - Real.exp (-r * z)) * (Real.exp (-r / a) / r)) (Set.Ioi 0) volume := by
    refine ⟨(by fun_prop : Measurable fun r : ℝ => (1 - Real.exp (-r * z)) * (Real.exp (-r / a) / r)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖(1 - Real.exp (-r * z)) * (Real.exp (-r / a) / r)‖ₑ =
          ENNReal.ofReal ((1 - Real.exp (-r * z)) * (Real.exp (-r / a) / r)) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr =>
        Real.enorm_eq_ofReal (hnn r hr))
    rw [lintegral_congr_ae hae, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hnn))
  rw [hlint] at hof
  have hlog_nn : 0 ≤ Real.log (1 + a * z) := Real.log_nonneg (by nlinarith)
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hnn) hlog_nn).mp hof

/-! ### Steutel's interlacing roots theorem for mixtures of `(1 + u z)⁻¹` -/

lemma polynomial_prod_linear_dvd_of_roots {S : Finset ℝ} {P : Polynomial ℝ}
    (hroots : ∀ r ∈ S, P.eval r = 0) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hs : ∀ r ∈ s, P.eval r = 0 := fun r hr => hroots r (Finset.mem_insert_of_mem hr)
    obtain ⟨Q, hQ⟩ := ih hs
    have ha_root : P.eval a = 0 := hroots a (Finset.mem_insert_self a s)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha_root
    have hprod_ne : ∏ r ∈ s, (Polynomial.X - Polynomial.C r).eval a ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      intro heq; subst heq; exact has hr
    have hQa : Q.eval a = 0 := (mul_eq_zero.mp ha_root).resolve_left hprod_ne
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
    refine ⟨R, ?_⟩
    rw [Finset.prod_insert has, hQ, hR]
    ring

lemma steutel_interlacing_roots {M : ℕ} (hM : 0 < M) (u w : Fin M → ℝ)
    (hu_mono : StrictMono u) (hu_pos : 0 < u ⟨0, hM⟩)
    (hw_pos : ∀ k : Fin M, 0 < w k) (hw_sum : ∑ k : Fin M, w k = 1) :
    ∃ v : Fin (M - 1) → ℝ,
      (∀ k : Fin (M - 1), u ⟨k.val, by omega⟩ < v k ∧ v k < u ⟨k.val + 1, by omega⟩) ∧
      ∀ z : ℝ, 0 ≤ z →
        (∑ k : Fin M, w k / (1 + u k * z)) =
          (∏ k : Fin (M - 1), (1 + v k * z)) / (∏ k : Fin M, (1 + u k * z)) := by
  have hu_all_pos : ∀ k : Fin M, 0 < u k := by
    intro k
    rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hkpos
    · have : k = ⟨0, hM⟩ := Fin.ext hk0.symm
      rwa [this]
    · exact lt_trans hu_pos (hu_mono (show (⟨0, hM⟩ : Fin M) < k from hkpos))
  -- Build numerator polynomial P(X) = ∑ k, w_k * ∏_{j ≠ k} (1 + u_j X)
  let P : Polynomial ℝ :=
    ∑ k : Fin M, Polynomial.C (w k) * ∏ j ∈ Finset.univ.erase k, (1 + Polynomial.C (u j) * Polynomial.X)
  have hP0 : P.eval 0 = 1 := by
    dsimp [P]
    simp [Polynomial.eval_finsetSum, Polynomial.eval_prod, hw_sum]
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hP0; norm_num at hP0
  have hP_deg : P.natDegree ≤ M - 1 := by
    dsimp [P]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ j ∈ Finset.univ.erase k, (1 + Polynomial.C (u j) * Polynomial.X).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase k, 1 := by
          apply Finset.sum_le_sum
          intro j _
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          exact max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))
      _ = (Finset.univ.erase k).card := by simp
      _ = M - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  -- Evaluate P at -(u k)⁻¹
  have hP_eval_pole : ∀ k : Fin M,
      P.eval (-(u k)⁻¹) = w k * ∏ j ∈ Finset.univ.erase k, (1 - u j / u k) := by
    intro k
    dsimp [P]
    rw [Polynomial.eval_finsetSum]
    have hsingle : ∀ i : Fin M, i ≠ k →
        (Polynomial.C (w i) * ∏ j ∈ Finset.univ.erase i, (1 + Polynomial.C (u j) * Polynomial.X)).eval (-(u k)⁻¹) = 0 := by
      intro i hik
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      have hzero : (1 + Polynomial.C (u k) * Polynomial.X).eval (-(u k)⁻¹) = 0 := by
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        have huk := (hu_all_pos k).ne'
        field_simp [huk]
        ring
      rw [Finset.prod_eq_zero hmem hzero, mul_zero]
    rw [Finset.sum_eq_single k (fun i _ hik => hsingle i hik) (fun hk => absurd (Finset.mem_univ k) hk)]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  -- Sign of P.eval (-(u k)⁻¹) is (-1)^(M - 1 - k.val)
  have hP_sign : ∀ k : Fin M, 0 < (-1 : ℝ) ^ (M - 1 - k.val) * P.eval (-(u k)⁻¹) := by
    intro k
    rw [hP_eval_pole k]
    let hiSet : Finset (Fin M) := (Finset.univ.erase k).filter (fun j => k < j)
    let loSet : Finset (Fin M) := (Finset.univ.erase k).filter (fun j => ¬ k < j)
    have hcard_hi : hiSet.card = M - 1 - k.val := by
      have hbij : hiSet = Finset.univ.filter (fun j : Fin M => k.val < j.val) := by
        ext j; simp only [hiSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
          Fin.lt_def]
        exact ⟨fun h => h.2, fun h => ⟨Fin.ne_of_gt h, h⟩⟩
      rw [hbij]
      have hcard_eq : (Finset.univ.filter (fun j : Fin M => k.val < j.val)).card =
          (Finset.Ioo k.val M).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ioo.mpr ⟨hj, j.isLt⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro n hn
          rw [Finset.mem_Ioo] at hn
          exact ⟨⟨n, hn.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1⟩, rfl⟩
      rw [hcard_eq, Nat.card_Ioo]
      omega
    have hsplit : ∏ j ∈ Finset.univ.erase k, (1 - u j / u k) =
        (∏ j ∈ hiSet, (1 - u j / u k)) * (∏ j ∈ loSet, (1 - u j / u k)) :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase k) (fun j => k < j) _).symm
    have hlo_pos : 0 < ∏ j ∈ loSet, (1 - u j / u k) := by
      apply Finset.prod_pos
      intro j hj
      simp only [loSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_lt] at hj
      have hlt : j < k := lt_of_le_of_ne hj.2 hj.1
      have huj : u j < u k := hu_mono hlt
      rw [sub_pos, div_lt_one (hu_all_pos k)]
      exact huj
    have hhi_pos : 0 < (-1 : ℝ) ^ hiSet.card * ∏ j ∈ hiSet, (1 - u j / u k) := by
      have heq : (-1 : ℝ) ^ hiSet.card * ∏ j ∈ hiSet, (1 - u j / u k) =
          ∏ j ∈ hiSet, (u j / u k - 1) := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _; ring
      rw [heq]
      apply Finset.prod_pos
      intro j hj
      simp only [hiSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have huj : u k < u j := hu_mono hj.2
      rw [sub_pos, one_lt_div (hu_all_pos k)]
      exact huj
    rw [hsplit, ← hcard_hi]
    have hrew : (-1 : ℝ) ^ hiSet.card *
        (w k * ((∏ j ∈ hiSet, (1 - u j / u k)) * ∏ j ∈ loSet, (1 - u j / u k))) =
        w k * ((-1 : ℝ) ^ hiSet.card * ∏ j ∈ hiSet, (1 - u j / u k)) * ∏ j ∈ loSet, (1 - u j / u k) := by
      ring
    rw [hrew]
    exact mul_pos (mul_pos (hw_pos k) hhi_pos) hlo_pos
  -- IVT gives a root z_k in (-(u k)⁻¹, -(u (k+1))⁻¹) for each k : Fin (M - 1)
  have hex_root : ∀ k : Fin (M - 1),
      ∃ r : ℝ, u ⟨k.val, by omega⟩ < r ∧ r < u ⟨k.val + 1, by omega⟩ ∧ P.eval (-r⁻¹) = 0 := by
    intro k
    let k0 : Fin M := ⟨k.val, by omega⟩
    let k1 : Fin M := ⟨k.val + 1, by omega⟩
    have hlt_u : u k0 < u k1 := hu_mono (show k0 < k1 by simp [k0, k1, Fin.lt_def])
    have ha_lt_b : -(u k0)⁻¹ < -(u k1)⁻¹ := by
      have : (u k1)⁻¹ < (u k0)⁻¹ := (inv_lt_inv₀ (hu_all_pos k1) (hu_all_pos k0)).mpr hlt_u
      linarith
    have hopp : P.eval (-(u k0)⁻¹) * P.eval (-(u k1)⁻¹) < 0 := by
      have hs0 := hP_sign k0
      have hs1 := hP_sign k1
      have hexp : M - 1 - k0.val = (M - 1 - k1.val) + 1 := by
        simp only [k0, k1]; omega
      rw [hexp, pow_succ] at hs0
      have hmul := mul_pos hs0 hs1
      have hsq : (-1 : ℝ) ^ (M - 1 - k1.val) * (-1 : ℝ) ^ (M - 1 - k1.val) = 1 := by
        rw [← mul_pow]; norm_num
      have hrew : (-1 : ℝ) ^ (M - 1 - k1.val) * -1 * P.eval (-(u k0)⁻¹) *
          ((-1 : ℝ) ^ (M - 1 - k1.val) * P.eval (-(u k1)⁻¹)) =
          -((-1 : ℝ) ^ (M - 1 - k1.val) * (-1 : ℝ) ^ (M - 1 - k1.val)) *
            (P.eval (-(u k0)⁻¹) * P.eval (-(u k1)⁻¹)) := by ring
      rw [hrew, hsq] at hmul
      linarith
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc (-(u k0)⁻¹) (-(u k1)⁻¹)) :=
      P.continuous.continuousOn
    obtain ⟨z, hz_mem, hz_zero⟩ : ∃ z ∈ Set.Ioo (-(u k0)⁻¹) (-(u k1)⁻¹), P.eval z = 0 := by
      by_cases h0 : P.eval (-(u k0)⁻¹) < 0
      · have h1 : 0 < P.eval (-(u k1)⁻¹) := by nlinarith
        exact intermediate_value_Ioo ha_lt_b.le hcont ⟨h0, h1⟩
      · have h0' : 0 < P.eval (-(u k0)⁻¹) := by
          rcases lt_or_gt_of_ne (show P.eval (-(u k0)⁻¹) ≠ 0 by intro he; rw [he, zero_mul] at hopp; exact lt_irrefl 0 hopp) with hlt | hgt
          · exact absurd hlt h0
          · exact hgt
        have h1 : P.eval (-(u k1)⁻¹) < 0 := by nlinarith
        exact intermediate_value_Ioo' ha_lt_b.le hcont ⟨h1, h0'⟩
    have hz_neg : z < 0 := lt_trans hz_mem.2 (neg_lt_zero.mpr (inv_pos.mpr (hu_all_pos k1)))
    let r : ℝ := -z⁻¹
    have hr_pos : 0 < r := by dsimp [r]; exact neg_pos.mpr (inv_lt_zero.mpr hz_neg)
    have hz_eq : -r⁻¹ = z := by dsimp [r]; rw [inv_neg, neg_neg, inv_inv]
    refine ⟨r, ?_, ?_, by rw [hz_eq]; exact hz_zero⟩
    · have h1 : (u k1)⁻¹ < -z ∧ -z < (u k0)⁻¹ := ⟨by linarith [hz_mem.2], by linarith [hz_mem.1]⟩
      have hpos_nz : 0 < -z := by linarith
      have hinv := (inv_lt_inv₀ (inv_pos.mpr (hu_all_pos k0)) hpos_nz).mpr h1.2
      rw [inv_inv, inv_neg] at hinv
      exact hinv
    · have h1 : (u k1)⁻¹ < -z := by linarith [hz_mem.2]
      have hpos_nz : 0 < -z := by linarith
      have hinv := (inv_lt_inv₀ hpos_nz (inv_pos.mpr (hu_all_pos k1))).mpr h1
      rw [inv_inv, inv_neg] at hinv
      exact hinv
  choose v hv using hex_root
  have hv_pos : ∀ k : Fin (M - 1), 0 < v k := fun k => lt_trans (hu_all_pos _) (hv k).1
  have hv_mono : StrictMono v := by
    intro a b hab
    have h1 : v a < u ⟨a.val + 1, by omega⟩ := (hv a).2.1
    have h2 : u ⟨a.val + 1, by omega⟩ ≤ u ⟨b.val, by omega⟩ :=
      hu_mono.monotone (show (⟨a.val + 1, by omega⟩ : Fin M) ≤ ⟨b.val, by omega⟩ by
        simp [Fin.le_def]; exact hab)
    have h3 : u ⟨b.val, by omega⟩ < v b := (hv b).1
    linarith
  -- Show P = Q := ∏ k, (1 + v_k X)
  let Q : Polynomial ℝ := ∏ k : Fin (M - 1), (1 + Polynomial.C (v k) * Polynomial.X)
  have hQ0 : Q.eval 0 = 1 := by
    dsimp [Q]; simp [Polynomial.eval_prod]
  have hQ_dvd : Q ∣ P := by
    let S : Finset ℝ := Finset.univ.image (fun k : Fin (M - 1) => -(v k)⁻¹)
    have hdvd1 : (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ P := by
      apply polynomial_prod_linear_dvd_of_roots
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      exact (hv k).2.2
    have hinj : Function.Injective (fun k : Fin (M - 1) => -(v k)⁻¹) := by
      intro a b hab
      have hinv : (v a)⁻¹ = (v b)⁻¹ := by linarith
      have hveq : v a = v b := inv_injective hinv
      exact hv_mono.injective hveq
    have hprod_S : ∏ r ∈ S, (Polynomial.X - Polynomial.C r) =
        ∏ k : Fin (M - 1), (Polynomial.X - Polynomial.C (-(v k)⁻¹)) :=
      Finset.prod_image (fun a _ b _ hab => hinj hab)
    rw [hprod_S] at hdvd1
    have hQ_eq : Q = Polynomial.C (∏ k : Fin (M - 1), v k) *
        ∏ k : Fin (M - 1), (Polynomial.X - Polynomial.C (-(v k)⁻¹)) := by
      dsimp [Q]
      rw [map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      rw [mul_sub, ← map_mul, mul_neg, mul_inv_cancel₀ (hv_pos k).ne', map_neg, map_one]
      ring
    obtain ⟨R, hR⟩ := hdvd1
    have hprod_v_ne : ∏ k : Fin (M - 1), v k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => (hv_pos k).ne'
    refine ⟨Polynomial.C ((∏ k : Fin (M - 1), v k)⁻¹) * R, ?_⟩
    rw [hQ_eq, ← mul_assoc, mul_comm (Polynomial.C _ * _), mul_assoc]
    calc P = (∏ k : Fin (M - 1), (Polynomial.X - Polynomial.C (-(v k)⁻¹))) * R := hR
      _ = (∏ k : Fin (M - 1), (Polynomial.X - Polynomial.C (-(v k)⁻¹))) *
            (Polynomial.C ((∏ k : Fin (M - 1), v k) * (∏ k : Fin (M - 1), v k)⁻¹) * R) := by
            rw [mul_inv_cancel₀ hprod_v_ne, map_one, one_mul]
      _ = Polynomial.C (∏ k : Fin (M - 1), v k) * Polynomial.C (∏ k : Fin (M - 1), v k)⁻¹ *
            ((∏ k : Fin (M - 1), (Polynomial.X - Polynomial.C (-(v k)⁻¹))) * R) := by
            rw [map_mul]; ring
      _ = _ := by ring
  have hQ_deg : Q.natDegree = M - 1 := by
    dsimp [Q]
    have hlin_deg : ∀ k : Fin (M - 1), (1 + Polynomial.C (v k) * Polynomial.X).natDegree = 1 := by
      intro k
      have h1 : (Polynomial.C (v k) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X (v k) (hv_pos k).ne'
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · simp [h1]
    have hlin_ne : ∀ k ∈ (Finset.univ : Finset (Fin (M - 1))), (1 + Polynomial.C (v k) * Polynomial.X) ≠ 0 := by
      intro k _ h0
      have := congrArg (fun q : Polynomial ℝ => q.eval 0) h0
      simp at this
    rw [Polynomial.natDegree_prod _ _ hlin_ne]
    simp [hlin_deg]
  have hPQ : P = Q := by
    obtain ⟨R, hR⟩ := hQ_dvd
    have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, zero_mul] at hR; exact hP_ne hR
    have hR_ne : R ≠ 0 := by intro h0; rw [h0, mul_zero] at hR; exact hP_ne hR
    have hdeg_sum : P.natDegree = Q.natDegree + R.natDegree := by
      rw [hR, Polynomial.natDegree_mul hQ_ne hR_ne]
    have hR_deg0 : R.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg0] at hR
    have hc : R.coeff 0 = 1 := by
      have := congrArg (fun q : Polynomial ℝ => q.eval 0) hR
      simp only [hP0, Polynomial.eval_mul, hQ0, one_mul, Polynomial.eval_C] at this
      exact this.symm
    rw [hc, map_one, mul_one] at hR
    exact hR
  refine ⟨v, fun k => ⟨(hv k).1, (hv k).2.1⟩, fun z hz => ?_⟩
  have hden_pos : ∀ k : Fin M, 0 < 1 + u k * z := fun k => by linarith [mul_nonneg (hu_all_pos k).le hz]
  have hprod_pos : 0 < ∏ k : Fin M, (1 + u k * z) := Finset.prod_pos fun k _ => hden_pos k
  rw [eq_div_iff hprod_pos.ne', Finset.sum_mul]
  have hterm : ∀ k : Fin M, w k / (1 + u k * z) * (∏ j : Fin M, (1 + u j * z)) =
      w k * ∏ j ∈ Finset.univ.erase k, (1 + u j * z) := by
    intro k
    rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 + u j * z) (Finset.mem_univ k)]
    field_simp [(hden_pos k).ne']
  simp_rw [hterm]
  have heval := congrArg (fun q : Polynomial ℝ => q.eval z) hPQ
  simpa [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_prod] using heval

/-! ### Positive Gaussian Lévy kernel for finite Laplace mixtures -/

lemma steutel_finite_levy_rep {M : ℕ} (hM : 0 < M) (u w : Fin M → ℝ)
    (hu_mono : StrictMono u) (hu_pos : 0 < u ⟨0, hM⟩)
    (hw_pos : ∀ k : Fin M, 0 < w k) (hw_sum : ∑ k : Fin M, w k = 1) :
    ∃ h : ℝ → ℝ, Measurable h ∧
      (∀ r : ℝ, 0 < r → 0 < h r) ∧
      IntegrableOn (fun r : ℝ => r * h r) (Set.Ioi 0) volume ∧
      (∀ δ : ℝ, 0 < δ → IntegrableOn h (Set.Ioi δ) volume) ∧
      ∀ z : ℝ, 0 ≤ z →
        IntegrableOn (fun r : ℝ => (1 - Real.exp (-r * z)) * h r) (Set.Ioi 0) volume ∧
        Real.log (∑ k : Fin M, w k / (1 + u k * z)) =
          -(∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-r * z)) * h r) := by
  have hu_all_pos : ∀ k : Fin M, 0 < u k := by
    intro k
    rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hkpos
    · have : k = ⟨0, hM⟩ := Fin.ext hk0.symm; rwa [this]
    · exact lt_trans hu_pos (hu_mono (show (⟨0, hM⟩ : Fin M) < k from hkpos))
  obtain ⟨v, hv_int, hv_eq⟩ := steutel_interlacing_roots hM u w hu_mono hu_pos hw_pos hw_sum
  have hv_pos : ∀ k : Fin (M - 1), 0 < v k := fun k => lt_trans (hu_all_pos _) (hv_int k).1
  let h : ℝ → ℝ := fun r =>
    Real.exp (-r / u ⟨0, hM⟩) / r +
      ∑ k : Fin (M - 1), (Real.exp (-r / u ⟨k.val + 1, by omega⟩) / r - Real.exp (-r / v k) / r)
  have hh_meas : Measurable h := by
    dsimp [h]
    refine Measurable.add (by fun_prop) ?_
    exact Finset.measurable_sum _ fun k _ => by fun_prop
  have hh_pos : ∀ r : ℝ, 0 < r → 0 < h r := by
    intro r hr
    dsimp [h]
    have hfirst : 0 < Real.exp (-r / u ⟨0, hM⟩) / r := div_pos (Real.exp_pos _) hr
    have hsum_nn : 0 ≤ ∑ k : Fin (M - 1),
        (Real.exp (-r / u ⟨k.val + 1, by omega⟩) / r - Real.exp (-r / v k) / r) := by
      apply Finset.sum_nonneg
      intro k _
      have hlt : v k < u ⟨k.val + 1, by omega⟩ := (hv_int k).2
      have hdiv : r / u ⟨k.val + 1, by omega⟩ < r / v k :=
        div_lt_div_of_pos_left hr (hv_pos k) hlt
      have hexp : Real.exp (-r / v k) < Real.exp (-r / u ⟨k.val + 1, by omega⟩) := by
        apply Real.exp_lt_exp.mpr
        rw [neg_div, neg_div]
        linarith
      have hdiv_le : Real.exp (-r / v k) / r ≤ Real.exp (-r / u ⟨k.val + 1, by omega⟩) / r :=
        div_le_div_of_nonneg_right hexp.le hr.le
      linarith
    linarith
  have hrh_int : IntegrableOn (fun r : ℝ => r * h r) (Set.Ioi 0) volume := by
    have hterm_int : ∀ a : ℝ, 0 < a → IntegrableOn (fun r : ℝ => Real.exp (-r / a)) (Set.Ioi 0) volume := by
      intro a ha
      have heq : (fun r : ℝ => Real.exp (-r / a)) = fun r : ℝ => Real.exp (-(a⁻¹) * r) := by
        ext r; congr 1; ring
      rw [heq]
      exact integrableOn_exp_mul_Ioi (by linarith [inv_pos.mpr ha]) 0
    have h1 : IntegrableOn (fun r : ℝ => Real.exp (-r / u ⟨0, hM⟩) +
        ∑ k : Fin (M - 1), (Real.exp (-r / u ⟨k.val + 1, by omega⟩) - Real.exp (-r / v k))) (Set.Ioi 0) volume := by
      refine (hterm_int _ hu_pos).add ?_
      exact integrable_finsetSum _ fun k _ => (hterm_int _ (hu_all_pos _)).sub (hterm_int _ (hv_pos k))
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : r ≠ 0 := hr.out.ne'
    dsimp [h]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · field_simp [hr0]
    · apply Finset.sum_congr rfl
      intro k _; field_simp [hr0]
  have hh_tail : ∀ δ : ℝ, 0 < δ → IntegrableOn h (Set.Ioi δ) volume := by
    intro δ hδ
    have hdom : IntegrableOn (fun r : ℝ => δ⁻¹ * (r * h r)) (Set.Ioi δ) volume :=
      (hrh_int.mono_set (Set.Ioi_subset_Ioi hδ.le)).const_mul δ⁻¹
    refine Integrable.mono' hdom hh_meas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr => ?_))
    have hr0 : 0 < r := lt_trans hδ hr
    rw [Real.norm_of_nonneg (hh_pos r hr0).le]
    have h1 : 1 ≤ δ⁻¹ * r := by rw [← div_eq_inv_mul, one_le_div hδ]; exact hr.out.le
    calc h r = 1 * h r := (one_mul _).symm
      _ ≤ (δ⁻¹ * r) * h r := mul_le_mul_of_nonneg_right h1 (hh_pos r hr0).le
      _ = δ⁻¹ * (r * h r) := by ring
  refine ⟨h, hh_meas, hh_pos, hrh_int, hh_tail, fun z hz => ?_⟩
  have heq_f : ∀ r : ℝ, (1 - Real.exp (-r * z)) * h r =
      (1 - Real.exp (-r * z)) * (Real.exp (-r / u ⟨0, hM⟩) / r) +
        ∑ k : Fin (M - 1),
          ((1 - Real.exp (-r * z)) * (Real.exp (-r / u ⟨k.val + 1, by omega⟩) / r) -
           (1 - Real.exp (-r * z)) * (Real.exp (-r / v k) / r)) := by
    intro r
    dsimp [h]
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _; ring
  have hint_diff : ∀ k : Fin (M - 1),
      IntegrableOn (fun r : ℝ =>
        (1 - Real.exp (-r * z)) * (Real.exp (-r / u ⟨k.val + 1, by omega⟩) / r) -
        (1 - Real.exp (-r * z)) * (Real.exp (-r / v k) / r)) (Set.Ioi 0) volume :=
    fun k => (integral_frullani_log (hu_all_pos _) hz).1.sub (integral_frullani_log (hv_pos k) hz).1
  have hint_sum : IntegrableOn (fun r : ℝ => ∑ k : Fin (M - 1),
      ((1 - Real.exp (-r * z)) * (Real.exp (-r / u ⟨k.val + 1, by omega⟩) / r) -
       (1 - Real.exp (-r * z)) * (Real.exp (-r / v k) / r))) (Set.Ioi 0) volume :=
    integrable_finsetSum _ fun k _ => hint_diff k
  have hint_z : IntegrableOn (fun r : ℝ => (1 - Real.exp (-r * z)) * h r) (Set.Ioi 0) volume := by
    simp_rw [heq_f]
    exact (integral_frullani_log hu_pos hz).1.add hint_sum
  refine ⟨hint_z, ?_⟩
  have hint_eval : ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-r * z)) * h r =
      Real.log (1 + u ⟨0, hM⟩ * z) +
        ∑ k : Fin (M - 1), (Real.log (1 + u ⟨k.val + 1, by omega⟩ * z) - Real.log (1 + v k * z)) := by
    simp_rw [heq_f]
    rw [integral_add (integral_frullani_log hu_pos hz).1 hint_sum,
      (integral_frullani_log hu_pos hz).2, integral_finsetSum _ fun k _ => hint_diff k]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_sub (integral_frullani_log (hu_all_pos _) hz).1 (integral_frullani_log (hv_pos k) hz).1,
      (integral_frullani_log (hu_all_pos _) hz).2, (integral_frullani_log (hv_pos k) hz).2]
  rw [hint_eval, hv_eq z hz]
  have hprod_v_pos : 0 < ∏ k : Fin (M - 1), (1 + v k * z) :=
    Finset.prod_pos fun k _ => by linarith [mul_nonneg (hv_pos k).le hz]
  have hprod_u_pos : 0 < ∏ k : Fin M, (1 + u k * z) :=
    Finset.prod_pos fun k _ => by linarith [mul_nonneg (hu_all_pos k).le hz]
  rw [Real.log_div hprod_v_pos.ne' hprod_u_pos.ne',
    Real.log_prod (fun k _ => by linarith [mul_nonneg (hv_pos k).le hz]),
    Real.log_prod (fun k _ => by linarith [mul_nonneg (hu_all_pos k).le hz])]
  -- Split ∑_{k : Fin M} log(1 + u_k z) = log(1 + u_0 z) + ∑_{k : Fin (M-1)} log(1 + u_{k+1} z)
  have hsum_split : ∑ k : Fin M, Real.log (1 + u k * z) =
      Real.log (1 + u ⟨0, hM⟩ * z) + ∑ k : Fin (M - 1), Real.log (1 + u ⟨k.val + 1, by omega⟩ * z) := by
    cases M with
    | zero => exact absurd hM (lt_irrefl 0)
    | succ m =>
      rw [Fin.sum_univ_succ]
      rfl
  rw [hsum_split, Finset.sum_sub_distrib]
  ring

/-- Given a positive Lévy kernel `h` with `∫_{δ}^∞ h < ∞`, construct an explicit compound Poisson
mixture of Gaussians whose characteristic function is `exp(∫_{δ}^∞ (exp(-r t^2) - 1) (h r / n) dr)`. -/
lemma exists_gaussian_compoundPoisson_of_kernel (h : ℝ → ℝ) (hh_meas : Measurable h)
    (hh_pos : ∀ r : ℝ, 0 < r → 0 < h r)
    {δ : ℝ} (hδ : 0 < δ) (hh_int : IntegrableOn h (Set.Ioi δ) volume)
    {n : ℕ} (hn : 0 < n) :
    ∃ η : ProbabilityMeasure ℝ, ∀ t : ℝ,
      charFun (η : Measure ℝ) t =
        Complex.exp (((∫ r in Set.Ioi δ, (Real.exp (-r * t ^ 2) - 1) * (h r / (n : ℝ)) : ℝ) : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let ν : Measure ℝ := (volume.restrict (Set.Ioi δ)).withDensity (fun r => ENNReal.ofReal (h r / (n : ℝ)))
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint' : IntegrableOn (fun r => h r / (n : ℝ)) (Set.Ioi δ) volume := hh_int.div_const (n : ℝ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint'
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr =>
        div_nonneg (hh_pos r (lt_trans hδ hr)).le hn_pos.le))]
    exact ENNReal.ofReal_lt_top
  let fscale : ℝ × ℝ → ℝ := fun q => Real.sqrt (2 * max q.1 0) * q.2
  have hfscale_meas : Measurable fscale := by
    dsimp [fscale]; fun_prop
  let Λ : Measure ℝ := Measure.map fscale (ν.prod (ProbabilityTheory.gaussianReal 0 1))
  have hΛ_fin : IsFiniteMeasure Λ := Measure.isFiniteMeasure_map (ν.prod (ProbabilityTheory.gaussianReal 0 1)) fscale
  let η : ProbabilityMeasure ℝ := ⟨compoundPoisson Λ, isProbabilityMeasure_compoundPoisson Λ⟩
  refine ⟨η, fun t => ?_⟩
  change charFun (compoundPoisson Λ) t = _
  rw [charFun_compoundPoisson Λ t]
  congr 1
  dsimp [Λ]
  rw [integral_map hfscale_meas.aemeasurable
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I) - 1).aestronglyMeasurable]
  have hint_prod : Integrable (fun q : ℝ × ℝ => Complex.exp (↑t * ↑(fscale q) * Complex.I) - 1)
      (ν.prod (ProbabilityTheory.gaussianReal 0 1)) := by
    refine Integrable.of_bound
      ((by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I) - 1).measurable.comp hfscale_meas).aestronglyMeasurable
      2 (Filter.Eventually.of_forall fun q => ?_)
    calc ‖Complex.exp (↑t * ↑(fscale q) * Complex.I) - 1‖
        ≤ ‖Complex.exp (↑t * ↑(fscale q) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  rw [integral_prod _ hint_prod]
  have hinner : ∀ r : ℝ, 0 ≤ r →
      ∫ y : ℝ, (Complex.exp (↑t * ↑(fscale (r, y)) * Complex.I) - 1) ∂(ProbabilityTheory.gaussianReal 0 1) =
        (((Real.exp (-r * t ^ 2) - 1 : ℝ) : ℂ)) := by
    intro r hr
    have hint_g : Integrable (fun y : ℝ => Complex.exp (↑t * ↑(fscale (r, y)) * Complex.I))
        (ProbabilityTheory.gaussianReal 0 1) :=
      Integrable.of_bound
        (by fun_prop : Continuous fun y : ℝ => Complex.exp (↑t * ↑(fscale (r, y)) * Complex.I)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun y => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    rw [integral_sub hint_g (integrable_const (1 : ℂ)), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hcf : ∫ y : ℝ, Complex.exp (↑t * ↑(fscale (r, y)) * Complex.I) ∂(ProbabilityTheory.gaussianReal 0 1) =
        charFun (ProbabilityTheory.gaussianReal 0 1) (t * Real.sqrt (2 * r)) := by
      rw [charFun_apply_real]
      congr 1; ext y; dsimp [fscale]
      rw [max_eq_left hr]
      congr 1; push_cast; ring
    rw [hcf, ProbabilityTheory.charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one, one_mul]
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
    congr 2
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring
  dsimp [ν]
  have hmeas_d : Measurable (fun r : ℝ => ENNReal.ofReal (h r / (n : ℝ))) :=
    ENNReal.continuous_ofReal.measurable.comp (hh_meas.div_const (n : ℝ))
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : Set.EqOn
      (fun r : ℝ => (ENNReal.ofReal (h r / (n : ℝ))).toReal •
        ∫ y : ℝ, (Complex.exp (↑t * ↑(fscale (r, y)) * Complex.I) - 1) ∂(ProbabilityTheory.gaussianReal 0 1))
      (fun r : ℝ => (((Real.exp (-r * t ^ 2) - 1) * (h r / (n : ℝ)) : ℝ) : ℂ)) (Set.Ioi δ) := by
    intro r hr
    have hr0 : 0 < r := lt_trans hδ hr
    dsimp only
    rw [hinner r hr0.le, ENNReal.toReal_ofReal (div_nonneg (hh_pos r hr0).le hn_pos.le),
      Complex.real_smul, Complex.ofReal_mul, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_ofReal_complex]

/-! ### Discrete approximation of any Laplace mixture & Steutel infinite divisibility -/

lemma exists_finite_approx_laplaceMixture (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hsupp : σ (Set.Iic 0) = 0) (m : ℕ) (hm : 0 < m) :
    ∃ (M : ℕ) (hM : 0 < M) (u w : Fin M → ℝ),
      StrictMono u ∧ 0 < u ⟨0, hM⟩ ∧ (∀ k, 0 < w k) ∧ (∑ k, w k = 1) ∧
      ∀ t : ℝ,
        |(∑ k : Fin M, w k / (1 + u k * t ^ 2)) - ∫ x : ℝ, (1 / (1 + x * t ^ 2)) ∂σ| ≤
          t ^ 2 / (m : ℝ) + (σ (Set.Ioi (m : ℝ))).toReal := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let N : ℕ := m * m + 1
  -- Partition (0, ∞) into N measurable pieces B_k with representatives a_k
  let B : Fin N → Set ℝ := fun k =>
    if k.val < m * m then Set.Ioc ((k.val : ℝ) / (m : ℝ)) (((k.val : ℝ) + 1) / (m : ℝ))
    else Set.Ioi (m : ℝ)
  let a : Fin N → ℝ := fun k =>
    if k.val < m * m then ((k.val : ℝ) + 1) / (m : ℝ) else (m : ℝ) + 1
  have hB_meas : ∀ k : Fin N, MeasurableSet (B k) := by
    intro k; dsimp [B]; split_ifs <;> [exact measurableSet_Ioc; exact measurableSet_Ioi]
  have ha_mono : StrictMono a := by
    intro i j hij
    dsimp [a]
    by_cases hi : i.val < m * m
    · by_cases hj : j.val < m * m
      · rw [if_pos hi, if_pos hj]
        have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
        exact div_lt_div_of_pos_right (by linarith) hm_pos
      · rw [if_pos hi, if_neg hj]
        have hi_le : (i.val : ℝ) + 1 ≤ (m : ℝ) * (m : ℝ) := by
          have : i.val + 1 ≤ m * m := hi
          exact_mod_cast this
        have hdiv : ((i.val : ℝ) + 1) / (m : ℝ) ≤ (m : ℝ) := by
          rw [div_le_iff₀ hm_pos]; exact hi_le
        linarith
    · exfalso; have := j.isLt; omega
  have ha_pos : ∀ k : Fin N, 0 < a k := by
    intro k; dsimp [a]; split_ifs <;> positivity
  have hB_disj : Pairwise fun i j : Fin N => Disjoint (B i) (B j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    wlog hlt : i < j generalizing i j
    · exact this hij.symm hxj hxi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    dsimp [B] at hxi hxj
    have hi : i.val < m * m := by have := j.isLt; omega
    rw [if_pos hi] at hxi
    by_cases hj : j.val < m * m
    · rw [if_pos hj] at hxj
      have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      have h2 : ((i.val : ℝ) + 1) / (m : ℝ) ≤ (j.val : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right h1 hm_pos.le
      linarith [hxi.2, hxj.1]
    · rw [if_neg hj] at hxj
      have h1 : (i.val : ℝ) + 1 ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast (show i.val + 1 ≤ m * m from hi)
      have h2 : ((i.val : ℝ) + 1) / (m : ℝ) ≤ (m : ℝ) := (div_le_iff₀ hm_pos).mpr h1
      linarith [hxi.2, hxj.out]
  have hB_union : (⋃ k : Fin N, B k) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioi]
    constructor
    · rintro ⟨k, hk⟩
      dsimp [B] at hk
      split_ifs at hk with h
      · exact lt_of_le_of_lt (by positivity) hk.1
      · exact lt_trans hm_pos hk
    · intro hx
      by_cases hxm : (m : ℝ) < x
      · refine ⟨⟨m * m, by omega⟩, ?_⟩
        dsimp [B]; rw [if_neg (lt_irrefl _)]; exact hxm
      · push Not at hxm
        -- Find k = ⌈m * x⌉₊ - 1
        let n := Nat.ceil (x * (m : ℝ))
        have hxm_pos : 0 < x * (m : ℝ) := mul_pos hx hm_pos
        have hn_pos : 0 < n := Nat.ceil_pos.mpr hxm_pos
        have hn_le : n ≤ m * m := by
          dsimp [n]
          rw [Nat.ceil_le]
          have : x * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hxm hm_pos.le
          exact_mod_cast this
        refine ⟨⟨n - 1, by omega⟩, ?_⟩
        dsimp [B]
        rw [if_pos (by omega)]
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          have : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
          exact_mod_cast this
        constructor
        · rw [div_lt_iff₀ hm_pos]
          by_contra hle
          push Not at hle
          have hceil : n ≤ n - 1 := Nat.ceil_le.mpr hle
          omega
        · rw [hcast, le_div_iff₀ hm_pos]
          exact Nat.le_ceil (x * (m : ℝ))
  -- Total weight is 1
  have hw_tot : ∑ k : Fin N, (σ (B k)).toReal = 1 := by
    have hsum_e : ∑ k : Fin N, σ (B k) = σ (⋃ k : Fin N, B k) := by
      rw [measure_iUnion hB_disj hB_meas, tsum_fintype]
    rw [hB_union] at hsum_e
    have hIoi : σ (Set.Ioi 0) = 1 := by
      have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
      have hadd := measure_add_measure_compl (μ := σ) (measurableSet_Ioi (a := (0 : ℝ)))
      rw [hcompl, hsupp, add_zero, measure_univ] at hadd
      exact hadd
    rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top σ _), hsum_e, hIoi, ENNReal.toReal_one]
  -- Filter to positive-weight pieces in sorted order
  let posFin : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => 0 < (σ (B k)).toReal)
  have hpos_ne : posFin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ k : Fin N, (σ (B k)).toReal = 0 := by
      intro k
      by_contra hne
      have hgt : 0 < (σ (B k)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      have : k ∈ posFin := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
      rw [hemp] at this; exact Finset.notMem_empty k this
    simp [hall0] at hw_tot
  let M : ℕ := posFin.card
  have hM : 0 < M := Finset.card_pos.mpr hpos_ne
  let e : Fin M ≃o posFin := posFin.orderIsoOfFin rfl
  let u : Fin M → ℝ := fun k => a (e k).val
  let w : Fin M → ℝ := fun k => (σ (B (e k).val)).toReal
  have hu_mono : StrictMono u := fun i j hij => ha_mono (e.strictMono hij)
  have hu_pos : 0 < u ⟨0, hM⟩ := ha_pos _
  have hw_pos : ∀ k : Fin M, 0 < w k := fun k => (Finset.mem_filter.mp (e k).prop).2
  have hw_sum : ∑ k : Fin M, w k = 1 := by
    have h1 : ∑ k : Fin M, w k = ∑ k ∈ posFin, (σ (B k)).toReal := by
      dsimp [w]
      rw [← Finset.sum_attach posFin (fun k => (σ (B k)).toReal)]
      exact Fintype.sum_equiv e (fun k => (σ (B (e k).val)).toReal)
        (fun x : posFin => (σ (B x.val)).toReal) (fun _ => rfl)
    rw [h1, ← hw_tot]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    exact le_antisymm hk ENNReal.toReal_nonneg
  refine ⟨M, hM, u, w, hu_mono, hu_pos, hw_pos, hw_sum, fun t => ?_⟩
  -- Rewrite ∑ k : Fin M as ∑ k : Fin N
  have hsum_MN : ∑ k : Fin M, w k / (1 + u k * t ^ 2) =
      ∑ k : Fin N, (σ (B k)).toReal / (1 + a k * t ^ 2) := by
    have h1 : ∑ k : Fin M, w k / (1 + u k * t ^ 2) =
        ∑ k ∈ posFin, (σ (B k)).toReal / (1 + a k * t ^ 2) := by
      dsimp [u, w]
      rw [← Finset.sum_attach posFin (fun k => (σ (B k)).toReal / (1 + a k * t ^ 2))]
      exact Fintype.sum_equiv e (fun k => (σ (B (e k).val)).toReal / (1 + a (e k).val * t ^ 2))
        (fun x : posFin => (σ (B x.val)).toReal / (1 + a x.val * t ^ 2)) (fun _ => rfl)
    rw [h1]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    have h0 : (σ (B k)).toReal = 0 := le_antisymm hk ENNReal.toReal_nonneg
    rw [h0, zero_div]
  rw [hsum_MN]
  -- Split ∫ x, (1 + x t^2)⁻¹ ∂σ across the disjoint partition B_k of Ioi 0
  have hint_all : Integrable (fun x : ℝ => 1 / (1 + x * t ^ 2)) σ := by
    refine Integrable.of_bound
      (by fun_prop : Measurable fun x : ℝ => 1 / (1 + x * t ^ 2)).aestronglyMeasurable 1 ?_
    have hae : ∀ᵐ x ∂σ, 0 < x := by rw [ae_iff]; convert hsupp; ext x; simp
    filter_upwards [hae] with x hx
    have hden : 1 ≤ 1 + x * t ^ 2 := by linarith [mul_nonneg hx.le (sq_nonneg t)]
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_le_one_of_one_le₀ hden
  have hint_split : ∫ x : ℝ, (1 / (1 + x * t ^ 2)) ∂σ =
      ∑ k : Fin N, ∫ x in B k, (1 / (1 + x * t ^ 2)) ∂σ := by
    have h1 : ∫ x : ℝ, (1 / (1 + x * t ^ 2)) ∂σ = ∫ x in Set.Ioi (0 : ℝ), (1 / (1 + x * t ^ 2)) ∂σ := by
      rw [← integral_add_compl measurableSet_Ioi hint_all, Set.compl_Ioi,
        setIntegral_measure_zero _ hsupp, add_zero]
    rw [h1, ← hB_union, integral_iUnion_fintype hB_meas hB_disj (fun _ => hint_all.integrableOn)]
  rw [hint_split, ← Finset.sum_sub_distrib]
  -- Bound each piece k
  have hpiece : ∀ k : Fin N,
      |(σ (B k)).toReal / (1 + a k * t ^ 2) - ∫ x in B k, (1 / (1 + x * t ^ 2)) ∂σ| ≤
        if k.val < m * m then (t ^ 2 / (m : ℝ)) * (σ (B k)).toReal
        else (σ (B k)).toReal := by
    intro k
    have hconst : (σ (B k)).toReal / (1 + a k * t ^ 2) =
        ∫ _x in B k, (1 / (1 + a k * t ^ 2)) ∂σ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
    rw [hconst, ← integral_sub (integrable_const (1 / (1 + a k * t ^ 2))) hint_all.integrableOn,
      ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hnorm_int : IntegrableOn (fun x => ‖1 / (1 + a k * t ^ 2) - 1 / (1 + x * t ^ 2)‖) (B k) σ :=
      ((integrable_const (1 / (1 + a k * t ^ 2))).sub hint_all.integrableOn).norm
    split_ifs with hk
    · have hle : ∫ x in B k, ‖1 / (1 + a k * t ^ 2) - 1 / (1 + x * t ^ 2)‖ ∂σ ≤
          ∫ _x in B k, (t ^ 2 / (m : ℝ)) ∂σ := by
        apply setIntegral_mono_on hnorm_int (integrable_const (t ^ 2 / (m : ℝ))) (hB_meas k)
        intro x hx
        dsimp [B, a] at hx ⊢
        rw [if_pos hk] at hx ⊢
        have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
        have ha0 : 0 < ((k.val : ℝ) + 1) / (m : ℝ) := by positivity
        have hd1 : 1 ≤ 1 + ((k.val : ℝ) + 1) / (m : ℝ) * t ^ 2 := by nlinarith [sq_nonneg t]
        have hd2 : 1 ≤ 1 + x * t ^ 2 := by nlinarith [sq_nonneg t]
        have hdiff : 1 / (1 + ((k.val : ℝ) + 1) / (m : ℝ) * t ^ 2) - 1 / (1 + x * t ^ 2) =
            ((x - ((k.val : ℝ) + 1) / (m : ℝ)) * t ^ 2) /
              ((1 + ((k.val : ℝ) + 1) / (m : ℝ) * t ^ 2) * (1 + x * t ^ 2)) := by
          field_simp [(show 0 < 1 + ((k.val : ℝ) + 1) / (m : ℝ) * t ^ 2 by linarith).ne',
            (show 0 < 1 + x * t ^ 2 by linarith).ne']
          ring
        rw [hdiff, abs_div, abs_mul, abs_of_nonneg (sq_nonneg t),
          abs_of_pos (mul_pos (lt_of_lt_of_le zero_lt_one hd1) (lt_of_lt_of_le zero_lt_one hd2))]
        have hnum : |x - ((k.val : ℝ) + 1) / (m : ℝ)| ≤ 1 / (m : ℝ) := by
          rw [abs_le]
          have hstep : ((k.val : ℝ) + 1) / (m : ℝ) - (k.val : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by ring
          constructor <;> linarith [hx.1, hx.2]
        have hden1 : 1 ≤ (1 + ((k.val : ℝ) + 1) / (m : ℝ) * t ^ 2) * (1 + x * t ^ 2) := by
          nlinarith
        calc |x - ((k.val : ℝ) + 1) / (m : ℝ)| * t ^ 2 /
              ((1 + ((k.val : ℝ) + 1) / (m : ℝ) * t ^ 2) * (1 + x * t ^ 2))
            ≤ |x - ((k.val : ℝ) + 1) / (m : ℝ)| * t ^ 2 :=
              div_le_self (by positivity) hden1
          _ ≤ (1 / (m : ℝ)) * t ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg t)
          _ = t ^ 2 / (m : ℝ) := by ring
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      linarith
    · have hle : ∫ x in B k, ‖1 / (1 + a k * t ^ 2) - 1 / (1 + x * t ^ 2)‖ ∂σ ≤
          ∫ _x in B k, (1 : ℝ) ∂σ := by
        apply setIntegral_mono_on hnorm_int (integrable_const (1 : ℝ)) (hB_meas k)
        intro x hx
        dsimp [B, a] at hx ⊢
        rw [if_neg hk] at hx ⊢
        have hx0 : 0 < x := lt_trans hm_pos hx
        have ha0 : 0 < (m : ℝ) + 1 := by positivity
        have h1 : 0 ≤ 1 / (1 + ((m : ℝ) + 1) * t ^ 2) := by positivity
        have h2 : 1 / (1 + ((m : ℝ) + 1) * t ^ 2) ≤ 1 := by
          rw [one_div]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
        have h3 : 0 ≤ 1 / (1 + x * t ^ 2) := by positivity
        have h4 : 1 / (1 + x * t ^ 2) ≤ 1 := by
          rw [one_div]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
        rw [abs_le]; constructor <;> linarith
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
      exact hle
  calc |∑ k : Fin N, ((σ (B k)).toReal / (1 + a k * t ^ 2) - ∫ x in B k, (1 / (1 + x * t ^ 2)) ∂σ)|
      ≤ ∑ k : Fin N, |(σ (B k)).toReal / (1 + a k * t ^ 2) - ∫ x in B k, (1 / (1 + x * t ^ 2)) ∂σ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, (if k.val < m * m then (t ^ 2 / (m : ℝ)) * (σ (B k)).toReal else (σ (B k)).toReal) :=
        Finset.sum_le_sum fun k _ => hpiece k
    _ ≤ (t ^ 2 / (m : ℝ)) * (∑ k : Fin N, (σ (B k)).toReal) + (σ (Set.Ioi (m : ℝ))).toReal := by
        let last : Fin N := ⟨m * m, by omega⟩
        have hsplit_s : ∑ k : Fin N, (if k.val < m * m then (t ^ 2 / (m : ℝ)) * (σ (B k)).toReal else (σ (B k)).toReal) =
            (σ (B last)).toReal + ∑ k ∈ Finset.univ.erase last, ((t ^ 2 / (m : ℝ)) * (σ (B k)).toReal) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
          congr 1
          · simp [last]
          · apply Finset.sum_congr rfl
            intro k hk
            have hne : k ≠ last := (Finset.mem_erase.mp hk).1
            have hlt : k.val < m * m := by
              have h1 := k.isLt
              have h2 : k.val ≠ m * m := fun heq => hne (Fin.ext heq)
              omega
            rw [if_pos hlt]
        rw [hsplit_s, ← Finset.mul_sum]
        have hBlast : B last = Set.Ioi (m : ℝ) := by dsimp [B, last]; simp
        rw [hBlast]
        have hsub_sum : ∑ k ∈ Finset.univ.erase last, (σ (B k)).toReal ≤ ∑ k : Fin N, (σ (B k)).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => ENNReal.toReal_nonneg
        have hmul_le := mul_le_mul_of_nonneg_left hsub_sum (by positivity : 0 ≤ t ^ 2 / (m : ℝ))
        linarith
    _ = t ^ 2 / (m : ℝ) + (σ (Set.Ioi (m : ℝ))).toReal := by rw [hw_tot, mul_one]

/-- Main Steutel theorem: any probability measure `μ` on `ℝ` whose characteristic function is
a mixture of `(1 + u t²)⁻¹` over `u > 0` is infinitely divisible. -/
theorem infinitelyDivisible_of_laplaceMixture (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hsupp : σ (Set.Iic 0) = 0)
    (hcf : ∀ t : ℝ, charFun μ t = ∫ u : ℝ, (((1 / (1 + u * t ^ 2) : ℝ) : ℂ)) ∂σ) :
    OMA.S_mo_166272.infinitelyDivisible μ := by
  refine ⟨inferInstance, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ_pos_ae : ∀ᵐ u ∂σ, 0 < u := by rw [ae_iff]; convert hsupp; ext u; simp
  let φ : ℝ → ℝ := fun t => ∫ u : ℝ, (1 / (1 + u * t ^ 2)) ∂σ
  have hφ_int : ∀ t : ℝ, Integrable (fun u : ℝ => 1 / (1 + u * t ^ 2)) σ := by
    intro t
    refine Integrable.of_bound
      (by fun_prop : Measurable fun u : ℝ => 1 / (1 + u * t ^ 2)).aestronglyMeasurable 1 ?_
    filter_upwards [hσ_pos_ae] with u hu
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  have hφ_eq_cf : ∀ t : ℝ, charFun μ t = ((φ t : ℝ) : ℂ) := fun t => by
    rw [hcf t, integral_ofReal_complex]
  have hφ0 : φ 0 = 1 := by
    dsimp [φ]; simp
  have hφ_pos : ∀ t : ℝ, 0 < φ t := by
    intro t
    dsimp [φ]
    have hpos_ae : ∀ᵐ u ∂σ, 0 < 1 / (1 + u * t ^ 2) := by
      filter_upwards [hσ_pos_ae] with u hu; positivity
    have hne : (σ : Measure ℝ) ≠ 0 := IsProbabilityMeasure.ne_zero σ
    -- Direct integral_pos via Set.Icc (1/K) K having positive measure
    have hex_K : ∃ K : ℕ, 0 < K ∧ 0 < σ (Set.Ioc (0 : ℝ) (K : ℝ)) := by
      have hcov : (⋃ K : ℕ, Set.Ioc (0 : ℝ) (K : ℝ)) = Set.Ioi (0 : ℝ) := by
        ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun ⟨_, h1, _⟩ => h1, fun hu => let ⟨K, hK⟩ := exists_nat_gt u; ⟨K, hu, hK.le⟩⟩
      have hIoi : σ (Set.Ioi (0 : ℝ)) = 1 := by
        have hadd := measure_add_measure_compl (μ := σ) (measurableSet_Ioi (a := (0 : ℝ)))
        rw [Set.compl_Ioi, hsupp, add_zero, measure_univ] at hadd; exact hadd
      by_contra hall
      push Not at hall
      have h0 : ∀ K : ℕ, σ (Set.Ioc (0 : ℝ) (K : ℝ)) = 0 := by
        intro K
        cases K with
        | zero => simp
        | succ k => exact le_antisymm (hall (k + 1) (Nat.succ_pos k)) bot_le
      have hzero : σ (⋃ K : ℕ, Set.Ioc (0 : ℝ) (K : ℝ)) = 0 := measure_iUnion_null h0
      rw [hcov, hIoi] at hzero
      exact one_ne_zero hzero
    obtain ⟨K, _, hKpos⟩ := hex_K
    have hlow : (1 / (1 + (K : ℝ) * t ^ 2)) * (σ (Set.Ioc (0 : ℝ) (K : ℝ))).toReal ≤ φ t := by
      have h1 : ∫ _u in Set.Ioc (0 : ℝ) (K : ℝ), (1 / (1 + (K : ℝ) * t ^ 2)) ∂σ ≤
          ∫ u in Set.Ioc (0 : ℝ) (K : ℝ), (1 / (1 + u * t ^ 2)) ∂σ := by
        apply setIntegral_mono_on (integrableOn_const (by simp)) (hφ_int t).integrableOn measurableSet_Ioc
        intro u hu
        rw [one_div, one_div]
        exact inv_anti₀ (by nlinarith [hu.1, sq_nonneg t]) (by nlinarith [hu.2, sq_nonneg t])
      have h2 : ∫ u in Set.Ioc (0 : ℝ) (K : ℝ), (1 / (1 + u * t ^ 2)) ∂σ ≤ φ t := by
        apply setIntegral_le_integral (hφ_int t)
        filter_upwards [hσ_pos_ae] with u hu; positivity
      rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
      linarith
    have htoReal : 0 < (σ (Set.Ioc (0 : ℝ) (K : ℝ))).toReal :=
      ENNReal.toReal_pos hKpos.ne' (measure_ne_top σ _)
    have hcpos : 0 < 1 / (1 + (K : ℝ) * t ^ 2) := by positivity
    nlinarith
  have hφ_cont : Continuous φ := by
    have : Continuous (fun t : ℝ => (charFun μ t).re) := Complex.continuous_re.comp continuous_charFun
    exact this.congr fun t => by rw [hφ_eq_cf t, Complex.ofReal_re]
  -- Build diagonal sequence η_m of Gaussian compound Poisson laws
  have hex_seq : ∀ m : ℕ,
      ∃ η : ProbabilityMeasure ℝ,
        (∀ t : ℝ, (charFun (η : Measure ℝ) t).im = 0 ∧
          1 - (charFun (η : Measure ℝ) t).re ≤ (1 - φ t) + (t ^ 2 / ((m + 1 : ℕ) : ℝ) + (σ (Set.Ioi ((m + 1 : ℕ) : ℝ))).toReal)) ∧
        (∀ t : ℝ, ∃ Rval : ℝ, 0 < Rval ∧
          |Rval - φ t| ≤ t ^ 2 / ((m + 1 : ℕ) : ℝ) + (σ (Set.Ioi ((m + 1 : ℕ) : ℝ))).toReal ∧
          Rval ^ ((n : ℝ)⁻¹) ≤ (charFun (η : Measure ℝ) t).re ∧
          (charFun (η : Measure ℝ) t).re ≤ Rval ^ ((n : ℝ)⁻¹) * Real.exp (t ^ 2 / ((m + 1 : ℕ) : ℝ))) := by
    intro m
    let m1 : ℕ := m + 1
    have hm1 : 0 < m1 := Nat.succ_pos m
    obtain ⟨M, hM, u, w, hu_mono, hu_pos, hw_pos, hw_sum, happrox⟩ :=
      exists_finite_approx_laplaceMixture σ hsupp m1 hm1
    obtain ⟨h, hh_meas, hh_pos, hrh_int, hh_tail, hh_log⟩ :=
      steutel_finite_levy_rep hM u w hu_mono hu_pos hw_pos hw_sum
    -- Choose δ > 0 small enough that ∫ r in Ioo 0 δ, r * (h r / n) ≤ 1 / m1
    have hsmall_δ : ∃ δ : ℝ, 0 < δ ∧ ∫ r in Set.Ioo (0 : ℝ) δ, r * (h r / (n : ℝ)) ≤ 1 / (m1 : ℝ) := by
      have hlim0 : Tendsto (fun k : ℕ => ∫ r in Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)), r * (h r / (n : ℝ)))
          atTop (𝓝 0) := by
        have hrew : ∀ k : ℕ, ∫ r in Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)), r * (h r / (n : ℝ)) =
            ∫ r in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)))
              (fun r => r * (h r / (n : ℝ))) r := by
          intro k
          rw [setIntegral_indicator measurableSet_Ioo]
          congr 1
          rw [Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
        simp_rw [hrew]
        have hdom : IntegrableOn (fun r : ℝ => r * (h r / (n : ℝ))) (Set.Ioi 0) volume := by
          have : (fun r : ℝ => r * (h r / (n : ℝ))) = fun r => (n : ℝ)⁻¹ * (r * h r) := by ext r; ring
          rw [this]; exact hrh_int.const_mul _
        have hmeas_rh : Measurable (fun r : ℝ => r * (h r / (n : ℝ))) :=
          measurable_id.mul (hh_meas.div_const (n : ℝ))
        have hconv := tendsto_integral_of_dominated_convergence (fun r => r * (h r / (n : ℝ)))
          (fun k => (hmeas_rh.indicator measurableSet_Ioo).aestronglyMeasurable)
          hdom
          (fun k => (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr => by
            have hnn : 0 ≤ r * (h r / (n : ℝ)) := mul_nonneg hr.out.le (div_nonneg (hh_pos r hr).le hn_pos.le)
            by_cases hmem : r ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))
            · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hnn]
            · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hnn))
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr => by
            obtain ⟨K, hK⟩ := exists_nat_gt (1 / r)
            refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩)
            have hle : 1 / ((k : ℝ) + 1) ≤ r := by
              rw [div_le_iff₀ (by positivity)]
              have h1 : 1 / r < (k : ℝ) + 1 := by
                have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
                linarith
              have h2 := (div_lt_iff₀ hr).mp h1
              linarith
            have hnot : r ∉ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)) := fun hmem => not_lt_of_ge hle hmem.2
            exact (Set.indicator_of_notMem hnot (fun r => r * (h r / (n : ℝ)))).symm))
        simpa using hconv
      obtain ⟨k, hk⟩ := (hlim0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (m1 : ℝ)))).exists
      exact ⟨1 / ((k : ℝ) + 1), by positivity, hk.le⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hsmall_δ
    obtain ⟨η, hη_cf⟩ := exists_gaussian_compoundPoisson_of_kernel h hh_meas hh_pos hδ_pos (hh_tail δ hδ_pos) hn
    have hu_all_pos : ∀ k : Fin M, 0 < u k := by
      intro k
      rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hkpos
      · have : k = ⟨0, hM⟩ := Fin.ext hk0.symm; rwa [this]
      · exact lt_trans hu_pos (hu_mono (show (⟨0, hM⟩ : Fin M) < k from hkpos))
    -- Key sandwich for each t
    have hsand : ∀ t : ℝ,
        let Rval := ∑ k : Fin M, w k / (1 + u k * t ^ 2)
        0 < Rval ∧ Rval ≤ 1 ∧
        (charFun (η : Measure ℝ) t).im = 0 ∧
        Rval ^ ((n : ℝ)⁻¹) ≤ (charFun (η : Measure ℝ) t).re ∧
        (charFun (η : Measure ℝ) t).re ≤ Rval ^ ((n : ℝ)⁻¹) * Real.exp (t ^ 2 / (m1 : ℝ)) := by
      intro t
      let Rval : ℝ := ∑ k : Fin M, w k / (1 + u k * t ^ 2)
      have hRpos : 0 < Rval :=
        Finset.sum_pos (fun k _ => div_pos (hw_pos k) (by linarith [mul_nonneg (hu_all_pos k).le (sq_nonneg t)]))
          ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      have hRle1 : Rval ≤ 1 := by
        calc Rval ≤ ∑ k : Fin M, w k := Finset.sum_le_sum fun k _ =>
              div_le_self (hw_pos k).le (by linarith [mul_nonneg (hu_all_pos k).le (sq_nonneg t)])
          _ = 1 := hw_sum
      have hcf_t := hη_cf t
      rw [← Complex.ofReal_exp] at hcf_t
      have him0 : (charFun (η : Measure ℝ) t).im = 0 := by rw [hcf_t, Complex.ofReal_im]
      have hre_eq : (charFun (η : Measure ℝ) t).re =
          Real.exp (∫ r in Set.Ioi δ, (Real.exp (-r * t ^ 2) - 1) * (h r / (n : ℝ))) := by
        rw [hcf_t, Complex.ofReal_re]
      -- Relate ∫_{δ}^∞ to ∫_0^∞ = (log Rval) / n
      have hlog_R := (hh_log (t ^ 2) (sq_nonneg t)).2
      have hint_all_t := (hh_log (t ^ 2) (sq_nonneg t)).1
      have hsplit_int : ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ)) =
          (∫ r in Set.Ioo (0 : ℝ) δ, (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ))) +
          (∫ r in Set.Ioi δ, (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ))) := by
        have hint_div : IntegrableOn (fun r => (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ))) (Set.Ioi 0) volume := by
          have : (fun r => (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ))) =
              fun r => (n : ℝ)⁻¹ * ((1 - Real.exp (-r * t ^ 2)) * h r) := by ext r; ring
          rw [this]; exact hint_all_t.const_mul _
        have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 δ ∪ Set.Ioi δ := by
          ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          constructor
          · intro hr; by_cases hle : r ≤ δ <;> [exact Or.inl ⟨hr, hle⟩; exact Or.inr (lt_of_not_ge hle)]
          · rintro (⟨hr, _⟩ | hr) <;> linarith
        rw [hunion, setIntegral_union (Set.disjoint_left.mpr fun r h1 h2 => by
          simp only [Set.mem_Ioc, Set.mem_Ioi] at h1 h2; linarith) measurableSet_Ioi
          (hint_div.mono_set (by intro r hr; exact hr.1)) (hint_div.mono_set (Set.Ioi_subset_Ioi hδ_pos.le)),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have htot_eq : ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ)) =
          -(Real.log Rval) / (n : ℝ) := by
        have : (fun r => (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ))) =
            fun r => (n : ℝ)⁻¹ * ((1 - Real.exp (-r * t ^ 2)) * h r) := by ext r; ring
        rw [this, integral_const_mul]
        have hneg : ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-r * t ^ 2)) * h r = -(Real.log Rval) := by
          linarith
        rw [hneg]; ring
      have hneg_tail : ∫ r in Set.Ioi δ, (Real.exp (-r * t ^ 2) - 1) * (h r / (n : ℝ)) =
          -(∫ r in Set.Ioi δ, (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ))) := by
        rw [← integral_neg]; congr 1; ext r; ring
      have hsmall_nn : 0 ≤ ∫ r in Set.Ioo (0 : ℝ) δ, (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ)) :=
        setIntegral_nonneg measurableSet_Ioo fun r hr =>
          mul_nonneg (by linarith [Real.exp_le_one_iff.mpr (show -r * t ^ 2 ≤ 0 by nlinarith [hr.1, sq_nonneg t])])
            (div_nonneg (hh_pos r hr.1).le hn_pos.le)
      have hsmall_ub : ∫ r in Set.Ioo (0 : ℝ) δ, (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ)) ≤
          t ^ 2 / (m1 : ℝ) := by
        have hint_l : IntegrableOn (fun r => (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ))) (Set.Ioo 0 δ) volume := by
          have : (fun r => (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ))) =
              fun r => (n : ℝ)⁻¹ * ((1 - Real.exp (-r * t ^ 2)) * h r) := by ext r; ring
          rw [this]; exact (hint_all_t.mono_set Set.Ioo_subset_Ioi_self).const_mul _
        have hint_r : IntegrableOn (fun r => t ^ 2 * (r * (h r / (n : ℝ)))) (Set.Ioo 0 δ) volume := by
          have : (fun r => t ^ 2 * (r * (h r / (n : ℝ)))) = fun r => (t ^ 2 / (n : ℝ)) * (r * h r) := by ext r; ring
          rw [this]; exact (hrh_int.mono_set Set.Ioo_subset_Ioi_self).const_mul _
        have hmono := setIntegral_mono_on hint_l hint_r measurableSet_Ioo (fun r hr => by
          have h1 : 1 - Real.exp (-r * t ^ 2) ≤ r * t ^ 2 := by
            have := Real.add_one_le_exp (-r * t ^ 2)
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (hh_pos r hr.1).le hn_pos.le)
          linarith)
        rw [integral_const_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_left hδ_le (sq_nonneg t)
        calc ∫ r in Set.Ioo (0 : ℝ) δ, (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ))
            ≤ t ^ 2 * ∫ r in Set.Ioo (0 : ℝ) δ, r * (h r / (n : ℝ)) := hmono
          _ ≤ t ^ 2 * (1 / (m1 : ℝ)) := hmul
          _ = t ^ 2 / (m1 : ℝ) := by ring
      have hexp_eq : ∫ r in Set.Ioi δ, (Real.exp (-r * t ^ 2) - 1) * (h r / (n : ℝ)) =
          Real.log Rval / (n : ℝ) + ∫ r in Set.Ioo (0 : ℝ) δ, (1 - Real.exp (-r * t ^ 2)) * (h r / (n : ℝ)) := by
        have hdiv_neg : -(Real.log Rval) / (n : ℝ) = -(Real.log Rval / (n : ℝ)) := neg_div _ _
        linarith
      have hrpow_eq : Rval ^ ((n : ℝ)⁻¹) = Real.exp (Real.log Rval / (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hRpos, div_eq_mul_inv]
      refine ⟨hRpos, hRle1, him0, ?_, ?_⟩
      · rw [hre_eq, hrpow_eq, hexp_eq]
        exact Real.exp_le_exp.mpr (by linarith)
      · rw [hre_eq, hrpow_eq, hexp_eq, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
    refine ⟨η, fun t => ?_, fun t => ?_⟩
    · obtain ⟨hRpos, hRle1, him0, hge_rpow, _⟩ := hsand t
      refine ⟨him0, ?_⟩
      let Rval := ∑ k : Fin M, w k / (1 + u k * t ^ 2)
      have hR_le_rpow : Rval ≤ Rval ^ ((n : ℝ)⁻¹) := by
        have h1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
        calc Rval = Rval ^ (1 : ℝ) := (Real.rpow_one Rval).symm
          _ ≤ Rval ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow_of_exponent_ge hRpos hRle1 h1
      have happ := (abs_le.mp (happrox t)).1
      linarith
    · obtain ⟨hRpos, _, _, hge, hle⟩ := hsand t
      exact ⟨∑ k : Fin M, w k / (1 + u k * t ^ 2), hRpos, happrox t, hge, hle⟩
  choose ηs hηs_tight hηs_lim using hex_seq
  -- Tail of σ tends to 0
  have hσ_tail0 : Tendsto (fun m : ℕ => (σ (Set.Ioi ((m + 1 : ℕ) : ℝ))).toReal) atTop (𝓝 0) := by
    have hcov : (⋂ m : ℕ, Set.Ioi ((m + 1 : ℕ) : ℝ)) = ∅ := by
      ext u; simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
      push Not; obtain ⟨k, hk⟩ := exists_nat_gt u; exact ⟨k, by push_cast; linarith⟩
    have hanti : Antitone (fun m : ℕ => Set.Ioi ((m + 1 : ℕ) : ℝ)) := by
      intro a b hab u hu
      have : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 1
      exact lt_of_le_of_lt this hu
    have h1 := tendsto_measure_iInter_atTop
      (fun m : ℕ => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top σ _⟩
    rw [hcov, measure_empty] at h1
    have h2 := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp h1
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h2
  -- Prove tightness of ηs using isTight_of_charFun_bound
  have htight : IsTightMeasureSet (Set.range (fun m => (ηs m : Measure ℝ))) := by
    refine isTight_of_charFun_bound ηs φ hφ0 hφ_cont.continuousAt fun u hu δ hδ => ?_
    have herr_lim : Tendsto (fun m : ℕ => u ^ 2 / ((m + 1 : ℕ) : ℝ) + (σ (Set.Ioi ((m + 1 : ℕ) : ℝ))).toReal)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => u ^ 2 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact tendsto_const_nhds.div_atTop hnat
      simpa using h1.add hσ_tail0
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (herr_lim.eventually (gt_mem_nhds hδ)))
    refine ⟨N, fun m hm t ht => ?_⟩
    have ht2 : t ^ 2 ≤ u ^ 2 := by
      have habs : |t| ≤ u := abs_le.mpr ⟨ht.1, ht.2⟩
      nlinarith [sq_abs t, abs_nonneg t]
    have h1 := (hηs_tight m t).2
    have hdiv_le : t ^ 2 / ((m + 1 : ℕ) : ℝ) ≤ u ^ 2 / ((m + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right ht2 (by positivity)
    linarith [hN m hm]
  -- Extract Prokhorov cluster point ν and verify charFun ν t = (φ t)^(1/n)
  obtain ⟨ν, hν_cl⟩ := exists_clusterPt_of_isTight ηs htight
  have hν_cf : ∀ t : ℝ, charFun (ν : Measure ℝ) t = (((φ t) ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) := by
    intro t
    apply charFun_eq_of_clusterPt ηs ν hν_cl t
    -- Show charFun (ηs m) t → ((φ t)^(1/n) : ℂ)
    have herr : Tendsto (fun m : ℕ => t ^ 2 / ((m + 1 : ℕ) : ℝ) + (σ (Set.Ioi ((m + 1 : ℕ) : ℝ))).toReal)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => t ^ 2 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h1.add hσ_tail0
    have hre_lim : Tendsto (fun m : ℕ => (charFun (ηs m : Measure ℝ) t).re)
        atTop (𝓝 ((φ t) ^ ((n : ℝ)⁻¹))) := by
      choose Rval hRval using fun m => hηs_lim m t
      have hR_lim : Tendsto Rval atTop (𝓝 (φ t)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun m => norm_nonneg _) (fun m => (hRval m).2.1) herr
      have hRpow_lim : Tendsto (fun m => (Rval m) ^ ((n : ℝ)⁻¹)) atTop (𝓝 ((φ t) ^ ((n : ℝ)⁻¹))) :=
        (Real.continuousAt_rpow_const (φ t) ((n : ℝ)⁻¹) (Or.inl (hφ_pos t).ne')).tendsto.comp hR_lim
      have hexp_lim : Tendsto (fun m : ℕ => Real.exp (t ^ 2 / ((m + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ => t ^ 2 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h2 := Real.continuous_exp.continuousAt.tendsto.comp h1
        simpa only [Function.comp_def, Real.exp_zero] using h2
      have hhi_lim : Tendsto (fun m : ℕ => (Rval m) ^ ((n : ℝ)⁻¹) * Real.exp (t ^ 2 / ((m + 1 : ℕ) : ℝ)))
          atTop (𝓝 ((φ t) ^ ((n : ℝ)⁻¹))) := by
        simpa using hRpow_lim.mul hexp_lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hRpow_lim hhi_lim
        (fun m => (hRval m).2.2.1) (fun m => (hRval m).2.2.2)
    have hcf_eq : ∀ m : ℕ, charFun (ηs m : Measure ℝ) t = (((charFun (ηs m : Measure ℝ) t).re : ℝ) : ℂ) := by
      intro m
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im, (hηs_tight m t).1]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hre_lim).congr fun m => (hcf_eq m).symm
  refine ⟨(ν : Measure ℝ), ν.prop, ?_⟩
  change sumMeasure (ν : Measure ℝ) n = μ
  have := isProbabilityMeasure_sumMeasure (ν : Measure ℝ) n
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_sumMeasure, hν_cf t, hφ_eq_cf t, ← Complex.ofReal_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hφ_pos t).le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]

theorem infinitelyDivisible_law_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    OMA.S_mo_166272.infinitelyDivisible (OMA.S_mo_166272.law p) := by
  have := isProbabilityMeasure_law hp0
  obtain ⟨σ, hσP, hσ_supp, hσ_cf⟩ := exists_laplaceMixture_of_le_one hp0 hp1
  have := hσP
  exact infinitelyDivisible_of_laplaceMixture (OMA.S_mo_166272.law p) σ hσ_supp hσ_cf

end MO166272


theorem OMA.solution : type_of% @OMA.S_mo_166272.main := by
  intro p hp
  constructor
  · intro hid
    by_cases hle : p ≤ 1
    · exact Or.inl hle
    · exact Or.inr (MO166272.eq_two_of_gt_one_of_infinitelyDivisible (lt_of_not_ge hle) hid)
  · rintro (hle | rfl)
    · exact MO166272.infinitelyDivisible_law_of_le_one hp hle
    · exact MO166272.infinitelyDivisible_law_two
