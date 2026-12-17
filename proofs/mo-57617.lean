import OMAStatements.S_mo_57617

open MeasureTheory Filter Topology

namespace MO57617

lemma cos_sub_eq_exp_mul (a b : ℝ) :
    (2 : ℂ) - 2 * Complex.cos ((a : ℂ) - (b : ℂ)) =
      (Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ))) *
      (Complex.exp (-(Complex.I * (b : ℂ))) - Complex.exp (-(Complex.I * (a : ℂ)))) := by
  have h1 : Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (-(Complex.I * (b : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-(Complex.I * (a : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h3 : Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (-(Complex.I * (a : ℂ))) =
      Complex.exp (-(((a : ℂ) - (b : ℂ)) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h4 : Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-(Complex.I * (b : ℂ))) =
      Complex.exp (((a : ℂ) - (b : ℂ)) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.cos, neg_mul]
  calc
    (2 : ℂ) - 2 * ((Complex.exp (((a : ℂ) - (b : ℂ)) * Complex.I) +
        Complex.exp (-(((a : ℂ) - (b : ℂ)) * Complex.I))) / 2)
      = 1 - Complex.exp (-(((a : ℂ) - (b : ℂ)) * Complex.I)) -
          Complex.exp (((a : ℂ) - (b : ℂ)) * Complex.I) + 1 := by ring
    _ = Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (-(Complex.I * (b : ℂ))) -
          Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (-(Complex.I * (a : ℂ))) -
          Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-(Complex.I * (b : ℂ))) +
          Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-(Complex.I * (a : ℂ))) := by
        rw [h1, h2, h3, h4]
    _ = (Complex.exp (Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (a : ℂ))) *
          (Complex.exp (-(Complex.I * (b : ℂ))) - Complex.exp (-(Complex.I * (a : ℂ)))) := by
        ring

lemma eigenangleWeight_eq_vandermonde_mul {n : ℕ} (θ : Fin n → ℝ) :
    (OMA.S_mo_57617.eigenangleWeight θ : ℂ) =
      Matrix.det (Matrix.vandermonde (fun i : Fin n => Complex.exp (Complex.I * (θ i : ℂ)))) *
      Matrix.det (Matrix.vandermonde (fun i : Fin n => Complex.exp (-(Complex.I * (θ i : ℂ))))) := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
  unfold OMA.S_mo_57617.eigenangleWeight
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  have hset : Finset.univ.filter (i < ·) = Finset.Ioi i := by
    ext j
    simp
  rw [hset]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact cos_sub_eq_exp_mul (θ i) (θ j)

lemma det_vandermonde_eq_sum {n : ℕ} (v : Fin n → ℂ) :
    Matrix.det (Matrix.vandermonde v) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin n, v k ^ (σ k).val := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.vandermonde, Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]

lemma integrand_eq_double_sum {n : ℕ} (t : ℝ) (θ : Fin n → ℝ) :
    ((Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
        OMA.S_mo_57617.eigenangleWeight θ : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        ∏ k : Fin n, ((Real.exp (-t * (θ k) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((((σ k).val : ℝ) - ((τ k).val : ℝ) : ℝ) : ℂ) * (θ k : ℂ)) := by
  rw [Complex.ofReal_mul, eigenangleWeight_eq_vandermonde_mul,
    det_vandermonde_eq_sum, det_vandermonde_eq_sum]
  have hexp : ((Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) : ℝ) : ℂ) =
      ∏ k : Fin n, ((Real.exp (-t * (θ k) ^ 2) : ℝ) : ℂ) := by
    unfold OMA.S_mo_57617.squaredDistance
    rw [Finset.mul_sum, Real.exp_sum]
    push_cast
    rfl
  rw [hexp, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprod :
      (∏ k : Fin n, ((Real.exp (-t * (θ k) ^ 2) : ℝ) : ℂ)) *
        ((∏ k : Fin n, Complex.exp (Complex.I * (θ k : ℂ)) ^ (σ k).val) *
         (∏ k : Fin n, Complex.exp (-(Complex.I * (θ k : ℂ))) ^ (τ k).val)) =
      ∏ k : Fin n, ((Real.exp (-t * (θ k) ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((((σ k).val : ℝ) - ((τ k).val : ℝ) : ℝ) : ℂ) * (θ k : ℂ)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  calc
    (∏ k : Fin n, ((Real.exp (-t * (θ k) ^ 2) : ℝ) : ℂ)) *
        ((Equiv.Perm.sign σ : ℂ) * (∏ k : Fin n, Complex.exp (Complex.I * (θ k : ℂ)) ^ (σ k).val) *
          ((Equiv.Perm.sign τ : ℂ) *
            (∏ k : Fin n, Complex.exp (-(Complex.I * (θ k : ℂ))) ^ (τ k).val)))
      = (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        ((∏ k : Fin n, ((Real.exp (-t * (θ k) ^ 2) : ℝ) : ℂ)) *
          ((∏ k : Fin n, Complex.exp (Complex.I * (θ k : ℂ)) ^ (σ k).val) *
           (∏ k : Fin n, Complex.exp (-(Complex.I * (θ k : ℂ))) ^ (τ k).val))) := by ring
    _ = _ := by rw [hprod]

lemma integral_exp_sin_symm (t c : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.sin (c * x) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (fun x : ℝ => Real.exp (-t * x ^ 2) * Real.sin (c * x)) (a := -Real.pi) (b := Real.pi)
  have hsimp :
      (∫ x in (-Real.pi)..Real.pi, Real.exp (-t * (-x) ^ 2) * Real.sin (c * (-x))) =
        -(∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.sin (c * x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [mul_neg, Real.sin_neg]
  rw [neg_neg] at h
  linarith

lemma complex_1d_integral_eq_cos (t c : ℝ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi,
      ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) =
    ((∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.cos (c * x) : ℝ) : ℂ) := by
  rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hcongr : ∀ x : ℝ,
      ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) =
      (((Real.exp (-t * x ^ 2) * Real.cos (c * x) : ℝ) : ℂ) +
        ((Real.exp (-t * x ^ 2) * Real.sin (c * x) : ℝ) : ℂ) * Complex.I) := by
    intro x
    have he : Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) =
        ((Real.cos (c * x) : ℝ) : ℂ) + ((Real.sin (c * x) : ℝ) : ℂ) * Complex.I := by
      have harg : Complex.I * (c : ℂ) * (x : ℂ) = ((c * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [he]
    push_cast
    ring
  simp_rw [hcongr]
  have hint1 : IntervalIntegrable
      (fun x : ℝ => ((Real.exp (-t * x ^ 2) * Real.cos (c * x) : ℝ) : ℂ))
      volume (-Real.pi) Real.pi := by
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint2 : IntervalIntegrable
      (fun x : ℝ => ((Real.exp (-t * x ^ 2) * Real.sin (c * x) : ℝ) : ℂ) * Complex.I)
      volume (-Real.pi) Real.pi := by
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_exp_sin_symm]
  simp

lemma double_sum_eq_factorial_mul_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * ∏ k : Fin n, A (σ k) (τ k)) =
    (n.factorial : ℝ) * Matrix.det A := by
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ τ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * ∏ k : Fin n, A (σ k) (τ k)) =
      Matrix.det A := by
    intro σ
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
    have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) =
        (Equiv.Perm.sign (τ * σ⁻¹) : ℝ) := by
      have hmul : Equiv.Perm.sign (τ * σ⁻¹) = Equiv.Perm.sign τ * Equiv.Perm.sign σ := by
        rw [map_mul, map_inv, Int.units_inv_eq_self]
      rw [hmul]
      push_cast
      ring
    have hprod : (∏ k : Fin n, A (σ k) (τ k)) = ∏ i : Fin n, A.transpose ((τ * σ⁻¹) i) i := by
      refine Fintype.prod_equiv σ _ _ fun k => ?_
      simp [Matrix.transpose_apply, Equiv.Perm.mul_apply]
    rw [hsign, hprod]
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma clause1_toeplitz (n : ℕ) (t : ℝ) :
    OMA.S_mo_57617.unitaryMean n (fun θ => Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) =
      OMA.S_mo_57617.toeplitzLaplace n t := by
  let A : Fin n → Fin n → ℝ := fun i j =>
    ∫ x in (-Real.pi)..Real.pi,
      Real.exp (-t * x ^ 2) * Real.cos (((i.val : ℝ) - (j.val : ℝ)) * x)
  have hbox_compact : IsCompact (OMA.S_mo_57617.angleBox n) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hint_c :
      ((∫ θ in OMA.S_mo_57617.angleBox n,
          Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
            OMA.S_mo_57617.eigenangleWeight θ : ℝ) : ℂ) =
      ((∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            ∏ k : Fin n, A (σ k) (τ k) : ℝ) : ℂ) := by
    have hcontS : Continuous (OMA.S_mo_57617.squaredDistance (n := n)) := by
      unfold OMA.S_mo_57617.squaredDistance; fun_prop
    have hcontW : Continuous (OMA.S_mo_57617.eigenangleWeight (n := n)) := by
      unfold OMA.S_mo_57617.eigenangleWeight; fun_prop
    have h_ofReal :
        ((∫ θ in OMA.S_mo_57617.angleBox n,
            Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
              OMA.S_mo_57617.eigenangleWeight θ : ℝ) : ℂ) =
        ∫ θ in OMA.S_mo_57617.angleBox n,
          ((Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
              OMA.S_mo_57617.eigenangleWeight θ : ℝ) : ℂ) := by
      have hint_main : IntegrableOn (fun θ : Fin n → ℝ =>
          Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
            OMA.S_mo_57617.eigenangleWeight θ) (OMA.S_mo_57617.angleBox n) volume :=
        (by fun_prop : Continuous _).continuousOn.integrableOn_compact hbox_compact
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint_main
      exact hcomm.symm
    rw [h_ofReal]
    have hfun : ∀ θ : Fin n → ℝ,
        ((Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
            OMA.S_mo_57617.eigenangleWeight θ : ℝ) : ℂ) =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          ∏ k : Fin n, ((Real.exp (-t * (θ k) ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((((σ k).val : ℝ) - ((τ k).val : ℝ) : ℝ) : ℂ) *
              (θ k : ℂ)) :=
      fun θ => integrand_eq_double_sum t θ
    simp_rw [hfun]
    have hint_term : ∀ σ τ : Equiv.Perm (Fin n),
        IntegrableOn (fun θ : Fin n → ℝ =>
          (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          ∏ k : Fin n, ((Real.exp (-t * (θ k) ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((((σ k).val : ℝ) - ((τ k).val : ℝ) : ℝ) : ℂ) *
              (θ k : ℂ))) (OMA.S_mo_57617.angleBox n) volume := by
      intro σ τ
      exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact hbox_compact
    rw [MeasureTheory.integral_finsetSum _ fun σ _ =>
      MeasureTheory.integrable_finsetSum _ fun τ _ => hint_term σ τ]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
      Complex.ofReal_intCast]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun τ _ => hint_term σ τ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hmeas :
        (volume : Measure (Fin n → ℝ)).restrict (OMA.S_mo_57617.angleBox n) =
        Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) := by
      unfold OMA.S_mo_57617.angleBox
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
    rw [hmeas, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (k : Fin n) (x : ℝ) =>
        ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((((σ k).val : ℝ) - ((τ k).val : ℝ) : ℝ) : ℂ) * (x : ℂ)))]
    refine Finset.prod_congr rfl fun k _ => ?_
    exact complex_1d_integral_eq_cos t (((σ k).val : ℝ) - ((τ k).val : ℝ))
  have hint_real :
      (∫ θ in OMA.S_mo_57617.angleBox n,
          Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
            OMA.S_mo_57617.eigenangleWeight θ) =
      (n.factorial : ℝ) * Matrix.det (Matrix.of A) := by
    rw [Complex.ofReal_injective hint_c]
    simpa [Matrix.of_apply] using double_sum_eq_factorial_mul_det (Matrix.of A)
  have htoep : OMA.S_mo_57617.toeplitzLaplace n t = Matrix.det (Matrix.of A) / (2 * Real.pi) ^ n := by
    have hmat :
        (fun i j : Fin n =>
          (∫ θ in (-Real.pi)..Real.pi,
            Real.exp (-t * θ ^ 2) * Real.cos (((i.val : ℝ) - j.val) * θ)) /
            (2 * Real.pi)) =
        (2 * Real.pi)⁻¹ • Matrix.of A := by
      ext i j
      simp [A, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    unfold OMA.S_mo_57617.toeplitzLaplace
    rw [hmat, Matrix.det_smul, Fintype.card_fin, inv_pow, div_eq_inv_mul]
  unfold OMA.S_mo_57617.unitaryMean
  rw [hint_real, htoep]
  have hpi : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

lemma squaredDistance_nonneg {n : ℕ} (θ : Fin n → ℝ) :
    0 ≤ OMA.S_mo_57617.squaredDistance θ := by
  unfold OMA.S_mo_57617.squaredDistance
  exact Finset.sum_nonneg fun i _ => sq_nonneg (θ i)

lemma squaredDistance_le_of_mem_angleBox {n : ℕ} {θ : Fin n → ℝ}
    (hθ : θ ∈ OMA.S_mo_57617.angleBox n) :
    OMA.S_mo_57617.squaredDistance θ ≤ (n : ℝ) * Real.pi ^ 2 := by
  unfold OMA.S_mo_57617.squaredDistance
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), (θ i) ^ 2 ≤ Real.pi ^ 2 := by
    intro i _
    have hi : θ i ∈ Set.Icc (-Real.pi) Real.pi := hθ i (Set.mem_univ i)
    rw [sq_le_sq, abs_of_nonneg Real.pi_pos.le]
    exact abs_le.mpr hi
  calc
    ∑ i : Fin n, (θ i) ^ 2 ≤ ∑ _i : Fin n, Real.pi ^ 2 := Finset.sum_le_sum hterm
    _ = (n : ℝ) * Real.pi ^ 2 := by simp

lemma eigenangleWeight_nonneg {n : ℕ} (θ : Fin n → ℝ) :
    0 ≤ OMA.S_mo_57617.eigenangleWeight θ := by
  unfold OMA.S_mo_57617.eigenangleWeight
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
  have hcos : Real.cos (θ i - θ j) ≤ 1 := Real.cos_le_one _
  linarith

lemma eigenangleWeight_le_bound {n : ℕ} (θ : Fin n → ℝ) :
    OMA.S_mo_57617.eigenangleWeight θ ≤ (4 : ℝ) ^ (n * n) := by
  unfold OMA.S_mo_57617.eigenangleWeight
  have hinner : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.filter (i < ·), (2 - 2 * Real.cos (θ i - θ j))) ≤ (4 : ℝ) ^ n := by
    intro i
    have hle : ∀ j ∈ Finset.univ.filter (i < ·), 2 - 2 * Real.cos (θ i - θ j) ≤ 4 := by
      intro j _
      have hcos : -1 ≤ Real.cos (θ i - θ j) := Real.neg_one_le_cos _
      linarith
    have hnn : ∀ j ∈ Finset.univ.filter (i < ·), 0 ≤ 2 - 2 * Real.cos (θ i - θ j) := by
      intro j _
      have hcos : Real.cos (θ i - θ j) ≤ 1 := Real.cos_le_one _
      linarith
    calc
      (∏ j ∈ Finset.univ.filter (i < ·), (2 - 2 * Real.cos (θ i - θ j)))
        ≤ ∏ _j ∈ Finset.univ.filter (i < ·), (4 : ℝ) := Finset.prod_le_prod hnn hle
      _ = (4 : ℝ) ^ (Finset.univ.filter (i < ·)).card := by simp
      _ ≤ (4 : ℝ) ^ n := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          calc
            (Finset.univ.filter (i < ·)).card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_filter_le _ _
            _ = n := by simp
  calc
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (2 - 2 * Real.cos (θ i - θ j)))
      ≤ ∏ _i : Fin n, (4 : ℝ) ^ n := by
        refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => hinner i)
        refine Finset.prod_nonneg fun j _ => ?_
        have hcos : Real.cos (θ i - θ j) ≤ 1 := Real.cos_le_one _
        linarith
    _ = ((4 : ℝ) ^ n) ^ n := by simp
    _ = (4 : ℝ) ^ (n * n) := by rw [← pow_mul]

noncomputable def laplaceMoment (n m : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m *
    OMA.S_mo_57617.unitaryMean n
      (fun θ => (OMA.S_mo_57617.squaredDistance θ) ^ m *
        Real.exp (-t * OMA.S_mo_57617.squaredDistance θ))

lemma hasDerivAt_laplaceMoment (n m : ℕ) (t₀ : ℝ) :
    HasDerivAt (laplaceMoment n m) (laplaceMoment n (m + 1) t₀) t₀ := by
  have hbox_compact : IsCompact (OMA.S_mo_57617.angleBox n) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  let F : ℝ → (Fin n → ℝ) → ℝ := fun t θ =>
    (OMA.S_mo_57617.squaredDistance θ) ^ m *
      Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
      OMA.S_mo_57617.eigenangleWeight θ
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun t θ =>
    -((OMA.S_mo_57617.squaredDistance θ) ^ (m + 1) *
      Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
      OMA.S_mo_57617.eigenangleWeight θ)
  let bound : (Fin n → ℝ) → ℝ := fun θ =>
    (OMA.S_mo_57617.squaredDistance θ) ^ (m + 1) *
      Real.exp ((|t₀| + 1) * OMA.S_mo_57617.squaredDistance θ) *
      |OMA.S_mo_57617.eigenangleWeight θ|
  have hcontS : Continuous (OMA.S_mo_57617.squaredDistance (n := n)) := by
    unfold OMA.S_mo_57617.squaredDistance
    fun_prop
  have hcontW : Continuous (OMA.S_mo_57617.eigenangleWeight (n := n)) := by
    unfold OMA.S_mo_57617.eigenangleWeight
    fun_prop
  have hderiv_int :
      HasDerivAt (fun t : ℝ => ∫ θ in OMA.S_mo_57617.angleBox n, F t θ)
        (∫ θ in OMA.S_mo_57617.angleBox n, F' t₀ θ) t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
      (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Eventually.of_forall fun t => ?_)
      ?_
      ?_
      (Eventually.of_forall fun θ t ht => ?_)
      ?_
      (Eventually.of_forall fun θ t _ => ?_)).2
    · exact (by fun_prop : Continuous (F t)).aestronglyMeasurable
    · exact (by fun_prop : Continuous (F t₀)).continuousOn.integrableOn_compact hbox_compact
    · exact (by fun_prop : Continuous (F' t₀)).aestronglyMeasurable
    · have hSnn : 0 ≤ OMA.S_mo_57617.squaredDistance θ := squaredDistance_nonneg θ
      have ht_le : -t ≤ |t₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have h1 : |t| ≤ |t₀| + 1 := by
          have := abs_sub_abs_le_abs_sub t t₀
          linarith
        linarith [neg_le_abs t]
      have hexp_le :
          Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) ≤
            Real.exp ((|t₀| + 1) * OMA.S_mo_57617.squaredDistance θ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_le hSnn)
      rw [Real.norm_eq_abs]
      simp only [F', bound, abs_neg, abs_mul, abs_pow, abs_of_nonneg hSnn,
        abs_of_pos (Real.exp_pos _)]
      gcongr
    · exact (by fun_prop : Continuous bound).continuousOn.integrableOn_compact hbox_compact
    · have h1 : HasDerivAt (fun t : ℝ => -t * OMA.S_mo_57617.squaredDistance θ)
          (-OMA.S_mo_57617.squaredDistance θ) t := by
        have := (hasDerivAt_id t).neg.mul_const (OMA.S_mo_57617.squaredDistance θ)
        simpa using this
      have h2 := (h1.exp.const_mul ((OMA.S_mo_57617.squaredDistance θ) ^ m)).mul_const
        (OMA.S_mo_57617.eigenangleWeight θ)
      have hval :
          (OMA.S_mo_57617.squaredDistance θ) ^ m *
              (Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
                -OMA.S_mo_57617.squaredDistance θ) *
              OMA.S_mo_57617.eigenangleWeight θ = F' t θ := by
        simp only [F']
        ring
      rw [← hval]
      exact h2
  have hconst := (hderiv_int.div_const ((2 * Real.pi) ^ n * (n.factorial : ℝ))).const_mul
    ((-1 : ℝ) ^ m)
  have hfun_eq :
      (fun t : ℝ => (-1 : ℝ) ^ m *
        ((∫ θ in OMA.S_mo_57617.angleBox n, F t θ) /
          ((2 * Real.pi) ^ n * (n.factorial : ℝ)))) =
      laplaceMoment n m := by
    ext t
    rfl
  rw [hfun_eq] at hconst
  have hval :
      (-1 : ℝ) ^ m *
          ((∫ θ in OMA.S_mo_57617.angleBox n, F' t₀ θ) /
            ((2 * Real.pi) ^ n * (n.factorial : ℝ))) =
        laplaceMoment n (m + 1) t₀ := by
    unfold laplaceMoment OMA.S_mo_57617.unitaryMean
    have hneg :
        (∫ θ in OMA.S_mo_57617.angleBox n, F' t₀ θ) =
          -(∫ θ in OMA.S_mo_57617.angleBox n,
            (OMA.S_mo_57617.squaredDistance θ) ^ (m + 1) *
              Real.exp (-t₀ * OMA.S_mo_57617.squaredDistance θ) *
              OMA.S_mo_57617.eigenangleWeight θ) := by
      simp only [F']
      exact MeasureTheory.integral_neg _
    rw [hneg, pow_succ]
    ring
  rw [← hval]
  exact hconst

lemma iteratedDeriv_toeplitzLaplace (n m : ℕ) :
    iteratedDeriv m (OMA.S_mo_57617.toeplitzLaplace n) = laplaceMoment n m := by
  induction m with
  | zero =>
    ext t
    rw [iteratedDeriv_zero]
    unfold laplaceMoment
    rw [pow_zero, one_mul, ← clause1_toeplitz n t]
    simp
  | succ m ih =>
    ext t
    rw [iteratedDeriv_succ, ih]
    exact (hasDerivAt_laplaceMoment n m t).deriv

lemma oddMomentIntegrand_eq_unitaryMean (n m : ℕ) (t : ℝ) :
    OMA.S_mo_57617.oddMomentIntegrand n m t =
      OMA.S_mo_57617.unitaryMean n
        (fun θ => (OMA.S_mo_57617.squaredDistance θ) ^ m *
          ((1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ))) := by
  unfold OMA.S_mo_57617.oddMomentIntegrand
  rw [iteratedDeriv_toeplitzLaplace]
  unfold laplaceMoment OMA.S_mo_57617.unitaryMean
  have hbox_compact : IsCompact (OMA.S_mo_57617.angleBox n) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcontS : Continuous (OMA.S_mo_57617.squaredDistance (n := n)) := by
    unfold OMA.S_mo_57617.squaredDistance
    fun_prop
  have hcontW : Continuous (OMA.S_mo_57617.eigenangleWeight (n := n)) := by
    unfold OMA.S_mo_57617.eigenangleWeight
    fun_prop
  have hint0 : IntegrableOn
      (fun θ : Fin n → ℝ => (OMA.S_mo_57617.squaredDistance θ) ^ m *
        Real.exp (-0 * OMA.S_mo_57617.squaredDistance θ) *
        OMA.S_mo_57617.eigenangleWeight θ) (OMA.S_mo_57617.angleBox n) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact hbox_compact
  have hintt : IntegrableOn
      (fun θ : Fin n → ℝ => (OMA.S_mo_57617.squaredDistance θ) ^ m *
        Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
        OMA.S_mo_57617.eigenangleWeight θ) (OMA.S_mo_57617.angleBox n) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact hbox_compact
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hsub :
      (∫ θ in OMA.S_mo_57617.angleBox n,
        (OMA.S_mo_57617.squaredDistance θ) ^ m *
          Real.exp (-0 * OMA.S_mo_57617.squaredDistance θ) *
          OMA.S_mo_57617.eigenangleWeight θ) -
      (∫ θ in OMA.S_mo_57617.angleBox n,
        (OMA.S_mo_57617.squaredDistance θ) ^ m *
          Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
          OMA.S_mo_57617.eigenangleWeight θ) =
      ∫ θ in OMA.S_mo_57617.angleBox n,
        (OMA.S_mo_57617.squaredDistance θ) ^ m *
          (1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) *
          OMA.S_mo_57617.eigenangleWeight θ := by
    rw [← MeasureTheory.integral_sub hint0 hintt]
    refine MeasureTheory.setIntegral_congr_fun (hbox_compact.measurableSet) fun θ _ => ?_
    simp only [neg_zero, zero_mul, Real.exp_zero]
    ring
  have hdiv :
      (∫ θ in OMA.S_mo_57617.angleBox n,
        (OMA.S_mo_57617.squaredDistance θ) ^ m *
          ((1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ)) *
          OMA.S_mo_57617.eigenangleWeight θ) =
      (∫ θ in OMA.S_mo_57617.angleBox n,
        (OMA.S_mo_57617.squaredDistance θ) ^ m *
          (1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) *
          OMA.S_mo_57617.eigenangleWeight θ) / t ^ (3 / 2 : ℝ) := by
    rw [← MeasureTheory.integral_div]
    refine MeasureTheory.setIntegral_congr_fun (hbox_compact.measurableSet) fun θ _ => ?_
    ring
  rw [hdiv, ← hsub]
  calc
    (-1 : ℝ) ^ m *
        ((-1 : ℝ) ^ m * ((∫ θ in OMA.S_mo_57617.angleBox n,
            (OMA.S_mo_57617.squaredDistance θ) ^ m *
              Real.exp (-0 * OMA.S_mo_57617.squaredDistance θ) *
              OMA.S_mo_57617.eigenangleWeight θ) /
            ((2 * Real.pi) ^ n * (n.factorial : ℝ))) -
          (-1 : ℝ) ^ m * ((∫ θ in OMA.S_mo_57617.angleBox n,
            (OMA.S_mo_57617.squaredDistance θ) ^ m *
              Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
              OMA.S_mo_57617.eigenangleWeight θ) /
            ((2 * Real.pi) ^ n * (n.factorial : ℝ)))) / t ^ (3 / 2 : ℝ)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          (((∫ θ in OMA.S_mo_57617.angleBox n,
              (OMA.S_mo_57617.squaredDistance θ) ^ m *
                Real.exp (-0 * OMA.S_mo_57617.squaredDistance θ) *
                OMA.S_mo_57617.eigenangleWeight θ) -
            (∫ θ in OMA.S_mo_57617.angleBox n,
              (OMA.S_mo_57617.squaredDistance θ) ^ m *
                Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) *
                OMA.S_mo_57617.eigenangleWeight θ)) / t ^ (3 / 2 : ℝ)) /
          ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := by ring
    _ = _ := by rw [hsign, one_mul]

lemma one_sub_exp_neg_le_self (x : ℝ) :
    1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

lemma one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-x) := by
  have h : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma integrableOn_fracLaplace_one :
    IntegrableOn (fun u : ℝ => (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ)) (Set.Ioi 0) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion, MeasureTheory.integrableOn_union]
  constructor
  · have hdom : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := -(1 / 2 : ℝ)) (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
    refine hdom.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu.1
      have h1 : ContinuousAt (fun x : ℝ => 1 - Real.exp (-x)) u := (by fun_prop : Continuous _).continuousAt
      have h2 : ContinuousAt (fun x : ℝ => x ^ (3 / 2 : ℝ)) u :=
        Real.continuousAt_rpow_const u (3 / 2 : ℝ) (Or.inl hu0)
      exact (h1.div h2 (ne_of_gt (Real.rpow_pos_of_pos hu.1 _))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_pos : 0 < u := hu.1
      have hnn : 0 ≤ 1 - Real.exp (-u) := one_sub_exp_neg_nonneg hu_pos.le
      have hle : 1 - Real.exp (-u) ≤ u := one_sub_exp_neg_le_self u
      have hpow_pos : 0 < u ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hu_pos _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hpow_pos.le)]
      calc
        (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ) ≤ u / u ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right hle hpow_pos.le
        _ = u ^ (1 : ℝ) / u ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ (1 - 3 / 2 : ℝ) := (Real.rpow_sub hu_pos 1 (3 / 2)).symm
        _ = u ^ (-(1 / 2 : ℝ)) := by norm_num
  · have hdom : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      intro u hu
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      have h1 : ContinuousAt (fun x : ℝ => 1 - Real.exp (-x)) u := (by fun_prop : Continuous _).continuousAt
      have h2 : ContinuousAt (fun x : ℝ => x ^ (3 / 2 : ℝ)) u :=
        Real.continuousAt_rpow_const u (3 / 2 : ℝ) (Or.inl (ne_of_gt hu_pos))
      exact (h1.div h2 (ne_of_gt (Real.rpow_pos_of_pos hu_pos _))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      have hnn : 0 ≤ 1 - Real.exp (-u) := one_sub_exp_neg_nonneg hu_pos.le
      have hle : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
      have hpow_pos : 0 < u ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hu_pos _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hpow_pos.le)]
      calc
        (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ) ≤ 1 / u ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right hle hpow_pos.le
        _ = u ^ (-(3 / 2 : ℝ)) := by rw [one_div, Real.rpow_neg hu_pos.le]

lemma integral_fracLaplace_one :
    ∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ) =
      2 * Real.sqrt Real.pi := by
  let g : ℝ → ℝ := fun u => -2 * u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-u))
  let f1 : ℝ → ℝ := fun u => (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ)
  let f2 : ℝ → ℝ := fun u => Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1)
  have hg0 : g 0 = 0 := by simp [g]
  have hcont0 : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, hg0]
    refine squeeze_zero_norm' (a := fun u : ℝ => 2 * u ^ (1 / 2 : ℝ)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ u from hu) with rfl | hu_pos
      · simp [g]
      · have hnn : 0 ≤ 1 - Real.exp (-u) := one_sub_exp_neg_nonneg hu_pos.le
        have hle : 1 - Real.exp (-u) ≤ u := one_sub_exp_neg_le_self u
        have hpow_nn : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu_pos.le _
        rw [Real.norm_eq_abs]
        simp only [g, neg_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg hpow_nn, abs_of_nonneg hnn]
        calc
          2 * u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-u))
            ≤ 2 * u ^ (-(1 / 2 : ℝ)) * u := by gcongr
          _ = 2 * (u ^ (-(1 / 2 : ℝ)) * u ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
          _ = 2 * u ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hu_pos]
          _ = 2 * u ^ (1 / 2 : ℝ) := by norm_num
    · have ht : Tendsto (fun u : ℝ => 2 * u ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 (2 * (0 : ℝ) ^ (1 / 2 : ℝ))) := by
        refine (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.const_mul 2
      rw [Real.zero_rpow (by norm_num), mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
  have htend_top : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u : ℝ => 2 * u ^ (-(1 / 2 : ℝ))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu_pos
      have hnn : 0 ≤ 1 - Real.exp (-u) := one_sub_exp_neg_nonneg hu_pos.le
      have hle : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
      have hpow_nn : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu_pos.le _
      rw [Real.norm_eq_abs]
      simp only [g, neg_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hpow_nn, abs_of_nonneg hnn]
      nlinarith
    · have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
      simpa using ht
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt g (f1 u - 2 * f2 u) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hu0 : u ≠ 0 := ne_of_gt hu_pos
    have hpow : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0)
    have hexp : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      simpa using h1.const_sub 1
    have hprod := (hpow.const_mul (-2 : ℝ)).mul hexp
    have hval :
        -2 * (-(1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ) - 1)) * (1 - Real.exp (-u)) +
          -2 * u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) = f1 u - 2 * f2 u := by
      simp only [f1, f2]
      have h1 : u ^ (-(1 / 2 : ℝ) - 1) = (u ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hu_pos.le]
        congr 1
        norm_num
      have h2 : u ^ ((1 / 2 : ℝ) - 1) = u ^ (-(1 / 2 : ℝ)) := by
        congr 1
        norm_num
      rw [h1, h2, div_eq_mul_inv]
      ring
    rw [← hval]
    exact hprod
  have hint2 : IntegrableOn f2 (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
  have hint_diff : IntegrableOn (fun u : ℝ => f1 u - 2 * f2 u) (Set.Ioi 0) volume :=
    integrableOn_fracLaplace_one.sub (hint2.const_mul 2)
  have hftc : ∫ u in Set.Ioi (0 : ℝ), (f1 u - 2 * f2 u) = 0 - g 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hint_diff htend_top
  rw [hg0, sub_zero, MeasureTheory.integral_sub integrableOn_fracLaplace_one (hint2.const_mul 2),
    MeasureTheory.integral_const_mul] at hftc
  have hgam : ∫ u in Set.Ioi (0 : ℝ), f2 u = Real.sqrt Real.pi := by
    rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

lemma integral_fracLaplace_scale {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ) =
      2 * Real.sqrt Real.pi * Real.sqrt s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · have hrew : Set.EqOn
        (fun t : ℝ => (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ))
        (fun t : ℝ => s ^ (3 / 2 : ℝ) * ((1 - Real.exp (-(s * t))) / (s * t) ^ (3 / 2 : ℝ)))
        (Set.Ioi 0) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hmul : (s * t) ^ (3 / 2 : ℝ) = s ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) :=
        Real.mul_rpow hs_pos.le ht_pos.le
      have hs_pow : s ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs_pos _)
      dsimp only
      rw [hmul, show -t * s = -(s * t) by ring]
      field_simp
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hrew,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ => (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ)) 0 hs_pos,
      mul_zero, smul_eq_mul, integral_fracLaplace_one]
    have hs_pow : s ^ (3 / 2 : ℝ) * s⁻¹ = Real.sqrt s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hs_pos]
      congr 1
      norm_num
    calc
      s ^ (3 / 2 : ℝ) * (s⁻¹ * (2 * Real.sqrt Real.pi))
        = 2 * Real.sqrt Real.pi * (s ^ (3 / 2 : ℝ) * s⁻¹) := by ring
      _ = 2 * Real.sqrt Real.pi * Real.sqrt s := by rw [hs_pow]

lemma clause2_odd_moment (n m : ℕ) :
    IntegrableOn (OMA.S_mo_57617.oddMomentIntegrand n m) (Set.Ioi 0) volume ∧
    OMA.S_mo_57617.unitaryMean n
        (fun θ => (Real.sqrt (OMA.S_mo_57617.squaredDistance θ)) ^ (2 * m + 1)) =
      (∫ t in Set.Ioi (0 : ℝ), OMA.S_mo_57617.oddMomentIntegrand n m t) /
        (2 * Real.sqrt Real.pi) := by
  let H : ℝ → (Fin n → ℝ) → ℝ := fun t θ =>
    (OMA.S_mo_57617.squaredDistance θ) ^ m *
      ((1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ)) *
      OMA.S_mo_57617.eigenangleWeight θ
  let M : ℝ := (n : ℝ) * Real.pi ^ 2
  let W : ℝ := (4 : ℝ) ^ (n * n)
  let b : ℝ → ℝ := fun t =>
    (if t ≤ 1 then M ^ (m + 1) * t ^ (-(1 / 2 : ℝ)) else M ^ m * t ^ (-(3 / 2 : ℝ))) * W
  have hbox_compact : IsCompact (OMA.S_mo_57617.angleBox n) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hbox_meas : MeasurableSet (OMA.S_mo_57617.angleBox n) := hbox_compact.measurableSet
  have hb_int : IntegrableOn b (Set.Ioi 0) volume := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, MeasureTheory.integrableOn_union]
    constructor
    · have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := -(1 / 2 : ℝ)) (by norm_num)
      have h1 : IntegrableOn (fun t : ℝ => (M ^ (m + 1) * t ^ (-(1 / 2 : ℝ))) * W)
          (Set.Ioc 0 1) volume :=
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).const_mul _).mul_const _
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioc
      simp [b, ht.2]
    · have h2 : IntegrableOn (fun t : ℝ => (M ^ m * t ^ (-(3 / 2 : ℝ))) * W)
          (Set.Ioi 1) volume :=
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul _).mul_const _
      refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have hnot : ¬ t ≤ 1 := not_le.mpr ht
      simp [b, hnot]
  have h1_int : IntegrableOn (fun _ : Fin n → ℝ => (1 : ℝ)) (OMA.S_mo_57617.angleBox n) volume :=
    continuous_const.continuousOn.integrableOn_compact hbox_compact
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  let μθ : Measure (Fin n → ℝ) := volume.restrict (OMA.S_mo_57617.angleBox n)
  have hdom_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => b p.1 * (1 : ℝ)) (μt.prod μθ) :=
    hb_int.mul_prod h1_int
  have hcontS : Continuous (OMA.S_mo_57617.squaredDistance (n := n)) := by
    unfold OMA.S_mo_57617.squaredDistance
    fun_prop
  have hcontW : Continuous (OMA.S_mo_57617.eigenangleWeight (n := n)) := by
    unfold OMA.S_mo_57617.eigenangleWeight
    fun_prop
  have hprod_meas : μt.prod μθ =
      volume.restrict ((Set.Ioi (0 : ℝ)) ×ˢ OMA.S_mo_57617.angleBox n) := by
    simp only [μt, μθ, Measure.prod_restrict, Measure.volume_eq_prod]
  have hH_int : Integrable (Function.uncurry H) (μt.prod μθ) := by
    refine hdom_prod.mono' ?_ ?_
    · rw [hprod_meas]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod hbox_meas)
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hnum : ContinuousAt
          (fun q : ℝ × (Fin n → ℝ) =>
            (OMA.S_mo_57617.squaredDistance q.2) ^ m *
              (1 - Real.exp (-q.1 * OMA.S_mo_57617.squaredDistance q.2))) p := by
        have : Continuous (fun q : ℝ × (Fin n → ℝ) =>
            (OMA.S_mo_57617.squaredDistance q.2) ^ m *
              (1 - Real.exp (-q.1 * OMA.S_mo_57617.squaredDistance q.2))) := by fun_prop
        exact this.continuousAt
      have hden : ContinuousAt (fun q : ℝ × (Fin n → ℝ) => q.1 ^ (3 / 2 : ℝ)) p :=
        (Real.continuousAt_rpow_const p.1 (3 / 2 : ℝ) (Or.inl (ne_of_gt hp1))).comp
          continuous_fst.continuousAt
      have hW_at : ContinuousAt (fun q : ℝ × (Fin n → ℝ) => OMA.S_mo_57617.eigenangleWeight q.2) p :=
        hcontW.continuousAt.comp continuous_snd.continuousAt
      have hdiv_at : ContinuousAt (fun q : ℝ × (Fin n → ℝ) =>
          (OMA.S_mo_57617.squaredDistance q.2) ^ m *
            ((1 - Real.exp (-q.1 * OMA.S_mo_57617.squaredDistance q.2)) / q.1 ^ (3 / 2 : ℝ)) *
            OMA.S_mo_57617.eigenangleWeight q.2) p := by
        have hq := (hnum.div hden (ne_of_gt (Real.rpow_pos_of_pos hp1 _))).mul hW_at
        refine hq.congr (Eventually.of_forall fun q => ?_)
        simp only [Pi.mul_apply, Pi.div_apply]
        ring
      exact hdiv_at.continuousWithinAt
    · rw [hprod_meas]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod hbox_meas)] with p hp
      rcases p with ⟨t, θ⟩
      have ht_pos : 0 < t := hp.1
      have hθ_box : θ ∈ OMA.S_mo_57617.angleBox n := hp.2
      have hSnn : 0 ≤ OMA.S_mo_57617.squaredDistance θ := squaredDistance_nonneg θ
      have hSle : OMA.S_mo_57617.squaredDistance θ ≤ M := squaredDistance_le_of_mem_angleBox hθ_box
      have hWnn : 0 ≤ OMA.S_mo_57617.eigenangleWeight θ := eigenangleWeight_nonneg θ
      have hWle : OMA.S_mo_57617.eigenangleWeight θ ≤ W := eigenangleWeight_le_bound θ
      have h1nn : 0 ≤ 1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) := by
        rw [show -t * OMA.S_mo_57617.squaredDistance θ = -(t * OMA.S_mo_57617.squaredDistance θ) by ring]
        exact one_sub_exp_neg_nonneg (mul_nonneg ht_pos.le hSnn)
      have hpow_pos : 0 < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
      have hHnn : 0 ≤ H t θ := by
        exact mul_nonneg (mul_nonneg (pow_nonneg hSnn m) (div_nonneg h1nn hpow_pos.le)) hWnn
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg hHnn, mul_one]
      by_cases ht1 : t ≤ 1
      · simp only [b, ht1, ↓reduceIte]
        have h1le : 1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) ≤
            t * OMA.S_mo_57617.squaredDistance θ := by
          rw [show -t * OMA.S_mo_57617.squaredDistance θ = -(t * OMA.S_mo_57617.squaredDistance θ) by ring]
          exact one_sub_exp_neg_le_self (t * OMA.S_mo_57617.squaredDistance θ)
        have hfrac : (1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ) ≤
            OMA.S_mo_57617.squaredDistance θ * t ^ (-(1 / 2 : ℝ)) := by
          calc
            (1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ)
              ≤ (t * OMA.S_mo_57617.squaredDistance θ) / t ^ (3 / 2 : ℝ) :=
                div_le_div_of_nonneg_right h1le hpow_pos.le
            _ = OMA.S_mo_57617.squaredDistance θ * (t ^ (1 : ℝ) / t ^ (3 / 2 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = OMA.S_mo_57617.squaredDistance θ * t ^ (1 - 3 / 2 : ℝ) := by
                rw [← Real.rpow_sub ht_pos]
            _ = OMA.S_mo_57617.squaredDistance θ * t ^ (-(1 / 2 : ℝ)) := by norm_num
        have hSm : (OMA.S_mo_57617.squaredDistance θ) ^ (m + 1) ≤ M ^ (m + 1) :=
          pow_le_pow_left₀ hSnn hSle (m + 1)
        calc
          H t θ
            ≤ (OMA.S_mo_57617.squaredDistance θ) ^ m *
                (OMA.S_mo_57617.squaredDistance θ * t ^ (-(1 / 2 : ℝ))) * W := by
              have h1 : (OMA.S_mo_57617.squaredDistance θ) ^ m *
                  ((1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ)) ≤
                  (OMA.S_mo_57617.squaredDistance θ) ^ m *
                  (OMA.S_mo_57617.squaredDistance θ * t ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hfrac (pow_nonneg hSnn m)
              exact mul_le_mul h1 hWle hWnn (mul_nonneg (pow_nonneg hSnn m)
                (mul_nonneg hSnn (Real.rpow_nonneg ht_pos.le _)))
          _ = ((OMA.S_mo_57617.squaredDistance θ) ^ (m + 1) * t ^ (-(1 / 2 : ℝ))) * W := by
              rw [pow_succ]; ring
          _ ≤ (M ^ (m + 1) * t ^ (-(1 / 2 : ℝ))) * W := by
              have hW_pos : 0 ≤ W := by positivity
              have ht_nn : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht_pos.le _
              gcongr
      · simp only [b, ht1, ↓reduceIte]
        have h1le : 1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ) ≤ 1 := by
          linarith [Real.exp_pos (-t * OMA.S_mo_57617.squaredDistance θ)]
        have hfrac : (1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ) ≤
            t ^ (-(3 / 2 : ℝ)) := by
          calc
            (1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ)
              ≤ 1 / t ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right h1le hpow_pos.le
            _ = t ^ (-(3 / 2 : ℝ)) := by rw [one_div, Real.rpow_neg ht_pos.le]
        have hSm : (OMA.S_mo_57617.squaredDistance θ) ^ m ≤ M ^ m :=
          pow_le_pow_left₀ hSnn hSle m
        calc
          H t θ
            ≤ (OMA.S_mo_57617.squaredDistance θ) ^ m * t ^ (-(3 / 2 : ℝ)) * W := by
              have h1 : (OMA.S_mo_57617.squaredDistance θ) ^ m *
                  ((1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ)) ≤
                  (OMA.S_mo_57617.squaredDistance θ) ^ m * t ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hfrac (pow_nonneg hSnn m)
              exact mul_le_mul h1 hWle hWnn (mul_nonneg (pow_nonneg hSnn m)
                (Real.rpow_nonneg ht_pos.le _))
          _ ≤ (M ^ m * t ^ (-(3 / 2 : ℝ))) * W := by
              have hW_pos : 0 ≤ W := by positivity
              have ht_nn : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht_pos.le _
              gcongr
  have hodd_eq : ∀ t : ℝ,
      OMA.S_mo_57617.oddMomentIntegrand n m t =
        (∫ θ in OMA.S_mo_57617.angleBox n, H t θ) / ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := by
    intro t
    rw [oddMomentIntegrand_eq_unitaryMean]
    rfl
  constructor
  · have hint_left : Integrable (fun t : ℝ => ∫ θ, H t θ ∂μθ) μt := hH_int.integral_prod_left
    have hdiv_int : Integrable
        (fun t : ℝ => (∫ θ, H t θ ∂μθ) / ((2 * Real.pi) ^ n * (n.factorial : ℝ))) μt :=
      hint_left.div_const _
    refine hdiv_int.congr (Eventually.of_forall fun t => ?_)
    exact (hodd_eq t).symm
  · have hswap : (∫ t, ∫ θ, H t θ ∂μθ ∂μt) = ∫ θ, ∫ t, H t θ ∂μt ∂μθ :=
      MeasureTheory.integral_integral_swap hH_int
    have hinner : ∀ θ : Fin n → ℝ,
        (∫ t, H t θ ∂μt) =
          2 * Real.sqrt Real.pi *
            ((Real.sqrt (OMA.S_mo_57617.squaredDistance θ)) ^ (2 * m + 1) *
              OMA.S_mo_57617.eigenangleWeight θ) := by
      intro θ
      have hSnn : 0 ≤ OMA.S_mo_57617.squaredDistance θ := squaredDistance_nonneg θ
      have hpull : (∫ t, H t θ ∂μt) =
          (OMA.S_mo_57617.squaredDistance θ) ^ m * OMA.S_mo_57617.eigenangleWeight θ *
            ∫ t in Set.Ioi (0 : ℝ),
              (1 - Real.exp (-t * OMA.S_mo_57617.squaredDistance θ)) / t ^ (3 / 2 : ℝ) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [H]
        ring
      rw [hpull, integral_fracLaplace_scale hSnn]
      have hpow : (Real.sqrt (OMA.S_mo_57617.squaredDistance θ)) ^ (2 * m + 1) =
          (OMA.S_mo_57617.squaredDistance θ) ^ m *
            Real.sqrt (OMA.S_mo_57617.squaredDistance θ) := by
        rw [pow_succ, pow_mul, Real.sq_sqrt hSnn]
      rw [hpow]
      ring
    have hodd_int :
        (∫ t in Set.Ioi (0 : ℝ), OMA.S_mo_57617.oddMomentIntegrand n m t) =
          (∫ t, ∫ θ, H t θ ∂μθ ∂μt) / ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := by
      simp_rw [hodd_eq]
      exact MeasureTheory.integral_div _ _
    rw [hodd_int, hswap]
    simp_rw [hinner]
    rw [MeasureTheory.integral_const_mul]
    unfold OMA.S_mo_57617.unitaryMean
    have h2pi : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
    dsimp only [μθ]
    field_simp

lemma integral_mul_sin_sq_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, θ * (Real.sin θ) ^ 2 = Real.pi ^ 2 / 4 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => θ * (Real.sin θ) ^ 2) Real.pi (a := (0 : ℝ)) (b := Real.pi)
  simp only [sub_self, sub_zero] at hsub
  have hsin : ∀ θ : ℝ, (Real.pi - θ) * (Real.sin (Real.pi - θ)) ^ 2 =
      Real.pi * (Real.sin θ) ^ 2 - θ * (Real.sin θ) ^ 2 := by
    intro θ
    rw [Real.sin_pi_sub]
    ring
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, (Real.pi - θ) * (Real.sin (Real.pi - θ)) ^ 2) =
      Real.pi * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2) -
        ∫ θ in (0 : ℝ)..Real.pi, θ * (Real.sin θ) ^ 2 := by
    simp_rw [hsin]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul]
  have hsq : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 = Real.pi / 2 := by
    rw [integral_sin_sq]
    simp
  rw [hsq] at h1
  nlinarith

lemma clause3_su2 :
    OMA.S_mo_57617.specialUnitaryTwoMoment 1 = Real.pi / Real.sqrt 2 := by
  unfold OMA.S_mo_57617.specialUnitaryTwoMoment
  simp only [pow_one]
  have hrew : (∫ θ in (0 : ℝ)..Real.pi, Real.sqrt 2 * θ * Real.sin θ ^ 2) =
      Real.sqrt 2 * ∫ θ in (0 : ℝ)..Real.pi, θ * Real.sin θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  rw [hrew, integral_mul_sin_sq_zero_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith

lemma clause4_so2 (k : ℕ) :
    OMA.S_mo_57617.specialOrthogonalTwoMoment k =
      (Real.sqrt 2 * Real.pi) ^ k / (k + 1 : ℝ) := by
  unfold OMA.S_mo_57617.specialOrthogonalTwoMoment
  have hrew : (∫ θ in (0 : ℝ)..Real.pi, (Real.sqrt 2 * θ) ^ k) =
      Real.sqrt 2 ^ k * ∫ θ in (0 : ℝ)..Real.pi, θ ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [mul_pow]
  rw [hrew, integral_pow]
  have h0 : (0 : ℝ) ^ (k + 1) = 0 := zero_pow (Nat.succ_ne_zero k)
  rw [h0, sub_zero, pow_succ, mul_pow]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

end MO57617

theorem OMA.solution : type_of% @OMA.S_mo_57617.main :=
  ⟨MO57617.clause1_toeplitz, MO57617.clause2_odd_moment, MO57617.clause3_su2, MO57617.clause4_so2⟩
