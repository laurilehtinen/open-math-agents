import OMAStatements.S_mo_229290

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace MO229290

/-! ## Section 1: Counterexample parameters and positive rays -/

private def mk4 (x₀ x₁ x₂ x₃ : ℝ) : Fin 4 → ℝ
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃

private def mk3 (x₀ x₁ x₂ : ℝ) : Fin 3 → ℝ
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂

private def aVec : Fin 4 → ℝ := mk4 1 (-1) 1 (-1)
private def bVec : Fin 4 → ℝ := mk4 1 (-1) 1 (-1)
private def etaRay (lam ε : ℝ) : Fin 4 → ℝ := mk4 (lam * ε) (lam * ε) ε ε

private lemma ab_ne_zero : ∀ j : Fin 4, aVec j ≠ 0 ∧ bVec j ≠ 0 := by
  intro j
  fin_cases j <;> simp [aVec, bVec, mk4]

private lemma etaRay_pos {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∀ j : Fin 4, 0 < etaRay lam ε j := by
  intro j
  fin_cases j <;> simp [etaRay, mk4] <;> positivity

private lemma tendsto_etaRay {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (etaRay lam) (𝓝[Ioi 0] 0) (𝓝[{η : Fin 4 → ℝ | ∀ j, 0 < η j}] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun ε hε => etaRay_pos hlam hε⟩
  have hcont : Continuous (etaRay lam) := by
    rw [continuous_pi_iff]
    intro j
    fin_cases j <;> simp [etaRay, mk4] <;> fun_prop
  have h0 : etaRay lam 0 = 0 := by
    ext j
    fin_cases j <;> simp [etaRay, mk4]
  exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0])

/-! ## Section 2: Invertible linear change of variables on `Fin 4 → ℝ` -/

private noncomputable def TMat (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i.1, j.1 with
    | 0, 0 => Real.sqrt ε
    | 0, 1 => Real.sqrt ε / 2
    | 0, 2 => 1 / (2 * Real.sqrt ε)
    | 0, 3 => 1 / (2 * Real.sqrt ε)
    | 1, 1 => Real.sqrt ε / 2
    | 1, 2 => 1 / (2 * Real.sqrt ε)
    | 1, 3 => 1 / (2 * Real.sqrt ε)
    | 2, 1 => Real.sqrt ε / 2
    | 2, 3 => 1 / (2 * Real.sqrt ε)
    | 3, 1 => -(Real.sqrt ε / 2)
    | 3, 3 => 1 / (2 * Real.sqrt ε)
    | _, _ => 0

private noncomputable def TLin (ε : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  Matrix.toLin' (TMat ε)

private lemma TLin_apply (ε : ℝ) (y : Fin 4 → ℝ) :
    let s := Real.sqrt ε
    TLin ε y 0 = s * y 0 + (s / 2) * y 1 + (1 / (2 * s)) * y 2 + (1 / (2 * s)) * y 3 ∧
    TLin ε y 1 = (s / 2) * y 1 + (1 / (2 * s)) * y 2 + (1 / (2 * s)) * y 3 ∧
    TLin ε y 2 = (s / 2) * y 1 + (1 / (2 * s)) * y 3 ∧
    TLin ε y 3 = -(s / 2) * y 1 + (1 / (2 * s)) * y 3 := by
  simp only [TLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, TMat]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

private lemma det_TMat {ε : ℝ} (hε : 0 < ε) : (TMat ε).det = -(1 / 4 : ℝ) := by
  have hs : Real.sqrt ε ≠ 0 := Real.sqrt_ne_zero'.mpr hε
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, TMat,
    Fin.succAbove, Fin.succ, Fin.castSucc, Fin.lt_def, Fin.val_mk, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num
  field_simp [hs]
  ring

private lemma det_TLin_abs {ε : ℝ} (hε : 0 < ε) :
    |((TLin ε).toContinuousLinearMap).det| = (1 / 4 : ℝ) := by
  change |LinearMap.det (TLin ε)| = (1 / 4 : ℝ)
  rw [TLin, LinearMap.det_toLin', det_TMat hε]
  norm_num

private noncomputable def TInv (ε : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let s := Real.sqrt ε
  mk4 ((x 0 - x 1) / s) ((x 2 - x 3) / s) (2 * s * (x 1 - x 2)) (s * (x 2 + x 3))

private lemma TInv_TLin {ε : ℝ} (hε : 0 < ε) (y : Fin 4 → ℝ) : TInv ε (TLin ε y) = y := by
  have hs : Real.sqrt ε ≠ 0 := Real.sqrt_ne_zero'.mpr hε
  obtain ⟨h0, h1, h2, h3⟩ := TLin_apply ε y
  ext j
  fin_cases j
  · change (TLin ε y 0 - TLin ε y 1) / Real.sqrt ε = y 0; rw [h0, h1]; field_simp [hs]; ring
  · change (TLin ε y 2 - TLin ε y 3) / Real.sqrt ε = y 1; rw [h2, h3]; field_simp [hs]; ring
  · change 2 * Real.sqrt ε * (TLin ε y 1 - TLin ε y 2) = y 2; rw [h1, h2]; field_simp [hs]; ring
  · change Real.sqrt ε * (TLin ε y 2 + TLin ε y 3) = y 3; rw [h2, h3]; field_simp [hs]; ring

private lemma TLin_TInv {ε : ℝ} (hε : 0 < ε) (x : Fin 4 → ℝ) : TLin ε (TInv ε x) = x := by
  have hs : Real.sqrt ε ≠ 0 := Real.sqrt_ne_zero'.mpr hε
  obtain ⟨h0, h1, h2, h3⟩ := TLin_apply ε (TInv ε x)
  ext j
  fin_cases j
  · change TLin ε (TInv ε x) 0 = x 0; rw [h0]; simp only [TInv, mk4]; field_simp [hs]; ring
  · change TLin ε (TInv ε x) 1 = x 1; rw [h1]; simp only [TInv, mk4]; field_simp [hs]; ring
  · change TLin ε (TInv ε x) 2 = x 2; rw [h2]; simp only [TInv, mk4]; field_simp [hs]; ring
  · change TLin ε (TInv ε x) 3 = x 3; rw [h3]; simp only [TInv, mk4]; field_simp [hs]; ring

private lemma TLin_injective {ε : ℝ} (hε : 0 < ε) : Function.Injective (TLin ε) :=
  Function.LeftInverse.injective (TInv_TLin hε)

private def posCone : Set (Fin 4 → ℝ) :=
  {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2}

private lemma measurableSet_posCone : MeasurableSet posCone := by
  have h0 : MeasurableSet {y : Fin 4 → ℝ | 0 ≤ y 0} :=
    (isClosed_le continuous_const (continuous_apply 0)).measurableSet
  have h1 : MeasurableSet {y : Fin 4 → ℝ | 0 ≤ y 1} :=
    (isClosed_le continuous_const (continuous_apply 1)).measurableSet
  have h2 : MeasurableSet {y : Fin 4 → ℝ | 0 ≤ y 2} :=
    (isClosed_le continuous_const (continuous_apply 2)).measurableSet
  exact h0.inter (h1.inter h2)

private lemma TLin_image_posCone {ε : ℝ} (hε : 0 < ε) :
    (TLin ε) '' posCone = {x : Fin 4 → ℝ | Antitone x} := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  ext x
  constructor
  · rintro ⟨y, ⟨hy0, hy1, hy2⟩, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := TLin_apply ε y
    have h01 : TLin ε y 1 ≤ TLin ε y 0 := by rw [h0, h1]; nlinarith
    have h12 : TLin ε y 2 ≤ TLin ε y 1 := by
      rw [h1, h2]
      have : 0 ≤ 1 / (2 * Real.sqrt ε) * y 2 := by positivity
      linarith
    have h23 : TLin ε y 3 ≤ TLin ε y 2 := by rw [h2, h3]; nlinarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    all_goals first | exact le_rfl | linarith | exact absurd hij (by decide)
  · intro hx
    refine ⟨TInv ε x, ?_, TLin_TInv hε x⟩
    have h01 : x 1 ≤ x 0 := hx (by decide : (0 : Fin 4) ≤ 1)
    have h12 : x 2 ≤ x 1 := hx (by decide : (1 : Fin 4) ≤ 2)
    have h23 : x 3 ≤ x 2 := hx (by decide : (2 : Fin 4) ≤ 3)
    exact ⟨div_nonneg (sub_nonneg.mpr h01) hs.le,
      div_nonneg (sub_nonneg.mpr h23) hs.le,
      mul_nonneg (by positivity) (sub_nonneg.mpr h12)⟩

/-! ## Section 3: Exact exponent factorization and 1D complex Gaussian integration -/

private noncomputable def origExponent (lam ε : ℝ) (x : Fin 4 → ℝ) : ℂ :=
  ∑ j : Fin 4, (Complex.I * (aVec j * (x j) ^ 2 + bVec j * x j) -
    ((etaRay lam ε j * (x j) ^ 2 : ℝ) : ℂ))

private noncomputable def reducedExponent (lam ε U₁ U₂ W : ℝ) : ℂ :=
  let sε := W + ε * (U₁ + U₂)
  ((-((U₁ + U₂) ^ 2 / (2 * (lam + 1))) - lam * sε ^ 2 / (2 * (lam + 1)) -
      (ε ^ 2 / 2) * (lam * U₁ ^ 2 + U₂ ^ 2) : ℝ) : ℂ) +
    Complex.I * ((((U₁ - lam * U₂) / (lam + 1)) * sε + Real.sqrt ε * (U₁ + U₂) : ℝ) : ℂ)

private lemma origExponent_TLin {lam ε : ℝ} (hε : 0 < ε) (y : Fin 4 → ℝ) :
    let U₁ := y 0; let U₂ := y 1; let W := y 2; let V := y 3
    let sε := W + ε * (U₁ + U₂)
    origExponent lam ε (TLin ε y) =
      (-(((lam + 1) / 2 : ℝ) : ℂ)) * (V : ℂ) ^ 2 +
      (Complex.I * ((U₁ + U₂ : ℝ) : ℂ) - ((lam * sε : ℝ) : ℂ)) * (V : ℂ) +
      (Complex.I * ((U₁ * sε + Real.sqrt ε * (U₁ + U₂) : ℝ) : ℂ) -
        (((lam / 2) * sε ^ 2 + (ε ^ 2 / 2) * (lam * U₁ ^ 2 + U₂ ^ 2) : ℝ) : ℂ)) := by
  intro U₁ U₂ W V sε
  have hs : Real.sqrt ε ≠ 0 := Real.sqrt_ne_zero'.mpr hε
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  obtain ⟨h0, h1, h2, h3⟩ := TLin_apply ε y
  simp only [origExponent, Fin.sum_univ_four, aVec, bVec, etaRay, mk4, h0, h1, h2, h3]
  set s : ℝ := Real.sqrt ε
  have hre : ∀ r₁ r₂ : ℝ, (Complex.I * ((r₁ : ℂ) + (r₂ : ℂ))).re = 0 := by
    intro r₁ r₂; rw [← Complex.ofReal_add]; simp
  have him : ∀ r₁ r₂ : ℝ, (Complex.I * ((r₁ : ℂ) + (r₂ : ℂ))).im = r₁ + r₂ := by
    intro r₁ r₂; rw [← Complex.ofReal_add]; simp
  apply Complex.ext
  · simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      zero_mul, mul_zero, sub_zero, zero_sub]
    dsimp only [sε, U₁, U₂, W, V]
    rw [← hs2]
    field_simp [hs]
    ring
  · simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
      one_mul, mul_zero, sub_zero]
    dsimp only [sε, U₁, U₂, W, V]
    rw [← hs2]
    field_simp [hs]
    ring

private lemma origExponent_TLin_re {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (y : Fin 4 → ℝ) :
    let U₁ := y 0; let U₂ := y 1; let W := y 2; let V := y 3
    let sε := W + ε * (U₁ + U₂)
    (origExponent lam ε (TLin ε y)).re =
      -((lam + 1) / 2) * (V + lam / (lam + 1) * sε) ^ 2 -
      lam / (2 * (lam + 1)) * sε ^ 2 -
      (ε ^ 2 / 2) * (lam * U₁ ^ 2 + U₂ ^ 2) := by
  intro U₁ U₂ W V sε
  rw [origExponent_TLin hε y]
  have hlp : lam + 1 ≠ 0 := by linarith
  simp only [← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    zero_mul, mul_zero, sub_zero, zero_sub]
  field_simp [hlp]
  ring

private lemma gaussian_V_integral {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (U₁ U₂ W : ℝ) :
    ∫ V : ℝ, Complex.exp (origExponent lam ε (TLin ε (mk4 U₁ U₂ W V))) =
      ((Real.sqrt (2 * Real.pi / (lam + 1)) : ℝ) : ℂ) *
        Complex.exp (reducedExponent lam ε U₁ U₂ W) := by
  have hlp : 0 < lam + 1 := by linarith
  let sε := W + ε * (U₁ + U₂)
  let bC : ℂ := -(((lam + 1) / 2 : ℝ) : ℂ)
  let cC : ℂ := Complex.I * ((U₁ + U₂ : ℝ) : ℂ) - ((lam * sε : ℝ) : ℂ)
  let dC : ℂ := Complex.I * ((U₁ * sε + Real.sqrt ε * (U₁ + U₂) : ℝ) : ℂ) -
    (((lam / 2) * sε ^ 2 + (ε ^ 2 / 2) * (lam * U₁ ^ 2 + U₂ ^ 2) : ℝ) : ℂ)
  have hfun : (fun V : ℝ => Complex.exp (origExponent lam ε (TLin ε (mk4 U₁ U₂ W V)))) =
      (fun V : ℝ => Complex.exp (bC * (V : ℂ) ^ 2 + cC * (V : ℂ) + dC)) := by
    ext V
    congr 1
    simpa [bC, cC, dC, sε, mk4] using origExponent_TLin (lam := lam) hε (mk4 U₁ U₂ W V)
  rw [hfun]
  have hb : bC.re < 0 := by
    simp only [bC, Complex.neg_re, Complex.ofReal_re]
    linarith
  rw [integral_cexp_quadratic hb cC dC]
  congr 1
  · have hpi : 0 ≤ 2 * Real.pi / (lam + 1) := by positivity
    have hnb : (↑Real.pi / -bC : ℂ) = ((2 * Real.pi / (lam + 1) : ℝ) : ℂ) := by
      simp only [bC, neg_neg]
      push_cast
      field_simp [hlp.ne']
    rw [hnb, Real.sqrt_eq_rpow, Complex.ofReal_cpow hpi]
    norm_num
  · congr 1
    have hc2 : cC ^ 2 = ((((lam * sε) ^ 2 - (U₁ + U₂) ^ 2 : ℝ) : ℂ)) -
        Complex.I * (((2 * lam * sε * (U₁ + U₂) : ℝ) : ℂ)) := by
      simp only [cC]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have h4b : (4 : ℂ) * bC = (((-(2 * (lam + 1)) : ℝ) : ℂ)) := by
      simp only [bC]
      push_cast
      ring
    rw [hc2, h4b]
    simp only [dC, reducedExponent, sε]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.normSq_apply, zero_mul, mul_zero, sub_zero, zero_sub, add_zero]
      field_simp [hlp.ne']
      ring
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.normSq_apply, one_mul, mul_zero, sub_zero, zero_sub, add_zero]
      field_simp [hlp.ne']
      ring

/-! ## Section 4: Fubini reduction to 3D positive octant and Dominated Convergence -/

private def posOctant : Set (Fin 3 → ℝ) :=
  {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2}

private lemma measurableSet_posOctant : MeasurableSet posOctant := by
  have h0 : MeasurableSet {u : Fin 3 → ℝ | 0 ≤ u 0} :=
    (isClosed_le continuous_const (continuous_apply 0)).measurableSet
  have h1 : MeasurableSet {u : Fin 3 → ℝ | 0 ≤ u 1} :=
    (isClosed_le continuous_const (continuous_apply 1)).measurableSet
  have h2 : MeasurableSet {u : Fin 3 → ℝ | 0 ≤ u 2} :=
    (isClosed_le continuous_const (continuous_apply 2)).measurableSet
  exact h0.inter (h1.inter h2)

private lemma integrable_exp_neg_quad_fin3 {c₀ c₁ c₂ : ℝ} (h0 : 0 < c₀) (h1 : 0 < c₁) (h2 : 0 < c₂) :
    Integrable (fun u : Fin 3 → ℝ =>
      Real.exp (-(c₀ * (u 0) ^ 2 + c₁ * (u 1) ^ 2 + c₂ * (u 2) ^ 2))) volume := by
  let f : Fin 3 → ℝ → ℝ := fun i x => Real.exp (-(mk3 c₀ c₁ c₂ i * x ^ 2))
  have heq : (fun u : Fin 3 → ℝ =>
      Real.exp (-(c₀ * (u 0) ^ 2 + c₁ * (u 1) ^ 2 + c₂ * (u 2) ^ 2))) =
      (fun u : Fin 3 → ℝ => ∏ i : Fin 3, f i (u i)) := by
    ext u
    simp only [f, Fin.prod_univ_three, mk3, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  have hvol : (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  rw [hvol]
  exact MeasureTheory.Integrable.fintype_prod (f := f) fun i => by
    fin_cases i
    · simpa [f, mk3, neg_mul] using integrable_exp_neg_mul_sq h0
    · simpa [f, mk3, neg_mul] using integrable_exp_neg_mul_sq h1
    · simpa [f, mk3, neg_mul] using integrable_exp_neg_mul_sq h2

private lemma damped_eq_octant_integral {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    OMA.S_mo_229290.damped aVec bVec (etaRay lam ε) =
      (((1 / 4 : ℝ) * Real.sqrt (2 * Real.pi / (lam + 1)) : ℝ) : ℂ) *
        ∫ u : Fin 3 → ℝ in posOctant, Complex.exp (reducedExponent lam ε (u 0) (u 1) (u 2)) := by
  have hlp : 0 < lam + 1 := by linarith
  -- Step 1: linear change of variables on Fin 4 → ℝ
  have h1 : OMA.S_mo_229290.damped aVec bVec (etaRay lam ε) =
      (1 / 4 : ℝ) • ∫ y : Fin 4 → ℝ in posCone, Complex.exp (origExponent lam ε (TLin ε y)) := by
    unfold OMA.S_mo_229290.damped
    rw [← TLin_image_posCone hε]
    let TL := (TLin ε).toContinuousLinearMap
    have hTL : (TLin ε : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = (TL : (Fin 4 → ℝ) → (Fin 4 → ℝ)) := rfl
    rw [hTL]
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_posCone
      (fun y _ => TL.hasFDerivAt.hasFDerivWithinAt) (TLin_injective hε).injOn]
    simp_rw [show |TL.det| = (1 / 4 : ℝ) from det_TLin_abs hε]
    rw [integral_smul]
    rfl
  rw [h1]
  -- Step 2: split Fin 4 → ℝ into ℝ × (Fin 3 → ℝ) via piFinSuccAbove 3
  let e : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (3 : Fin 4)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (3 : Fin 4)
  have he_inv : ∀ p : ℝ × (Fin 3 → ℝ), e.symm p = mk4 (p.2 0) (p.2 1) (p.2 2) p.1 := by
    intro ⟨V, u⟩
    ext j
    fin_cases j
    · change Fin.insertNth (α := fun _ : Fin 4 => ℝ) 3 V u 0 = u 0; rfl
    · change Fin.insertNth (α := fun _ : Fin 4 => ℝ) 3 V u 1 = u 1; rfl
    · change Fin.insertNth (α := fun _ : Fin 4 => ℝ) 3 V u 2 = u 2; rfl
    · change Fin.insertNth (α := fun _ : Fin 4 => ℝ) 3 V u 3 = V; simp [Fin.insertNth]
  have hcone_pre : e.symm ⁻¹' posCone = Set.univ ×ˢ posOctant := by
    ext ⟨V, u⟩
    simp [he_inv, posCone, posOctant, mk4]
  have h2 : ∫ y : Fin 4 → ℝ in posCone, Complex.exp (origExponent lam ε (TLin ε y)) =
      ∫ p : ℝ × (Fin 3 → ℝ) in Set.univ ×ˢ posOctant,
        Complex.exp (origExponent lam ε (TLin ε (mk4 (p.2 0) (p.2 1) (p.2 2) p.1))) := by
    have h := hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun y => Complex.exp (origExponent lam ε (TLin ε y))) posCone
    rw [hcone_pre] at h
    rw [← h]
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_posOctant) ?_
    intro p _
    dsimp only
    rw [he_inv p]
  rw [h2]
  -- Step 3: prove joint integrability on volume.prod (volume.restrict posOctant)
  let G : ℝ × (Fin 3 → ℝ) → ℂ :=
    fun p => Complex.exp (origExponent lam ε (TLin ε (mk4 (p.2 0) (p.2 1) (p.2 2) p.1)))
  have hG_cont : Continuous G := by
    have hT : Continuous (TLin ε) := (TLin ε).toContinuousLinearMap.continuous
    have hpack : Continuous (fun p : ℝ × (Fin 3 → ℝ) => mk4 (p.2 0) (p.2 1) (p.2 2) p.1) := by
      rw [continuous_pi_iff]
      intro j
      fin_cases j <;> simp [mk4] <;> fun_prop
    have hexp : Continuous (origExponent lam ε) := by
      unfold origExponent
      fun_prop
    exact Complex.continuous_exp.comp (hexp.comp (hT.comp hpack))
  have hG_int : Integrable G (volume.prod (volume.restrict posOctant)) := by
    rw [integrable_prod_iff' hG_cont.aestronglyMeasurable]
    have hnorm : ∀ (u : Fin 3 → ℝ) (V : ℝ),
        ‖G (V, u)‖ = Real.exp (-((lam + 1) / 2) * (V + lam / (lam + 1) * (u 2 + ε * (u 0 + u 1))) ^ 2) *
          Real.exp (-(lam / (2 * (lam + 1)) * (u 2 + ε * (u 0 + u 1)) ^ 2 +
            (ε ^ 2 / 2) * (lam * (u 0) ^ 2 + (u 1) ^ 2))) := by
      intro u V
      simp only [G, Complex.norm_exp]
      have hre := origExponent_TLin_re hlam hε (mk4 (u 0) (u 1) (u 2) V)
      simp only [mk4] at hre
      rw [hre, ← Real.exp_add]
      congr 1; ring
    refine ⟨Eventually.of_forall fun u => ?_, ?_⟩
    · have hmeasV : AEStronglyMeasurable (fun V : ℝ => G (V, u)) volume :=
        (hG_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      rw [← integrable_norm_iff hmeasV]
      have hfn : (fun V : ℝ => ‖G (V, u)‖) =
          (fun V => Real.exp (-((lam + 1) / 2) * (V + lam / (lam + 1) * (u 2 + ε * (u 0 + u 1))) ^ 2) *
            Real.exp (-(lam / (2 * (lam + 1)) * (u 2 + ε * (u 0 + u 1)) ^ 2 +
              (ε ^ 2 / 2) * (lam * (u 0) ^ 2 + (u 1) ^ 2)))) := by
        ext V; exact hnorm u V
      rw [hfn]
      have hgauss : Integrable (fun V : ℝ => Real.exp (-((lam + 1) / 2) * V ^ 2)) volume := by
        simpa [neg_mul] using integrable_exp_neg_mul_sq (by linarith : 0 < (lam + 1) / 2)
      exact (hgauss.comp_add_right (lam / (lam + 1) * (u 2 + ε * (u 0 + u 1)))).mul_const _
    · let c₀ : ℝ := ε ^ 2 * lam / 2
      let c₁ : ℝ := ε ^ 2 / 2
      let c₂ : ℝ := lam / (2 * (lam + 1))
      have hc0 : 0 < c₀ := by positivity
      have hc1 : 0 < c₁ := by positivity
      have hc2 : 0 < c₂ := by positivity
      have hdom : Integrable (fun u : Fin 3 → ℝ =>
          Real.sqrt (Real.pi / ((lam + 1) / 2)) *
            Real.exp (-(c₀ * (u 0) ^ 2 + c₁ * (u 1) ^ 2 + c₂ * (u 2) ^ 2)))
          (volume.restrict posOctant) :=
        ((integrable_exp_neg_quad_fin3 hc0 hc1 hc2).const_mul _).integrableOn
      have hmeas : AEStronglyMeasurable (fun u : Fin 3 → ℝ => ∫ V : ℝ, ‖G (V, u)‖)
          (volume.restrict posOctant) := by
        have hswap : Continuous (fun p : (Fin 3 → ℝ) × ℝ => ‖G (p.2, p.1)‖) :=
          hG_cont.norm.comp continuous_swap
        exact hswap.aestronglyMeasurable.integral_prod_right'
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_posOctant] with u hu
      have hVint : ∫ V : ℝ, ‖G (V, u)‖ =
          Real.sqrt (Real.pi / ((lam + 1) / 2)) *
            Real.exp (-(lam / (2 * (lam + 1)) * (u 2 + ε * (u 0 + u 1)) ^ 2 +
              (ε ^ 2 / 2) * (lam * (u 0) ^ 2 + (u 1) ^ 2))) := by
        simp_rw [hnorm u]
        rw [integral_mul_const]
        congr 1
        have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun V : ℝ => Real.exp (-((lam + 1) / 2) * V ^ 2))
          (lam / (lam + 1) * (u 2 + ε * (u 0 + u 1)))
        rw [hshift]
        simpa [neg_mul] using integral_gaussian ((lam + 1) / 2)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hVint]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      obtain ⟨hu0, hu1, hu2⟩ := hu
      have hsq : (u 2) ^ 2 ≤ (u 2 + ε * (u 0 + u 1)) ^ 2 := by
        have : 0 ≤ ε * (u 0 + u 1) := by positivity
        nlinarith
      have hmul : lam / (2 * (lam + 1)) * (u 2) ^ 2 ≤
          lam / (2 * (lam + 1)) * (u 2 + ε * (u 0 + u 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      simp only [c₀, c₁, c₂]
      linarith
  -- Step 4: apply Fubini (`integral_prod_symm`) and `gaussian_V_integral`
  have hprod_eq : Measure.restrict ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ)))
      ((Set.univ : Set ℝ) ×ˢ posOctant) =
      (volume : Measure ℝ).prod ((volume : Measure (Fin 3 → ℝ)).restrict posOctant) := by
    rw [← MeasureTheory.Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin 3 → ℝ))) (Set.univ : Set ℝ) posOctant, Measure.restrict_univ]
  change (1 / 4 : ℝ) • ∫ p : ℝ × (Fin 3 → ℝ), G p ∂
      Measure.restrict ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ)))
        ((Set.univ : Set ℝ) ×ˢ posOctant) = _
  rw [hprod_eq, integral_prod_symm G hG_int]
  have hinner : ∀ u : Fin 3 → ℝ, ∫ V : ℝ, G (V, u) =
      ((Real.sqrt (2 * Real.pi / (lam + 1)) : ℝ) : ℂ) *
        Complex.exp (reducedExponent lam ε (u 0) (u 1) (u 2)) :=
    fun u => gaussian_V_integral hlam hε (u 0) (u 1) (u 2)
  simp_rw [hinner]
  rw [integral_const_mul, Complex.real_smul]
  push_cast
  ring

/-! ## Section 5: Limit as `ε → 0⁺` via Dominated Convergence -/

private noncomputable def limExponent (lam U₁ U₂ W : ℝ) : ℂ :=
  ((-((U₁ + U₂) ^ 2 / (2 * (lam + 1))) - lam * W ^ 2 / (2 * (lam + 1)) : ℝ) : ℂ) +
    Complex.I * ((((U₁ - lam * U₂) / (lam + 1)) * W : ℝ) : ℂ)

private noncomputable def limVal (lam : ℝ) : ℂ :=
  (((1 / 4 : ℝ) * Real.sqrt (2 * Real.pi / (lam + 1)) : ℝ) : ℂ) *
    ∫ u : Fin 3 → ℝ in posOctant, Complex.exp (limExponent lam (u 0) (u 1) (u 2))

private lemma tendsto_damped_etaRay {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε => OMA.S_mo_229290.damped aVec bVec (etaRay lam ε))
      (𝓝[Ioi 0] 0) (𝓝 (limVal lam)) := by
  have hlp : 0 < lam + 1 := by linarith
  have hev : (fun ε => OMA.S_mo_229290.damped aVec bVec (etaRay lam ε)) =ᶠ[𝓝[Ioi 0] 0]
      (fun ε => (((1 / 4 : ℝ) * Real.sqrt (2 * Real.pi / (lam + 1)) : ℝ) : ℂ) *
        ∫ u : Fin 3 → ℝ in posOctant, Complex.exp (reducedExponent lam ε (u 0) (u 1) (u 2))) :=
    eventually_nhdsWithin_of_forall fun ε hε => damped_eq_octant_integral hlam hε
  rw [tendsto_congr' hev]
  refine Tendsto.const_mul _ ?_
  let c₁ : ℝ := 1 / (2 * (lam + 1))
  let c₂ : ℝ := lam / (2 * (lam + 1))
  have hc1 : 0 < c₁ := by positivity
  have hc2 : 0 < c₂ := by positivity
  let bound : (Fin 3 → ℝ) → ℝ :=
    fun u => Real.exp (-(c₁ * (u 0) ^ 2 + c₁ * (u 1) ^ 2 + c₂ * (u 2) ^ 2))
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun ε _ => ?_
    have hcont : Continuous (fun u : Fin 3 → ℝ =>
        Complex.exp (reducedExponent lam ε (u 0) (u 1) (u 2))) := by
      unfold reducedExponent
      fun_prop
    exact hcont.aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun ε hε => ?_
    filter_upwards [ae_restrict_mem measurableSet_posOctant] with u hu
    obtain ⟨hu0, hu1, hu2⟩ := hu
    simp only [Complex.norm_exp, reducedExponent, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero, bound, c₁, c₂]
    refine Real.exp_le_exp.mpr ?_
    have hsq1 : (u 0) ^ 2 + (u 1) ^ 2 ≤ (u 0 + u 1) ^ 2 := by nlinarith
    have hsq2 : (u 2) ^ 2 ≤ (u 2 + ε * (u 0 + u 1)) ^ 2 := by
      have hεp : 0 < ε := hε
      have : 0 ≤ ε * (u 0 + u 1) := by positivity
      nlinarith
    have h1 : (u 0) ^ 2 / (2 * (lam + 1)) + (u 1) ^ 2 / (2 * (lam + 1)) ≤
        (u 0 + u 1) ^ 2 / (2 * (lam + 1)) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsq1 (by positivity)
    have h2 : lam * (u 2) ^ 2 / (2 * (lam + 1)) ≤
        lam * (u 2 + ε * (u 0 + u 1)) ^ 2 / (2 * (lam + 1)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 hlam.le) (by positivity)
    have h3 : 0 ≤ (ε ^ 2 / 2) * (lam * (u 0) ^ 2 + (u 1) ^ 2) := by positivity
    linarith [show 1 / (2 * (lam + 1)) * (u 0) ^ 2 = (u 0) ^ 2 / (2 * (lam + 1)) by ring,
      show 1 / (2 * (lam + 1)) * (u 1) ^ 2 = (u 1) ^ 2 / (2 * (lam + 1)) by ring,
      show lam / (2 * (lam + 1)) * (u 2) ^ 2 = lam * (u 2) ^ 2 / (2 * (lam + 1)) by ring]
  · exact (integrable_exp_neg_quad_fin3 hc1 hc1 hc2).integrableOn
  · refine Eventually.of_forall fun u => ?_
    have hcont : Continuous (fun ε : ℝ => Complex.exp (reducedExponent lam ε (u 0) (u 1) (u 2))) := by
      unfold reducedExponent
      fun_prop
    have h0 : Complex.exp (reducedExponent lam 0 (u 0) (u 1) (u 2)) =
        Complex.exp (limExponent lam (u 0) (u 1) (u 2)) := by
      simp [reducedExponent, limExponent]
    rw [← h0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-! ## Section 6: Imaginary part at `λ = 1` vanishes; imaginary part at `λ = 2` is strictly negative -/

private noncomputable def imIntegrand (lam : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  Real.exp (-((u 0 + u 1) ^ 2 / (2 * (lam + 1))) - lam * (u 2) ^ 2 / (2 * (lam + 1))) *
    Real.sin (((u 0 - lam * u 1) / (lam + 1)) * u 2)

private lemma limExponent_im_part (lam : ℝ) (u : Fin 3 → ℝ) :
    (Complex.exp (limExponent lam (u 0) (u 1) (u 2))).im = imIntegrand lam u := by
  simp only [limExponent, imIntegrand, Complex.exp_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]

private lemma integrable_limExp {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun u : Fin 3 → ℝ => Complex.exp (limExponent lam (u 0) (u 1) (u 2)))
      (volume.restrict posOctant) := by
  have hlp : 0 < lam + 1 := by linarith
  let c₁ : ℝ := 1 / (2 * (lam + 1))
  let c₂ : ℝ := lam / (2 * (lam + 1))
  have hdom : Integrable (fun u : Fin 3 → ℝ =>
      Real.exp (-(c₁ * (u 0) ^ 2 + c₁ * (u 1) ^ 2 + c₂ * (u 2) ^ 2)))
      (volume.restrict posOctant) :=
    (integrable_exp_neg_quad_fin3 (by positivity) (by positivity) (by positivity)).integrableOn
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun u : Fin 3 → ℝ => Complex.exp (limExponent lam (u 0) (u 1) (u 2))) := by
      unfold limExponent; fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_posOctant] with u hu
    obtain ⟨hu0, hu1, _⟩ := hu
    simp only [Complex.norm_exp, limExponent, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero, c₁, c₂]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 ≤ (u 0 + u 1) ^ 2 := by nlinarith
    have h1 : (u 0) ^ 2 / (2 * (lam + 1)) + (u 1) ^ 2 / (2 * (lam + 1)) ≤
        (u 0 + u 1) ^ 2 / (2 * (lam + 1)) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    linarith [show 1 / (2 * (lam + 1)) * (u 0) ^ 2 = (u 0) ^ 2 / (2 * (lam + 1)) by ring,
      show 1 / (2 * (lam + 1)) * (u 1) ^ 2 = (u 1) ^ 2 / (2 * (lam + 1)) by ring,
      show lam / (2 * (lam + 1)) * (u 2) ^ 2 = lam * (u 2) ^ 2 / (2 * (lam + 1)) by ring]

private lemma limVal_im {lam : ℝ} (hlam : 0 < lam) :
    (limVal lam).im = (1 / 4 : ℝ) * Real.sqrt (2 * Real.pi / (lam + 1)) *
      ∫ u : Fin 3 → ℝ in posOctant, imIntegrand lam u := by
  unfold limVal
  rw [Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  congr 1
  have him := Complex.imCLM.integral_comp_comm (integrable_limExp hlam)
  simp only [Complex.imCLM_apply] at him
  rw [← him]
  congr 1
  ext u
  exact limExponent_im_part lam u

private def swap01Mat : Matrix (Fin 3) (Fin 3) ℝ
  | 0, 1 => 1
  | 1, 0 => 1
  | 2, 2 => 1
  | _, _ => 0

private lemma limVal_one_im : (limVal 1).im = 0 := by
  rw [limVal_im zero_lt_one]
  suffices h0 : ∫ u : Fin 3 → ℝ in posOctant, imIntegrand 1 u = 0 by rw [h0, mul_zero]
  let S : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' swap01Mat
  have hS_app : ∀ u : Fin 3 → ℝ, S u 0 = u 1 ∧ S u 1 = u 0 ∧ S u 2 = u 2 := by
    intro u
    simp only [S, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, swap01Mat]
    refine ⟨by ring, by ring, by ring⟩
  have hS_inv : ∀ u : Fin 3 → ℝ, S (S u) = u := by
    intro u
    ext i
    obtain ⟨h0, h1, h2⟩ := hS_app u
    obtain ⟨h0', h1', h2'⟩ := hS_app (S u)
    fin_cases i
    · change S (S u) 0 = u 0; rw [h0', h1]
    · change S (S u) 1 = u 1; rw [h1', h0]
    · change S (S u) 2 = u 2; rw [h2', h2]
  have hS_inj : Function.Injective S := Function.LeftInverse.injective hS_inv
  have hS_det : |(S.toContinuousLinearMap).det| = 1 := by
    change |LinearMap.det S| = 1
    rw [show S = Matrix.toLin' swap01Mat from rfl, LinearMap.det_toLin', Matrix.det_fin_three]
    simp [swap01Mat]
  have hS_img : S '' posOctant = posOctant := by
    ext u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2⟩, rfl⟩
      obtain ⟨h0, h1, h2⟩ := hS_app v
      exact ⟨by rw [h0]; exact hv1, by rw [h1]; exact hv0, by rw [h2]; exact hv2⟩
    · rintro ⟨hu0, hu1, hu2⟩
      refine ⟨S u, ?_, hS_inv u⟩
      obtain ⟨h0, h1, h2⟩ := hS_app u
      exact ⟨by rw [h0]; exact hu1, by rw [h1]; exact hu0, by rw [h2]; exact hu2⟩
  have heq : ∫ u : Fin 3 → ℝ in posOctant, imIntegrand 1 u =
      ∫ u : Fin 3 → ℝ in posOctant, imIntegrand 1 (S u) := by
    let SC := S.toContinuousLinearMap
    have hSC : (S : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = (SC : (Fin 3 → ℝ) → (Fin 3 → ℝ)) := rfl
    conv_lhs => rw [← hS_img, hSC]
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_posOctant
      (fun u _ => SC.hasFDerivAt.hasFDerivWithinAt) hS_inj.injOn]
    simp_rw [show |SC.det| = 1 from hS_det, one_smul]
    rfl
  have hneg : ∀ u : Fin 3 → ℝ, imIntegrand 1 (S u) = -imIntegrand 1 u := by
    intro u
    obtain ⟨h0, h1, h2⟩ := hS_app u
    simp only [imIntegrand, h0, h1, h2]
    rw [show ((u 1 - 1 * u 0) / (1 + 1)) * u 2 = -(((u 0 - 1 * u 1) / (1 + 1)) * u 2) by ring,
      Real.sin_neg, mul_neg, show u 1 + u 0 = u 0 + u 1 by ring]
  simp_rw [hneg] at heq
  rw [integral_neg] at heq
  linarith

/-! ### Exact 1D Gaussian-sine integral on `(0, ∞)` -/

private lemma integral_Ioi_mul_exp_mul_sin {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ s in Ioi (0 : ℝ), s * Real.exp (-a * s ^ 2) * Real.sin (b * s) =
      b / (4 * a) * Real.sqrt (Real.pi / a) * Real.exp (-(b ^ 2 / (4 * a))) := by
  let F : ℝ → ℝ := fun s => -(1 / (2 * a)) * Real.exp (-a * s ^ 2) * Real.sin (b * s)
  let F' : ℝ → ℝ := fun s => s * Real.exp (-a * s ^ 2) * Real.sin (b * s) -
    (b / (2 * a)) * Real.exp (-a * s ^ 2) * Real.cos (b * s)
  have hderiv : ∀ s : ℝ, HasDerivAt F (F' s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-2 * a * s) s := by
      have h := (hasDerivAt_pow 2 s).const_mul (-a)
      have heq : -a * ((2 : ℕ) * s ^ (2 - 1)) = -2 * a * s := by norm_num; ring
      rwa [heq] at h
    have h2 : HasDerivAt (fun x => Real.exp (-a * x ^ 2)) (Real.exp (-a * s ^ 2) * (-2 * a * s)) s :=
      h1.exp
    have h3 : HasDerivAt (fun x => Real.sin (b * x)) (Real.cos (b * s) * b) s := by
      have h := ((hasDerivAt_id s).const_mul b).sin
      simpa only [id, mul_one] using h
    have h4 := (h2.const_mul (-(1 / (2 * a)))).mul h3
    have heq4 : -(1 / (2 * a)) * (Real.exp (-a * s ^ 2) * (-2 * a * s)) * Real.sin (b * s) +
        -(1 / (2 * a)) * Real.exp (-a * s ^ 2) * (Real.cos (b * s) * b) = F' s := by
      dsimp only [F']
      field_simp [ha.ne']
      ring
    rwa [heq4] at h4
  have hbound_mul : ∀ s : ℝ, |s| * Real.exp (-a * s ^ 2) ≤
      (1 + 1 / (2 * a)) * Real.exp (-(a / 2) * s ^ 2) := by
    intro s
    have h1 : |s| ≤ 1 / (2 * a) + (a / 2) * s ^ 2 := by
      have hsq : 0 ≤ (a / 2) * (|s| - 1 / a) ^ 2 := by positivity
      have hsqa : |s| ^ 2 = s ^ 2 := sq_abs s
      have hmul : (a / 2) * (|s| - 1 / a) ^ 2 = (a / 2) * s ^ 2 - |s| + 1 / (2 * a) := by
        have hstep : (a / 2) * (|s| - 1 / a) ^ 2 = (a / 2) * |s| ^ 2 - |s| + 1 / (2 * a) := by
          field_simp [ha.ne']; ring
        rw [hstep, hsqa]
      linarith
    have h2 : 1 / (2 * a) + (a / 2) * s ^ 2 ≤ (1 + 1 / (2 * a)) * (1 + (a / 2) * s ^ 2) := by
      have hpos : 0 ≤ 1 + (1 / 4) * s ^ 2 := by positivity
      have hdiff : (1 + 1 / (2 * a)) * (1 + (a / 2) * s ^ 2) - (1 / (2 * a) + (a / 2) * s ^ 2) =
          1 + (1 / 4) * s ^ 2 := by
        field_simp [ha.ne']; ring
      linarith
    have h3 : 1 + (a / 2) * s ^ 2 ≤ Real.exp ((a / 2) * s ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * s ^ 2)]
    have h4 : |s| ≤ (1 + 1 / (2 * a)) * Real.exp ((a / 2) * s ^ 2) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    calc |s| * Real.exp (-a * s ^ 2)
        ≤ (1 + 1 / (2 * a)) * Real.exp ((a / 2) * s ^ 2) * Real.exp (-a * s ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = (1 + 1 / (2 * a)) * Real.exp (-(a / 2) * s ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_sin : IntegrableOn (fun s => s * Real.exp (-a * s ^ 2) * Real.sin (b * s)) (Ioi 0) volume := by
    have hgauss : Integrable (fun s : ℝ => Real.exp (-(a / 2) * s ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)
    refine (hgauss.const_mul (1 + 1 / (2 * a))).integrableOn.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans (hbound_mul s)
  have hint_cos : IntegrableOn (fun s => (b / (2 * a)) * Real.exp (-a * s ^ 2) * Real.cos (b * s)) (Ioi 0) volume := by
    have hgauss : Integrable (fun s : ℝ => Real.exp (-a * s ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq ha
    refine (hgauss.const_mul |b / (2 * a)|).integrableOn.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hint_F' : IntegrableOn F' (Ioi 0) volume := hint_sin.sub hint_cos
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s => (1 / (2 * a)) * Real.exp (-a * s ^ 2)) (fun s => ?_) ?_
    · simp only [F, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (show 0 < 1 / (2 * a) by positivity),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    · have hsq : Tendsto (fun s : ℝ => a * s ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop ha
      have hexp : Tendsto (fun s : ℝ => Real.exp (-a * s ^ 2)) atTop (𝓝 0) := by
        have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
        exact h.congr fun s => by simp [neg_mul]
      simpa using hexp.const_mul (1 / (2 * a))
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    have : Continuous F := by unfold F; fun_prop
    exact this.continuousWithinAt
  have hF0 : F 0 = 0 := by simp [F]
  have hFT := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont
    (fun s _ => hderiv s) hint_F' hF_tendsto
  rw [hF0, sub_zero] at hFT
  have hIBP : ∫ s in Ioi (0 : ℝ), s * Real.exp (-a * s ^ 2) * Real.sin (b * s) =
      (b / (2 * a)) * ∫ s in Ioi (0 : ℝ), Real.exp (-a * s ^ 2) * Real.cos (b * s) := by
    have hsub := integral_sub hint_sin hint_cos
    change ∫ s in Ioi (0 : ℝ), F' s = _ at hsub
    rw [hFT] at hsub
    have hpull : ∫ s in Ioi (0 : ℝ), (b / (2 * a)) * Real.exp (-a * s ^ 2) * Real.cos (b * s) =
        (b / (2 * a)) * ∫ s in Ioi (0 : ℝ), Real.exp (-a * s ^ 2) * Real.cos (b * s) := by
      simp_rw [mul_assoc]
      exact integral_const_mul _ _
    linarith
  rw [hIBP]
  let g : ℝ → ℝ := fun s => Real.exp (-a * s ^ 2) * Real.cos (b * s)
  have hg_int : Integrable g volume := by
    have hgauss : Integrable (fun s : ℝ => Real.exp (-a * s ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq ha
    refine hgauss.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hg_even : ∀ s : ℝ, g (-s) = g s := by
    intro s; simp [g, Real.cos_neg]
  have hhalf : ∫ s in Ioi (0 : ℝ), g s = (1 / 2 : ℝ) * ∫ s : ℝ, g s := by
    have hIic : ∫ s in Iic (0 : ℝ), g s = ∫ s in Ioi (0 : ℝ), g s := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio]
      have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by
        ext s; simp
      have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Iio 0)
      rw [hpre] at h
      rw [← h]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => hg_even s
    have hsplit := MeasureTheory.integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) hg_int
    rw [compl_Iic] at hsplit
    linarith
  have hfull : ∫ s : ℝ, g s = Real.sqrt (Real.pi / a) * Real.exp (-(b ^ 2 / (4 * a))) := by
    let hC : ℝ → ℂ := fun s => Complex.exp ((-((a : ℝ) : ℂ)) * (s : ℂ) ^ 2 +
      (Complex.I * (b : ℂ)) * (s : ℂ) + 0)
    have hhC_int : Integrable hC volume := by
      have hgauss : Integrable (fun s : ℝ => Real.exp (-a * s ^ 2)) volume := by
        simpa [neg_mul] using integrable_exp_neg_mul_sq ha
      refine hgauss.mono' (by unfold hC; fun_prop) (Eventually.of_forall fun s => ?_)
      simp only [hC, ← Complex.ofReal_pow, Complex.norm_exp, add_zero, Complex.add_re,
        Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, neg_mul]
      exact le_rfl
    have hre_pt : ∀ s : ℝ, (hC s).re = g s := by
      intro s
      simp only [hC, g, ← Complex.ofReal_pow, add_zero, Complex.exp_re, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, mul_zero, sub_zero, neg_zero, add_zero, zero_add, neg_mul]
    have hre_int : (∫ s : ℝ, hC s).re = ∫ s : ℝ, g s := by
      have := Complex.reCLM.integral_comp_comm hhC_int
      simp only [Complex.reCLM_apply] at this
      rw [← this]
      exact integral_congr_ae (Eventually.of_forall hre_pt)
    rw [← hre_int]
    have hq := integral_cexp_quadratic (b := -((a : ℝ) : ℂ)) (by simp [ha]) (Complex.I * (b : ℂ)) 0
    change ∫ s : ℝ, hC s = _ at hq
    rw [hq]
    have hpi : 0 ≤ Real.pi / a := by positivity
    have h1 : (↑Real.pi / -(-((a : ℝ) : ℂ))) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
      rw [neg_neg, ← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow hpi]
      norm_num
    have h2 : (0 : ℂ) - (Complex.I * (b : ℂ)) ^ 2 / (4 * -((a : ℝ) : ℂ)) =
        ((-(b ^ 2 / (4 * a)) : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]
      push_cast
      field_simp [ha.ne']
      ring
    rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [show (∫ s in Ioi (0 : ℝ), Real.exp (-a * s ^ 2) * Real.cos (b * s)) = ∫ s in Ioi (0 : ℝ), g s from rfl,
    hhalf, hfull]
  ring

/-! ### Strictly negative imaginary part at `λ = 2` -/

private noncomputable def hSlice (W u : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.sqrt (6 * Real.pi) * W * u *
    Real.exp (-(W ^ 2 / 3) - (3 / 2 : ℝ) * u ^ 2 * W ^ 2)

private lemma hSlice_neg (W u : ℝ) : hSlice W (-u) = -hSlice W u := by
  simp only [hSlice, neg_sq]
  ring

private lemma hSlice_neg_of_neg {W u : ℝ} (hW : 0 < W) (hu : u < 0) : hSlice W u < 0 := by
  unfold hSlice
  have h1 : 0 < (3 / 2 : ℝ) * Real.sqrt (6 * Real.pi) * W := by positivity
  have h2 : 0 < Real.exp (-(W ^ 2 / 3) - (3 / 2 : ℝ) * u ^ 2 * W ^ 2) := Real.exp_pos _
  have h3 : (3 / 2 : ℝ) * Real.sqrt (6 * Real.pi) * W * u < 0 := mul_neg_of_pos_of_neg h1 hu
  exact mul_neg_of_neg_of_pos h3 h2

private lemma inner_simplex_integral {W : ℝ} (_hW : 0 < W) :
    ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      Real.exp (-((p.1 + p.2) ^ 2 / 6) - W ^ 2 / 3) * Real.sin (((p.1 - 2 * p.2) / 3) * W) =
      ∫ t in (0 : ℝ)..1, hSlice W (t - 2 / 3) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * q.2, q.1 * (1 - q.2))
  let Φ' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun q =>
    (q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (q.1 • (0 - ContinuousLinearMap.snd ℝ ℝ ℝ) + (1 - q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hderiv : ∀ q : ℝ × ℝ, HasFDerivAt Φ (Φ' q) q := by
    intro q
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))).prodMk
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).mul
        ((hasFDerivAt_const (1 : ℝ) q).sub
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))))
  have hdet : ∀ q : ℝ × ℝ, (Φ' q).det = -q.1 := by
    intro q
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.finTwoProd ℝ
    have hbm : LinearMap.det (Φ' q : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
        (LinearMap.toMatrix b b (Φ' q : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))).det :=
      (LinearMap.det_toMatrix b _).symm
    change LinearMap.det (Φ' q : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -q.1
    rw [hbm, Matrix.det_fin_two]
    have hb0 : b 0 = (1, 0) := by simp [b, Module.Basis.finTwoProd]
    have hb1 : b 1 = (0, 1) := by simp [b, Module.Basis.finTwoProd]
    have hr0 : ∀ p : ℝ × ℝ, b.repr p 0 = p.1 := fun p => by simp [b, Module.Basis.finTwoProd]
    have hr1 : ∀ p : ℝ × ℝ, b.repr p 1 = p.2 := fun p => by simp [b, Module.Basis.finTwoProd]
    simp only [LinearMap.toMatrix_apply, hb0, hb1, hr0, hr1, Φ', ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply, zero_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have himg : Φ '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht0, ht1⟩, hEq⟩
      simp only [Φ, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact ⟨mul_pos hs ht0, mul_pos hs (sub_pos.mpr ht1)⟩
    · rintro ⟨hu, hv⟩
      have hup : 0 < u := hu
      have hvp : 0 < v := hv
      have hs : 0 < u + v := by linarith
      refine ⟨(u + v, u / (u + v)), ⟨hs, div_pos hup hs, (div_lt_one hs).mpr (by linarith)⟩, ?_⟩
      simp only [Φ, Prod.mk.injEq]
      constructor
      · field_simp [hs.ne']
      · field_simp [hs.ne']; ring
  have hinj : Set.InjOn Φ (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
    rintro ⟨s₁, t₁⟩ ⟨hs₁, _, _⟩ ⟨s₂, t₂⟩ ⟨hs₂, _, _⟩ hEq
    simp only [Φ, Prod.mk.injEq] at hEq
    have hs : s₁ = s₂ := by linarith [hEq.1, hEq.2]
    subst hs
    have ht : t₁ = t₂ := mul_left_cancel₀ hs₁.ne' hEq.1
    rw [ht]
  rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioi.prod measurableSet_Ioo)
    (fun q _ => (hderiv q).hasFDerivWithinAt) hinj]
  let K : ℝ × ℝ → ℝ := fun q =>
    q.1 * Real.exp (-(q.1 ^ 2 / 6) - W ^ 2 / 3) * Real.sin (q.1 * (q.2 - 2 / 3) * W)
  have hcongr : ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      |(Φ' q).det| • (Real.exp (-(((Φ q).1 + (Φ q).2) ^ 2 / 6) - W ^ 2 / 3) *
        Real.sin ((((Φ q).1 - 2 * (Φ q).2) / 3) * W)) =
      ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1, K q := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨s, t⟩ ⟨hs, _, _⟩
    dsimp only
    rw [hdet (s, t), abs_neg, abs_of_pos hs, smul_eq_mul]
    simp only [Φ, K]
    have h1 : s * t + s * (1 - t) = s := by ring
    have h2 : (s * t - 2 * (s * (1 - t))) / 3 * W = s * (t - 2 / 3) * W := by ring
    rw [h1, h2]
    ring
  rw [hcongr]
  have hK_int : Integrable K ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hdom_s : Integrable (fun s : ℝ => s * Real.exp (-(s ^ 2 / 6))) (volume.restrict (Ioi (0 : ℝ))) := by
      have hgauss : Integrable (fun s : ℝ => Real.exp (-(1 / 12 : ℝ) * s ^ 2)) volume := by
        simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 12)
      refine (hgauss.const_mul 4).integrableOn.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsp : 0 < s := hs
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : s ≤ 4 * (1 + s ^ 2 / 12) := by nlinarith
      have h2 : 1 + s ^ 2 / 12 ≤ Real.exp (s ^ 2 / 12) := by linarith [Real.add_one_le_exp (s ^ 2 / 12)]
      calc s * Real.exp (-(s ^ 2 / 6))
          ≤ 4 * Real.exp (s ^ 2 / 12) * Real.exp (-(s ^ 2 / 6)) :=
            mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
              (Real.exp_pos _).le
        _ = 4 * Real.exp (-(1 / 12) * s ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hdom_t : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      integrable_const (1 : ℝ)
    have hdom : Integrable (fun q : ℝ × ℝ =>
        (q.1 * Real.exp (-(q.1 ^ 2 / 6))) * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      hdom_s.mul_prod hdom_t
    refine hdom.mono' (by unfold K; fun_prop) ?_
    rw [MeasureTheory.Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
    obtain ⟨hs, _, _⟩ := hq
    have hsp : 0 < q.1 := hs
    simp only [K, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hsp, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin (q.1 * (q.2 - 2 / 3) * W)| ≤ 1 := Real.abs_sin_le_one _
    have hexp : Real.exp (-(q.1 ^ 2 / 6) - W ^ 2 / 3) ≤ Real.exp (-(q.1 ^ 2 / 6)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc q.1 * Real.exp (-(q.1 ^ 2 / 6) - W ^ 2 / 3) * |Real.sin (q.1 * (q.2 - 2 / 3) * W)|
        ≤ q.1 * Real.exp (-(q.1 ^ 2 / 6) - W ^ 2 / 3) * 1 :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
      _ ≤ q.1 * Real.exp (-(q.1 ^ 2 / 6)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp hsp.le
  rw [show (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1)) from
      (MeasureTheory.Measure.prod_restrict _ _).symm]
  rw [integral_prod_symm K hK_int]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  have hpull : (fun s : ℝ => K (s, t)) = (fun s : ℝ =>
      Real.exp (-(W ^ 2 / 3)) * (s * Real.exp (-(1 / 6 : ℝ) * s ^ 2) * Real.sin (((t - 2 / 3) * W) * s))) := by
    ext s
    simp only [K]
    rw [show -(s ^ 2 / 6) - W ^ 2 / 3 = -(W ^ 2 / 3) + -(1 / 6 : ℝ) * s ^ 2 by ring, Real.exp_add]
    rw [show s * (t - 2 / 3) * W = ((t - 2 / 3) * W) * s by ring]
    ring
  rw [hpull, integral_const_mul, integral_Ioi_mul_exp_mul_sin (by norm_num : (0 : ℝ) < 1 / 6)]
  simp only [hSlice]
  rw [show Real.pi / (1 / 6 : ℝ) = 6 * Real.pi by ring]
  rw [show -(((t - 2 / 3) * W) ^ 2 / (4 * (1 / 6 : ℝ))) = -(3 / 2 : ℝ) * (t - 2 / 3) ^ 2 * W ^ 2 by ring]
  rw [show -(W ^ 2 / 3) - (3 / 2 : ℝ) * (t - 2 / 3) ^ 2 * W ^ 2 =
    -(W ^ 2 / 3) + -(3 / 2 : ℝ) * (t - 2 / 3) ^ 2 * W ^ 2 by ring, Real.exp_add]
  ring

private lemma intervalIntegral_hSlice_neg {W : ℝ} (hW : 0 < W) :
    ∫ t in (0 : ℝ)..1, hSlice W (t - 2 / 3) < 0 := by
  have hcont : Continuous (fun t : ℝ => hSlice W (t - 2 / 3)) := by
    unfold hSlice; fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := 1 / 3) (c := 1)
    (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)).symm
  rw [hsplit]
  have hzero : ∫ t in (1 / 3 : ℝ)..1, hSlice W (t - 2 / 3) = 0 := by
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => hSlice W u) (2 / 3 : ℝ)]
    rw [show (1 / 3 : ℝ) - 2 / 3 = -(1 / 3) by norm_num, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
    have hneg : ∫ u in -(1 / 3 : ℝ)..(1 / 3 : ℝ), hSlice W (-u) =
        ∫ u in -(1 / 3 : ℝ)..(1 / 3 : ℝ), hSlice W u := by
      simp [intervalIntegral.integral_comp_neg]
    have hodd : ∫ u in -(1 / 3 : ℝ)..(1 / 3 : ℝ), hSlice W (-u) =
        -(∫ u in -(1 / 3 : ℝ)..(1 / 3 : ℝ), hSlice W u) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ => hSlice_neg W u
    linarith
  rw [hzero, add_zero]
  have hpos : 0 < ∫ t in (0 : ℝ)..(1 / 3 : ℝ), (-hSlice W (t - 2 / 3)) := by
    refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 3)
      hcont.neg.continuousOn
      (fun t ht => le_of_lt (neg_pos.mpr (hSlice_neg_of_neg hW (by linarith [ht.2]))))
      ⟨1 / 6, ⟨by norm_num, by norm_num⟩, neg_pos.mpr (hSlice_neg_of_neg hW (by norm_num))⟩
  rw [intervalIntegral.integral_neg] at hpos
  linarith

private lemma limVal_two_im_neg : (limVal 2).im < 0 := by
  rw [limVal_im (by norm_num : (0 : ℝ) < 2)]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  let e2 : ℝ × (Fin 2 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow)
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) := e1.trans e2
  have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hmp2 : MeasurePreserving e2 (volume.prod volume) (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) := hmp2.comp hmp1
  have he_inv : ∀ q : ℝ × (ℝ × ℝ), e.symm q = mk3 q.2.1 q.2.2 q.1 := by
    intro ⟨W, U₁, U₂⟩
    ext j
    fin_cases j
    · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 W ![U₁, U₂] 0 = U₁; rfl
    · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 W ![U₁, U₂] 1 = U₂; rfl
    · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 W ![U₁, U₂] 2 = W; simp [Fin.insertNth]
  have hpre : e.symm ⁻¹' posOctant = Ici (0 : ℝ) ×ˢ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
    ext ⟨W, U₁, U₂⟩
    simp [he_inv, posOctant, mk3]
    tauto
  have hrestrict_eq :
      (volume.prod (volume.prod volume) : Measure (ℝ × (ℝ × ℝ))).restrict
        (Ici (0 : ℝ) ×ˢ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
    rw [← MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.prod_restrict]
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    rw [MeasureTheory.Measure.prod_restrict]
    rfl
  have h1 : ∫ u : Fin 3 → ℝ in posOctant, imIntegrand 2 u =
      ∫ q : ℝ × (ℝ × ℝ), imIntegrand 2 (mk3 q.2.1 q.2.2 q.1)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))) := by
    have h := hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding (imIntegrand 2) posOctant
    rw [hpre, hrestrict_eq] at h
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun q => by dsimp only; rw [he_inv q])
  rw [h1]
  let F : ℝ × (ℝ × ℝ) → ℝ := fun q => imIntegrand 2 (mk3 q.2.1 q.2.2 q.1)
  have hF_int : Integrable F
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))) := by
    have hdom1 : Integrable (fun W : ℝ => Real.exp (-(1 / 3 : ℝ) * W ^ 2)) (volume.restrict (Ioi (0 : ℝ))) :=
      (show Integrable (fun W : ℝ => Real.exp (-(1 / 3 : ℝ) * W ^ 2)) volume by
        simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 3)).integrableOn
    have hdom2 : Integrable (fun p : ℝ × ℝ => Real.exp (-(1 / 6 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 6 : ℝ) * p.2 ^ 2))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
      have hg : Integrable (fun x : ℝ => Real.exp (-(1 / 6 : ℝ) * x ^ 2)) volume := by
        simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 6)
      exact (hg.mul_prod hg).integrableOn
    have hdom := hdom1.mul_prod hdom2
    refine hdom.mono' (by unfold F imIntegrand mk3; fun_prop) ?_
    rw [MeasureTheory.Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))] with q hq
    obtain ⟨hW, hU1, hU2⟩ := hq
    simp only [F, imIntegrand, mk3, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : q.2.1 ^ 2 + q.2.2 ^ 2 ≤ (q.2.1 + q.2.2) ^ 2 := by nlinarith [hU1.out, hU2.out]
    linarith
  change ∫ q : ℝ × (ℝ × ℝ), F q ∂_ < 0
  rw [integral_prod F hF_int]
  have hS : ∀ W ∈ Ioi (0 : ℝ), ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F (W, p) =
      ∫ t in (0 : ℝ)..1, hSlice W (t - 2 / 3) := by
    intro W hW
    have hFeq : (fun p : ℝ × ℝ => F (W, p)) = (fun p : ℝ × ℝ =>
        Real.exp (-((p.1 + p.2) ^ 2 / 6) - W ^ 2 / 3) * Real.sin (((p.1 - 2 * p.2) / 3) * W)) := by
      ext p
      simp only [F, imIntegrand, mk3]
      congr 2 <;> ring
    rw [hFeq]
    exact inner_simplex_integral hW
  let S : ℝ → ℝ := fun W => ∫ t in (0 : ℝ)..1, hSlice W (t - 2 / 3)
  have hS_int : IntegrableOn S (Ioi 0) volume :=
    (hF_int.integral_prod_left).congr (ae_restrict_of_forall_mem measurableSet_Ioi hS)
  rw [setIntegral_congr_fun measurableSet_Ioi hS]
  have hpos : 0 < ∫ W in Ioi (0 : ℝ), (-S W) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun W => -S W) ∩ Ioi (0 : ℝ) := by
        intro W hW
        refine ⟨?_, hW⟩
        rw [Function.mem_support]
        exact (neg_pos.mpr (intervalIntegral_hSlice_neg hW)).ne'
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with W hW
      exact (neg_pos.mpr (intervalIntegral_hSlice_neg hW)).le
    · exact hS_int.neg
  rw [integral_neg] at hpos
  linarith

/-! ## Section 7: Final Disproof -/

theorem main_disproof : ¬ (type_of% @OMA.S_mo_229290.main) := by
  intro hmain
  obtain ⟨L, hL⟩ := hmain 4 (by norm_num) aVec bVec ab_ne_zero
  have h1 : Tendsto (fun ε => OMA.S_mo_229290.damped aVec bVec (etaRay 1 ε))
      (𝓝[Ioi 0] 0) (𝓝 L) := hL.comp (tendsto_etaRay zero_lt_one)
  have h2 : Tendsto (fun ε => OMA.S_mo_229290.damped aVec bVec (etaRay 2 ε))
      (𝓝[Ioi 0] 0) (𝓝 L) := hL.comp (tendsto_etaRay (by norm_num))
  have hL1 : limVal 1 = L := tendsto_nhds_unique (tendsto_damped_etaRay zero_lt_one) h1
  have hL2 : limVal 2 = L := tendsto_nhds_unique (tendsto_damped_etaRay (by norm_num)) h2
  have him_eq : (limVal 1).im = (limVal 2).im := by rw [hL1, hL2]
  linarith [limVal_one_im, limVal_two_im_neg]

end MO229290

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229290.main) :=
  MO229290.main_disproof
