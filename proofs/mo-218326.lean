import OMAStatements.S_mo_218326

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal ENNReal

namespace MO218326

open OMA.S_mo_218326

local instance matMeasurableSpace (k n : ℕ) : MeasurableSpace (Mat k n) :=
  OMA.S_mo_218326.instMeasurableSpaceMat k n

/-- Standard Gaussian product measure on `Fin N → ℝ`. -/
noncomputable def stdGauss (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N => gaussianReal 0 1

instance isProbabilityMeasure_stdGauss (N : ℕ) : IsProbabilityMeasure (stdGauss N) := by
  unfold stdGauss
  infer_instance

lemma norm₂_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ norm₂ x :=
  Real.sqrt_nonneg _

lemma norm₂_sq {n : ℕ} (x : Fin n → ℝ) : norm₂ x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma norm₂_eq_norm_toLp {n : ℕ} (x : Fin n → ℝ) :
    norm₂ x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [norm₂]

lemma norm₂_zero {n : ℕ} : norm₂ (0 : Fin n → ℝ) = 0 := by
  simp [norm₂]

lemma norm₂_neg {n : ℕ} (x : Fin n → ℝ) : norm₂ (-x) = norm₂ x := by
  simp [norm₂]

lemma norm₂_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : norm₂ (c • x) = |c| * norm₂ x := by
  rw [norm₂_eq_norm_toLp, norm₂_eq_norm_toLp]
  have h : WithLp.toLp 2 (c • x) = c • WithLp.toLp 2 x := rfl
  rw [h, norm_smul, Real.norm_eq_abs]

lemma norm₂_add_le {n : ℕ} (x y : Fin n → ℝ) : norm₂ (x + y) ≤ norm₂ x + norm₂ y := by
  rw [norm₂_eq_norm_toLp, norm₂_eq_norm_toLp, norm₂_eq_norm_toLp]
  exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma norm₂_sub_le {n : ℕ} (x y : Fin n → ℝ) : norm₂ (x - y) ≤ norm₂ x + norm₂ y := by
  rw [sub_eq_add_neg]
  simpa [norm₂_neg] using norm₂_add_le x (-y)

lemma abs_norm₂_sub_le {n : ℕ} (x y : Fin n → ℝ) : |norm₂ x - norm₂ y| ≤ norm₂ (x - y) := by
  rw [norm₂_eq_norm_toLp, norm₂_eq_norm_toLp, norm₂_eq_norm_toLp]
  exact abs_norm_sub_norm_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma abs_sum_mul_le_norm₂ {n : ℕ} (x y : Fin n → ℝ) :
    |∑ i, x i * y i| ≤ norm₂ x * norm₂ y := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [← norm₂_eq_norm_toLp, ← norm₂_eq_norm_toLp] at h
  have hin : @inner ℝ _ _ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = ∑ i, y i * x i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hin] at h
  simpa [mul_comm] using h

lemma continuous_norm₂ {n : ℕ} : Continuous (norm₂ (n := n)) := by
  unfold norm₂
  fun_prop

lemma norm₂_coord_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ norm₂ x := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

/-- Measure-preserving map from `stdGauss N` to `stdGaussian (EuclideanSpace ℝ (Fin N))`. -/
lemma measurePreserving_toLp (N : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N))
      (stdGauss N) (stdGaussian (EuclideanSpace ℝ (Fin N))) where
  measurable := (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.measurable
  map_eq := by
    simpa [stdGauss] using (map_pi_eq_stdGaussian (ι := Fin N))

/-- Rotation invariance of `(stdGauss N).prod (stdGauss N)`. -/
lemma measurePreserving_rot (N : ℕ) (θ : ℝ) :
    MeasurePreserving
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        (fun i => Real.cos θ * p.1 i + Real.sin θ * p.2 i,
         fun i => -Real.sin θ * p.1 i + Real.cos θ * p.2 i))
      ((stdGauss N).prod (stdGauss N)) ((stdGauss N).prod (stdGauss N)) := by
  let e : (Fin N → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e (stdGauss N) (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
    measurePreserving_toLp N
  have hprod : MeasurePreserving (e.prodCongr e)
      ((stdGauss N).prod (stdGauss N))
      ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod (stdGaussian (EuclideanSpace ℝ (Fin N)))) :=
    he.prod he
  have hrot : MeasurePreserving (ContinuousLinearMap.rotation θ)
      ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod (stdGaussian (EuclideanSpace ℝ (Fin N))))
      ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod (stdGaussian (EuclideanSpace ℝ (Fin N)))) := by
    refine ⟨(ContinuousLinearMap.rotation θ).continuous.measurable, ?_⟩
    exact IsGaussian.map_rotation_eq_self (μ := stdGaussian (EuclideanSpace ℝ (Fin N)))
      (by simp [integral_id_stdGaussian]) θ
  have hcomp := (hprod.symm.comp hrot).comp hprod
  have heq : (⇑(e.prodCongr e).symm ∘ ⇑(ContinuousLinearMap.rotation θ) ∘ ⇑(e.prodCongr e)) =
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        (fun i => Real.cos θ * p.1 i + Real.sin θ * p.2 i,
         fun i => -Real.sin θ * p.1 i + Real.cos θ * p.2 i)) := by
    ext p i
    · change (EuclideanSpace.equiv (Fin N) ℝ)
        (Real.cos θ • (EuclideanSpace.equiv (Fin N) ℝ).symm p.1 +
          Real.sin θ • (EuclideanSpace.equiv (Fin N) ℝ).symm p.2) i = _
      simp
    · change (EuclideanSpace.equiv (Fin N) ℝ)
        (-Real.sin θ • (EuclideanSpace.equiv (Fin N) ℝ).symm p.1 +
          Real.cos θ • (EuclideanSpace.equiv (Fin N) ℝ).symm p.2) i = _
      simp [neg_mul]
  exact heq ▸ hcomp

/-- Flatten a `k × n` matrix to a vector in `Fin (k * n) → ℝ`. -/
def matFlatEquiv (k n : ℕ) : (Fin k → Fin n → ℝ) ≃ᵐ (Fin (k * n) → ℝ) :=
  (MeasurableEquiv.curry (Fin k) (Fin n) ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv)

lemma matFlatEquiv_apply {k n : ℕ} (A : Fin k → Fin n → ℝ) (i : Fin k) (j : Fin n) :
    matFlatEquiv k n A (finProdFinEquiv (i, j)) = A i j := by
  change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv)
      ((MeasurableEquiv.curry (Fin k) (Fin n) ℝ).symm A) (finProdFinEquiv (i, j)) = A i j
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

lemma matFlatEquiv_sum_sq {k n : ℕ} (A : Fin k → Fin n → ℝ) :
    ∑ p : Fin (k * n), (matFlatEquiv k n A p) ^ 2 = ∑ i : Fin k, ∑ j : Fin n, A i j ^ 2 := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [matFlatEquiv_apply]

lemma measurePreserving_matFlat (k n : ℕ) :
    MeasurePreserving (matFlatEquiv k n)
      (gaussianMatrix k n : Measure (Fin k → Fin n → ℝ)) (stdGauss (k * n)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.curry (Fin k) (Fin n) ℝ).symm
      (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (Measure.pi fun _ : Fin k × Fin n => gaussianReal 0 1) := by
    refine ⟨(MeasurableEquiv.curry (Fin k) (Fin n) ℝ).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (MeasurableEquiv.curry (Fin k) (Fin n) ℝ).symm.measurable
      (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.curry (Fin k) (Fin n) ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : Fin k => Set.univ.pi fun j : Fin n => s (i, j) := by
      ext A
      simp [Set.mem_pi, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv)
      (Measure.pi fun _ : Fin k × Fin n => gaussianReal 0 1) (stdGauss (k * n)) := by
    simpa [stdGauss] using
      (measurePreserving_piCongrLeft (fun _ : Fin (k * n) => gaussianReal 0 1) finProdFinEquiv)
  exact h2.comp h1

/-- Inner product of a standard Gaussian vector with a unit vector is standard normal `N(0, 1)`. -/
lemma stdGauss_map_dotProduct {N : ℕ} (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    (stdGauss N).map (fun x => ∑ i, u i * x i) = gaussianReal 0 1 := by
  let uE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 u
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) := innerSL ℝ uE
  have hL_apply : ∀ x : Fin N → ℝ, L (WithLp.toLp 2 x) = ∑ i, u i * x i := by
    intro x
    simp [L, uE, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hcomp : (fun x : Fin N → ℝ => ∑ i, u i * x i) = L ∘ WithLp.toLp 2 := by
    ext x; exact (hL_apply x).symm
  rw [hcomp, ← Measure.map_map L.continuous.measurable (measurePreserving_toLp N).measurable,
    (measurePreserving_toLp N).map_eq]
  rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hnorm : ‖L‖ = 1 := by
    rw [innerSL_apply_norm]
    have hsq : ‖uE‖ ^ 2 = 1 := by
      rw [← norm₂_eq_norm_toLp, norm₂_sq, hu]
    nlinarith [norm_nonneg uE]
  simp [hnorm]

/-- Integrability of `x ↦ x i`, `x ↦ (x i)^2`, and `norm₂` under `stdGauss N`. -/
lemma integrable_coord_stdGauss {N : ℕ} (i : Fin N) :
    Integrable (fun x : Fin N → ℝ => x i) (stdGauss N) := by
  have hmp : MeasurePreserving (Function.eval i) (stdGauss N) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i
  have hid : Integrable id ((stdGauss N).map (Function.eval i)) := by
    rw [hmp.map_eq]; exact IsGaussian.integrable_id
  exact (integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable).mp hid

lemma integrable_coord_sq_stdGauss {N : ℕ} (i : Fin N) :
    Integrable (fun x : Fin N → ℝ => x i ^ 2) (stdGauss N) := by
  have hmp : MeasurePreserving (Function.eval i) (stdGauss N) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i
  have h2 : Integrable (fun t : ℝ => t ^ 2) ((stdGauss N).map (Function.eval i)) := by
    rw [hmp.map_eq]
    have hm : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
    simpa [pow_two] using hm.integrable_sq
  exact (integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable).mp h2

lemma integrable_sq_norm₂ (N : ℕ) :
    Integrable (fun x : Fin N → ℝ => ∑ i, x i ^ 2) (stdGauss N) :=
  integrable_finsetSum _ fun i _ => integrable_coord_sq_stdGauss i

lemma integrable_norm₂ (N : ℕ) :
    Integrable (fun x : Fin N → ℝ => norm₂ x) (stdGauss N) := by
  refine ((integrable_const (1 : ℝ)).add (integrable_sq_norm₂ N)).mono'
    continuous_norm₂.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (norm₂_nonneg x)]
  change norm₂ x ≤ 1 + ∑ i, x i ^ 2
  have hsq : norm₂ x ^ 2 = ∑ i, x i ^ 2 := norm₂_sq x
  nlinarith [sq_nonneg (norm₂ x - 1), norm₂_nonneg x]

lemma integral_sq_gaussianReal : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at hvar
  simpa [integral_id_gaussianReal] using hvar

lemma integral_sq_norm₂ (N : ℕ) :
    ∫ x : Fin N → ℝ, (∑ i, x i ^ 2) ∂(stdGauss N) = (N : ℝ) := by
  rw [integral_finsetSum _ fun i _ => integrable_coord_sq_stdGauss i]
  have hterm : ∀ i : Fin N, ∫ x : Fin N → ℝ, x i ^ 2 ∂(stdGauss N) = 1 := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) (stdGauss N) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i
    have h1 : ∫ t : ℝ, t ^ 2 ∂((stdGauss N).map (Function.eval i)) =
        ∫ x : Fin N → ℝ, x i ^ 2 ∂(stdGauss N) :=
      integral_map hmp.measurable.aemeasurable (by fun_prop)
    rw [hmp.map_eq, integral_sq_gaussianReal] at h1
    exact h1.symm
  simp [hterm]

lemma chiMean_le_sqrt_aux (N : ℕ) :
    ∫ x : Fin N → ℝ, norm₂ x ∂(stdGauss N) ≤ Real.sqrt N := by
  have hnonneg : 0 ≤ ∫ x, norm₂ x ∂(stdGauss N) :=
    integral_nonneg fun x => norm₂_nonneg x
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg N)
  rw [Real.sq_sqrt (Nat.cast_nonneg N)]
  have hcs : (∫ x, norm₂ x ∂(stdGauss N)) ^ 2 ≤ ∫ x, norm₂ x ^ 2 ∂(stdGauss N) := by
    have hint2 : Integrable (fun x => norm₂ x ^ 2) (stdGauss N) := by
      simpa [norm₂_sq] using integrable_sq_norm₂ N
    set c := ∫ x, norm₂ x ∂(stdGauss N)
    have h0 : 0 ≤ ∫ x, (norm₂ x - c) ^ 2 ∂(stdGauss N) :=
      integral_nonneg fun x => sq_nonneg _
    have hexp : ∫ x, (norm₂ x - c) ^ 2 ∂(stdGauss N) =
        (∫ x, norm₂ x ^ 2 ∂(stdGauss N)) - c ^ 2 := by
      have h1 : (fun x : Fin N → ℝ => (norm₂ x - c) ^ 2) =
          fun x : Fin N → ℝ => (norm₂ x ^ 2 - 2 * c * norm₂ x) + c ^ 2 := by ext x; ring
      have hint_sub : Integrable (fun x : Fin N → ℝ => norm₂ x ^ 2 - 2 * c * norm₂ x) (stdGauss N) :=
        hint2.sub ((integrable_norm₂ N).const_mul (2 * c))
      rw [h1, integral_add hint_sub (integrable_const (c ^ 2)),
        integral_sub hint2 ((integrable_norm₂ N).const_mul (2 * c)), integral_const_mul,
        integral_const]
      simp [c]
      ring
    linarith
  calc (∫ x, norm₂ x ∂(stdGauss N)) ^ 2
      ≤ ∫ x, norm₂ x ^ 2 ∂(stdGauss N) := hcs
    _ = ∫ x, (∑ i, x i ^ 2) ∂(stdGauss N) := by simp_rw [norm₂_sq]
    _ = N := integral_sq_norm₂ N

/-! ### 1D and N-D Gaussian Integration by Parts (Stein's Lemma) -/

lemma hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hdef : gaussianPDFReal 0 1 = fun t => (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    ext t
    simp [gaussianPDFReal_def]
  rw [hdef]
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
    have hsq := ((hasDerivAt_pow 2 x).neg).div_const 2
    refine hsq.congr_deriv ?_
    norm_num; ring
  have h2 := (h1.exp).const_mul (√(2 * Real.pi))⁻¹
  refine h2.congr_deriv ?_
  ring

/-- 1D Gaussian Integration by Parts (Stein's lemma). -/
theorem integral_mul_gaussianReal_eq_integral_deriv {f f' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 1))
    (hxf : Integrable (fun x => x * f x) (gaussianReal 0 1))
    (hf' : Integrable f' (gaussianReal 0 1)) :
    ∫ x, x * f x ∂(gaussianReal 0 1) = ∫ x, f' x ∂(gaussianReal 0 1) := by
  let φ := gaussianPDFReal 0 1
  have hmul_deriv : ∀ x, HasDerivAt (fun t => f t * φ t) ((f' x - x * f x) * φ x) x := by
    intro x
    refine ((hderiv x).mul (hasDerivAt_gaussianPDFReal_std x)).congr_deriv ?_
    ring
  have hconv : ∀ g : ℝ → ℝ, Integrable g (gaussianReal 0 1) ↔
      Integrable (fun x => g x * φ x) volume := by
    intro g
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, mul_comm, φ]
  have h1 : Integrable (fun x => f x * φ x) volume := (hconv f).mp hf
  have h2 : Integrable (fun x => (f' x - x * f x) * φ x) volume := by
    have := (hconv (fun x => f' x - x * f x)).mp (hf'.sub hxf)
    simpa [sub_mul] using this
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hmul_deriv h2 h1
  have h3 : (∫ x, f' x * φ x) - (∫ x, (x * f x) * φ x) = 0 := by
    rw [← integral_sub ((hconv f').mp hf') ((hconv _).mp hxf)]
    simpa [sub_mul] using hzero
  have h4 : ∀ g : ℝ → ℝ, ∫ x, g x ∂(gaussianReal 0 1) = ∫ x, g x * φ x := by
    intro g
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, mul_comm, φ]
  rw [h4 (fun x => x * f x), h4 f']
  linarith

/-- N-D Gaussian Integration by Parts along coordinate `i`. -/
theorem integral_coord_mul_stdGauss {N : ℕ} (i : Fin N) {f f' : (Fin N → ℝ) → ℝ}
    (hf_meas : AEStronglyMeasurable f (stdGauss N))
    (hf'_meas : AEStronglyMeasurable f' (stdGauss N))
    (hderiv : ∀ x, HasDerivAt (fun t => f (Function.update x i t)) (f' x) (x i))
    (hf_bound : ∃ C, ∀ x, |f x| ≤ C * (1 + norm₂ x))
    (hf'_bound : ∃ C, ∀ x, |f' x| ≤ C * (1 + norm₂ x)) :
    ∫ x, x i * f x ∂(stdGauss N) = ∫ x, f' x ∂(stdGauss N) := by
  obtain ⟨Cf, hCf⟩ := hf_bound
  obtain ⟨Cf', hCf'⟩ := hf'_bound
  have hf_int : Integrable f (stdGauss N) := by
    refine (((integrable_const (1 : ℝ)).add (integrable_norm₂ N)).const_mul |Cf|).mono' hf_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    calc |f x| ≤ Cf * (1 + norm₂ x) := hCf x
      _ ≤ |Cf| * (1 + norm₂ x) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [norm₂_nonneg x])
  have hf'_int : Integrable f' (stdGauss N) := by
    refine (((integrable_const (1 : ℝ)).add (integrable_norm₂ N)).const_mul |Cf'|).mono' hf'_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    calc |f' x| ≤ Cf' * (1 + norm₂ x) := hCf' x
      _ ≤ |Cf'| * (1 + norm₂ x) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [norm₂_nonneg x])
  have hxf_int : Integrable (fun x => x i * f x) (stdGauss N) := by
    have hdom : Integrable (fun x : Fin N → ℝ => |Cf| * (1 + 2 * ∑ j, x j ^ 2)) (stdGauss N) :=
      ((integrable_const (1 : ℝ)).add ((integrable_sq_norm₂ N).const_mul 2)).const_mul |Cf|
    refine hdom.mono' ((continuous_apply i).aestronglyMeasurable.mul hf_meas) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    have hxi : |x i| ≤ norm₂ x := norm₂_coord_le x i
    have hn : norm₂ x ≥ 0 := norm₂_nonneg x
    have hfx : |f x| ≤ |Cf| * (1 + norm₂ x) :=
      (hCf x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have h1 : |x i| * |f x| ≤ |Cf| * (norm₂ x * (1 + norm₂ x)) := by
      calc |x i| * |f x| ≤ norm₂ x * (|Cf| * (1 + norm₂ x)) :=
            mul_le_mul hxi hfx (abs_nonneg _) hn
        _ = |Cf| * (norm₂ x * (1 + norm₂ x)) := by ring
    have h2 : norm₂ x * (1 + norm₂ x) ≤ 1 + 2 * ∑ j, x j ^ 2 := by
      have hsq := norm₂_sq x
      nlinarith [sq_nonneg (norm₂ x - 1), norm₂_nonneg x]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  cases N with
  | zero => exact Fin.elim0 i
  | succ M =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) i).symm
    have hmp : MeasurePreserving e
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
        (stdGauss (M + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => gaussianReal 0 1) i).symm
    have he_apply : ∀ (t : ℝ) (y : Fin M → ℝ), e (t, y) = i.insertNth (α := fun _ => ℝ) t y :=
      fun _ _ => rfl
    have he_upd : ∀ (t s : ℝ) (y : Fin M → ℝ),
        Function.update (i.insertNth (α := fun _ => ℝ) t y) i s =
          i.insertNth (α := fun _ => ℝ) s y := by
      intro t s y
      ext j
      refine Fin.succAboveCases i ?_ ?_ j
      · simp
      · intro k; simp [Fin.succAbove_ne]
    rw [← hmp.integral_comp' (g := fun x => x i * f x),
        ← hmp.integral_comp' (g := f')]
    have hxf_prod : Integrable (fun p => (e p) i * f (e p))
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hxf_int
    have hf'_prod : Integrable (fun p => f' (e p))
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf'_int
    rw [integral_prod_symm _ hxf_prod, integral_prod_symm _ hf'_prod]
    congr 1; ext y
    have hslice_deriv : ∀ t : ℝ,
        HasDerivAt (fun s => f (i.insertNth (α := fun _ => ℝ) s y))
          (f' (i.insertNth (α := fun _ => ℝ) t y)) t := by
      intro t
      have h := hderiv (i.insertNth (α := fun _ => ℝ) t y)
      simp only [Fin.insertNth_apply_same] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [he_upd]
    have hnorm_le : ∀ t : ℝ, norm₂ (i.insertNth (α := fun _ => ℝ) t y) ≤ |t| + norm₂ y := by
      intro t
      have hsq : ∑ j : Fin (M + 1), (i.insertNth (α := fun _ => ℝ) t y j) ^ 2 =
          t ^ 2 + ∑ k : Fin M, y k ^ 2 := by
        rw [Fin.sum_univ_succAbove _ i]
        simp
      have hnon : 0 ≤ |t| + norm₂ y := by linarith [abs_nonneg t, norm₂_nonneg y]
      refine le_of_sq_le_sq ?_ hnon
      rw [norm₂_sq, hsq]
      nlinarith [norm₂_sq y, norm₂_nonneg y, sq_abs t, abs_nonneg t]
    have ht_int : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) :=
      IsGaussian.integrable_id.norm
    have ht2_int : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
      have hm : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
      simpa [pow_two] using hm.integrable_sq
    have hslice_f_int : Integrable (fun t : ℝ => f (i.insertNth (α := fun _ => ℝ) t y)) (gaussianReal 0 1) := by
      have hcont : Continuous (fun t : ℝ => f (i.insertNth (α := fun _ => ℝ) t y)) :=
        continuous_iff_continuousAt.mpr fun t => (hslice_deriv t).continuousAt
      refine (((integrable_const (1 + norm₂ y)).add ht_int).const_mul |Cf|).mono'
        hcont.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs]
      calc |f (i.insertNth (α := fun _ => ℝ) t y)|
          ≤ Cf * (1 + norm₂ (i.insertNth (α := fun _ => ℝ) t y)) := hCf _
        _ ≤ |Cf| * (1 + norm₂ (i.insertNth (α := fun _ => ℝ) t y)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [norm₂_nonneg (i.insertNth (α := fun _ => ℝ) t y)])
        _ ≤ |Cf| * (1 + norm₂ y + |t|) :=
            mul_le_mul_of_nonneg_left (by linarith [hnorm_le t]) (abs_nonneg _)
    have hslice_xf_int : Integrable (fun t : ℝ => t * f (i.insertNth (α := fun _ => ℝ) t y)) (gaussianReal 0 1) := by
      have hcont : Continuous (fun t : ℝ => t * f (i.insertNth (α := fun _ => ℝ) t y)) :=
        continuous_id.mul (continuous_iff_continuousAt.mpr fun t => (hslice_deriv t).continuousAt)
      have hdom : Integrable (fun t : ℝ => |Cf| * ((1 + norm₂ y) * |t| + t ^ 2)) (gaussianReal 0 1) :=
        ((ht_int.const_mul (1 + norm₂ y)).add ht2_int).const_mul |Cf|
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul]
      calc |t| * |f (i.insertNth (α := fun _ => ℝ) t y)|
          ≤ |t| * (|Cf| * (1 + norm₂ y + |t|)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |f (i.insertNth (α := fun _ => ℝ) t y)|
                ≤ |Cf| * (1 + norm₂ (i.insertNth (α := fun _ => ℝ) t y)) :=
                  (hCf _).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
                    (by linarith [norm₂_nonneg (i.insertNth (α := fun _ => ℝ) t y)]))
              _ ≤ |Cf| * (1 + norm₂ y + |t|) :=
                  mul_le_mul_of_nonneg_left (by linarith [hnorm_le t]) (abs_nonneg _)
        _ = |Cf| * ((1 + norm₂ y) * |t| + t ^ 2) := by
            have hst : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
            linear_combination |Cf| * hst
    have hslice_f'_int : Integrable (fun t : ℝ => f' (i.insertNth (α := fun _ => ℝ) t y)) (gaussianReal 0 1) := by
      have hm : Measurable (fun t : ℝ => f' (i.insertNth (α := fun _ => ℝ) t y)) := by
        have : (fun t : ℝ => f' (i.insertNth (α := fun _ => ℝ) t y)) =
            deriv (fun s => f (i.insertNth (α := fun _ => ℝ) s y)) := by
          ext t; exact (hslice_deriv t).deriv.symm
        rw [this]
        exact measurable_deriv _
      refine (((integrable_const (1 + norm₂ y)).add ht_int).const_mul |Cf'|).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs]
      calc |f' (i.insertNth (α := fun _ => ℝ) t y)|
          ≤ |Cf'| * (1 + norm₂ (i.insertNth (α := fun _ => ℝ) t y)) :=
            (hCf' _).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
              (by linarith [norm₂_nonneg (i.insertNth (α := fun _ => ℝ) t y)]))
        _ ≤ |Cf'| * (1 + norm₂ y + |t|) :=
            mul_le_mul_of_nonneg_left (by linarith [hnorm_le t]) (abs_nonneg _)
    simpa [he_apply, Fin.insertNth_apply_same] using
      integral_mul_gaussianReal_eq_integral_deriv hslice_deriv hslice_f_int hslice_xf_int hslice_f'_int

/-! ### Exact Chi Expectation and Gap `chiMean m - chiMean k ≥ √m - √k` -/

/-- Expected Euclidean norm of a standard Gaussian vector in `ℝ^n`. -/
noncomputable def chiMean (n : ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, norm₂ x ∂(stdGauss n)

lemma chiMean_nonneg (n : ℕ) : 0 ≤ chiMean n :=
  integral_nonneg fun x => norm₂_nonneg x

lemma chiMean_le_sqrt (n : ℕ) : chiMean n ≤ Real.sqrt n :=
  chiMean_le_sqrt_aux n

/-- 1D Gaussian Laplace transform `E[exp(-t g^2)] = (1 + 2 t)^{-1/2}` for `t ≥ 0`. -/
lemma integral_exp_neg_mul_sq_gaussianReal {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, Real.exp (-t * x ^ 2) ∂(gaussianReal 0 1) = (1 + 2 * t) ^ (-(1 : ℝ) / 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hcomb : ∀ x : ℝ, (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (-t * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-((1 + 2 * t) / 2) * x ^ 2) := by
    intro x
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hcomb, integral_const_mul, integral_gaussian]
  have h1 : 0 < 1 + 2 * t := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / ((1 + 2 * t) / 2)) =
      Real.sqrt (2 * Real.pi) * (Real.sqrt (1 + 2 * t))⁻¹ := by
    rw [div_div_eq_mul_div, mul_comm Real.pi 2, Real.sqrt_div (by positivity), div_eq_mul_inv]
  rw [hsqrt, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le]
  congr 1; ring

/-- Integral representation of `√a` for `a ≥ 0`:
`√a = (1 / (2 √π)) ∫_{t > 0} (1 - exp(-t a)) t^{-3/2} dt`. -/
lemma sqrt_eq_integral_exp {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt a = (2 * Real.sqrt Real.pi)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * a)) * t ^ (-(3 : ℝ) / 2) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  have hunit : ∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-(3 : ℝ) / 2) =
      2 * Real.sqrt Real.pi := by
    have hgauss : ∫ u in Set.Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * Real.exp (-u) = Real.sqrt Real.pi := by
      have hinj : Set.InjOn (fun x : ℝ => x ^ 2) (Set.Ioi (0 : ℝ)) := by
        intro x hx y hy hxy
        nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
      have hsub := integral_image_eq_integral_abs_deriv_smul (f := fun x : ℝ => x ^ 2)
        (f' := fun x : ℝ => 2 * x) measurableSet_Ioi
        (fun x _ => ((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).hasDerivWithinAt)
        hinj (fun u => u ^ (-(1 : ℝ) / 2) * Real.exp (-u))
      have himg : (fun x : ℝ => x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext u; constructor
        · rintro ⟨x, hx, rfl⟩; exact sq_pos_of_pos (Set.mem_Ioi.mp hx)
        · intro hu; exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt (le_of_lt hu)⟩
      rw [himg] at hsub
      rw [hsub]
      have hcongr : Set.EqOn
          (fun x : ℝ => |2 * x| • ((x ^ 2) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2))))
          (fun x : ℝ => 2 * Real.exp (-1 * x ^ 2)) (Set.Ioi (0 : ℝ)) := by
        intro x hx
        have hxpos : 0 < x := hx
        simp only [smul_eq_mul, abs_of_pos (mul_pos (two_pos : (0 : ℝ) < 2) hxpos)]
        have hpow : (x ^ 2) ^ (-(1 : ℝ) / 2) = x⁻¹ := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hxpos.le]
          norm_num [Real.rpow_neg_one]
        rw [hpow]
        have hcancel : 2 * x * (x⁻¹ * Real.exp (-(x ^ 2))) = 2 * Real.exp (-1 * x ^ 2) := by
          have : x * x⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
          rw [neg_one_mul]; linear_combination 2 * Real.exp (-(x ^ 2)) * this
        exact hcancel
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_gaussian_Ioi 1]
      simp; ring
    let F : ℝ → ℝ := fun u => -2 * (1 - Real.exp (-u)) * u ^ (-(1 : ℝ) / 2)
    let F' : ℝ → ℝ := fun u => (1 - Real.exp (-u)) * u ^ (-(3 : ℝ) / 2) -
      2 * u ^ (-(1 : ℝ) / 2) * Real.exp (-u)
    have hFderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' u) u := by
      intro u hu
      have hupos : 0 < u := hu
      have h1 : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-u)) u := by
        refine (((hasDerivAt_id u).neg.exp).const_sub 1).congr_deriv ?_
        simp
      have h2 : HasDerivAt (fun t : ℝ => t ^ (-(1 : ℝ) / 2))
          ((-(1 : ℝ) / 2) * u ^ (-(3 : ℝ) / 2)) u := by
        have h := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hupos.ne')
        have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
        rw [hexp] at h
        exact h
      refine ((h1.const_mul (-2)).mul h2).congr_deriv ?_
      dsimp only [F']; ring
    have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hbound : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖F u‖ ≤ 2 * Real.sqrt u := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hupos : 0 < u := hu
        have h1e : 0 ≤ 1 - Real.exp (-u) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hupos.le)]
        have h2e : 1 - Real.exp (-u) ≤ u := by
          linarith [Real.add_one_le_exp (-u)]
        rw [Real.norm_eq_abs]
        have hpow : u * u ^ (-(1 : ℝ) / 2) = Real.sqrt u := by
          rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_add_one hupos.ne']
          norm_num
        have habs : |F u| = 2 * (1 - Real.exp (-u)) * u ^ (-(1 : ℝ) / 2) := by
          simp only [F, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg h1e,
            abs_of_pos (Real.rpow_pos_of_pos hupos _)]
        rw [habs]
        calc 2 * (1 - Real.exp (-u)) * u ^ (-(1 : ℝ) / 2)
            ≤ 2 * u * u ^ (-(1 : ℝ) / 2) := by gcongr
          _ = 2 * (u * u ^ (-(1 : ℝ) / 2)) := by ring
          _ = 2 * Real.sqrt u := by rw [hpow]
      refine squeeze_zero_norm' hbound ?_
      have hcont : Continuous (fun u : ℝ => 2 * Real.sqrt u) := Real.continuous_sqrt.const_mul 2
      have hlim := (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      simpa using hlim
    have hF_top : Tendsto F atTop (𝓝 0) := by
      have hbound : ∀ᶠ u in atTop, ‖F u‖ ≤ 2 * u ^ (-(1 : ℝ) / 2) := by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
        have h1e : 0 ≤ 1 - Real.exp (-u) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)]
        have h2e : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
        rw [Real.norm_eq_abs]
        have habs : |F u| = 2 * (1 - Real.exp (-u)) * u ^ (-(1 : ℝ) / 2) := by
          simp only [F, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg h1e,
            abs_of_pos (Real.rpow_pos_of_pos hu _)]
        rw [habs]
        have hrp : 0 ≤ u ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hu.le _
        nlinarith
      refine squeeze_zero_norm' hbound ?_
      have hlim : Tendsto (fun u : ℝ => 2 * u ^ (-(1 / 2 : ℝ))) atTop (𝓝 (2 * 0)) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
      simpa [neg_div] using hlim
    have hint1 : IntegrableOn (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-(3 : ℝ) / 2))
        (Set.Ioi 0) volume := by
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit, integrableOn_union]
      constructor
      · have hdom : IntegrableOn (fun u : ℝ => u ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hupos : 0 < u := hu.1
        have h1e : 0 ≤ 1 - Real.exp (-u) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hupos.le)]
        have h2e : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1e (Real.rpow_nonneg hupos.le _))]
        calc (1 - Real.exp (-u)) * u ^ (-(3 : ℝ) / 2)
            ≤ u * u ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_right h2e (Real.rpow_nonneg hupos.le _)
          _ = u ^ (-(1 : ℝ) / 2) := by
              rw [mul_comm, ← Real.rpow_add_one hupos.ne']; norm_num
      · have hdom : IntegrableOn (fun u : ℝ => u ^ (-(3 : ℝ) / 2)) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hupos : 0 < u := zero_lt_one.trans hu
        have h1e : 0 ≤ 1 - Real.exp (-u) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hupos.le)]
        have h2e : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1e (Real.rpow_nonneg hupos.le _))]
        calc (1 - Real.exp (-u)) * u ^ (-(3 : ℝ) / 2)
            ≤ 1 * u ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_right h2e (Real.rpow_nonneg hupos.le _)
          _ = u ^ (-(3 : ℝ) / 2) := one_mul _
    have hint2 : IntegrableOn (fun u : ℝ => 2 * u ^ (-(1 : ℝ) / 2) * Real.exp (-u))
        (Set.Ioi 0) volume := by
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit, integrableOn_union]
      constructor
      · have hdom : IntegrableOn (fun u : ℝ => 2 * u ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hupos : 0 < u := hu.1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hupos.le)
        nlinarith [Real.rpow_nonneg hupos.le (-(1 : ℝ) / 2)]
      · have hdom : IntegrableOn (fun u : ℝ => 2 * Real.exp (-u)) (Set.Ioi 1) volume :=
          (integrableOn_exp_neg_Ioi 1).const_mul 2
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have h1le : (1 : ℝ) ≤ u := hu.le
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hpow : u ^ (-(1 : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1le (by norm_num)
        nlinarith [Real.exp_pos (-u)]
    have hftc : ∫ u in Set.Ioi (0 : ℝ), F' u = 0 := by
      have hF0 : F 0 = 0 := by simp [F]
      have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
        rw [continuousWithinAt_Ioi_iff_Ici.symm]
        simpa [ContinuousWithinAt, hF0] using hF_zero
      have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hFderiv (hint1.sub hint2) hF_top
      simpa [hF0] using h
    have hsub_eq : (∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-(3 : ℝ) / 2)) -
        ∫ u in Set.Ioi (0 : ℝ), 2 * u ^ (-(1 : ℝ) / 2) * Real.exp (-u) = 0 := by
      rw [← integral_sub hint1 hint2]
      exact hftc
    have h2g : ∫ u in Set.Ioi (0 : ℝ), 2 * u ^ (-(1 : ℝ) / 2) * Real.exp (-u) =
        2 * Real.sqrt Real.pi := by
      simp_rw [mul_assoc, integral_const_mul, hgauss]
    linarith
  have hscale := integral_comp_mul_left_Ioi
    (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-(3 : ℝ) / 2)) 0 ha_pos
  rw [mul_zero] at hscale
  have hrew : Set.EqOn
      (fun t : ℝ => (1 - Real.exp (-(a * t))) * (a * t) ^ (-(3 : ℝ) / 2))
      (fun t : ℝ => a ^ (-(3 : ℝ) / 2) * ((1 - Real.exp (-t * a)) * t ^ (-(3 : ℝ) / 2)))
      (Set.Ioi (0 : ℝ)) := by
    intro t ht
    change (1 - Real.exp (-(a * t))) * (a * t) ^ (-(3 : ℝ) / 2) =
      a ^ (-(3 : ℝ) / 2) * ((1 - Real.exp (-t * a)) * t ^ (-(3 : ℝ) / 2))
    rw [Real.mul_rpow ha_pos.le (le_of_lt ht), show -(a * t) = -t * a by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul] at hscale
  rw [hunit] at hscale
  have hmain : ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * a)) * t ^ (-(3 : ℝ) / 2) =
      2 * Real.sqrt Real.pi * Real.sqrt a := by
    have hpos1 : (0 : ℝ) < a ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos ha_pos _
    have h1 : a ^ (-(3 : ℝ) / 2) * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * a)) * t ^ (-(3 : ℝ) / 2) =
        a⁻¹ * (2 * Real.sqrt Real.pi) := by
      simpa [smul_eq_mul] using hscale
    have hinv : (a ^ (-(3 : ℝ) / 2))⁻¹ * a⁻¹ = Real.sqrt a := by
      rw [← Real.rpow_neg ha_pos.le, neg_div, neg_neg, Real.sqrt_eq_rpow, ← Real.rpow_neg_one a,
        ← Real.rpow_add ha_pos]; norm_num
    calc ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * a)) * t ^ (-(3 : ℝ) / 2)
        = (a ^ (-(3 : ℝ) / 2))⁻¹ * (a ^ (-(3 : ℝ) / 2) *
            ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * a)) * t ^ (-(3 : ℝ) / 2)) := by
          rw [inv_mul_cancel_left₀ hpos1.ne']
      _ = (a ^ (-(3 : ℝ) / 2))⁻¹ * (a⁻¹ * (2 * Real.sqrt Real.pi)) := by rw [h1]
      _ = ((a ^ (-(3 : ℝ) / 2))⁻¹ * a⁻¹) * (2 * Real.sqrt Real.pi) := by ring
      _ = 2 * Real.sqrt Real.pi * Real.sqrt a := by rw [hinv]; ring
  rw [hmain, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Exact Wallis-integral formula for `chiMean n`:
`chiMean n = √(2 / π) * n * ∫_{0}^{π/2} sin(θ)^n dθ` for `n ≥ 1`. -/
theorem chiMean_eq_wallis (n : ℕ) (hn : 0 < n) :
    chiMean n = Real.sqrt (2 / Real.pi) * n * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ n := by
  have hton : chiMean n = (2 * Real.sqrt Real.pi)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(3 : ℝ) / 2) := by
    unfold chiMean
    have hpt : ∀ x : Fin n → ℝ, norm₂ x = (2 * Real.sqrt Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-t * ∑ i, x i ^ 2)) * t ^ (-(3 : ℝ) / 2) := by
      intro x
      unfold norm₂
      exact sqrt_eq_integral_exp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hpt, integral_const_mul]
    congr 1
    let g : (Fin n → ℝ) → ℝ → ℝ := fun x t =>
      (1 - Real.exp (-t * ∑ i, x i ^ 2)) * t ^ (-(3 : ℝ) / 2)
    have hg_nonneg : ∀ x, ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g x t := by
      intro x t ht
      have hsum : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : Real.exp (-t * ∑ i, x i ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt ht) _)
    have hg_meas : Measurable (Function.uncurry g) := by
      unfold Function.uncurry g
      fun_prop
    have hprod_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
        ∫ x, g x t ∂(stdGauss n) = (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(3 : ℝ) / 2) := by
      intro t ht
      simp only [g, integral_mul_const]
      congr 1
      have hexp_prod : (fun x : Fin n → ℝ => Real.exp (-t * ∑ i, x i ^ 2)) =
          fun x => ∏ i : Fin n, Real.exp (-t * x i ^ 2) := by
        ext x; rw [Finset.mul_sum, Real.exp_sum]
      have hmeas_exp : Measurable (fun x : Fin n → ℝ => Real.exp (-t * ∑ i, x i ^ 2)) := by
        fun_prop
      have hint_exp : Integrable (fun x : Fin n → ℝ => Real.exp (-t * ∑ i, x i ^ 2)) (stdGauss n) := by
        refine (integrable_const (1 : ℝ)).mono' hmeas_exp.aestronglyMeasurable ?_
        filter_upwards with x
        have hsum : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])
      rw [integral_sub (integrable_const 1) hint_exp, integral_const]
      have h1 : (stdGauss n).real Set.univ = 1 := by simp [measureReal_def]
      rw [h1, one_smul, hexp_prod, stdGauss]
      rw [integral_fin_nat_prod_eq_prod (f := fun _ : Fin n => fun x : ℝ => Real.exp (-t * x ^ 2))]
      have htpos : 0 < t := ht
      simp_rw [integral_exp_neg_mul_sq_gaussianReal htpos.le, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 2; ring
    have hlhs_fin : ∫⁻ x, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g x t)) ∂(stdGauss n) ≠ ⊤ := by
      have hinner : ∀ x, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g x t) =
          ENNReal.ofReal (2 * Real.sqrt Real.pi * norm₂ x) := by
        intro x
        have hint_t : IntegrableOn (fun t => g x t) (Set.Ioi 0) volume := by
          have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
            (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
          rw [hsplit, integrableOn_union]
          constructor
          · have hdom : IntegrableOn (fun t : ℝ => (∑ i, x i ^ 2) * t ^ (-(1 : ℝ) / 2))
                (Set.Ioc 0 1) volume := by
              rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
              exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
            refine hdom.mono' (by fun_prop) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x t ht.1)]
            have h2e : 1 - Real.exp (-t * ∑ i, x i ^ 2) ≤ t * ∑ i, x i ^ 2 := by
              linarith [Real.add_one_le_exp (-t * ∑ i, x i ^ 2)]
            calc g x t ≤ (t * ∑ i, x i ^ 2) * t ^ (-(3 : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_right h2e (Real.rpow_nonneg ht.1.le _)
              _ = (∑ i, x i ^ 2) * (t * t ^ (-(3 : ℝ) / 2)) := by ring
              _ = (∑ i, x i ^ 2) * t ^ (-(1 : ℝ) / 2) := by
                  congr 1; rw [mul_comm, ← Real.rpow_add_one ht.1.ne']; norm_num
          · have hdom : IntegrableOn (fun t : ℝ => t ^ (-(3 : ℝ) / 2)) (Set.Ioi 1) volume :=
              integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
            refine hdom.mono' (by fun_prop) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := zero_lt_one.trans ht
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x t ht0)]
            have h2e : 1 - Real.exp (-t * ∑ i, x i ^ 2) ≤ 1 := by linarith [Real.exp_pos (-t * ∑ i, x i ^ 2)]
            calc g x t ≤ 1 * t ^ (-(3 : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_right h2e (Real.rpow_nonneg ht0.le _)
              _ = t ^ (-(3 : ℝ) / 2) := one_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hg_nonneg x t ht)]
        have hval := hpt x
        have hpos : (2 * Real.sqrt Real.pi) ≠ 0 := by positivity
        have heq : ∫ t in Set.Ioi (0 : ℝ), g x t = 2 * Real.sqrt Real.pi * norm₂ x := by
          have hmul := congr_arg (fun z => (2 * Real.sqrt Real.pi) * z) hval
          have hcancel : (2 * Real.sqrt Real.pi) * ((2 * Real.sqrt Real.pi)⁻¹ *
              ∫ t in Set.Ioi (0 : ℝ), g x t) = ∫ t in Set.Ioi (0 : ℝ), g x t := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
          exact hcancel.symm.trans hmul.symm
        rw [heq]
      simp_rw [hinner]
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_norm₂ n).const_mul _)
        (ae_of_all _ fun x => mul_nonneg (by positivity) (norm₂_nonneg x))]
      exact ENNReal.ofReal_ne_top
    have hg_joint : Integrable (Function.uncurry g)
        ((stdGauss n).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod]
      · have hcongr : ∀ x, ∫⁻ t in Set.Ioi (0 : ℝ), ‖g x t‖ₑ =
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g x t) := by
          intro x
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          rw [Real.enorm_eq_ofReal (hg_nonneg x t ht)]
        dsimp only [Function.uncurry]
        simp_rw [hcongr]
        exact lt_top_iff_ne_top.mpr hlhs_fin
      · exact hg_meas.enorm.aemeasurable
    rw [integral_integral_swap hg_joint]
    exact setIntegral_congr_fun measurableSet_Ioi hprod_eq
  -- Step 2: Integrate by parts in `t` on `(0, ∞)`
  have hibp : ∫ t in Set.Ioi (0 : ℝ), (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(3 : ℝ) / 2) =
      2 * n * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1) := by
    let F : ℝ → ℝ := fun t => -2 * (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(1 : ℝ) / 2)
    let f1 : ℝ → ℝ := fun t => (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(3 : ℝ) / 2)
    let f2 : ℝ → ℝ := fun t => 2 * n * (t ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1))
    have hFderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (f1 t - f2 t) t := by
      intro t ht
      have htpos : 0 < t := ht
      have h12 : 0 < 1 + 2 * t := by linarith
      have hlin : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
        refine (((hasDerivAt_id t).const_mul 2).const_add 1).congr_deriv ?_
        ring
      have hpow1 : HasDerivAt (fun s : ℝ => (1 + 2 * s) ^ (-(n : ℝ) / 2))
          ((-(n : ℝ) / 2) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1) * 2) t := by
        simpa [Function.comp_def] using
          HasDerivAt.comp t
            (Real.hasDerivAt_rpow_const (x := 1 + 2 * t) (p := -(n : ℝ) / 2) (Or.inl h12.ne')) hlin
      have hsub1 : HasDerivAt (fun s : ℝ => 1 - (1 + 2 * s) ^ (-(n : ℝ) / 2))
          ((n : ℝ) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1)) t := by
        refine (hpow1.const_sub 1).congr_deriv ?_
        ring
      have hpow2 : HasDerivAt (fun s : ℝ => s ^ (-(1 : ℝ) / 2))
          ((-(1 : ℝ) / 2) * t ^ (-(3 : ℝ) / 2)) t := by
        have h := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl htpos.ne')
        have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
        rw [hexp] at h
        exact h
      refine ((hsub1.const_mul (-2)).mul hpow2).congr_deriv ?_
      dsimp only [f1, f2]; ring
    have h1_sub_le : ∀ t : ℝ, 0 < t → 0 ≤ 1 - (1 + 2 * t) ^ (-(n : ℝ) / 2) ∧
        1 - (1 + 2 * t) ^ (-(n : ℝ) / 2) ≤ (n : ℝ) * t ∧
        1 - (1 + 2 * t) ^ (-(n : ℝ) / 2) ≤ 1 := by
      intro t ht
      have h12 : 1 ≤ 1 + 2 * t := by linarith
      have hneg_exp : -(n : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpow_le : (1 + 2 * t) ^ (-(n : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h12 hneg_exp
      have hpow_pos : 0 < (1 + 2 * t) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
      refine ⟨by linarith, ?_, by linarith⟩
      have hexp1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
      have hexp2 : Real.exp (-(n : ℝ) * t) ≤ (1 + 2 * t) ^ (-(n : ℝ) / 2) := by
        have h1 : (Real.exp (2 * t)) ^ (-(n : ℝ) / 2) ≤ (1 + 2 * t) ^ (-(n : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hexp1 hneg_exp
        rw [← Real.exp_mul] at h1
        have harg : 2 * t * (-(n : ℝ) / 2) = -(n : ℝ) * t := by ring
        rwa [harg] at h1
      linarith [Real.add_one_le_exp (-(n : ℝ) * t)]
    have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖F t‖ ≤ 2 * (n : ℝ) * Real.sqrt t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htpos : 0 < t := ht
        obtain ⟨h0, hnt, _⟩ := h1_sub_le t htpos
        rw [Real.norm_eq_abs]
        have habs : |F t| = 2 * (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(1 : ℝ) / 2) := by
          simp only [F, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg h0,
            abs_of_pos (Real.rpow_pos_of_pos htpos _)]
        have hpow : t * t ^ (-(1 : ℝ) / 2) = Real.sqrt t := by
          rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_add_one htpos.ne']; norm_num
        rw [habs]
        have hrp : 0 ≤ t ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg htpos.le _
        calc 2 * (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(1 : ℝ) / 2)
            ≤ 2 * ((n : ℝ) * t) * t ^ (-(1 : ℝ) / 2) := by gcongr
          _ = 2 * (n : ℝ) * (t * t ^ (-(1 : ℝ) / 2)) := by ring
          _ = 2 * (n : ℝ) * Real.sqrt t := by rw [hpow]
      refine squeeze_zero_norm' hb ?_
      have hcont : Continuous (fun t : ℝ => 2 * (n : ℝ) * Real.sqrt t) :=
        Real.continuous_sqrt.const_mul (2 * (n : ℝ))
      have hlim := (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      simpa using hlim
    have hF_top : Tendsto F atTop (𝓝 0) := by
      have hb : ∀ᶠ t in atTop, ‖F t‖ ≤ 2 * t ^ (-(1 : ℝ) / 2) := by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
        obtain ⟨h0, _, h1⟩ := h1_sub_le t ht
        rw [Real.norm_eq_abs]
        have habs : |F t| = 2 * (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(1 : ℝ) / 2) := by
          simp only [F, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg h0,
            abs_of_pos (Real.rpow_pos_of_pos ht _)]
        rw [habs]
        have hrp : 0 ≤ t ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg ht.le _
        nlinarith
      refine squeeze_zero_norm' hb ?_
      have hlim : Tendsto (fun t : ℝ => 2 * t ^ (-(1 / 2 : ℝ))) atTop (𝓝 (2 * 0)) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
      simpa [neg_div] using hlim
    have hint1 : IntegrableOn f1 (Set.Ioi 0) volume := by
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit, integrableOn_union]
      constructor
      · have hdom : IntegrableOn (fun t : ℝ => (n : ℝ) * t ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        obtain ⟨h0, hnt, _⟩ := h1_sub_le t ht.1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (Real.rpow_nonneg ht.1.le _))]
        calc (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(3 : ℝ) / 2)
            ≤ (n : ℝ) * t * t ^ (-(3 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hnt (Real.rpow_nonneg ht.1.le _)
          _ = (n : ℝ) * (t * t ^ (-(3 : ℝ) / 2)) := by ring
          _ = (n : ℝ) * t ^ (-(1 : ℝ) / 2) := by
              congr 1; rw [mul_comm, ← Real.rpow_add_one ht.1.ne']; norm_num
      · have hdom : IntegrableOn (fun t : ℝ => t ^ (-(3 : ℝ) / 2)) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        obtain ⟨h0, _, h1⟩ := h1_sub_le t ht0
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (Real.rpow_nonneg ht0.le _))]
        calc (1 - (1 + 2 * t) ^ (-(n : ℝ) / 2)) * t ^ (-(3 : ℝ) / 2)
            ≤ 1 * t ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
          _ = t ^ (-(3 : ℝ) / 2) := one_mul _
    have hint2 : IntegrableOn f2 (Set.Ioi 0) volume := by
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit, integrableOn_union]
      constructor
      · have hdom : IntegrableOn (fun t : ℝ => 2 * (n : ℝ) * t ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ht.1
        have hneg : -(n : ℝ) / 2 - 1 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hp : (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hneg
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        simp only [f2]
        have : t ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1) ≤ t ^ (-(1 : ℝ) / 2) := by
          nlinarith [Real.rpow_nonneg ht0.le (-(1 : ℝ) / 2)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · have hdom : IntegrableOn (fun t : ℝ => 2 * (n : ℝ) * t ^ (-(3 : ℝ) / 2)) (Set.Ioi 1) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        have h12 : t ≤ 1 + 2 * t := by linarith
        have hneg : -(n : ℝ) / 2 - 1 ≤ -(1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hp : (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1) ≤ t ^ (-(1 : ℝ)) := by
          calc (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1)
              ≤ (1 + 2 * t) ^ (-(1 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) hneg
            _ ≤ t ^ (-(1 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos ht0 h12 (by norm_num)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        simp only [f2]
        have hmul : t ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1) ≤ t ^ (-(3 : ℝ) / 2) := by
          calc t ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1)
              ≤ t ^ (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ)) :=
                mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg ht0.le _)
            _ = t ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_add ht0]; norm_num
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hzero : ∫ t in Set.Ioi (0 : ℝ), (f1 t - f2 t) = 0 := by
      have hF0 : F 0 = 0 := by simp [F]
      have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
        rw [continuousWithinAt_Ioi_iff_Ici.symm]
        simpa [ContinuousWithinAt, hF0] using hF_zero
      have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hFderiv (hint1.sub hint2) hF_top
      simpa [hF0] using h
    have hsub_int := integral_sub hint1 hint2
    have h2eq : ∫ t in Set.Ioi (0 : ℝ), f2 t =
        2 * (n : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1) := by
      simp only [f2, integral_const_mul]
    dsimp only [f1] at hzero hsub_int
    linarith
  -- Step 3: Change variables `t = cos²θ / (2 sin²θ)` on `θ ∈ (0, π/2)`
  have hsub : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1) =
      Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ n := by
    have hpi : 0 < Real.pi := Real.pi_pos
    let φ : ℝ → ℝ := fun θ => (Real.cos θ) ^ 2 / (2 * (Real.sin θ) ^ 2)
    let φ' : ℝ → ℝ := fun θ => -(Real.cos θ / (Real.sin θ) ^ 3)
    have hφ_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivWithinAt φ (φ' θ) (Set.Ioo 0 (Real.pi / 2)) θ := by
      intro θ hθ
      have hsin : Real.sin θ ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, hpi])).ne'
      have hnum : HasDerivAt (fun x => Real.cos x ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ := by
        refine ((Real.hasDerivAt_cos θ).pow 2).congr_deriv ?_
        norm_num
      have hden : HasDerivAt (fun x => 2 * Real.sin x ^ 2) (4 * Real.sin θ * Real.cos θ) θ := by
        refine (((Real.hasDerivAt_sin θ).pow 2).const_mul 2).congr_deriv ?_
        norm_num; ring
      have hdiv := hnum.div hden (by positivity)
      refine (hdiv.congr_deriv ?_).hasDerivWithinAt
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      dsimp only [φ']
      field_simp [hsin]
      linear_combination -4 * Real.cos θ * hsc
    have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
      intro a ha b hb hab
      have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, hpi])
      have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2, hpi])
      have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, hpi], ha.2⟩
      have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, hpi], hb.2⟩
      have hsq : (Real.cos a / Real.sin a) ^ 2 = (Real.cos b / Real.sin b) ^ 2 := by
        have h1 : Real.cos a ^ 2 / (2 * Real.sin a ^ 2) = Real.cos b ^ 2 / (2 * Real.sin b ^ 2) := hab
        field_simp [hsa.ne', hsb.ne'] at h1 ⊢
        linarith
      have hcot : Real.cos a / Real.sin a = Real.cos b / Real.sin b := by
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
        · exact h
        · exfalso
          have h1 : 0 < Real.cos a / Real.sin a := div_pos hca hsa
          have h2 : 0 < Real.cos b / Real.sin b := div_pos hcb hsb
          linarith
      have htan : Real.tan a = Real.tan b := by
        rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
        field_simp [hsa.ne', hsb.ne', hca.ne', hcb.ne'] at hcot ⊢
        linarith
      exact Real.strictMonoOn_tan.injOn
        ⟨by linarith [ha.1, hpi], ha.2⟩ ⟨by linarith [hb.1, hpi], hb.2⟩ htan
    have hφ_img : φ '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioi (0 : ℝ) := by
      ext t; constructor
      · rintro ⟨θ, hθ, rfl⟩
        have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, hpi])
        have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hpi], hθ.2⟩
        exact div_pos (sq_pos_of_pos hc) (by positivity)
      · intro ht
        have htpos : 0 < t := ht
        let θ := Real.arctan (1 / Real.sqrt (2 * t))
        have hpos : 0 < 1 / Real.sqrt (2 * t) := by positivity
        have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
          ⟨Real.arctan_pos.mpr hpos, Real.arctan_lt_pi_div_two _⟩
        refine ⟨θ, hθ_mem, ?_⟩
        have htan : Real.tan θ = 1 / Real.sqrt (2 * t) := Real.tan_arctan _
        have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 (by linarith [hθ_mem.2, hpi])
        have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, hpi], hθ_mem.2⟩
        have hdiv : Real.sin θ / Real.cos θ = 1 / Real.sqrt (2 * t) := by
          rw [← Real.tan_eq_sin_div_cos, htan]
        have hsq : Real.sin θ ^ 2 / Real.cos θ ^ 2 = 1 / (2 * t) := by
          have h1 := congr_arg (fun z => z ^ 2) hdiv
          simp only [div_pow, one_pow] at h1
          rwa [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * t)] at h1
        simp only [φ]
        field_simp [hsin.ne', hcos.ne', (by linarith : (2 : ℝ) * t ≠ 0)] at hsq ⊢
        linarith
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj
      (fun t => t ^ (-(1 : ℝ) / 2) * (1 + 2 * t) ^ (-(n : ℝ) / 2 - 1))
    rw [hφ_img] at hchg
    rw [hchg]
    have hcongr : Set.EqOn
        (fun θ => |φ' θ| • ((φ θ) ^ (-(1 : ℝ) / 2) * (1 + 2 * φ θ) ^ (-(n : ℝ) / 2 - 1)))
        (fun θ => Real.sqrt 2 * Real.sin θ ^ n) (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
      intro θ hθ
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, hpi])
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hpi], hθ.2⟩
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have habs : |φ' θ| = Real.cos θ / Real.sin θ ^ 3 := by
        simp only [φ', abs_neg, abs_of_pos (div_pos hcos (pow_pos hsin 3))]
      have h1 : (φ θ) ^ (-(1 : ℝ) / 2) = Real.sqrt 2 * Real.sin θ / Real.cos θ := by
        have hφ_pos : 0 < φ θ := div_pos (sq_pos_of_pos hcos) (by positivity)
        have hsq : (Real.sqrt 2 * Real.sin θ / Real.cos θ) ^ 2 = (φ θ)⁻¹ := by
          simp only [φ, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hsin.ne', hcos.ne']
        rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hφ_pos.le, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_inv, ← hsq, Real.sqrt_sq (by positivity)]
      have h12 : 1 + 2 * φ θ = (Real.sin θ) ^ (-2 : ℤ) := by
        simp only [φ, zpow_neg, zpow_two]
        field_simp [hsin.ne']
        linarith [hsc]
      have h2 : (1 + 2 * φ θ) ^ (-(n : ℝ) / 2 - 1) = Real.sin θ ^ (n + 2) := by
        rw [h12, ← Real.rpow_intCast (Real.sin θ) (-2), ← Real.rpow_mul hsin.le]
        have hexp : (-2 : ℤ) * (-(n : ℝ) / 2 - 1) = ((n + 2 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_natCast]
      simp only [smul_eq_mul, habs, h1, h2]
      field_simp [hsin.ne', hcos.ne']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hton, hibp, hsub]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : (2 * Real.sqrt Real.pi)⁻¹ * (2 * (n : ℝ) * Real.sqrt 2) =
      Real.sqrt (2 / Real.pi) * (n : ℝ) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [Real.sqrt_ne_zero'.mpr hpi]
  calc (2 * Real.sqrt Real.pi)⁻¹ * (2 * (n : ℝ) * (Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ n))
      = ((2 * Real.sqrt Real.pi)⁻¹ * (2 * (n : ℝ) * Real.sqrt 2)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ n := by ring
    _ = Real.sqrt (2 / Real.pi) * (n : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ n := by rw [hsqrt]

lemma chiMean_one : chiMean 1 = Real.sqrt (2 / Real.pi) := by
  rw [chiMean_eq_wallis 1 one_pos]
  simp [integral_sin]

lemma chiMean_two : chiMean 2 = Real.sqrt (Real.pi / 2) := by
  rw [chiMean_eq_wallis 2 (by norm_num)]
  have h2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 = Real.pi / 4 := by
    rw [integral_sin_sq]
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  rw [h2]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hpi.le]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  field_simp [Real.sqrt_ne_zero'.mpr hpi, Real.sqrt_ne_zero'.mpr two_pos]
  rw [hs2, hsp]
  ring

lemma chiMean_add_two (n : ℕ) (hn : 0 < n) :
    chiMean (n + 2) = ((n + 1 : ℝ) / n) * chiMean n := by
  rw [chiMean_eq_wallis (n + 2) (by omega), chiMean_eq_wallis n hn, integral_sin_pow]
  simp [Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hnpos, hn2]

lemma chiMean_mul_succ (n : ℕ) (hn : 0 < n) :
    chiMean n * chiMean (n + 1) = (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [chiMean_one, chiMean_two, ← Real.sqrt_mul (by positivity)]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi]
      rw [this, Real.sqrt_one]; simp
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      have h1 := ih hk
      have h2 := chiMean_add_two (k + 1) hk
      rw [h2]
      push_cast at h1 h2 ⊢
      calc chiMean (k + 2) * (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) * chiMean (k + 1))
          = (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) * (chiMean (k + 1) * chiMean (k + 2)) := by ring
        _ = (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) := by rw [h1]
        _ = (k : ℝ) + 1 + 1 := div_mul_cancel₀ _ (by positivity)

lemma chiMean_pos (n : ℕ) (hn : 0 < n) : 0 < chiMean n := by
  have h := chiMean_mul_succ n hn
  have hne : chiMean n ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h
    exact (Nat.cast_pos.mpr hn).ne' h.symm
  exact lt_of_le_of_ne (chiMean_nonneg n) hne.symm

/-- Sharp rational upper bound `chiMean n ^ 2 ≤ n - 1/2 + 1/(7n)` proved by backward monotonicity
of `chiMean n ^ 2 / U(n)` (using the exact identity `(n - 2)^2 ≥ 0`). -/
lemma chiMean_sq_le_sharp (n : ℕ) (hn : 0 < n) :
    chiMean n ^ 2 ≤ (n : ℝ) - 1 / 2 + 1 / (7 * (n : ℝ)) := by
  let U : ℕ → ℝ := fun m => (m : ℝ) - 1 / 2 + 1 / (7 * (m : ℝ))
  have hU_pos : ∀ m : ℕ, 0 < m → 0 < U m := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : 0 < 1 / (7 * (m : ℝ)) := by positivity
    simp only [U]; linarith
  have hstep : ∀ m : ℕ, 0 < m → chiMean m ^ 2 / U m ≤ chiMean (m + 2) ^ 2 / U (m + 2) := by
    intro m hm
    rw [chiMean_add_two m hm, mul_pow]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hU1 : 0 < U m := hU_pos m hm
    have hU2 : 0 < U (m + 2) := hU_pos (m + 2) (by omega)
    rw [div_le_div_iff₀ hU1 hU2]
    have hpoly : U (m + 2) ≤ ((m + 1 : ℝ) / m) ^ 2 * U m := by
      simp only [U]
      push_cast
      have hdiff : ((m + 1 : ℝ) / m) ^ 2 * ((m : ℝ) - 1 / 2 + 1 / (7 * (m : ℝ))) -
          (((m : ℝ) + 2) - 1 / 2 + 1 / (7 * ((m : ℝ) + 2))) =
          ((m : ℝ) - 2) ^ 2 / (14 * (m : ℝ) ^ 3 * ((m : ℝ) + 2)) := by
        field_simp [hm_pos.ne', (by positivity : ((m : ℝ) + 2) ≠ 0)]
        ring
      have hnn : 0 ≤ ((m : ℝ) - 2) ^ 2 / (14 * (m : ℝ) ^ 3 * ((m : ℝ) + 2)) := by positivity
      linarith
    have hc2 : 0 ≤ chiMean m ^ 2 := sq_nonneg _
    calc chiMean m ^ 2 * U (m + 2)
        ≤ chiMean m ^ 2 * (((m + 1 : ℝ) / m) ^ 2 * U m) := mul_le_mul_of_nonneg_left hpoly hc2
      _ = ((m + 1 : ℝ) / m) ^ 2 * chiMean m ^ 2 * U m := by ring
  have hmono : ∀ k : ℕ, chiMean n ^ 2 / U n ≤ chiMean (n + 2 * k) ^ 2 / U (n + 2 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      exact ih.trans (by
        have := hstep (n + 2 * k) (by omega)
        simpa [Nat.mul_succ, Nat.add_assoc] using this)
  have hle_ratio : ∀ k : ℕ, chiMean n ^ 2 / U n ≤ ((n + 2 * k : ℕ) : ℝ) / U (n + 2 * k) := by
    intro k
    refine (hmono k).trans ?_
    have hUpos := hU_pos (n + 2 * k) (by omega)
    refine div_le_div_of_nonneg_right ?_ hUpos.le
    have := chiMean_le_sqrt (n + 2 * k)
    have hnn := chiMean_nonneg (n + 2 * k)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n + 2 * k))]
  have hlim : Tendsto (fun k : ℕ => ((n + 2 * k : ℕ) : ℝ) / U (n + 2 * k)) atTop (𝓝 1) := by
    have hrewrite : ∀ k : ℕ, ((n + 2 * k : ℕ) : ℝ) / U (n + 2 * k) =
        (1 - 1 / (2 * ((n + 2 * k : ℕ) : ℝ)) + 1 / (7 * ((n + 2 * k : ℕ) : ℝ) ^ 2))⁻¹ := by
      intro k
      have hm : (0 : ℝ) < (n + 2 * k : ℕ) := Nat.cast_pos.mpr (by omega)
      simp only [U]
      field_simp [hm.ne']
    simp_rw [hrewrite]
    have ht : Tendsto (fun k : ℕ => ((n + 2 * k : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun k : ℕ => ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (show k ≤ n + 2 * k by omega)
    have h1 : Tendsto (fun k : ℕ => 1 / (2 * ((n + 2 * k : ℕ) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (ht.const_mul_atTop two_pos)
    have h2 : Tendsto (fun k : ℕ => 1 / (7 * ((n + 2 * k : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht |>.const_mul_atTop (by norm_num))
    have h3 : Tendsto (fun k : ℕ => 1 - 1 / (2 * ((n + 2 * k : ℕ) : ℝ)) +
        1 / (7 * ((n + 2 * k : ℕ) : ℝ) ^ 2)) atTop (𝓝 (1 - 0 + 0)) :=
      (tendsto_const_nhds.sub h1).add h2
    simpa using h3.inv₀ (by norm_num)
  have hle1 : chiMean n ^ 2 / U n ≤ 1 :=
    ge_of_tendsto hlim (Eventually.of_forall hle_ratio)
  exact (div_le_one (hU_pos n hn)).mp hle1

/-- Key 1-step gap inequality: `√(n+1) - √n ≤ chiMean (n+1) - chiMean n` for all `n ≥ 1`. -/
lemma sqrt_succ_sub_le_chiMean_succ_sub (n : ℕ) (hn : 0 < n) :
    Real.sqrt (n + 1 : ℕ) - Real.sqrt n ≤ chiMean (n + 1) - chiMean n := by
  have hcpos : 0 < chiMean n := chiMean_pos n hn
  have hprod : chiMean n * chiMean (n + 1) = n := chiMean_mul_succ n hn
  have hcn1 : chiMean (n + 1) = (n : ℝ) / chiMean n := by
    field_simp [hcpos.ne']; linarith
  rw [hcn1]
  set u : ℝ := (n : ℝ) - 1 / 2 + 1 / (7 * (n : ℝ))
  have hm1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_pos : 0 < u := by
    have hinv : 0 < 1 / (7 * (n : ℝ)) := by positivity
    dsimp only [u]; linarith
  have hc_le : chiMean n ≤ Real.sqrt u := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg u)
    rw [Real.sq_sqrt hu_pos.le]
    exact chiMean_sq_le_sharp n hn
  have hstep1 : (n : ℝ) / Real.sqrt u - Real.sqrt u ≤ (n : ℝ) / chiMean n - chiMean n := by
    have hdiv : (n : ℝ) / Real.sqrt u ≤ (n : ℝ) / chiMean n :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hcpos hc_le
    linarith
  refine le_trans ?_ hstep1
  have hs_pos : 0 < Real.sqrt (n + 1 : ℕ) + Real.sqrt n := by positivity
  have hdiff_s : Real.sqrt (n + 1 : ℕ) - Real.sqrt n = 1 / (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) := by
    rw [eq_div_iff hs_pos.ne']
    have h1 : Real.sqrt (n + 1 : ℕ) ^ 2 = (n : ℝ) + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
    have h2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    nlinarith
  rw [hdiff_s]
  have hnu : (n : ℝ) / Real.sqrt u - Real.sqrt u = ((n : ℝ) - u) / Real.sqrt u := by
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    field_simp [hsu]
    rw [Real.sq_sqrt hu_pos.le]
  rw [hnu, div_le_div_iff₀ hs_pos (Real.sqrt_pos.mpr hu_pos), one_mul]
  have hnu_pos : 0 ≤ (n : ℝ) - u := by
    dsimp only [u]
    have : 1 / (7 * (n : ℝ)) ≤ 1 / 7 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  refine le_of_sq_le_sq ?_ (mul_nonneg hnu_pos hs_pos.le)
  rw [Real.sq_sqrt hu_pos.le, mul_pow]
  have hsum_sq : 4 * (n : ℝ) + 2 - 1 / (2 * (n : ℝ) + 1) ≤ (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) ^ 2 := by
    have h1 : Real.sqrt (n + 1 : ℕ) ^ 2 = (n : ℝ) + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
    have h2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hprod_lb : 2 * (n : ℝ) + 1 - 1 / (2 * (n : ℝ) + 1) ≤ 2 * (Real.sqrt (n + 1 : ℕ) * Real.sqrt n) := by
      have hnn : 0 ≤ 2 * (Real.sqrt (n + 1 : ℕ) * Real.sqrt n) := by positivity
      refine le_of_sq_le_sq ?_ hnn
      have hrhs : (2 * (Real.sqrt (n + 1 : ℕ) * Real.sqrt n)) ^ 2 = 4 * ((n : ℝ) + 1) * (n : ℝ) := by
        calc (2 * (Real.sqrt (n + 1 : ℕ) * Real.sqrt n)) ^ 2
            = 4 * Real.sqrt (n + 1 : ℕ) ^ 2 * Real.sqrt n ^ 2 := by ring
          _ = 4 * ((n : ℝ) + 1) * (n : ℝ) := by rw [h1, h2]
      rw [hrhs]
      have hpos21 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
      have hsq_le : 1 / (2 * (n : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hpos21)]; nlinarith
      have hid : (2 * (n : ℝ) + 1 - 1 / (2 * (n : ℝ) + 1)) ^ 2 =
          4 * ((n : ℝ) + 1) * (n : ℝ) - (1 - 1 / (2 * (n : ℝ) + 1) ^ 2) := by
        field_simp [hpos21.ne']; ring
      linarith
    nlinarith
  have hpoly : u ≤ ((n : ℝ) - u) ^ 2 * (4 * (n : ℝ) + 2 - 1 / (2 * (n : ℝ) + 1)) := by
    dsimp only [u]
    have hpos7 : (0 : ℝ) < 7 * (n : ℝ) := by positivity
    have hpos21 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
    set m : ℝ := (n : ℝ) - 1
    have hm0 : 0 ≤ m := by linarith
    have hnm : (n : ℝ) = m + 1 := by ring
    have hdiff : ((n : ℝ) - ((n : ℝ) - 1 / 2 + 1 / (7 * (n : ℝ)))) ^ 2 *
          (4 * (n : ℝ) + 2 - 1 / (2 * (n : ℝ) + 1)) -
          ((n : ℝ) - 1 / 2 + 1 / (7 * (n : ℝ))) =
        (168 * m ^ 3 + 403 * m ^ 2 + 278 * m + 47) /
          (196 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) := by
      field_simp [hpos7.ne', hpos21.ne', (by positivity : (n : ℝ) ≠ 0)]
      rw [hnm]; ring
    have hnn : 0 ≤ (168 * m ^ 3 + 403 * m ^ 2 + 278 * m + 47) /
        (196 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) := by positivity
    linarith
  calc u ≤ ((n : ℝ) - u) ^ 2 * (4 * (n : ℝ) + 2 - 1 / (2 * (n : ℝ) + 1)) := hpoly
    _ ≤ ((n : ℝ) - u) ^ 2 * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)

/-- Telescoping chi-expectation gap: `√m - √k ≤ chiMean m - chiMean k` for `1 ≤ k ≤ m`. -/
theorem sqrt_sub_le_chiMean_sub {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    Real.sqrt m - Real.sqrt k ≤ chiMean m - chiMean k := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have hstep := sqrt_succ_sub_le_chiMean_succ_sub m (lt_of_lt_of_le hk hkm)
    linarith

/-! ### Part 1: Angle-parametrized Ornstein–Uhlenbeck Operator & Bakry–Émery Log-Sobolev Inequality -/

/-- Angle-parametrized Ornstein–Uhlenbeck operator `Q_θ f(x) = E_z[f(cos θ · x + sin θ · z)]`. -/
noncomputable def ouOp {N : ℕ} (θ : ℝ) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∫ z, f (fun i => Real.cos θ * x i + Real.sin θ * z i) ∂(stdGauss N)

lemma ouOp_zero {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    ouOp 0 f x = f x := by
  simp [ouOp, measureReal_def]

lemma ouOp_pi_div_two {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    ouOp (Real.pi / 2) f x = ∫ z, f z ∂(stdGauss N) := by
  simp [ouOp]

lemma ouOp_bounds {N : ℕ} (θ : ℝ) {f : (Fin N → ℝ) → ℝ} {c C : ℝ}
    (hf_meas : Continuous f) (hf : ∀ x, c ≤ f x ∧ f x ≤ C) (x : Fin N → ℝ) :
    c ≤ ouOp θ f x ∧ ouOp θ f x ≤ C := by
  have hint : Integrable (fun z : Fin N → ℝ => f (fun i => Real.cos θ * x i + Real.sin θ * z i))
      (stdGauss N) := by
    refine (integrable_const (max |c| |C|)).mono' ?_ ?_
    · exact (hf_meas.comp (continuous_pi fun i => by fun_prop)).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs]
      have hz := hf (fun i => Real.cos θ * x i + Real.sin θ * z i)
      exact abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |C|],
        by linarith [le_abs_self C, le_max_right |c| |C|]⟩
  constructor
  · have h1 : c = ∫ _ : Fin N → ℝ, c ∂(stdGauss N) := by simp [measureReal_def]
    rw [h1]
    exact integral_mono (integrable_const c) hint fun z => (hf _).1
  · have h2 : C = ∫ _ : Fin N → ℝ, C ∂(stdGauss N) := by simp [measureReal_def]
    rw [h2]
    exact integral_mono hint (integrable_const C) fun z => (hf _).2

/-- Rotation invariance of `ouOp θ`: `E[Q_θ h] = E[h]` for continuous bounded `h`. -/
lemma integral_ouOp {N : ℕ} (θ : ℝ) {h : (Fin N → ℝ) → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∃ M, ∀ x, |h x| ≤ M) :
    ∫ x, ouOp θ h x ∂(stdGauss N) = ∫ x, h x ∂(stdGauss N) := by
  obtain ⟨M, hM⟩ := hh_bdd
  let F : (Fin N → ℝ) × (Fin N → ℝ) → ℝ :=
    fun p => h (fun i => Real.cos θ * p.1 i + Real.sin θ * p.2 i)
  have hF_cont : Continuous F :=
    hh_cont.comp (continuous_pi fun i => by fun_prop)
  have hF_int : Integrable F ((stdGauss N).prod (stdGauss N)) := by
    refine (integrable_const (max M 0)).mono' hF_cont.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact (hM _).trans (le_max_left _ _)
  have h1 : ∫ x, ouOp θ h x ∂(stdGauss N) = ∫ p, F p ∂((stdGauss N).prod (stdGauss N)) :=
    (integral_prod F hF_int).symm
  rw [h1]
  have hrot := measurePreserving_rot N θ
  have hmap : ∫ p, h p.1 ∂((stdGauss N).prod (stdGauss N)) =
      ∫ p, F p ∂((stdGauss N).prod (stdGauss N)) := by
    have hcomp : ∫ p, h p.1 ∂(((stdGauss N).prod (stdGauss N)).map
        (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
          (fun i => Real.cos θ * p.1 i + Real.sin θ * p.2 i,
           fun i => -Real.sin θ * p.1 i + Real.cos θ * p.2 i))) =
        ∫ p, F p ∂((stdGauss N).prod (stdGauss N)) :=
      integral_map hrot.measurable.aemeasurable (hh_cont.comp continuous_fst).aestronglyMeasurable
    rwa [hrot.map_eq] at hcomp
  rw [← hmap]
  have hh_int : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => h p.1)
      ((stdGauss N).prod (stdGauss N)) := by
    refine (integrable_const (max M 0)).mono' (hh_cont.comp continuous_fst).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact (hM _).trans (le_max_left _ _)
  rw [integral_prod _ hh_int]
  simp [measureReal_def]

/-- Linear functional from a gradient vector `v : Fin N → ℝ`. -/
noncomputable def gradCLM {N : ℕ} (v : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin N, v i • ContinuousLinearMap.proj (R := ℝ) i

lemma gradCLM_apply {N : ℕ} (v w : Fin N → ℝ) :
    gradCLM v w = ∑ i : Fin N, v i * w i := by
  simp [gradCLM, smul_eq_mul]

/-- Elementary Cauchy–Schwarz for `ouOp` via quadratic discriminant:
`(ouOp θ h x)^2 ≤ ouOp θ f x * ouOp θ (fun y => h y ^ 2 / f y) x`. -/
lemma sq_ouOp_le {N : ℕ} (θ : ℝ) {f h : (Fin N → ℝ) → ℝ} {c C M : ℝ}
    (hc : 0 < c) (hf_cont : Continuous f) (hf : ∀ x, c ≤ f x ∧ f x ≤ C)
    (hh_cont : Continuous h) (hh : ∀ x, |h x| ≤ M) (x : Fin N → ℝ) :
    ouOp θ h x ^ 2 ≤ ouOp θ f x * ouOp θ (fun y => h y ^ 2 / f y) x := by
  let g_x : (Fin N → ℝ) → (Fin N → ℝ) := fun z i => Real.cos θ * x i + Real.sin θ * z i
  have hg_cont : Continuous g_x := continuous_pi fun i => by fun_prop
  have hQ_pos : 0 < ouOp θ f x := lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf x).1
  have hf_int : Integrable (fun z => f (g_x z)) (stdGauss N) := by
    refine (integrable_const (max |c| |C|)).mono' (hf_cont.comp hg_cont).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hz := hf (g_x z)
    exact abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |C|],
      by linarith [le_abs_self C, le_max_right |c| |C|]⟩
  have hh_int : Integrable (fun z => h (g_x z)) (stdGauss N) := by
    refine (integrable_const (max M 0)).mono' (hh_cont.comp hg_cont).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (hh _).trans (le_max_left _ _)
  have hq_cont : Continuous (fun y => h y ^ 2 / f y) :=
    (hh_cont.pow 2).div hf_cont fun y => (lt_of_lt_of_le hc (hf y).1).ne'
  have hq_int : Integrable (fun z => h (g_x z) ^ 2 / f (g_x z)) (stdGauss N) := by
    refine (integrable_const (M ^ 2 / c)).mono' (hq_cont.comp hg_cont).aestronglyMeasurable ?_
    filter_upwards with z
    have hfz : c ≤ f (g_x z) := (hf _).1
    have hpos : 0 < f (g_x z) := lt_of_lt_of_le hc hfz
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
    have hsq : h (g_x z) ^ 2 ≤ M ^ 2 := by
      have hab := hh (g_x z)
      have hM0 : 0 ≤ M := (abs_nonneg _).trans hab
      nlinarith [sq_abs (h (g_x z)), abs_nonneg (h (g_x z))]
    exact div_le_div₀ (sq_nonneg M) hsq hc hfz
  set t : ℝ := ouOp θ h x / ouOp θ f x
  have h0 : 0 ≤ ∫ z, (h (g_x z) - t * f (g_x z)) ^ 2 / f (g_x z) ∂(stdGauss N) :=
    integral_nonneg fun z => div_nonneg (sq_nonneg _) (lt_of_lt_of_le hc (hf _).1).le
  have hexp : (fun z => (h (g_x z) - t * f (g_x z)) ^ 2 / f (g_x z)) =
      fun z => (h (g_x z) ^ 2 / f (g_x z) - 2 * t * h (g_x z)) + t ^ 2 * f (g_x z) := by
    ext z
    have hne : f (g_x z) ≠ 0 := (lt_of_lt_of_le hc (hf _).1).ne'
    field_simp [hne]; ring
  have hsub_int : Integrable (fun z => h (g_x z) ^ 2 / f (g_x z) - 2 * t * h (g_x z)) (stdGauss N) :=
    hq_int.sub (hh_int.const_mul (2 * t))
  rw [hexp, integral_add hsub_int (hf_int.const_mul (t ^ 2)),
    integral_sub hq_int (hh_int.const_mul (2 * t)), integral_const_mul, integral_const_mul] at h0
  change 0 ≤ ouOp θ (fun y => h y ^ 2 / f y) x - 2 * t * ouOp θ h x + t ^ 2 * ouOp θ f x at h0
  have ht_mul : t * ouOp θ f x = ouOp θ h x := div_mul_cancel₀ _ hQ_pos.ne'
  have hkey : 0 ≤ ouOp θ f x * ouOp θ (fun y => h y ^ 2 / f y) x - ouOp θ h x ^ 2 := by
    have h1 := mul_nonneg hQ_pos.le h0
    have halg : ouOp θ f x * (ouOp θ (fun y => h y ^ 2 / f y) x - 2 * t * ouOp θ h x + t ^ 2 * ouOp θ f x) =
        ouOp θ f x * ouOp θ (fun y => h y ^ 2 / f y) x - ouOp θ h x ^ 2 := by
      dsimp only [t]
      field_simp [hQ_pos.ne']
      ring
    linarith
  linarith

/-- **Bakry–Émery Gaussian Log-Sobolev Inequality** for bounded `C¹` functions `f ≥ c > 0`
with bounded continuous gradient `g`. Proved via angle-parametrized OU interpolation on `[0, π/2]`. -/
theorem gaussian_log_sobolev {N : ℕ} {f : (Fin N → ℝ) → ℝ} {g : (Fin N → ℝ) → Fin N → ℝ}
    {c C M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hf_bounds : ∀ x, c ≤ f x ∧ f x ≤ C)
    (hg_cont : ∀ i, Continuous (fun x => g x i))
    (hg_bound : ∀ x i, |g x i| ≤ M)
    (hf_fderiv : ∀ x, HasFDerivAt f (gradCLM (g x)) x) :
    (∫ x, f x * Real.log (f x) ∂(stdGauss N)) -
      (∫ x, f x ∂(stdGauss N)) * Real.log (∫ x, f x ∂(stdGauss N)) ≤
      (1 / 2) * ∫ x, (∑ i, g x i ^ 2) / f x ∂(stdGauss N) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf_fderiv x).continuousAt
  have hC_pos : 0 < C := lt_of_lt_of_le hc ((hf_bounds 0).1.trans (hf_bounds 0).2)
  let Φ : ℝ → ℝ := fun θ => ∫ x, ouOp θ f x * Real.log (ouOp θ f x) ∂(stdGauss N)
  let I : ℝ := ∫ x, (∑ i, g x i ^ 2) / f x ∂(stdGauss N)
  -- Helper: `θ ↦ ouOp θ f x` has derivative `dQ θ x`
  let dQ : ℝ → (Fin N → ℝ) → ℝ := fun θ x =>
    ∫ z, (∑ i, g (fun j => Real.cos θ * x j + Real.sin θ * z j) i *
      (-Real.sin θ * x i + Real.cos θ * z i)) ∂(stdGauss N)
  have h_sum_abs_int : Integrable (fun z : Fin N → ℝ => ∑ i : Fin N, |z i|) (stdGauss N) :=
    integrable_finsetSum _ fun i _ => (integrable_coord_stdGauss i).norm
  have h_curve_deriv : ∀ (x z : Fin N → ℝ) (θ : ℝ),
      HasDerivAt (fun φ => f (fun j => Real.cos φ * x j + Real.sin φ * z j))
        (∑ i, g (fun j => Real.cos θ * x j + Real.sin θ * z j) i *
          (-Real.sin θ * x i + Real.cos θ * z i)) θ := by
    intro x z θ
    have hγ : HasDerivAt (fun φ => fun j => Real.cos φ * x j + Real.sin φ * z j)
        (fun j => -Real.sin θ * x j + Real.cos θ * z j) θ := by
      rw [hasDerivAt_pi]
      intro j
      exact ((Real.hasDerivAt_cos θ).mul_const (x j)).add ((Real.hasDerivAt_sin θ).mul_const (z j))
    have hcomp := (hf_fderiv (fun j => Real.cos θ * x j + Real.sin θ * z j)).comp_hasDerivAt θ hγ
    simpa [Function.comp_def, gradCLM_apply] using hcomp
  have hdQ_deriv : ∀ (x : Fin N → ℝ) (θ : ℝ), HasDerivAt (fun φ => ouOp φ f x) (dQ θ x) θ := by
    intro x θ
    have hdom : Integrable (fun z : Fin N → ℝ => M * ∑ i : Fin N, (|x i| + |z i|)) (stdGauss N) :=
      (integrable_finsetSum _ fun i _ =>
        (integrable_const |x i|).add (integrable_coord_stdGauss i).norm).const_mul M
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun φ z => f (fun j => Real.cos φ * x j + Real.sin φ * z j))
      (F' := fun φ z => ∑ i, g (fun j => Real.cos φ * x j + Real.sin φ * z j) i *
        (-Real.sin φ * x i + Real.cos φ * z i))
      (s := Set.univ) (x₀ := θ) Filter.univ_mem
      (Eventually.of_forall fun φ => (hf_cont.comp (continuous_pi fun j => by fun_prop)).aestronglyMeasurable)
      (by
        refine (integrable_const (max |c| |C|)).mono'
          (hf_cont.comp (continuous_pi fun j => by fun_prop)).aestronglyMeasurable ?_
        filter_upwards with z
        rw [Real.norm_eq_abs]
        have hz := hf_bounds (fun j => Real.cos θ * x j + Real.sin θ * z j)
        exact abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |C|],
          by linarith [le_abs_self C, le_max_right |c| |C|]⟩)
      (by
        have hcont : Continuous (fun z : Fin N → ℝ =>
            ∑ i, g (fun j => Real.cos θ * x j + Real.sin θ * z j) i *
              (-Real.sin θ * x i + Real.cos θ * z i)) :=
          continuous_finsetSum _ fun i _ =>
            ((hg_cont i).comp (continuous_pi fun j => by fun_prop)).mul (by fun_prop)
        exact hcont.aestronglyMeasurable)
      (ae_of_all _ fun z φ _ => by
        rw [Real.norm_eq_abs]
        calc |∑ i, g (fun j => Real.cos φ * x j + Real.sin φ * z j) i *
              (-Real.sin φ * x i + Real.cos φ * z i)|
            ≤ ∑ i, |g (fun j => Real.cos φ * x j + Real.sin φ * z j) i *
              (-Real.sin φ * x i + Real.cos φ * z i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, M * (|x i| + |z i|) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have hsc : |-Real.sin φ * x i + Real.cos φ * z i| ≤ |x i| + |z i| := by
                calc |-Real.sin φ * x i + Real.cos φ * z i|
                    ≤ |-Real.sin φ * x i| + |Real.cos φ * z i| := abs_add_le _ _
                  _ = |Real.sin φ| * |x i| + |Real.cos φ| * |z i| := by simp [abs_mul]
                  _ ≤ 1 * |x i| + 1 * |z i| :=
                      add_le_add (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one φ) (abs_nonneg _))
                        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) (abs_nonneg _))
                  _ = |x i| + |z i| := by ring
              exact mul_le_mul (hg_bound _ i) hsc (abs_nonneg _) hM
          _ = M * ∑ i, (|x i| + |z i|) := (Finset.mul_sum _ _ _).symm)
      hdom
      (ae_of_all _ fun z φ _ => h_curve_deriv x z φ)
    exact hres.2
  -- Bound `|dQ θ x|` uniformly in `θ`:
  have hdQ_bound : ∀ θ x, |dQ θ x| ≤ M * (∑ i, |x i| + ∫ z, (∑ i, |z i|) ∂(stdGauss N)) := by
    intro θ x
    have hdom : Integrable (fun z : Fin N → ℝ => M * ∑ i : Fin N, (|x i| + |z i|)) (stdGauss N) :=
      (integrable_finsetSum _ fun i _ =>
        (integrable_const |x i|).add (integrable_coord_stdGauss i).norm).const_mul M
    calc |dQ θ x|
        ≤ ∫ z, |∑ i, g (fun j => Real.cos θ * x j + Real.sin θ * z j) i *
            (-Real.sin θ * x i + Real.cos θ * z i)| ∂(stdGauss N) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, M * ∑ i, (|x i| + |z i|) ∂(stdGauss N) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom
            (ae_of_all _ fun z => ?_)
          calc |∑ i, g (fun j => Real.cos θ * x j + Real.sin θ * z j) i *
                (-Real.sin θ * x i + Real.cos θ * z i)|
              ≤ ∑ i, |g (fun j => Real.cos θ * x j + Real.sin θ * z j) i *
                (-Real.sin θ * x i + Real.cos θ * z i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i, M * (|x i| + |z i|) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul]
                have hsc : |-Real.sin θ * x i + Real.cos θ * z i| ≤ |x i| + |z i| := by
                  calc |-Real.sin θ * x i + Real.cos θ * z i|
                      ≤ |-Real.sin θ * x i| + |Real.cos θ * z i| := abs_add_le _ _
                    _ = |Real.sin θ| * |x i| + |Real.cos θ| * |z i| := by simp [abs_mul]
                    _ ≤ 1 * |x i| + 1 * |z i| :=
                        add_le_add (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
                          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
                    _ = |x i| + |z i| := by ring
                exact mul_le_mul (hg_bound _ i) hsc (abs_nonneg _) hM
            _ = M * ∑ i, (|x i| + |z i|) := (Finset.mul_sum _ _ _).symm
      _ = M * (∑ i, |x i| + ∫ z, (∑ i, |z i|) ∂(stdGauss N)) := by
          rw [integral_const_mul]
          congr 1
          simp_rw [Finset.sum_add_distrib]
          rw [integral_add (integrable_const _) h_sum_abs_int, integral_const]
          simp [measureReal_def]
  -- Continuity of `x ↦ ouOp θ f x` and `x ↦ ouOp θ (g · i) x`
  have hou_cont : ∀ θ, Continuous (ouOp θ f) := by
    intro θ
    refine continuous_of_dominated (bound := fun _ => max |c| |C|) ?_ ?_ (integrable_const _) ?_
    · intro x
      exact (hf_cont.comp (continuous_pi fun j => by fun_prop)).aestronglyMeasurable
    · intro x
      filter_upwards with z
      rw [Real.norm_eq_abs]
      have hz := hf_bounds (fun j => Real.cos θ * x j + Real.sin θ * z j)
      exact abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |C|],
        by linarith [le_abs_self C, le_max_right |c| |C|]⟩
    · filter_upwards with z
      exact hf_cont.comp (continuous_pi fun j => by fun_prop)
  have hou_g_cont : ∀ θ i, Continuous (ouOp θ (fun y => g y i)) := by
    intro θ i
    refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · intro x
      exact ((hg_cont i).comp (continuous_pi fun j => by fun_prop)).aestronglyMeasurable
    · intro x
      filter_upwards with z
      rw [Real.norm_eq_abs]
      exact hg_bound _ i
    · filter_upwards with z
      exact (hg_cont i).comp (continuous_pi fun j => by fun_prop)
  -- Coordinate partial derivative of `ouOp θ f`
  have hou_pderiv : ∀ (θ : ℝ) (i : Fin N) (x : Fin N → ℝ),
      HasDerivAt (fun t => ouOp θ f (Function.update x i t))
        (Real.cos θ * ouOp θ (fun y => g y i) x) (x i) := by
    intro θ i x
    have hupd_deriv : ∀ (z : Fin N → ℝ) (t : ℝ),
        HasDerivAt (fun s => f (fun j => Real.cos θ * Function.update x i s j + Real.sin θ * z j))
          (Real.cos θ * g (fun j => Real.cos θ * Function.update x i t j + Real.sin θ * z j) i) t := by
      intro z t
      have hγ : HasDerivAt (fun s => fun j => Real.cos θ * Function.update x i s j + Real.sin θ * z j)
          (Pi.single i (Real.cos θ)) t := by
        rw [hasDerivAt_pi]
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Pi.single_eq_same]
          simpa using ((hasDerivAt_id t).const_mul (Real.cos θ)).add_const (Real.sin θ * z j)
        · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
          exact hasDerivAt_const t _
      have hcomp := (hf_fderiv (fun j => Real.cos θ * Function.update x i t j + Real.sin θ * z j)).comp_hasDerivAt t hγ
      refine (show HasDerivAt (fun s => f (fun j => Real.cos θ * Function.update x i s j + Real.sin θ * z j)) _ t from hcomp).congr_deriv ?_
      simp only [gradCLM_apply, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGauss N)
      (F := fun s z => f (fun j => Real.cos θ * Function.update x i s j + Real.sin θ * z j))
      (F' := fun s z => Real.cos θ * g (fun j => Real.cos θ * Function.update x i s j + Real.sin θ * z j) i)
      (s := Set.univ) (x₀ := x i) Filter.univ_mem
      (Eventually.of_forall fun s =>
        (hf_cont.comp (continuous_pi fun j => by fun_prop)).aestronglyMeasurable)
      (by
        refine (integrable_const (max |c| |C|)).mono'
          (hf_cont.comp (continuous_pi fun j => by fun_prop)).aestronglyMeasurable ?_
        filter_upwards with z
        rw [Real.norm_eq_abs]
        have hz := hf_bounds (fun j => Real.cos θ * Function.update x i (x i) j + Real.sin θ * z j)
        exact abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |C|],
          by linarith [le_abs_self C, le_max_right |c| |C|]⟩)
      ((((hg_cont i).comp (continuous_pi fun j => by fun_prop)).const_mul _).aestronglyMeasurable)
      (ae_of_all _ fun z s _ => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |Real.cos θ| * |g _ i| ≤ 1 * M :=
              mul_le_mul (Real.abs_cos_le_one θ) (hg_bound _ i) (abs_nonneg _) zero_le_one
          _ = M := one_mul M)
      (integrable_const M)
      (ae_of_all _ fun z s _ => hupd_deriv z s)
    simpa [ouOp, integral_const_mul, Function.update_eq_self] using hres.2
  -- Derivative of `Φ` at every `θ`
  have hΦ_deriv : ∀ θ : ℝ,
      HasDerivAt Φ (∫ x, (Real.log (ouOp θ f x) + 1) * dQ θ x ∂(stdGauss N)) θ := by
    intro θ
    set K : ℝ := max |Real.log c| |Real.log C| + 1
    have hlog_bound : ∀ φ x, |Real.log (ouOp φ f x) + 1| ≤ K := by
      intro φ x
      have hb := ouOp_bounds φ hf_cont hf_bounds x
      have hlog_lo : Real.log c ≤ Real.log (ouOp φ f x) := Real.log_le_log hc hb.1
      have hlog_hi : Real.log (ouOp φ f x) ≤ Real.log C :=
        Real.log_le_log (lt_of_lt_of_le hc hb.1) hb.2
      have habs_log : |Real.log (ouOp φ f x)| ≤ max |Real.log c| |Real.log C| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
          by linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩
      calc |Real.log (ouOp φ f x) + 1| ≤ |Real.log (ouOp φ f x)| + 1 := by
            simpa using abs_add_le (Real.log (ouOp φ f x)) 1
        _ ≤ K := by linarith
    have hK_nonneg : 0 ≤ K := by
      have : 0 ≤ max |Real.log c| |Real.log C| := le_trans (abs_nonneg _) (le_max_left _ _)
      linarith
    have hdom : Integrable (fun x : Fin N → ℝ =>
        K * (M * (∑ i, |x i| + ∫ z, (∑ i, |z i|) ∂(stdGauss N)))) (stdGauss N) :=
      ((h_sum_abs_int.add (integrable_const _)).const_mul M).const_mul K
    have hdQ_meas : ∀ φ, AEStronglyMeasurable (dQ φ) (stdGauss N) := by
      intro φ
      have hcont_joint : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
          ∑ i, g (fun j => Real.cos φ * p.1 j + Real.sin φ * p.2 j) i *
            (-Real.sin φ * p.1 i + Real.cos φ * p.2 i)) :=
        continuous_finsetSum _ fun i _ =>
          ((hg_cont i).comp (continuous_pi fun j => by fun_prop)).mul (by fun_prop)
      exact hcont_joint.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGauss N)
      (F := fun φ x => ouOp φ f x * Real.log (ouOp φ f x))
      (F' := fun φ x => (Real.log (ouOp φ f x) + 1) * dQ φ x)
      (s := Set.univ) (x₀ := θ) Filter.univ_mem
      (Eventually.of_forall fun φ =>
        ((hou_cont φ).mul ((hou_cont φ).log fun x => (lt_of_lt_of_le hc (ouOp_bounds φ hf_cont hf_bounds x).1).ne')).aestronglyMeasurable)
      (by
        refine (integrable_const (C * max |Real.log c| |Real.log C|)).mono'
          (((hou_cont θ).mul ((hou_cont θ).log fun x =>
            (lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds x).1).ne')).aestronglyMeasurable) ?_
        filter_upwards with x
        have hb := ouOp_bounds θ hf_cont hf_bounds x
        have hpos : 0 < ouOp θ f x := lt_of_lt_of_le hc hb.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
        have hlog_lo : Real.log c ≤ Real.log (ouOp θ f x) := Real.log_le_log hc hb.1
        have hlog_hi : Real.log (ouOp θ f x) ≤ Real.log C := Real.log_le_log hpos hb.2
        have habs_log : |Real.log (ouOp θ f x)| ≤ max |Real.log c| |Real.log C| :=
          abs_le.mpr ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
            by linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩
        exact mul_le_mul hb.2 habs_log (abs_nonneg _) hC_pos.le)
      (((((hou_cont θ).log fun x =>
        (lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds x).1).ne').add continuous_const).aestronglyMeasurable).mul
        (hdQ_meas θ))
      (ae_of_all _ fun x φ _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hlog_bound φ x) (hdQ_bound φ x) (abs_nonneg _) hK_nonneg)
      hdom
      (ae_of_all _ fun x φ _ => by
        have hpos : 0 < ouOp φ f x := lt_of_lt_of_le hc (ouOp_bounds φ hf_cont hf_bounds x).1
        have h1 := hdQ_deriv x φ
        have h2 := h1.log hpos.ne'
        refine (h1.mul h2).congr_deriv ?_
        field_simp [hpos.ne'])
    exact hres.2
  -- Key identity: `Φ'(θ) = -sin θ * cos θ * ∫ x, (∑ i, (ouOp θ (g · i) x)^2) / ouOp θ f x`
  have hΦ_deriv_eq : ∀ θ : ℝ,
      ∫ x, (Real.log (ouOp θ f x) + 1) * dQ θ x ∂(stdGauss N) =
        -(Real.sin θ * Real.cos θ) *
          ∫ x, (∑ i, ouOp θ (fun y => g y i) x ^ 2) / ouOp θ f x ∂(stdGauss N) := by
    intro θ
    set K : ℝ := max |Real.log c| |Real.log C| + 1
    have hlog_bound : ∀ x, |Real.log (ouOp θ f x) + 1| ≤ K := by
      intro x
      have hb := ouOp_bounds θ hf_cont hf_bounds x
      have hpos : 0 < ouOp θ f x := lt_of_lt_of_le hc hb.1
      have hlog_lo : Real.log c ≤ Real.log (ouOp θ f x) := Real.log_le_log hc hb.1
      have hlog_hi : Real.log (ouOp θ f x) ≤ Real.log C := Real.log_le_log hpos hb.2
      have habs_log : |Real.log (ouOp θ f x)| ≤ max |Real.log c| |Real.log C| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
          by linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩
      calc |Real.log (ouOp θ f x) + 1| ≤ |Real.log (ouOp θ f x)| + 1 := by
            simpa using abs_add_le (Real.log (ouOp θ f x)) 1
        _ ≤ K := by linarith
    have hK_nonneg : 0 ≤ K := by
      have : 0 ≤ max |Real.log c| |Real.log C| := le_trans (abs_nonneg _) (le_max_left _ _)
      linarith
    -- Write LHS as sum over `i` of double integrals on `(stdGauss N).prod (stdGauss N)`
    let hlog : (Fin N → ℝ) → ℝ := fun x => Real.log (ouOp θ f x) + 1
    have hhlog_cont : Continuous hlog :=
      ((hou_cont θ).log fun x => (lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds x).1).ne').add continuous_const
    let term : Fin N → (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun i p =>
      hlog p.1 * (g (fun j => Real.cos θ * p.1 j + Real.sin θ * p.2 j) i *
        (-Real.sin θ * p.1 i + Real.cos θ * p.2 i))
    have hterm_int : ∀ i, Integrable (term i) ((stdGauss N).prod (stdGauss N)) := by
      intro i
      have hcont : Continuous (term i) :=
        (hhlog_cont.comp continuous_fst).mul
          (((hg_cont i).comp (continuous_pi fun j => by fun_prop)).mul (by fun_prop))
      have hdom : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
          (K * M) * (|p.1 i| + |p.2 i|)) ((stdGauss N).prod (stdGauss N)) :=
        (((integrable_coord_stdGauss i).norm.comp_fst (μ := stdGauss N) (ν := stdGauss N)).add
          ((integrable_coord_stdGauss i).norm.comp_snd (μ := stdGauss N) (ν := stdGauss N))).const_mul (K * M)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
      simp only [term, abs_mul]
      have hsc : |-Real.sin θ * p.1 i + Real.cos θ * p.2 i| ≤ |p.1 i| + |p.2 i| := by
        calc |-Real.sin θ * p.1 i + Real.cos θ * p.2 i|
            ≤ |-Real.sin θ * p.1 i| + |Real.cos θ * p.2 i| := abs_add_le _ _
          _ = |Real.sin θ| * |p.1 i| + |Real.cos θ| * |p.2 i| := by simp [abs_mul]
          _ ≤ 1 * |p.1 i| + 1 * |p.2 i| :=
              add_le_add (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
          _ = |p.1 i| + |p.2 i| := by ring
      have h1 : |hlog p.1| * (|g (fun j => Real.cos θ * p.1 j + Real.sin θ * p.2 j) i| *
          |-Real.sin θ * p.1 i + Real.cos θ * p.2 i|) ≤ K * (M * (|p.1 i| + |p.2 i|)) :=
        mul_le_mul (hlog_bound p.1)
          (mul_le_mul (hg_bound (fun j => Real.cos θ * p.1 j + Real.sin θ * p.2 j) i) hsc
            (abs_nonneg _) hM)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK_nonneg
      linarith
    have hlhs_eq : ∫ x, hlog x * dQ θ x ∂(stdGauss N) =
        ∑ i : Fin N, ∫ p, term i p ∂((stdGauss N).prod (stdGauss N)) := by
      have hsum_int : Integrable (fun p => ∑ i : Fin N, term i p) ((stdGauss N).prod (stdGauss N)) :=
        integrable_finsetSum _ fun i _ => hterm_int i
      rw [← integral_finsetSum _ fun i _ => hterm_int i, integral_prod _ hsum_int]
      congr 1; ext x
      simp only [dQ, term, ← integral_const_mul, Finset.mul_sum]
    rw [hlhs_eq]
    -- Transform each `i`-th term via rotation `(-θ)` and Gaussian IBP!
    have hterm_eq : ∀ i : Fin N,
        ∫ p, term i p ∂((stdGauss N).prod (stdGauss N)) =
          -(Real.sin θ * Real.cos θ) *
            ∫ x, ouOp θ (fun y => g y i) x ^ 2 / ouOp θ f x ∂(stdGauss N) := by
      intro i
      -- Apply `measurePreserving_rot N (-θ)`: `(x, z) = (cos θ u - sin θ v, sin θ u + cos θ v)`
      have hrot := measurePreserving_rot N (-θ)
      have hstep1 : ∫ p, term i p ∂((stdGauss N).prod (stdGauss N)) =
          ∫ q : (Fin N → ℝ) × (Fin N → ℝ),
            g q.1 i * (q.2 i * hlog (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j))
            ∂((stdGauss N).prod (stdGauss N)) := by
        have hmap := integral_map hrot.measurable.aemeasurable
          (hrot.map_eq.symm ▸ (hterm_int i).aestronglyMeasurable)
        rw [hrot.map_eq] at hmap
        rw [hmap]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        have h1 : (fun j => Real.cos θ * (Real.cos (-θ) * q.1 j + Real.sin (-θ) * q.2 j) +
            Real.sin θ * (-Real.sin (-θ) * q.1 j + Real.cos (-θ) * q.2 j)) = q.1 := by
          ext j
          simp only [Real.cos_neg, Real.sin_neg]
          linear_combination q.1 j * Real.sin_sq_add_cos_sq θ
        have h2 : -Real.sin θ * (Real.cos (-θ) * q.1 i + Real.sin (-θ) * q.2 i) +
            Real.cos θ * (-Real.sin (-θ) * q.1 i + Real.cos (-θ) * q.2 i) = q.2 i := by
          simp only [Real.cos_neg, Real.sin_neg]
          linear_combination q.2 i * Real.sin_sq_add_cos_sq θ
        have h3 : (fun j => Real.cos (-θ) * q.1 j + Real.sin (-θ) * q.2 j) =
            fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j := by
          ext j; simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
        dsimp only [term]
        rw [h1, h2, h3]
        ring
      rw [hstep1]
      -- Fubini on `(u, v)` and Gaussian IBP on `v`!
      have hint_q : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) =>
          g q.1 i * (q.2 i * hlog (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j)))
          ((stdGauss N).prod (stdGauss N)) := by
        have hcont : Continuous (fun q : (Fin N → ℝ) × (Fin N → ℝ) =>
            g q.1 i * (q.2 i * hlog (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j))) :=
          ((hg_cont i).comp continuous_fst).mul
            (((continuous_apply i).comp continuous_snd).mul
              (hhlog_cont.comp (continuous_pi fun j => by fun_prop)))
        have hdom : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) =>
            (M * K) * |q.2 i|) ((stdGauss N).prod (stdGauss N)) :=
          ((integrable_coord_stdGauss i).norm.comp_snd (μ := stdGauss N) (ν := stdGauss N)).const_mul (M * K)
        refine hdom.mono' hcont.aestronglyMeasurable ?_
        filter_upwards with q
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |g q.1 i| * (|q.2 i| * |hlog _|) ≤ M * (|q.2 i| * K) :=
              mul_le_mul (hg_bound _ i) (mul_le_mul_of_nonneg_left (hlog_bound _) (abs_nonneg _))
                (by positivity) hM
          _ = M * K * |q.2 i| := by ring
      rw [integral_prod _ hint_q]
      -- Apply `integral_coord_mul_stdGauss` to the inner integral in `v` for each fixed `u`!
      have hinner_ibp : ∀ u : Fin N → ℝ,
          ∫ v, g u i * (v i * hlog (fun j => Real.cos θ * u j - Real.sin θ * v j)) ∂(stdGauss N) =
            -(Real.sin θ * Real.cos θ) *
              ∫ v, g u i * (ouOp θ (fun y => g y i) (fun j => Real.cos θ * u j - Real.sin θ * v j) /
                ouOp θ f (fun j => Real.cos θ * u j - Real.sin θ * v j)) ∂(stdGauss N) := by
        intro u
        rw [integral_const_mul, integral_const_mul]
        let Fv : (Fin N → ℝ) → ℝ := fun v => hlog (fun j => Real.cos θ * u j - Real.sin θ * v j)
        let Fv' : (Fin N → ℝ) → ℝ := fun v =>
          -(Real.sin θ * Real.cos θ) *
            (ouOp θ (fun y => g y i) (fun j => Real.cos θ * u j - Real.sin θ * v j) /
              ouOp θ f (fun j => Real.cos θ * u j - Real.sin θ * v j))
        have hFv_cont : Continuous Fv := hhlog_cont.comp (continuous_pi fun j => by fun_prop)
        have hFv'_cont : Continuous Fv' :=
          continuous_const.mul
            (((hou_g_cont θ i).comp (continuous_pi fun j => by fun_prop)).div
              ((hou_cont θ).comp (continuous_pi fun j => by fun_prop))
              fun v => (lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds _).1).ne')
        have hFv_deriv : ∀ v, HasDerivAt (fun t => Fv (Function.update v i t)) (Fv' v) (v i) := by
          intro v
          let x : Fin N → ℝ := fun j => Real.cos θ * u j - Real.sin θ * v j
          have hupd : ∀ t : ℝ, (fun j => Real.cos θ * u j - Real.sin θ * Function.update v i t j) =
              Function.update x i (Real.cos θ * u i - Real.sin θ * t) := by
            intro t; ext j
            by_cases hj : j = i
            · subst hj; simp [x]
            · simp [x, hj]
          have hlin : HasDerivAt (fun t => Real.cos θ * u i - Real.sin θ * t) (-Real.sin θ) (v i) := by
            refine (((hasDerivAt_id (v i)).const_mul (Real.sin θ)).const_sub (Real.cos θ * u i)).congr_deriv ?_
            ring
          have hq := hou_pderiv θ i x
          have hx_i : x i = Real.cos θ * u i - Real.sin θ * v i := rfl
          rw [hx_i] at hq
          have hcomp := hq.comp (v i) hlin
          have hpos : 0 < ouOp θ f x := lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds x).1
          have hlogd : HasDerivAt (fun t => Real.log (ouOp θ f (Function.update x i (Real.cos θ * u i - Real.sin θ * t))) + 1)
              ((Real.cos θ * ouOp θ (fun y => g y i) x * (-Real.sin θ)) / ouOp θ f x) (v i) := by
            have hupd_self : Function.update x i (Real.cos θ * u i - Real.sin θ * v i) = x := by
              rw [← hx_i, Function.update_eq_self]
            have h := (hcomp.log (by rw [Function.comp_apply, hupd_self]; exact hpos.ne')).add_const (1 : ℝ)
            simpa [Function.comp_def, hupd_self] using h
          refine (hlogd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
          · simp only [Fv, hlog, hupd]
          · simp only [Fv', x]; ring
        have hibp := integral_coord_mul_stdGauss i hFv_cont.aestronglyMeasurable hFv'_cont.aestronglyMeasurable
          hFv_deriv
          ⟨K, fun v => by
            calc |Fv v| ≤ K := hlog_bound _
              _ ≤ K * (1 + norm₂ v) := by nlinarith [norm₂_nonneg v]⟩
          ⟨M / c, fun v => by
            have hb_f : c ≤ ouOp θ f (fun j => Real.cos θ * u j - Real.sin θ * v j) :=
              (ouOp_bounds θ hf_cont hf_bounds _).1
            have hb_g : |ouOp θ (fun y => g y i) (fun j => Real.cos θ * u j - Real.sin θ * v j)| ≤ M := by
              have hbg := ouOp_bounds θ (hg_cont i) (fun y => abs_le.mp (hg_bound y i))
                (fun j => Real.cos θ * u j - Real.sin θ * v j)
              exact abs_le.mpr hbg
            have hsc : |-(Real.sin θ * Real.cos θ)| ≤ 1 := by
              rw [abs_neg, abs_mul]
              exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one θ)
            have hdiv : |ouOp θ (fun y => g y i) (fun j => Real.cos θ * u j - Real.sin θ * v j) /
                ouOp θ f (fun j => Real.cos θ * u j - Real.sin θ * v j)| ≤ M / c := by
              rw [abs_div, abs_of_pos (lt_of_lt_of_le hc hb_f)]
              exact div_le_div₀ hM hb_g hc hb_f
            have h1 : |Fv' v| ≤ M / c := by
              simp only [Fv', abs_mul]
              calc |-(Real.sin θ * Real.cos θ)| * |ouOp θ (fun y => g y i) _ / ouOp θ f _|
                  ≤ 1 * (M / c) := mul_le_mul hsc hdiv (abs_nonneg _) zero_le_one
                _ = M / c := one_mul _
            have hmc : 0 ≤ M / c := div_nonneg hM hc.le
            nlinarith [norm₂_nonneg v]⟩
        rw [hibp]
        simp only [Fv', integral_const_mul]
        ring
      simp_rw [hinner_ibp, integral_const_mul]
      congr 1
      -- Rotate back using `measurePreserving_rot N (-θ)`!
      let H : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun p =>
        g (fun j => Real.cos θ * p.1 j + Real.sin θ * p.2 j) i *
          (ouOp θ (fun y => g y i) p.1 / ouOp θ f p.1)
      have hH_cont : Continuous H :=
        ((hg_cont i).comp (continuous_pi fun j => by fun_prop)).mul
          (((hou_g_cont θ i).comp continuous_fst).div ((hou_cont θ).comp continuous_fst)
            fun p => (lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds p.1).1).ne')
      have hH_int : Integrable H ((stdGauss N).prod (stdGauss N)) := by
        refine (integrable_const (M * (M / c))).mono' hH_cont.aestronglyMeasurable ?_
        filter_upwards with p
        rw [Real.norm_eq_abs]
        simp only [H, abs_mul, abs_div]
        have hb_f : c ≤ ouOp θ f p.1 := (ouOp_bounds θ hf_cont hf_bounds p.1).1
        have hb_g : |ouOp θ (fun y => g y i) p.1| ≤ M :=
          abs_le.mpr (ouOp_bounds θ (hg_cont i) (fun y => abs_le.mp (hg_bound y i)) p.1)
        rw [abs_of_pos (lt_of_lt_of_le hc hb_f)]
        exact mul_le_mul (hg_bound _ i) (div_le_div₀ hM hb_g hc hb_f) (div_nonneg (abs_nonneg _) (lt_of_lt_of_le hc hb_f).le) hM
      have hH_rot_int : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) =>
          g q.1 i * (ouOp θ (fun y => g y i) (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j) /
            ouOp θ f (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j)))
          ((stdGauss N).prod (stdGauss N)) := by
        have hcont : Continuous (fun q : (Fin N → ℝ) × (Fin N → ℝ) =>
            g q.1 i * (ouOp θ (fun y => g y i) (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j) /
              ouOp θ f (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j))) :=
          ((hg_cont i).comp continuous_fst).mul
            (((hou_g_cont θ i).comp (continuous_pi fun j => by fun_prop)).div
              ((hou_cont θ).comp (continuous_pi fun j => by fun_prop))
              fun q => (lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds _).1).ne')
        refine (integrable_const (M * (M / c))).mono' hcont.aestronglyMeasurable ?_
        filter_upwards with q
        rw [Real.norm_eq_abs, abs_mul, abs_div]
        have hb_f : c ≤ ouOp θ f (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j) :=
          (ouOp_bounds θ hf_cont hf_bounds _).1
        have hb_g : |ouOp θ (fun y => g y i) (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j)| ≤ M :=
          abs_le.mpr (ouOp_bounds θ (hg_cont i) (fun y => abs_le.mp (hg_bound y i)) _)
        rw [abs_of_pos (lt_of_lt_of_le hc hb_f)]
        exact mul_le_mul (hg_bound _ i) (div_le_div₀ hM hb_g hc hb_f) (div_nonneg (abs_nonneg _) (lt_of_lt_of_le hc hb_f).le) hM
      have hprod_eq := integral_prod
        (fun q : (Fin N → ℝ) × (Fin N → ℝ) =>
          g q.1 i * (ouOp θ (fun y => g y i) (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j) /
            ouOp θ f (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j))) hH_rot_int
      have hmap2 := integral_map hrot.measurable.aemeasurable (hrot.map_eq.symm ▸ hH_int.aestronglyMeasurable)
      rw [hrot.map_eq] at hmap2
      have hcongr2 : ∫ q, H (fun j => Real.cos (-θ) * q.1 j + Real.sin (-θ) * q.2 j,
          fun j => -Real.sin (-θ) * q.1 j + Real.cos (-θ) * q.2 j) ∂((stdGauss N).prod (stdGauss N)) =
          ∫ q, g q.1 i * (ouOp θ (fun y => g y i) (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j) /
            ouOp θ f (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j))
            ∂((stdGauss N).prod (stdGauss N)) := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        have h1 : (fun j => Real.cos θ * (Real.cos (-θ) * q.1 j + Real.sin (-θ) * q.2 j) +
            Real.sin θ * (-Real.sin (-θ) * q.1 j + Real.cos (-θ) * q.2 j)) = q.1 := by
          ext j; simp only [Real.cos_neg, Real.sin_neg]
          linear_combination q.1 j * Real.sin_sq_add_cos_sq θ
        have h3 : (fun j => Real.cos (-θ) * q.1 j + Real.sin (-θ) * q.2 j) =
            fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j := by
          ext j; simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
        dsimp only [H]
        rw [h1, h3]
      calc ∫ x, g x i * ∫ v, (ouOp θ (fun y => g y i) (fun j => Real.cos θ * x j - Real.sin θ * v j) /
              ouOp θ f (fun j => Real.cos θ * x j - Real.sin θ * v j)) ∂(stdGauss N) ∂(stdGauss N)
          = ∫ x, ∫ v, g x i * (ouOp θ (fun y => g y i) (fun j => Real.cos θ * x j - Real.sin θ * v j) /
              ouOp θ f (fun j => Real.cos θ * x j - Real.sin θ * v j)) ∂(stdGauss N) ∂(stdGauss N) := by
            simp_rw [integral_const_mul]
        _ = ∫ q, g q.1 i * (ouOp θ (fun y => g y i) (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j) /
              ouOp θ f (fun j => Real.cos θ * q.1 j - Real.sin θ * q.2 j)) ∂((stdGauss N).prod (stdGauss N)) :=
            hprod_eq.symm
        _ = ∫ q, H (fun j => Real.cos (-θ) * q.1 j + Real.sin (-θ) * q.2 j,
              fun j => -Real.sin (-θ) * q.1 j + Real.cos (-θ) * q.2 j) ∂((stdGauss N).prod (stdGauss N)) :=
            hcongr2.symm
        _ = ∫ p, H p ∂((stdGauss N).prod (stdGauss N)) := hmap2.symm
        _ = ∫ x, ∫ z, H (x, z) ∂(stdGauss N) ∂(stdGauss N) := integral_prod _ hH_int
        _ = ∫ x, ouOp θ (fun y => g y i) x ^ 2 / ouOp θ f x ∂(stdGauss N) := by
            congr 1; ext x
            simp only [H, integral_mul_const]
            change ouOp θ (fun y => g y i) x * (ouOp θ (fun y => g y i) x / ouOp θ f x) =
              ouOp θ (fun y => g y i) x ^ 2 / ouOp θ f x
            ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    congr 1
    have hq_int : ∀ i : Fin N,
        Integrable (fun x => ouOp θ (fun y => g y i) x ^ 2 / ouOp θ f x) (stdGauss N) := by
      intro i
      have hcont : Continuous (fun x => ouOp θ (fun y => g y i) x ^ 2 / ouOp θ f x) :=
        ((hou_g_cont θ i).pow 2).div (hou_cont θ)
          fun x => (lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds x).1).ne'
      refine (integrable_const (M ^ 2 / c)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards with x
      have hb_f : c ≤ ouOp θ f x := (ouOp_bounds θ hf_cont hf_bounds x).1
      have hb_g : |ouOp θ (fun y => g y i) x| ≤ M :=
        abs_le.mpr (ouOp_bounds θ (hg_cont i) (fun y => abs_le.mp (hg_bound y i)) x)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le hc hb_f).le)]
      have hsq : ouOp θ (fun y => g y i) x ^ 2 ≤ M ^ 2 := by
        nlinarith [sq_abs (ouOp θ (fun y => g y i) x), abs_nonneg (ouOp θ (fun y => g y i) x)]
      exact div_le_div₀ (sq_nonneg M) hsq hc hb_f
    rw [← integral_finsetSum _ fun i _ => hq_int i]
    congr 1; ext x; exact (Finset.sum_div _ _ _).symm
  -- Lower bound on `Φ'(θ)` via `sq_ouOp_le` and `integral_ouOp`!
  have hΦ_deriv_ge : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      -(Real.sin θ * Real.cos θ) * I ≤ deriv Φ θ := by
    intro θ hθ
    rw [(hΦ_deriv θ).deriv, hΦ_deriv_eq θ]
    have hsc_nn : 0 ≤ Real.sin θ * Real.cos θ :=
      mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    have hbound_int : ∫ x, (∑ i, ouOp θ (fun y => g y i) x ^ 2) / ouOp θ f x ∂(stdGauss N) ≤ I := by
      have hpt : ∀ x, (∑ i, ouOp θ (fun y => g y i) x ^ 2) / ouOp θ f x ≤
          ouOp θ (fun y => (∑ i, g y i ^ 2) / f y) x := by
        intro x
        have hQpos : 0 < ouOp θ f x := lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds x).1
        rw [div_le_iff₀ hQpos]
        have hsum_le : ∑ i : Fin N, ouOp θ (fun y => g y i) x ^ 2 ≤
            ∑ i : Fin N, ouOp θ f x * ouOp θ (fun y => g y i ^ 2 / f y) x :=
          Finset.sum_le_sum fun i _ =>
            sq_ouOp_le θ hc hf_cont hf_bounds (hg_cont i) (fun y => hg_bound y i) x
        refine hsum_le.trans_eq ?_
        rw [← Finset.mul_sum, mul_comm]
        congr 1
        have hterm_i : ∀ i : Fin N,
            Integrable (fun z : Fin N → ℝ => g (fun j => Real.cos θ * x j + Real.sin θ * z j) i ^ 2 /
              f (fun j => Real.cos θ * x j + Real.sin θ * z j)) (stdGauss N) := by
          intro i
          have hcont : Continuous (fun z : Fin N → ℝ => g (fun j => Real.cos θ * x j + Real.sin θ * z j) i ^ 2 /
              f (fun j => Real.cos θ * x j + Real.sin θ * z j)) :=
            (((hg_cont i).comp (continuous_pi fun j => by fun_prop)).pow 2).div
              (hf_cont.comp (continuous_pi fun j => by fun_prop))
              fun z => (lt_of_lt_of_le hc (hf_bounds _).1).ne'
          refine (integrable_const (M ^ 2 / c)).mono' hcont.aestronglyMeasurable ?_
          filter_upwards with z
          have hfz : c ≤ f (fun j => Real.cos θ * x j + Real.sin θ * z j) := (hf_bounds _).1
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le hc hfz).le)]
          have hsq : g (fun j => Real.cos θ * x j + Real.sin θ * z j) i ^ 2 ≤ M ^ 2 := by
            have := hg_bound (fun j => Real.cos θ * x j + Real.sin θ * z j) i
            nlinarith [sq_abs (g (fun j => Real.cos θ * x j + Real.sin θ * z j) i),
              abs_nonneg (g (fun j => Real.cos θ * x j + Real.sin θ * z j) i)]
          exact div_le_div₀ (sq_nonneg M) hsq hc hfz
        simp only [ouOp]
        rw [← integral_finsetSum _ fun i _ => hterm_i i]
        congr 1; ext z; exact (Finset.sum_div _ _ _).symm
      have h_rhs_cont : Continuous (fun y => (∑ i : Fin N, g y i ^ 2) / f y) :=
        (continuous_finsetSum _ fun i _ => (hg_cont i).pow 2).div hf_cont
          fun y => (lt_of_lt_of_le hc (hf_bounds y).1).ne'
      have h_rhs_bdd : ∃ B, ∀ y, |(∑ i : Fin N, g y i ^ 2) / f y| ≤ B := by
        refine ⟨(N : ℝ) * M ^ 2 / c, fun y => ?_⟩
        have hfy : c ≤ f y := (hf_bounds y).1
        rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (lt_of_lt_of_le hc hfy).le)]
        have hsum : ∑ i : Fin N, g y i ^ 2 ≤ (N : ℝ) * M ^ 2 := by
          calc ∑ i : Fin N, g y i ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
                Finset.sum_le_sum fun i _ => by
                  have := hg_bound y i
                  nlinarith [sq_abs (g y i), abs_nonneg (g y i)]
            _ = (N : ℝ) * M ^ 2 := by simp
        exact div_le_div₀ (by positivity) hsum hc hfy
      have hint_lhs : Integrable (fun x => (∑ i, ouOp θ (fun y => g y i) x ^ 2) / ouOp θ f x) (stdGauss N) := by
        have hcont : Continuous (fun x => (∑ i, ouOp θ (fun y => g y i) x ^ 2) / ouOp θ f x) :=
          (continuous_finsetSum _ fun i _ => (hou_g_cont θ i).pow 2).div (hou_cont θ)
            fun x => (lt_of_lt_of_le hc (ouOp_bounds θ hf_cont hf_bounds x).1).ne'
        refine (integrable_const ((N : ℝ) * M ^ 2 / c)).mono' hcont.aestronglyMeasurable ?_
        filter_upwards with x
        have hfx : c ≤ ouOp θ f x := (ouOp_bounds θ hf_cont hf_bounds x).1
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (lt_of_lt_of_le hc hfx).le)]
        have hsum : ∑ i : Fin N, ouOp θ (fun y => g y i) x ^ 2 ≤ (N : ℝ) * M ^ 2 := by
          calc ∑ i : Fin N, ouOp θ (fun y => g y i) x ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
                Finset.sum_le_sum fun i _ => by
                  have := abs_le.mpr (ouOp_bounds θ (hg_cont i) (fun y => abs_le.mp (hg_bound y i)) x)
                  nlinarith [sq_abs (ouOp θ (fun y => g y i) x), abs_nonneg (ouOp θ (fun y => g y i) x)]
            _ = (N : ℝ) * M ^ 2 := by simp
        exact div_le_div₀ (by positivity) hsum hc hfx
      have hint_rhs : Integrable (ouOp θ (fun y => (∑ i, g y i ^ 2) / f y)) (stdGauss N) := by
        obtain ⟨B, hB⟩ := h_rhs_bdd
        have hcont : Continuous (ouOp θ (fun y => (∑ i, g y i ^ 2) / f y)) := by
          refine continuous_of_dominated (bound := fun _ => max B 0) ?_ ?_ (integrable_const _) ?_
          · intro x; exact (h_rhs_cont.comp (continuous_pi fun j => by fun_prop)).aestronglyMeasurable
          · intro x; filter_upwards with z; rw [Real.norm_eq_abs]; exact (hB _).trans (le_max_left _ _)
          · filter_upwards with z; exact h_rhs_cont.comp (continuous_pi fun j => by fun_prop)
        refine (integrable_const (max B 0)).mono' hcont.aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs]
        have h1 := ouOp_bounds θ h_rhs_cont (fun y => abs_le.mp ((hB y).trans (le_max_left B 0))) x
        exact abs_le.mpr h1
      calc ∫ x, (∑ i, ouOp θ (fun y => g y i) x ^ 2) / ouOp θ f x ∂(stdGauss N)
          ≤ ∫ x, ouOp θ (fun y => (∑ i, g y i ^ 2) / f y) x ∂(stdGauss N) :=
            integral_mono hint_lhs hint_rhs hpt
        _ = I := integral_ouOp θ h_rhs_cont h_rhs_bdd
    nlinarith
  -- Monotonicity of `H(θ) = Φ(θ) - (1/2) * cos²θ * I` on `[0, π/2]`!
  let H : ℝ → ℝ := fun θ => Φ θ - (1 / 2) * Real.cos θ ^ 2 * I
  have hH_deriv : ∀ θ, HasDerivAt H (deriv Φ θ + Real.sin θ * Real.cos θ * I) θ := by
    intro θ
    have h1 : HasDerivAt Φ (deriv Φ θ) θ := (hΦ_deriv θ).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun φ => (1 / 2) * Real.cos φ ^ 2 * I) (-(Real.sin θ * Real.cos θ * I)) θ := by
      refine ((((Real.hasDerivAt_cos θ).pow 2).const_mul (1 / 2)).mul_const I).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hH_mono : MonotoneOn H (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun θ => (hH_deriv θ).continuousAt).continuousOn
    · exact fun θ _ => (hH_deriv θ).differentiableAt.differentiableWithinAt
    · intro θ hθ
      rw [(hH_deriv θ).deriv]
      have hge := hΦ_deriv_ge θ (interior_subset hθ)
      linarith
  have h0_le : H 0 ≤ H (Real.pi / 2) :=
    hH_mono (Set.left_mem_Icc.mpr (by positivity)) (Set.right_mem_Icc.mpr (by positivity)) (by positivity)
  have hΦ0 : Φ 0 = ∫ x, f x * Real.log (f x) ∂(stdGauss N) := by
    simp [Φ, ouOp_zero]
  have hΦpi : Φ (Real.pi / 2) = (∫ x, f x ∂(stdGauss N)) * Real.log (∫ x, f x ∂(stdGauss N)) := by
    simp [Φ, ouOp_pi_div_two, measureReal_def]
  simp only [H, hΦ0, hΦpi, Real.cos_zero, Real.cos_pi_div_two] at h0_le
  linarith

/-! ### Part 2: Herbst's Argument (Sub-Gaussian MGF Bound) -/

/-- **Herbst's Argument:** If `u` is bounded `C¹` with `∑ (∂_i u)^2 ≤ 1`, then
`E[exp(λ (u - E[u]))] ≤ exp(λ^2 / 2)` for all `λ > 0`. -/
theorem herbst_mgf_bound {N : ℕ} {u : (Fin N → ℝ) → ℝ} {g : (Fin N → ℝ) → Fin N → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hu_bdd : ∀ x, |u x| ≤ R)
    (hg_cont : ∀ i, Continuous (fun x => g x i))
    (hg_norm : ∀ x, ∑ i, g x i ^ 2 ≤ 1)
    (hu_fderiv : ∀ x, HasFDerivAt u (gradCLM (g x)) x)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, Real.exp (lam * (u x - ∫ y, u y ∂(stdGauss N))) ∂(stdGauss N) ≤
      Real.exp (lam ^ 2 / 2) := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_fderiv x).continuousAt
  set μu : ℝ := ∫ y, u y ∂(stdGauss N)
  let v : (Fin N → ℝ) → ℝ := fun x => u x - μu
  have hv_cont : Continuous v := hu_cont.sub continuous_const
  have hμu_bdd : |μu| ≤ R := by
    have hu_int : Integrable u (stdGauss N) :=
      (integrable_const R).mono' hu_cont.aestronglyMeasurable
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hu_bdd y)
    calc |μu| ≤ ∫ y, |u y| ∂(stdGauss N) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin N → ℝ, R ∂(stdGauss N) :=
          integral_mono hu_int.abs (integrable_const R) fun y => hu_bdd y
      _ = R := by simp [measureReal_def]
  have hv_bdd : ∀ x, |v x| ≤ 2 * R := by
    intro x
    calc |u x - μu| ≤ |u x| + |μu| := abs_sub _ _
      _ ≤ R + R := add_le_add (hu_bdd x) hμu_bdd
      _ = 2 * R := by ring
  have hv_mean : ∫ x, v x ∂(stdGauss N) = 0 := by
    have hu_int : Integrable u (stdGauss N) :=
      (integrable_const R).mono' hu_cont.aestronglyMeasurable
        (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hu_bdd y)
    simp only [v, integral_sub hu_int (integrable_const μu), integral_const, measureReal_def]
    simp [μu]
  let Z : ℝ → ℝ := fun t => ∫ x, Real.exp (t * v x) ∂(stdGauss N)
  have hZ_pos : ∀ t, 0 < Z t := by
    intro t
    have hlo : 0 < Real.exp (-(|t| * (2 * R))) := Real.exp_pos _
    have hint : Integrable (fun x => Real.exp (t * v x)) (stdGauss N) := by
      refine (integrable_const (Real.exp (|t| * (2 * R)))).mono'
        (Real.continuous_exp.comp (hv_cont.const_mul t)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have : t * v x ≤ |t * v x| := le_abs_self _
      rw [abs_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hv_bdd x) (abs_nonneg t))
    have hle : Real.exp (-(|t| * (2 * R))) ≤ Z t := by
      have h1 : Real.exp (-(|t| * (2 * R))) = ∫ _ : Fin N → ℝ, Real.exp (-(|t| * (2 * R))) ∂(stdGauss N) := by
        simp [measureReal_def]
      rw [h1]
      refine integral_mono (integrable_const _) hint fun x => Real.exp_le_exp.mpr ?_
      have := neg_abs_le (t * v x)
      rw [abs_mul] at this
      have : |t| * |v x| ≤ |t| * (2 * R) := mul_le_mul_of_nonneg_left (hv_bdd x) (abs_nonneg t)
      linarith
    exact lt_of_lt_of_le hlo hle
  have hZ0 : Z 0 = 1 := by simp [Z, measureReal_def]
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (∫ x, v x * Real.exp (t * v x) ∂(stdGauss N)) t := by
    intro t
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGauss N)
      (F := fun s x => Real.exp (s * v x))
      (F' := fun s x => v x * Real.exp (s * v x))
      (s := Metric.ball t 1) (x₀ := t) (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s => (Real.continuous_exp.comp (hv_cont.const_mul s)).aestronglyMeasurable)
      (by
        refine (integrable_const (Real.exp (|t| * (2 * R)))).mono'
          (Real.continuous_exp.comp (hv_cont.const_mul t)).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have := le_abs_self (t * v x); rw [abs_mul] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hv_bdd x) (abs_nonneg t)))
      ((hv_cont.mul (Real.continuous_exp.comp (hv_cont.const_mul t))).aestronglyMeasurable)
      (ae_of_all _ fun x s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hs_abs : |s| ≤ |t| + 1 := by
          have : |s - t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
          linarith [abs_sub_abs_le_abs_sub s t]
        have hexp : Real.exp (s * v x) ≤ Real.exp ((|t| + 1) * (2 * R)) := by
          apply Real.exp_le_exp.mpr
          have := le_abs_self (s * v x); rw [abs_mul] at this
          exact this.trans (mul_le_mul hs_abs (hv_bdd x) (abs_nonneg _) (by positivity))
        exact mul_le_mul (hv_bdd x) hexp (Real.exp_pos _).le (by linarith))
      (integrable_const ((2 * R) * Real.exp ((|t| + 1) * (2 * R))))
      (ae_of_all _ fun x s _ => by
        have h := ((hasDerivAt_id s).mul_const (v x)).exp
        refine h.congr_deriv ?_; simp only [id_eq]; ring)
    exact hres.2
  -- Apply `gaussian_log_sobolev` to `f_t(x) = exp(t * v x)` for any `t > 0`!
  have hLSI_t : ∀ t : ℝ, 0 < t →
      t * deriv Z t - Z t * Real.log (Z t) ≤ (1 / 2) * t ^ 2 * Z t := by
    intro t ht
    let f : (Fin N → ℝ) → ℝ := fun x => Real.exp (t * v x)
    let gf : (Fin N → ℝ) → Fin N → ℝ := fun x i => t * f x * g x i
    have hf_bounds : ∀ x, Real.exp (-(t * (2 * R))) ≤ f x ∧ f x ≤ Real.exp (t * (2 * R)) := by
      intro x
      have hx := abs_le.mp (hv_bdd x)
      constructor <;> apply Real.exp_le_exp.mpr <;> nlinarith
    have hgf_bound : ∀ x i, |gf x i| ≤ t * Real.exp (t * (2 * R)) := by
      intro x i
      have hgi : |g x i| ≤ 1 := by
        have hsq : g x i ^ 2 ≤ 1 :=
          (Finset.single_le_sum (fun j _ => sq_nonneg (g x j)) (Finset.mem_univ i)).trans (hg_norm x)
        nlinarith [sq_abs (g x i), abs_nonneg (g x i)]
      have hfx : 0 < f x := Real.exp_pos _
      calc |gf x i| = t * f x * |g x i| := by
              simp only [gf, abs_mul, abs_of_pos ht, abs_of_pos hfx]
        _ ≤ t * Real.exp (t * (2 * R)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hf_bounds x).2 ht.le) hgi (abs_nonneg _) (by positivity)
        _ = t * Real.exp (t * (2 * R)) := mul_one _
    have hf_fderiv : ∀ x, HasFDerivAt f (gradCLM (gf x)) x := by
      intro x
      have hv_fd : HasFDerivAt v (gradCLM (g x)) x := (hu_fderiv x).sub_const μu
      have htv : HasFDerivAt (fun y => t * v y) (t • gradCLM (g x)) x := hv_fd.const_mul t
      have hexp := htv.exp
      refine hexp.congr_fderiv ?_
      ext w
      simp only [gradCLM_apply, smul_apply, smul_eq_mul, Finset.mul_sum, gf, f]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hlsi := gaussian_log_sobolev (f := f) (g := gf)
      (c := Real.exp (-(t * (2 * R)))) (C := Real.exp (t * (2 * R)))
      (M := t * Real.exp (t * (2 * R)))
      (Real.exp_pos _) (by positivity) hf_bounds
      (fun i => ((Real.continuous_exp.comp (hv_cont.const_mul t)).const_mul t).mul (hg_cont i))
      hgf_bound hf_fderiv
    have hlhs : ∫ x, f x * Real.log (f x) ∂(stdGauss N) = t * deriv Z t := by
      rw [(hZ_deriv t).deriv, ← integral_const_mul]
      congr 1; ext x
      simp only [f, Real.log_exp]; ring
    have hrhs : ∫ x, (∑ i, gf x i ^ 2) / f x ∂(stdGauss N) ≤ t ^ 2 * Z t := by
      have hint_Z : Integrable (fun x => t ^ 2 * f x) (stdGauss N) := by
        refine (integrable_const (t ^ 2 * Real.exp (t * (2 * R)))).mono'
          ((Real.continuous_exp.comp (hv_cont.const_mul t)).const_mul (t ^ 2)).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (sq_pos_of_pos ht) (Real.exp_pos _))]
        exact mul_le_mul_of_nonneg_left (hf_bounds x).2 (sq_nonneg t)
      have hpt : ∀ x, (∑ i, gf x i ^ 2) / f x ≤ t ^ 2 * f x := by
        intro x
        have hfx_pos : 0 < f x := Real.exp_pos _
        have heq : (∑ i, gf x i ^ 2) / f x = t ^ 2 * f x * ∑ i, g x i ^ 2 := by
          have : ∑ i, gf x i ^ 2 = (t ^ 2 * f x ^ 2) * ∑ i, g x i ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [gf]; ring
          rw [this]; field_simp [hfx_pos.ne']
        rw [heq]
        have htf_nn : 0 ≤ t ^ 2 * f x := mul_nonneg (sq_nonneg t) hfx_pos.le
        nlinarith [hg_norm x]
      have hcont_l : Continuous (fun x => (∑ i, gf x i ^ 2) / f x) :=
        (continuous_finsetSum _ fun i _ =>
          (((Real.continuous_exp.comp (hv_cont.const_mul t)).const_mul t).mul (hg_cont i)).pow 2).div
          (Real.continuous_exp.comp (hv_cont.const_mul t)) fun x => (Real.exp_pos _).ne'
      have hint_l : Integrable (fun x => (∑ i, gf x i ^ 2) / f x) (stdGauss N) :=
        hint_Z.mono' hcont_l.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)]
          exact hpt x)
      calc ∫ x, (∑ i, gf x i ^ 2) / f x ∂(stdGauss N)
          ≤ ∫ x, t ^ 2 * f x ∂(stdGauss N) := integral_mono hint_l hint_Z hpt
        _ = t ^ 2 * Z t := integral_const_mul _ _
    rw [hlhs] at hlsi
    change t * deriv Z t - Z t * Real.log (Z t) ≤ (1 / 2) * ∫ x, (∑ i, gf x i ^ 2) / f x ∂(stdGauss N) at hlsi
    linarith
  -- Show `Ψ(t) = log(Z t) / t - t / 2` is antitone on `(0, ∞)` and tends to `0` as `t → 0⁺`!
  let Ψ : ℝ → ℝ := fun t => Real.log (Z t) / t - t / 2
  have hΨ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt Ψ ((t * deriv Z t - Z t * Real.log (Z t)) / (t ^ 2 * Z t) - 1 / 2) t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hZ_d : HasDerivAt Z (deriv Z t) t := (hZ_deriv t).differentiableAt.hasDerivAt
    have hlogZ : HasDerivAt (fun s => Real.log (Z s)) (deriv Z t / Z t) t :=
      hZ_d.log (hZ_pos t).ne'
    have hdiv := hlogZ.div (hasDerivAt_id t) ht_pos.ne'
    have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    refine (hdiv.sub hhalf).congr_deriv ?_
    simp only [id_eq]
    field_simp [ht_pos.ne', (hZ_pos t).ne']
  have hΨ_anti : AntitoneOn Ψ (Set.Ioi (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hΨ_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hΨ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_pos : 0 < t := interior_subset ht
      rw [(hΨ_deriv t ht_pos).deriv]
      have hlsi := hLSI_t t ht_pos
      have hden : 0 < t ^ 2 * Z t := mul_pos (sq_pos_of_pos ht_pos) (hZ_pos t)
      rw [sub_nonpos, div_le_iff₀ hden]
      linarith
  have hΨ_zero : Tendsto Ψ (𝓝[>] 0) (𝓝 0) := by
    have hZ0_deriv : HasDerivAt (fun t => Real.log (Z t)) 0 0 := by
      have h1 := (hZ_deriv 0).log (hZ_pos 0).ne'
      have hdz : (∫ x, v x * Real.exp (0 * v x) ∂(stdGauss N)) / Z 0 = 0 := by
        simp [hZ0, hv_mean]
      exact h1.congr_deriv hdz
    have hslope : Tendsto (fun t : ℝ => (Real.log (Z t) - Real.log (Z 0)) / (t - 0)) (𝓝[≠] 0) (𝓝 0) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hZ0_deriv
      refine h.congr fun t => ?_
      simp [slope_def_field]
    have hlim1 : Tendsto (fun t : ℝ => Real.log (Z t) / t) (𝓝[>] 0) (𝓝 0) := by
      refine (hslope.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)).congr fun t => ?_
      simp [hZ0]
    have hlim2 : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝 (0 / 2)) :=
      ((continuous_id.div_const 2).continuousWithinAt).tendsto
    simpa [Ψ] using hlim1.sub hlim2
  have hΨ_le : Ψ lam ≤ 0 := by
    refine ge_of_tendsto hΨ_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hlam] with ε hε
    exact hΨ_anti hε.1 hlam hε.2.le
  have hlog_le : Real.log (Z lam) ≤ lam ^ 2 / 2 := by
    simp only [Ψ] at hΨ_le
    have : Real.log (Z lam) / lam ≤ lam / 2 := by linarith
    have hmul := (div_le_iff₀ hlam).mp this
    linarith
  calc Z lam = Real.exp (Real.log (Z lam)) := (Real.exp_log (hZ_pos lam)).symm
    _ ≤ Real.exp (lam ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le

/-! ### Part 3: Gaussian Mollification & Lipschitz Concentration Theorem -/

/-- Express a product of 1D nondegenerate Gaussian measures as a Lebesgue integral against the
product of `gaussianPDFReal`. -/
lemma integral_pi_gaussianReal_eq_volume {N : ℕ} (μ : Fin N → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {h : (Fin N → ℝ) → ℝ} (hh_cont : Continuous h) (hh_bdd : ∃ R, ∀ x, |h x| ≤ R) :
    ∫ z, h z ∂(Measure.pi fun i : Fin N => gaussianReal (μ i) v) =
      ∫ z : Fin N → ℝ, (∏ i : Fin N, gaussianPDFReal (μ i) v (z i)) * h z := by
  induction N with
  | zero =>
    have huniq : h = fun _ => h Fin.elim0 := funext fun x => congr_arg h (funext fun i => i.elim0)
    rw [huniq]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      simp
    simp [measureReal_def, hvol]
  | succ M ih =>
    obtain ⟨R, hR⟩ := hh_bdd
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) 0).symm
    have hmp_g : MeasurePreserving e
        ((gaussianReal (μ 0) v).prod (Measure.pi fun k : Fin M => gaussianReal (μ k.succ) v))
        (Measure.pi fun i : Fin (M + 1) => gaussianReal (μ i) v) :=
      (measurePreserving_piFinSuccAbove (fun i : Fin (M + 1) => gaussianReal (μ i) v) 0).symm
    have hmp_v : MeasurePreserving e
        ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ))) (volume : Measure (Fin (M + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) 0).symm
    have he_cont : Continuous e := by
      refine continuous_pi fun j => Fin.succAboveCases (0 : Fin (M + 1)) ?_ ?_ j
      · simpa [e] using continuous_fst
      · intro k
        have hcomp : (fun p : ℝ × (Fin M → ℝ) => e p (Fin.succAbove 0 k)) =
            (fun y : Fin M → ℝ => y k) ∘ Prod.snd := by ext p; simp [e]
        rw [hcomp]
        exact (continuous_apply k).comp continuous_snd
    rw [← hmp_g.integral_comp' (g := h),
        ← hmp_v.integral_comp' (g := fun z => (∏ i, gaussianPDFReal (μ i) v (z i)) * h z)]
    have hg_int : Integrable (fun p => h (e p))
        ((gaussianReal (μ 0) v).prod (Measure.pi fun k : Fin M => gaussianReal (μ k.succ) v)) := by
      refine (integrable_const R).mono' (hh_cont.comp he_cont).aestronglyMeasurable ?_
      filter_upwards with p; rw [Real.norm_eq_abs]; exact hR _
    have hprod_int_vol : Integrable (fun z : Fin (M + 1) → ℝ =>
        (∏ i, gaussianPDFReal (μ i) v (z i)) * h z) volume := by
      have hpdf : Integrable (fun z : Fin (M + 1) → ℝ => ∏ i, gaussianPDFReal (μ i) v (z i)) volume :=
        Integrable.fin_nat_prod (μ := fun _ => volume) fun i => integrable_gaussianPDFReal (μ i) v
      refine (hpdf.const_mul R).mono' ?_ ?_
      · exact ((continuous_finsetProd _ fun i _ =>
          (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal (μ i) v)).comp (continuous_apply i)).mul
          hh_cont).aestronglyMeasurable
      · filter_upwards with z
        have hpn : 0 ≤ ∏ i : Fin (M + 1), gaussianPDFReal (μ i) v (z i) :=
          Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg (μ i) v (z i)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpn]
        have := mul_le_mul_of_nonneg_left (hR z) hpn
        linarith
    have hv_int : Integrable (fun p => (∏ i, gaussianPDFReal (μ i) v (e p i)) * h (e p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ))) :=
      (hmp_v.integrable_comp_emb e.measurableEmbedding).mpr hprod_int_vol
    rw [integral_prod _ hg_int, integral_prod _ hv_int]
    rw [integral_gaussianReal_eq_integral_smul hv]
    congr 1; ext t
    simp only [smul_eq_mul]
    have hslice : ∫ y : Fin M → ℝ, h (e (t, y)) ∂(Measure.pi fun k : Fin M => gaussianReal (μ k.succ) v) =
        ∫ y : Fin M → ℝ, (∏ k : Fin M, gaussianPDFReal (μ k.succ) v (y k)) * h (e (t, y)) :=
      ih (fun k => μ k.succ) (hh_cont.comp (he_cont.comp (continuous_const.prodMk continuous_id))) ⟨R, fun y => hR _⟩
    rw [hslice, ← integral_const_mul]
    congr 1; ext y
    have hprod_split : ∏ i : Fin (M + 1), gaussianPDFReal (μ i) v (e (t, y) i) =
        gaussianPDFReal (μ 0) v t * ∏ k : Fin M, gaussianPDFReal (μ k.succ) v (y k) := by
      rw [Fin.prod_univ_succ]
      rfl
    rw [hprod_split]; ring

/-- Pushforward of `stdGauss N` by `z ↦ x + ε • z` is `Measure.pi (fun i => gaussianReal (x i) ε²)`. -/
lemma stdGauss_map_shift_scale {N : ℕ} (x : Fin N → ℝ) (ε : ℝ) :
    (stdGauss N).map (fun z : Fin N → ℝ => fun i => x i + ε * z i) =
      Measure.pi (fun i : Fin N => gaussianReal (x i) ⟨ε ^ 2, sq_nonneg ε⟩) := by
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  have h1d : ∀ i : Fin N,
      MeasurePreserving (fun t : ℝ => x i + ε * t) (gaussianReal 0 1)
        (gaussianReal (x i) v) := by
    intro i
    refine ⟨by fun_prop, ?_⟩
    have hcomp : (fun t : ℝ => x i + ε * t) = (fun s : ℝ => x i + s) ∘ (fun t : ℝ => ε * t) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · exact mul_one _
  have : ∀ i : Fin N, IsProbabilityMeasure (gaussianReal (x i) v) :=
    fun i => instIsProbabilityMeasureGaussianReal (x i) v
  have hmp : MeasurePreserving (fun z : Fin N → ℝ => fun i => x i + ε * z i)
      (stdGauss N) (Measure.pi fun i : Fin N => gaussianReal (x i) v) :=
    measurePreserving_pi (fun _ => gaussianReal 0 1)
      (fun i => gaussianReal (x i) v) h1d
  exact hmp.map_eq

/-- Coordinatewise affine change of variables `y i = x i + ε * z i` under `stdGauss N`. -/
lemma integral_stdGauss_shift_scale {N : ℕ} (x : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε)
    {h : (Fin N → ℝ) → ℝ} (hh_cont : Continuous h) (hh_bdd : ∃ R, ∀ y, |h y| ≤ R) :
    ∫ z : Fin N → ℝ, h (fun i => x i + ε * z i) ∂(stdGauss N) =
      ∫ y : Fin N → ℝ, (∏ i : Fin N, gaussianPDFReal (x i) ⟨ε ^ 2, sq_nonneg ε⟩ (y i)) * h y := by
  have hv : (⟨ε ^ 2, sq_nonneg ε⟩ : ℝ≥0) ≠ 0 := by
    intro h0; have : ε ^ 2 = 0 := congr_arg NNReal.toReal h0; nlinarith
  have hf_meas : Measurable (fun z : Fin N → ℝ => fun i => x i + ε * z i) :=
    (continuous_pi fun i => by fun_prop).measurable
  have hmap := integral_map (μ := stdGauss N) (φ := fun z : Fin N → ℝ => fun i => x i + ε * z i)
    hf_meas.aemeasurable hh_cont.aestronglyMeasurable
  rw [stdGauss_map_shift_scale x ε] at hmap
  rw [← hmap]
  exact integral_pi_gaussianReal_eq_volume x hv hh_cont hh_bdd

/-- Clamp a real number to `[-R, R]`. -/
def clamp (R : ℝ) (t : ℝ) : ℝ := max (-R) (min R t)

lemma continuous_clamp (R : ℝ) : Continuous (clamp R) := by
  unfold clamp; fun_prop

lemma abs_clamp_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clamp R t| ≤ R := by
  unfold clamp
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma abs_clamp_sub_le (R a b : ℝ) : |clamp R a - clamp R b| ≤ |a - b| := by
  unfold clamp
  have h1 : |min R a - min R b| ≤ |a - b| := by
    rcases le_total R a with hRa | haR <;> rcases le_total R b with hRb | hbR
    · simp [min_eq_left hRa, min_eq_left hRb, abs_nonneg]
    · simp only [min_eq_left hRa, min_eq_right hbR]
      rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    · simp only [min_eq_right haR, min_eq_left hRb]
      rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    · simp [min_eq_right haR, min_eq_right hbR]
  have h2 : |max (-R) (min R a) - max (-R) (min R b)| ≤ |min R a - min R b| := by
    rcases le_total (-R) (min R a) with ha | ha <;> rcases le_total (-R) (min R b) with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · simp only [max_eq_right ha, max_eq_left hb]
      rw [abs_le]; constructor <;> linarith [le_abs_self (min R a - min R b), neg_abs_le (min R a - min R b)]
    · simp only [max_eq_left ha, max_eq_right hb]
      rw [abs_le]; constructor <;> linarith [le_abs_self (min R a - min R b), neg_abs_le (min R a - min R b)]
    · simp [max_eq_left ha, max_eq_left hb, abs_nonneg]
  exact h2.trans h1

/-- Gaussian mollification of a clamped function:
`mollify R ε u x = E_z[clamp R (u (x + ε z))]`. -/
noncomputable def mollify {N : ℕ} (R ε : ℝ) (u : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∫ z, clamp R (u (fun i => x i + ε * z i)) ∂(stdGauss N)

/-- `mollify R ε u` is smooth (`HasFDerivAt`) with continuous gradient `g` satisfying `∑ g_i^2 ≤ 1`
when `u` is `1`-Lipschitz. -/
lemma mollify_smooth_lip {N : ℕ} {u : (Fin N → ℝ) → ℝ} {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε)
    (hu_lip : ∀ x y, |u x - u y| ≤ norm₂ (x - y)) :
    (∀ x, |mollify R ε u x| ≤ R) ∧
    (∃ g : (Fin N → ℝ) → Fin N → ℝ,
      (∀ i, Continuous (fun x => g x i)) ∧
      (∀ x, ∑ i, g x i ^ 2 ≤ 1) ∧
      (∀ x, HasFDerivAt (mollify R ε u) (gradCLM (g x)) x)) := by
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro δ hδ
    by_cases hN : N = 0
    · refine ⟨1, one_pos, fun y _ => ?_⟩
      have hxy : y = x := funext fun i => (hN ▸ i).elim0
      subst hxy; simpa using hδ
    · refine ⟨δ / Real.sqrt N, div_pos hδ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))),
        fun y hy => ?_⟩
      rw [Real.dist_eq]
      have hnorm : norm₂ (y - x) ≤ Real.sqrt N * dist y x := by
        have hsq : ∑ i : Fin N, (y i - x i) ^ 2 ≤ (N : ℝ) * dist y x ^ 2 := by
          calc ∑ i : Fin N, (y i - x i) ^ 2
              ≤ ∑ _i : Fin N, dist y x ^ 2 := Finset.sum_le_sum fun i _ => by
                have hci : |y i - x i| ≤ dist y x := by
                  simpa [Real.dist_eq] using dist_le_pi_dist y x i
                nlinarith [sq_abs (y i - x i), abs_nonneg (y i - x i), dist_nonneg (x := y) (y := x)]
            _ = (N : ℝ) * dist y x ^ 2 := by simp
        refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
        rw [norm₂_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact hsq
      have hlt : Real.sqrt N * dist y x < δ := by
        have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
        rwa [mul_comm, ← lt_div_iff₀ hsn]
      exact (hu_lip y x).trans_lt (hnorm.trans_lt hlt)
  let h : (Fin N → ℝ) → ℝ := fun y => clamp R (u y)
  have hh_cont : Continuous h := (continuous_clamp R).comp hu_cont
  have hh_bdd : ∀ y, |h y| ≤ R := fun y => abs_clamp_le hR (u y)
  have hm_bdd : ∀ x, |mollify R ε u x| ≤ R := by
    intro x
    have hint_x : Integrable (fun z : Fin N → ℝ => h (fun i => x i + ε * z i)) (stdGauss N) :=
      (integrable_const R).mono'
        (hh_cont.comp (continuous_pi fun i => by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hh_bdd _)
    calc |mollify R ε u x|
        ≤ ∫ z, |h (fun i => x i + ε * z i)| ∂(stdGauss N) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin N → ℝ, R ∂(stdGauss N) :=
          integral_mono hint_x.abs (integrable_const R) fun z => hh_bdd _
      _ = R := by simp [measureReal_def]
  have hm_lip : ∀ x y, |mollify R ε u x - mollify R ε u y| ≤ norm₂ (x - y) := by
    intro x y
    have hint : ∀ w : Fin N → ℝ, Integrable (fun z : Fin N → ℝ => h (fun i => w i + ε * z i)) (stdGauss N) :=
      fun w => (integrable_const R).mono'
        (hh_cont.comp (continuous_pi fun i => by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hh_bdd _)
    simp only [mollify]
    rw [← integral_sub (hint x) (hint y)]
    calc |∫ z, (h (fun i => x i + ε * z i) - h (fun i => y i + ε * z i)) ∂(stdGauss N)|
        ≤ ∫ z, |h (fun i => x i + ε * z i) - h (fun i => y i + ε * z i)| ∂(stdGauss N) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin N → ℝ, norm₂ (x - y) ∂(stdGauss N) := by
          refine integral_mono ((hint x).sub (hint y)).abs (integrable_const _) fun z => ?_
          have h1 := abs_clamp_sub_le R (u (fun i => x i + ε * z i)) (u (fun i => y i + ε * z i))
          have h2 := hu_lip (fun i => x i + ε * z i) (fun i => y i + ε * z i)
          have hdiff : (fun i => x i + ε * z i) - (fun i => y i + ε * z i) = x - y := by
            ext i; simp [Pi.sub_apply]
          rw [hdiff] at h2
          exact h1.trans h2
      _ = norm₂ (x - y) := by simp [measureReal_def]
  -- Define candidate gradient `g x i = ε⁻¹ * ∫ z, z i * h (x + ε z) dγ(z)`
  let g : (Fin N → ℝ) → Fin N → ℝ := fun x i =>
    ε⁻¹ * ∫ z, z i * h (fun j => x j + ε * z j) ∂(stdGauss N)
  have hg_cont : ∀ i, Continuous (fun x => g x i) := by
    intro i
    refine continuous_const.mul ?_
    refine continuous_of_dominated (bound := fun z => R * |z i|) ?_ ?_
      ((integrable_coord_stdGauss i).norm.const_mul R) ?_
    · intro x
      exact ((continuous_apply i).mul (hh_cont.comp (continuous_pi fun j => by fun_prop))).aestronglyMeasurable
    · intro x
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, mul_comm R]
      exact mul_le_mul_of_nonneg_left (hh_bdd _) (abs_nonneg _)
    · filter_upwards with z
      exact continuous_const.mul (hh_cont.comp (continuous_pi fun j => by fun_prop))
  -- Prove `HasFDerivAt (mollify R ε u) (gradCLM (g x₀)) x₀` via Lebesgue kernel differentiation!
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  have hv_ne : v ≠ 0 := by
    intro h0; have : ε ^ 2 = 0 := congr_arg NNReal.toReal h0; nlinarith
  let K : (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun x y => ∏ i : Fin N, gaussianPDFReal (x i) v (y i)
  have hK_eq : ∀ x y, K x y = (√(2 * Real.pi * ε ^ 2))⁻¹ ^ N *
      Real.exp (-(∑ i : Fin N, (y i - x i) ^ 2) / (2 * ε ^ 2)) := by
    intro x y
    have hpdf : ∀ i : Fin N, gaussianPDFReal (x i) v (y i) =
        (√(2 * Real.pi * ε ^ 2))⁻¹ * Real.exp (-(y i - x i) ^ 2 / (2 * ε ^ 2)) := by
      intro i
      rw [gaussianPDFReal_def]
      rfl
    simp_rw [K, hpdf]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
  have hK_fderiv : ∀ (x y : Fin N → ℝ),
      HasFDerivAt (fun w => K w y * h y)
        (gradCLM (fun i => ((y i - x i) / ε ^ 2) * (K x y * h y))) x := by
    intro x y
    have hsq_fd : ∀ i : Fin N,
        HasFDerivAt (fun w : Fin N → ℝ => (y i - w i) ^ 2)
          ((-2 * (y i - x i)) • ContinuousLinearMap.proj (R := ℝ) i) x := by
      intro i
      have hproj : HasFDerivAt (fun w : Fin N → ℝ => w i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt
      have hsub : HasFDerivAt (fun w : Fin N → ℝ => y i - w i)
          (-ContinuousLinearMap.proj (R := ℝ) i) x :=
        (hasFDerivAt_const (y i) x).sub hproj |>.congr_fderiv (by simp)
      have hpow := hsub.pow 2
      refine hpow.congr_fderiv ?_
      ext w; simp
    have hsum_fd : HasFDerivAt (fun w : Fin N → ℝ => ∑ i : Fin N, (y i - w i) ^ 2)
        (∑ i : Fin N, (-2 * (y i - x i)) • ContinuousLinearMap.proj (R := ℝ) i) x :=
      HasFDerivAt.fun_sum fun i _ => hsq_fd i
    have hexp_arg : HasFDerivAt (fun w : Fin N → ℝ => -(∑ i : Fin N, (y i - w i) ^ 2) / (2 * ε ^ 2))
        (gradCLM (fun i => (y i - x i) / ε ^ 2)) x := by
      have h1 : HasFDerivAt (fun w : Fin N → ℝ => (2 * ε ^ 2)⁻¹ * -(∑ i : Fin N, (y i - w i) ^ 2))
          ((2 * ε ^ 2)⁻¹ • -(∑ i : Fin N, (-2 * (y i - x i)) • ContinuousLinearMap.proj (R := ℝ) i)) x :=
        (hsum_fd.neg).const_mul ((2 * ε ^ 2)⁻¹)
      have heq_f : (fun w : Fin N → ℝ => (2 * ε ^ 2)⁻¹ * -(∑ i : Fin N, (y i - w i) ^ 2)) =
          fun w => -(∑ i : Fin N, (y i - w i) ^ 2) / (2 * ε ^ 2) := by ext w; ring
      rw [heq_f] at h1
      refine h1.congr_fderiv ?_
      ext w
      simp only [gradCLM_apply, neg_apply, smul_apply, smul_eq_mul,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply]
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hε.ne']
    have hK_fd : HasFDerivAt (fun w => K w y)
        (K x y • gradCLM (fun i => (y i - x i) / ε ^ 2)) x := by
      have h1 := (hexp_arg.exp).const_mul ((√(2 * Real.pi * ε ^ 2))⁻¹ ^ N)
      have heq_fn : (fun w => K w y) = fun w => (√(2 * Real.pi * ε ^ 2))⁻¹ ^ N *
          Real.exp (-(∑ i : Fin N, (y i - w i) ^ 2) / (2 * ε ^ 2)) := funext fun w => hK_eq w y
      rw [heq_fn]
      refine h1.congr_fderiv ?_
      ext w
      rw [hK_eq x y]
      simp only [smul_apply, smul_eq_mul]
      ring
    have hmul := hK_fd.mul_const (h y)
    refine hmul.congr_fderiv ?_
    ext w
    simp only [gradCLM_apply, smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hm_fderiv : ∀ x₀ : Fin N → ℝ, HasFDerivAt (mollify R ε u) (gradCLM (g x₀)) x₀ := by
    intro x₀
    have hm_eq : mollify R ε u = fun x => ∫ y : Fin N → ℝ, K x y * h y := by
      ext x
      simpa [mollify, K, h, v] using integral_stdGauss_shift_scale x hε hh_cont ⟨R, hh_bdd⟩
    rw [hm_eq]
    -- Domination on `Metric.ball x₀ 1` by a finite sum of integrable 1D Gaussian products!
    let c0 : ℝ := (√(2 * Real.pi * ε ^ 2))⁻¹ ^ N * Real.exp ((N : ℝ) / (2 * ε ^ 2))
    let q : Fin N → ℝ → ℝ := fun i t => Real.exp (-(t - x₀ i) ^ 2 / (4 * ε ^ 2))
    have hq_int : ∀ i, Integrable (q i) volume := by
      intro i
      have h1 : Integrable (fun s : ℝ => Real.exp (-(1 / (4 * ε ^ 2)) * s ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      have h2 := h1.comp_sub_right (x₀ i)
      refine h2.congr (ae_of_all _ fun t => ?_)
      simp only [q]; congr 1; ring
    have hq_abs_int : ∀ i, Integrable (fun t : ℝ => (|t - x₀ i| + 1) * q i t) volume := by
      intro i
      -- `(|s| + 1) * exp(-s^2 / (4 ε^2)) ≤ (4 ε^2 + 1) * exp(-s^2 / (8 ε^2))`!
      have h1 : Integrable (fun s : ℝ => (4 * ε ^ 2 + 1) * Real.exp (-(1 / (8 * ε ^ 2)) * s ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul _
      have h2 := h1.comp_sub_right (x₀ i)
      refine h2.mono' (by unfold q; fun_prop) (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
      change (|t - x₀ i| + 1) * Real.exp (-(t - x₀ i) ^ 2 / (4 * ε ^ 2)) ≤
        (4 * ε ^ 2 + 1) * Real.exp (-(1 / (8 * ε ^ 2)) * (t - x₀ i) ^ 2)
      set s : ℝ := t - x₀ i
      have hsplit_e : Real.exp (-s ^ 2 / (4 * ε ^ 2)) =
          Real.exp (-s ^ 2 / (8 * ε ^ 2)) * Real.exp (-s ^ 2 / (8 * ε ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hdom_s : (|s| + 1) * Real.exp (-s ^ 2 / (8 * ε ^ 2)) ≤ 4 * ε ^ 2 + 1 := by
        have he1 : 1 + s ^ 2 / (8 * ε ^ 2) ≤ Real.exp (s ^ 2 / (8 * ε ^ 2)) :=
          by linarith [Real.add_one_le_exp (s ^ 2 / (8 * ε ^ 2))]
        have hpos_e : 0 < Real.exp (s ^ 2 / (8 * ε ^ 2)) := Real.exp_pos _
        have he2 : Real.exp (-s ^ 2 / (8 * ε ^ 2)) = (Real.exp (s ^ 2 / (8 * ε ^ 2)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [he2, ← div_eq_mul_inv, div_le_iff₀ hpos_e]
        have hlin : |s| + 1 ≤ (4 * ε ^ 2 + 1) * (1 + s ^ 2 / (8 * ε ^ 2)) := by
          have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
          have hpos8 : 0 < 8 * ε ^ 2 := by positivity
          have h8 : 8 * ε ^ 2 * |s| ≤ s ^ 2 + 16 * ε ^ 4 := by
            nlinarith [sq_nonneg (|s| - 4 * ε ^ 2), hsq]
          have hdiv : |s| ≤ (s ^ 2 + 16 * ε ^ 4) / (8 * ε ^ 2) := (le_div_iff₀ hpos8).mpr (by linarith)
          have hrew : (s ^ 2 + 16 * ε ^ 4) / (8 * ε ^ 2) = 2 * ε ^ 2 + s ^ 2 / (8 * ε ^ 2) := by
            field_simp [hε.ne']; ring
          have hnn : 0 ≤ s ^ 2 / (8 * ε ^ 2) := by positivity
          nlinarith [sq_nonneg ε]
        exact hlin.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
      rw [hsplit_e, ← mul_assoc]
      have harg : -(1 / (8 * ε ^ 2)) * s ^ 2 = -s ^ 2 / (8 * ε ^ 2) := by ring
      rw [harg]
      exact mul_le_mul_of_nonneg_right hdom_s (Real.exp_pos _).le
    let bound : (Fin N → ℝ) → ℝ := fun y =>
      (c0 * R / ε ^ 2) * ∑ i : Fin N,
        ((|y i - x₀ i| + 1) * q i (y i) * ∏ j ∈ Finset.univ.erase i, q j (y j))
    have hbound_int : Integrable bound volume := by
      refine (integrable_finsetSum _ fun i _ => ?_).const_mul _
      have hprod_eq : (fun y : Fin N → ℝ =>
          (|y i - x₀ i| + 1) * q i (y i) * ∏ j ∈ Finset.univ.erase i, q j (y j)) =
          fun y => ∏ j : Fin N, (if j = i then (|y j - x₀ j| + 1) * q j (y j) else q j (y j)) := by
        ext y
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hprod_eq]
      change Integrable (fun y : Fin N → ℝ =>
          ∏ j : Fin N, (fun (j : Fin N) (t : ℝ) =>
            if j = i then (|t - x₀ j| + 1) * q j t else q j t) j (y j))
        (Measure.pi fun _ : Fin N => volume)
      refine Integrable.fin_nat_prod (μ := fun _ => volume)
        (f := fun (j : Fin N) (t : ℝ) => if j = i then (|t - x₀ j| + 1) * q j t else q j t) fun j => ?_
      by_cases hji : j = i
      · subst hji; simpa using hq_abs_int j
      · simpa [hji] using hq_int j
    have hgrad_norm : ∀ (v : Fin N → ℝ), ‖gradCLM v‖ ≤ ∑ i : Fin N, |v i| := by
      intro v
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun w => ?_
      rw [gradCLM_apply, Real.norm_eq_abs]
      calc |∑ i, v i * w i| ≤ ∑ i, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |v i| * |w i| := by simp_rw [abs_mul]
        _ ≤ ∑ i, |v i| * ‖w‖ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i) (abs_nonneg _)
        _ = (∑ i, |v i|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => K x y * h y)
      (F' := fun x y => gradCLM (fun i => ((y i - x i) / ε ^ 2) * (K x y * h y)))
      (s := Metric.ball x₀ 1) (x₀ := x₀) (Metric.ball_mem_nhds x₀ one_pos)
      (Eventually.of_forall fun x =>
        ((continuous_finsetProd _ fun i _ =>
          (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal (x i) v)).comp (continuous_apply i)).mul
          hh_cont).aestronglyMeasurable)
      (by
        have hpdf : Integrable (fun y : Fin N → ℝ => K x₀ y) volume := by
          change Integrable (fun y : Fin N → ℝ => ∏ i : Fin N, gaussianPDFReal (x₀ i) v (y i))
            (Measure.pi fun _ : Fin N => volume)
          exact Integrable.fin_nat_prod (μ := fun _ => volume) fun i => integrable_gaussianPDFReal (x₀ i) v
        refine (hpdf.const_mul R).mono' ?_ ?_
        · exact ((continuous_finsetProd _ fun i _ =>
            (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal (x₀ i) v)).comp (continuous_apply i)).mul
            hh_cont).aestronglyMeasurable
        · filter_upwards with y
          have hKnn : 0 ≤ K x₀ y := Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg (x₀ i) v (y i)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKnn]
          have := mul_le_mul_of_nonneg_left (hh_bdd y) hKnn
          linarith)
      (by
        have hcont : Continuous (fun y : Fin N → ℝ =>
            gradCLM (fun i => ((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y))) := by
          unfold gradCLM
          refine continuous_finsetSum _ fun i _ => ?_
          have hcoef : Continuous (fun y : Fin N → ℝ => ((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y)) :=
            (((continuous_apply i).sub continuous_const).div_const _).mul
              (((continuous_finsetProd _ fun j _ =>
                (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal (x₀ j) v)).comp (continuous_apply j)).mul
                hh_cont))
          exact hcoef.smul continuous_const
        exact hcont.aestronglyMeasurable)
      (ae_of_all _ fun y x hx => by
        have hdist : ∀ j, |x j - x₀ j| ≤ 1 := by
          intro j
          have hd : |x j - x₀ j| ≤ dist x x₀ := by simpa [Real.dist_eq] using dist_le_pi_dist x x₀ j
          exact hd.trans (Metric.mem_ball.mp hx).le
        have hK_le : K x y ≤ c0 * ∏ j : Fin N, q j (y j) := by
          rw [hK_eq x y]
          have hsum_ineq : -(∑ j : Fin N, (y j - x j) ^ 2) / (2 * ε ^ 2) ≤
              (N : ℝ) / (2 * ε ^ 2) + ∑ j : Fin N, -(y j - x₀ j) ^ 2 / (4 * ε ^ 2) := by
            have hpt : ∀ j : Fin N, (y j - x₀ j) ^ 2 / 2 - 1 ≤ (y j - x j) ^ 2 := by
              intro j
              have hj := hdist j
              have hsq1 : (x j - x₀ j) ^ 2 ≤ 1 := by nlinarith [sq_abs (x j - x₀ j), abs_nonneg (x j - x₀ j)]
              nlinarith [sq_nonneg ((y j - x₀ j) - 2 * (x j - x₀ j))]
            have hsum_p := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsum_p
            have hpos2 : 0 < 2 * ε ^ 2 := by positivity
            have hrew : (N : ℝ) / (2 * ε ^ 2) + ∑ j : Fin N, -(y j - x₀ j) ^ 2 / (4 * ε ^ 2) =
                ((N : ℝ) - (∑ j : Fin N, (y j - x₀ j) ^ 2) / 2) / (2 * ε ^ 2) := by
              rw [← Finset.sum_div, Finset.sum_neg_distrib]
              field_simp [hε.ne']; ring
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith) hpos2.le
          have hexp_le := Real.exp_le_exp.mpr hsum_ineq
          rw [Real.exp_add, Real.exp_sum] at hexp_le
          dsimp only [c0, q]
          rw [mul_assoc ((√(2 * Real.pi * ε ^ 2))⁻¹ ^ N)]
          exact mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) N)
        have hK_nn : 0 ≤ K x y := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
        refine (hgrad_norm _).trans ?_
        calc ∑ i : Fin N, |((y i - x i) / ε ^ 2) * (K x y * h y)|
            ≤ ∑ i : Fin N, ((|y i - x₀ i| + 1) / ε ^ 2) * ((c0 * ∏ j : Fin N, q j (y j)) * R) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hε), abs_mul, abs_of_nonneg hK_nn]
              have hyx : |y i - x i| ≤ |y i - x₀ i| + 1 := by
                have : y i - x i = (y i - x₀ i) - (x i - x₀ i) := by ring
                rw [this]
                linarith [abs_sub (y i - x₀ i) (x i - x₀ i), hdist i]
              exact mul_le_mul (div_le_div_of_nonneg_right hyx (sq_nonneg ε))
                (mul_le_mul hK_le (hh_bdd y) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
          _ = bound y := by
              dsimp only [bound]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (y j)) (Finset.mem_univ i)]
              ring)
      hbound_int
      (ae_of_all _ fun y x _ => hK_fderiv x y)
    -- Identify `∫ y, gradCLM (...) = gradCLM (g x₀)`!
    have hint_clm : ∀ i : Fin N,
        Integrable (fun y : Fin N → ℝ => ((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y)) volume := by
      intro i
      have hcont : Continuous (fun y : Fin N → ℝ => ((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y)) :=
        (((continuous_apply i).sub continuous_const).div_const _).mul
          (((continuous_finsetProd _ fun j _ =>
            (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal (x₀ j) v)).comp (continuous_apply j)).mul
            hh_cont))
      refine hbound_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have hK_le : K x₀ y ≤ c0 * ∏ j : Fin N, q j (y j) := by
        rw [hK_eq x₀ y]
        have hsum_ineq : -(∑ j : Fin N, (y j - x₀ j) ^ 2) / (2 * ε ^ 2) ≤
            (N : ℝ) / (2 * ε ^ 2) + ∑ j : Fin N, -(y j - x₀ j) ^ 2 / (4 * ε ^ 2) := by
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
          have hnn : 0 ≤ ∑ j : Fin N, (y j - x₀ j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hpos4 : 0 < 4 * ε ^ 2 := by positivity
          have hpos2 : 0 < 2 * ε ^ 2 := by positivity
          have h1 : -(∑ j : Fin N, (y j - x₀ j) ^ 2) / (2 * ε ^ 2) ≤
              -(∑ j : Fin N, (y j - x₀ j) ^ 2) / (4 * ε ^ 2) := by
            rw [div_le_div_iff₀ hpos2 hpos4]
            have hmul : 2 * ε ^ 2 ≤ 4 * ε ^ 2 := by nlinarith [sq_nonneg ε]
            nlinarith
          have h2 : 0 ≤ (N : ℝ) / (2 * ε ^ 2) := by positivity
          linarith
        have hexp_le := Real.exp_le_exp.mpr hsum_ineq
        rw [Real.exp_add, Real.exp_sum] at hexp_le
        dsimp only [c0, q]
        rw [mul_assoc ((√(2 * Real.pi * ε ^ 2))⁻¹ ^ N)]
        exact mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) N)
      have hK_nn : 0 ≤ K x₀ y := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hε), abs_mul, abs_of_nonneg hK_nn]
      have hterm_le : |y i - x₀ i| / ε ^ 2 * (K x₀ y * |h y|) ≤
          (c0 * R / ε ^ 2) * ((|y i - x₀ i| + 1) * q i (y i) * ∏ j ∈ Finset.univ.erase i, q j (y j)) := by
        have h1 : |y i - x₀ i| / ε ^ 2 * (K x₀ y * |h y|) ≤
            (|y i - x₀ i| + 1) / ε ^ 2 * ((c0 * ∏ j : Fin N, q j (y j)) * R) :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε))
            (mul_le_mul hK_le (hh_bdd y) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
        refine h1.trans_eq ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (y j)) (Finset.mem_univ i)]
        ring
      refine hterm_le.trans ?_
      dsimp only [bound]
      rw [Finset.mul_sum]
      refine Finset.single_le_sum (f := fun j => (c0 * R / ε ^ 2) *
          ((|y j - x₀ j| + 1) * q j (y j) * ∏ k ∈ Finset.univ.erase j, q k (y k)))
        (fun j _ => by
          refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))
        (Finset.mem_univ i)
    have hclm_eq : ∫ y : Fin N → ℝ, gradCLM (fun i => ((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y)) =
        gradCLM (g x₀) := by
      have hsum_int : ∫ y : Fin N → ℝ, gradCLM (fun i => ((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y)) =
          ∑ i : Fin N, (∫ y : Fin N → ℝ, ((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y)) •
            ContinuousLinearMap.proj (R := ℝ) i := by
        unfold gradCLM
        rw [integral_finsetSum _ fun i _ => (hint_clm i).smul_const _]
        refine Finset.sum_congr rfl fun i _ => integral_smul_const _ _
      rw [hsum_int]
      unfold gradCLM
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hshift_meas : Measurable (fun z : Fin N → ℝ => fun j => x₀ j + ε * z j) :=
        (continuous_pi fun j => by fun_prop).measurable
      have hchg_back : ∫ y : Fin N → ℝ, ((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y) =
          ∫ y : Fin N → ℝ, ((y i - x₀ i) / ε ^ 2) * h y ∂(Measure.pi fun j => gaussianReal (x₀ j) v) := by
        have hdom_g : Integrable (fun y : Fin N → ℝ => (|y i - x₀ i| / ε ^ 2) * R)
            (Measure.pi fun j => gaussianReal (x₀ j) v) := by
          have hmap := stdGauss_map_shift_scale x₀ ε
          rw [← hmap]
          have h1 : Integrable (fun z : Fin N → ℝ => (|ε * z i| / ε ^ 2) * R) (stdGauss N) := by
            have heq : (fun z : Fin N → ℝ => (|ε * z i| / ε ^ 2) * R) =
                fun z => (R / ε) * |z i| := by
              ext z; rw [abs_mul, abs_of_pos hε]; field_simp [hε.ne']
            rw [heq]
            exact (integrable_coord_stdGauss i).norm.const_mul (R / ε)
          have hcont_dom : Continuous (fun y : Fin N → ℝ => (|y i - x₀ i| / ε ^ 2) * R) :=
            ((((continuous_apply i).sub continuous_const).abs).div_const _).mul continuous_const
          exact (integrable_map_measure hcont_dom.aestronglyMeasurable hshift_meas.aemeasurable).mpr
            (by simpa [Function.comp_def] using h1)
        let φ : ℕ → (Fin N → ℝ) → ℝ := fun k y => (clamp k (y i - x₀ i) / ε ^ 2) * h y
        have hlim_g : Tendsto (fun k : ℕ => ∫ y, φ k y ∂(Measure.pi fun j => gaussianReal (x₀ j) v))
            atTop (𝓝 (∫ y, ((y i - x₀ i) / ε ^ 2) * h y ∂(Measure.pi fun j => gaussianReal (x₀ j) v))) := by
          refine tendsto_integral_of_dominated_convergence (fun y => (|y i - x₀ i| / ε ^ 2) * R) ?_ hdom_g ?_ ?_
          · intro k; exact ((((continuous_clamp k).comp ((continuous_apply i).sub continuous_const)).div_const _).mul hh_cont).aestronglyMeasurable
          · intro k; filter_upwards with y
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hε)]
            have hcl : |clamp k (y i - x₀ i)| ≤ |y i - x₀ i| := by
              simpa [clamp, min_eq_right (Nat.cast_nonneg (α := ℝ) k),
                max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) k))] using
                abs_clamp_sub_le k (y i - x₀ i) 0
            exact mul_le_mul (div_le_div_of_nonneg_right hcl (sq_nonneg ε)) (hh_bdd y) (abs_nonneg _) (by positivity)
          · filter_upwards with y
            refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |y i - x₀ i|) fun k hk => ?_
            have hkle : |y i - x₀ i| ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
            have hab := abs_le.mp hkle
            simp only [φ, clamp, min_eq_right hab.2, max_eq_right hab.1]
        have hlim_v : Tendsto (fun k : ℕ => ∫ y : Fin N → ℝ, K x₀ y * φ k y)
            atTop (𝓝 (∫ y : Fin N → ℝ, ((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y))) := by
          refine tendsto_integral_of_dominated_convergence
            (fun y => |((y i - x₀ i) / ε ^ 2) * (K x₀ y * h y)|) ?_ (hint_clm i).abs ?_ ?_
          · intro k
            exact ((continuous_finsetProd _ fun j _ =>
              (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal (x₀ j) v)).comp (continuous_apply j)).mul
              ((((continuous_clamp k).comp ((continuous_apply i).sub continuous_const)).div_const _).mul hh_cont)).aestronglyMeasurable
          · intro k; filter_upwards with y
            have hK_nn : 0 ≤ K x₀ y := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
            have hcl : |clamp k (y i - x₀ i)| ≤ |y i - x₀ i| := by
              simpa [clamp, min_eq_right (Nat.cast_nonneg (α := ℝ) k),
                max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) k))] using
                abs_clamp_sub_le k (y i - x₀ i) 0
            simp only [Real.norm_eq_abs, φ, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hε), abs_of_nonneg hK_nn]
            have h1 : K x₀ y * (|clamp k (y i - x₀ i)| / ε ^ 2 * |h y|) ≤
                K x₀ y * (|y i - x₀ i| / ε ^ 2 * |h y|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcl (sq_nonneg ε)) (abs_nonneg _)) hK_nn
            linarith
          · filter_upwards with y
            refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |y i - x₀ i|) fun k hk => ?_
            have hkle : |y i - x₀ i| ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
            have hab := abs_le.mp hkle
            simp only [φ, clamp, min_eq_right hab.2, max_eq_right hab.1]; ring
        have hterm_eq : ∀ k : ℕ, ∫ y, φ k y ∂(Measure.pi fun j => gaussianReal (x₀ j) v) =
            ∫ y : Fin N → ℝ, K x₀ y * φ k y := by
          intro k
          exact integral_pi_gaussianReal_eq_volume x₀ hv_ne
            ((((continuous_clamp k).comp ((continuous_apply i).sub continuous_const)).div_const _).mul hh_cont)
            ⟨(k : ℝ) / ε ^ 2 * R, fun y => by
              simp only [φ, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hε)]
              exact mul_le_mul (div_le_div_of_nonneg_right (abs_clamp_le (Nat.cast_nonneg k) _) (sq_nonneg ε))
                (hh_bdd y) (abs_nonneg _) (by positivity)⟩
        simp_rw [← hterm_eq] at hlim_v
        exact tendsto_nhds_unique hlim_v hlim_g
      rw [hchg_back]
      have hcont_f : Continuous (fun y : Fin N → ℝ => (y i - x₀ i) / ε ^ 2 * h y) :=
        (((continuous_apply i).sub continuous_const).div_const (ε ^ 2)).mul hh_cont
      have hmap_back := integral_map (μ := stdGauss N)
        (φ := fun z : Fin N → ℝ => fun j => x₀ j + ε * z j)
        (f := fun y : Fin N → ℝ => (y i - x₀ i) / ε ^ 2 * h y)
        hshift_meas.aemeasurable hcont_f.aestronglyMeasurable
      rw [stdGauss_map_shift_scale x₀ ε] at hmap_back
      rw [hmap_back]
      dsimp only [g]
      rw [← integral_const_mul]
      congr 1; ext z
      field_simp [hε.ne']; ring
    rw [hclm_eq] at hfd_int
    exact hfd_int
  -- Deduce `∑ i, g x i ^ 2 ≤ 1` from `1`-Lipschitzness of `mollify R ε u`!
  have hg_norm : ∀ x, ∑ i, g x i ^ 2 ≤ 1 := by
    intro x
    let w : Fin N → ℝ := g x
    have hdir : HasDerivAt (fun t : ℝ => mollify R ε u (fun i => x i + t * w i))
        (∑ i : Fin N, w i ^ 2) (0 : ℝ) := by
      have hγ : HasDerivAt (fun t : ℝ => fun i => x i + t * w i) w (0 : ℝ) := by
        rw [hasDerivAt_pi]
        intro i
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (x i)
      have hfd : HasFDerivAt (mollify R ε u) (gradCLM (g x)) (fun i : Fin N => x i + (0 : ℝ) * w i) := by
        simpa using hm_fderiv x
      have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hγ
      refine (show HasDerivAt (fun t : ℝ => mollify R ε u (fun i => x i + t * w i)) _ (0 : ℝ) from hcomp).congr_deriv ?_
      simp [gradCLM_apply, w, sq]
    have hslope : Tendsto (fun t : ℝ => (mollify R ε u (fun i => x i + t * w i) - mollify R ε u x) / t)
        (𝓝[>] 0) (𝓝 (∑ i : Fin N, w i ^ 2)) := by
      have h1 : Tendsto (fun t : ℝ => (mollify R ε u (fun i => x i + t * w i) - mollify R ε u x) / (t - 0))
          (𝓝[≠] 0) (𝓝 (∑ i : Fin N, w i ^ 2)) := by
        have h := hasDerivAt_iff_tendsto_slope.mp hdir
        refine h.congr fun t => ?_
        simp [slope_def_field]
      refine (h1.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)).congr fun t => by simp
    have hle_nw : ∑ i : Fin N, w i ^ 2 ≤ norm₂ w := by
      refine le_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 < t := ht
      have hlip := hm_lip (fun i => x i + t * w i) x
      have hdiff : (fun i => x i + t * w i) - x = t • w := by ext i; simp [Pi.sub_apply]
      rw [hdiff, norm₂_smul, abs_of_pos htpos] at hlip
      have h1 : mollify R ε u (fun i => x i + t * w i) - mollify R ε u x ≤ t * norm₂ w :=
        (le_abs_self _).trans hlip
      exact (div_le_iff₀ htpos).mpr (by linarith)
    have hsq : norm₂ w ^ 2 = ∑ i : Fin N, w i ^ 2 := norm₂_sq w
    have hnn : 0 ≤ norm₂ w := norm₂_nonneg w
    nlinarith [sq_nonneg (norm₂ w - 1)]
  exact ⟨hm_bdd, ⟨g, hg_cont, hg_norm, hm_fderiv⟩⟩

/-- **Gaussian Concentration for 1-Lipschitz Functions:**
For every `1`-Lipschitz `u : (Fin N → ℝ) → ℝ` and every `t > 0`,
`P(u(g) > E[u(g)] + t) ≤ exp(-t^2 / 2)`. -/
theorem stdGauss_lipschitz_tail_upper {N : ℕ} {u : (Fin N → ℝ) → ℝ}
    (hu_lip : ∀ x y, |u x - u y| ≤ norm₂ (x - y)) {t : ℝ} (ht : 0 < t) :
    stdGauss N {x | (∫ y, u y ∂(stdGauss N)) + t < u x} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro δ hδ
    by_cases hN : N = 0
    · refine ⟨1, one_pos, fun y _ => ?_⟩
      have hxy : y = x := funext fun i => (hN ▸ i).elim0
      subst hxy; simpa using hδ
    · refine ⟨δ / Real.sqrt N, div_pos hδ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))),
        fun y hy => ?_⟩
      rw [Real.dist_eq]
      have hnorm : norm₂ (y - x) ≤ Real.sqrt N * dist y x := by
        have hsq : ∑ i : Fin N, (y i - x i) ^ 2 ≤ (N : ℝ) * dist y x ^ 2 := by
          calc ∑ i : Fin N, (y i - x i) ^ 2
              ≤ ∑ _i : Fin N, dist y x ^ 2 := Finset.sum_le_sum fun i _ => by
                have hci : |y i - x i| ≤ dist y x := by
                  simpa [Real.dist_eq] using dist_le_pi_dist y x i
                nlinarith [sq_abs (y i - x i), abs_nonneg (y i - x i), dist_nonneg (x := y) (y := x)]
            _ = (N : ℝ) * dist y x ^ 2 := by simp
        refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
        rw [norm₂_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact hsq
      have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
      have hlt : Real.sqrt N * dist y x < δ := by rwa [mul_comm, ← lt_div_iff₀ hsn]
      exact (hu_lip y x).trans_lt (hnorm.trans_lt hlt)
  have hu_int : Integrable u (stdGauss N) := by
    refine ((integrable_const |u 0|).add (integrable_norm₂ N)).mono' hu_cont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    change |u x| ≤ |u 0| + norm₂ x
    have h1 := hu_lip x 0
    rw [sub_zero] at h1
    linarith [abs_sub_abs_le_abs_sub (u x) (u 0)]
  set μu : ℝ := ∫ y, u y ∂(stdGauss N)
  -- Show `stdGauss N {x | μu + t < u x} ≤ ofReal (exp (-s^2 / 2))` for every `0 < s < t`, then let `s → t`!
  suffices hsub : ∀ s : ℝ, 0 < s → s < t →
      stdGauss N {x | μu + t < u x} ≤ ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-((t - t / (n + 2 : ℝ)) ^ 2) / 2)))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)))) := by
      have ht_seq : Tendsto (fun n : ℕ => t - t / (n + 2 : ℝ)) atTop (𝓝 t) := by
        simpa [sub_zero] using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (Real.exp (-(r ^ 2) / 2))) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
      exact (hcont.continuousAt.tendsto).comp ht_seq
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 0 < t / ((n : ℝ) + 2) := div_pos ht (by linarith)
    have hdiv_lt : t / ((n : ℝ) + 2) < t := div_lt_self ht hn2
    exact hsub (t - t / ((n : ℝ) + 2)) (by linarith) (by linarith)
  intro s hs hst
  set δ : ℝ := (t - s) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  -- Choose `R > |μu| + t` large enough so `|E[clamp R ∘ u] - μu| ≤ δ`!
  have hclamp_lim : Tendsto (fun k : ℕ => ∫ y, clamp (k : ℝ) (u y) ∂(stdGauss N)) atTop (𝓝 μu) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |u y|) ?_ hu_int.abs ?_ ?_
    · intro k; exact ((continuous_clamp k).comp hu_cont).aestronglyMeasurable
    · intro k; filter_upwards with y
      rw [Real.norm_eq_abs]
      simpa [clamp, min_eq_right (Nat.cast_nonneg (α := ℝ) k),
        max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) k))] using
        abs_clamp_sub_le k (u y) 0
    · filter_upwards with y
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |u y|) fun k hk => ?_
      have hkle : |u y| ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      have hab := abs_le.mp hkle
      simp only [clamp, min_eq_right hab.2, max_eq_right hab.1]
  have hev_R : ∀ᶠ k : ℕ in atTop, |∫ y, clamp (k : ℝ) (u y) ∂(stdGauss N) - μu| < δ ∧ |μu| + t < (k : ℝ) := by
    have h1 : ∀ᶠ k : ℕ in atTop, |∫ y, clamp (k : ℝ) (u y) ∂(stdGauss N) - μu| < δ := by
      have ⟨K, hK⟩ := Metric.tendsto_atTop.mp hclamp_lim δ hδ
      exact Filter.eventually_atTop.mpr ⟨K, fun k hk => by simpa [Real.dist_eq] using hK k hk⟩
    refine h1.and ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.floor (|μu| + t) + 1)] with k hk
    have hlt : |μu| + t < (Nat.floor (|μu| + t) + 1 : ℝ) := by
      simpa using Nat.lt_floor_add_one (|μu| + t)
    have hle : ((Nat.floor (|μu| + t) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast at hle; linarith
  obtain ⟨kR, hkR_mean, hkR_big⟩ := hev_R.exists
  set R : ℝ := (kR : ℝ)
  have hR_nn : 0 ≤ R := Nat.cast_nonneg kR
  -- Choose `ε > 0` small enough so `ε * chiMean N < δ`!
  set ε : ℝ := δ / (chiMean N + 1)
  have hε : 0 < ε := div_pos hδ (by linarith [chiMean_nonneg N])
  have hε_chi : ε * chiMean N < δ := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [chiMean_nonneg N])]
    nlinarith [chiMean_nonneg N]
  -- Pointwise closeness `|mollify R ε u x - clamp R (u x)| ≤ ε * chiMean N < δ`!
  have hm_close : ∀ x, |mollify R ε u x - clamp R (u x)| ≤ ε * chiMean N := by
    intro x
    have hint_m : Integrable (fun z : Fin N → ℝ => clamp R (u (fun i => x i + ε * z i))) (stdGauss N) :=
      (integrable_const R).mono'
        (((continuous_clamp R).comp hu_cont).comp (continuous_pi fun i => by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using abs_clamp_le hR_nn _)
    have hsub_int : mollify R ε u x - clamp R (u x) =
        ∫ z, (clamp R (u (fun i => x i + ε * z i)) - clamp R (u x)) ∂(stdGauss N) := by
      rw [integral_sub hint_m (integrable_const _), integral_const]
      simp [mollify, measureReal_def]
    rw [hsub_int]
    calc |∫ z, (clamp R (u (fun i => x i + ε * z i)) - clamp R (u x)) ∂(stdGauss N)|
        ≤ ∫ z, |clamp R (u (fun i => x i + ε * z i)) - clamp R (u x)| ∂(stdGauss N) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, ε * norm₂ z ∂(stdGauss N) := by
          refine integral_mono (hint_m.sub (integrable_const _)).abs ((integrable_norm₂ N).const_mul ε) fun z => ?_
          have h1 := abs_clamp_sub_le R (u (fun i => x i + ε * z i)) (u x)
          have h2 := hu_lip (fun i => x i + ε * z i) x
          have hdiff : (fun i => x i + ε * z i) - x = ε • z := by ext i; simp [Pi.sub_apply]
          rw [hdiff, norm₂_smul, abs_of_pos hε] at h2
          exact h1.trans h2
      _ = ε * chiMean N := integral_const_mul _ _
  -- Mean closeness `|E[mollify R ε u] - μu| < 2 δ`!
  obtain ⟨hm_bdd, g, hg_cont, hg_norm, hm_fderiv⟩ := mollify_smooth_lip hR_nn hε hu_lip
  have hm_cont : Continuous (mollify R ε u) :=
    continuous_iff_continuousAt.mpr fun x => (hm_fderiv x).continuousAt
  have hm_int : Integrable (mollify R ε u) (stdGauss N) :=
    (integrable_const R).mono' hm_cont.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hm_bdd x)
  have hcl_int : Integrable (fun x => clamp R (u x)) (stdGauss N) :=
    (integrable_const R).mono' ((continuous_clamp R).comp hu_cont).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using abs_clamp_le hR_nn _)
  have hmean_close : |(∫ x, mollify R ε u x ∂(stdGauss N)) - μu| < 2 * δ := by
    have h1 : |(∫ x, mollify R ε u x ∂(stdGauss N)) - ∫ x, clamp R (u x) ∂(stdGauss N)| ≤ ε * chiMean N := by
      rw [← integral_sub hm_int hcl_int]
      calc |∫ x, (mollify R ε u x - clamp R (u x)) ∂(stdGauss N)|
          ≤ ∫ x, |mollify R ε u x - clamp R (u x)| ∂(stdGauss N) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin N → ℝ, ε * chiMean N ∂(stdGauss N) :=
            integral_mono (hm_int.sub hcl_int).abs (integrable_const _) fun x => hm_close x
        _ = ε * chiMean N := by simp [measureReal_def]
    have htri : |(∫ x, mollify R ε u x ∂(stdGauss N)) - μu| ≤
        |(∫ x, mollify R ε u x ∂(stdGauss N)) - ∫ x, clamp R (u x) ∂(stdGauss N)| +
          |(∫ x, clamp R (u x) ∂(stdGauss N)) - μu| := by
      have : (∫ x, mollify R ε u x ∂(stdGauss N)) - μu =
          ((∫ x, mollify R ε u x ∂(stdGauss N)) - ∫ x, clamp R (u x) ∂(stdGauss N)) +
            ((∫ x, clamp R (u x) ∂(stdGauss N)) - μu) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  -- Set inclusion: `{x | μu + t < u x} ⊆ {x | E[mollify] + s ≤ mollify x}`!
  have hsubset : {x | μu + t < u x} ⊆
      {x | (∫ y, mollify R ε u y ∂(stdGauss N)) + s ≤ mollify R ε u x} := by
    intro x hx
    have hcl_gt : μu + t < clamp R (u x) := by
      have h1 : μu + t < R := by linarith [le_abs_self μu]
      have h2 : -R < μu + t := by linarith [neg_abs_le μu]
      unfold clamp
      exact lt_max_of_lt_right (lt_min h1 hx)
    have hm_gt : μu + t - δ < mollify R ε u x := by
      have := (abs_le.mp (hm_close x)).1
      linarith
    have hmean_lt : (∫ y, mollify R ε u y ∂(stdGauss N)) < μu + 2 * δ := by
      have := (abs_lt.mp hmean_close).2
      linarith
    change (∫ y, mollify R ε u y ∂(stdGauss N)) + s ≤ mollify R ε u x
    dsimp only [δ] at hm_gt hmean_lt
    linarith
  -- Apply Markov's inequality + Herbst MGF bound at `lam = s`!
  refine (measure_mono hsubset).trans ?_
  set μm : ℝ := ∫ y, mollify R ε u y ∂(stdGauss N)
  have hmgf := herbst_mgf_bound hR_nn hm_bdd hg_cont hg_norm hm_fderiv hs
  have hexp_int : Integrable (fun x => Real.exp (s * (mollify R ε u x - μm))) (stdGauss N) := by
    have hμm_bdd : |μm| ≤ R := by
      calc |μm| ≤ ∫ y, |mollify R ε u y| ∂(stdGauss N) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin N → ℝ, R ∂(stdGauss N) :=
            integral_mono hm_int.abs (integrable_const R) fun y => hm_bdd y
        _ = R := by simp [measureReal_def]
    refine (integrable_const (Real.exp (s * (2 * R)))).mono'
      (Real.continuous_exp.comp ((hm_cont.sub continuous_const).const_mul s)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have : mollify R ε u x - μm ≤ 2 * R := by
      linarith [(abs_le.mp (hm_bdd x)).2, (abs_le.mp hμm_bdd).1]
    nlinarith
  have hmarkov : ENNReal.ofReal (Real.exp (s ^ 2)) *
      stdGauss N {x | μm + s ≤ mollify R ε u x} ≤
      ENNReal.ofReal (∫ x, Real.exp (s * (mollify R ε u x - μm)) ∂(stdGauss N)) := by
    have hset_eq : {x | μm + s ≤ mollify R ε u x} =
        {x | Real.exp (s ^ 2) ≤ Real.exp (s * (mollify R ε u x - μm))} := by
      ext x
      simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
      constructor <;> intro hx <;> nlinarith
    rw [hset_eq]
    have hm_le := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le)
      hexp_int (Real.exp (s ^ 2))
    have hfin : stdGauss N {x | Real.exp (s ^ 2) ≤ Real.exp (s * (mollify R ε u x - μm))} ≠ ⊤ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hm_le)
  have hdiv : stdGauss N {x | μm + s ≤ mollify R ε u x} ≤
      ENNReal.ofReal (Real.exp (-(s ^ 2))) *
        ENNReal.ofReal (∫ x, Real.exp (s * (mollify R ε u x - μm)) ∂(stdGauss N)) := by
    have h1 := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (Real.exp (-(s ^ 2)))) hmarkov bot_le
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
    exact h1
  refine hdiv.trans ?_
  calc ENNReal.ofReal (Real.exp (-(s ^ 2))) *
        ENNReal.ofReal (∫ x, Real.exp (s * (mollify R ε u x - μm)) ∂(stdGauss N))
      ≤ ENNReal.ofReal (Real.exp (-(s ^ 2))) * ENNReal.ofReal (Real.exp (s ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (Real.exp (-(s ^ 2))))
          (ENNReal.ofReal_le_ofReal hmgf) bot_le
    _ = ENNReal.ofReal (Real.exp (-(s ^ 2)) * Real.exp (s ^ 2 / 2)) :=
        (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    _ = ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Lower-tail Gaussian concentration for `1`-Lipschitz functions (applying upper tail to `-u`):
`P(u(g) < E[u(g)] - t) ≤ exp(-t^2 / 2)`. -/
theorem stdGauss_lipschitz_tail_lower {N : ℕ} {u : (Fin N → ℝ) → ℝ}
    (hu_lip : ∀ x y, |u x - u y| ≤ norm₂ (x - y)) {t : ℝ} (ht : 0 < t) :
    stdGauss N {x | u x < (∫ y, u y ∂(stdGauss N)) - t} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  have hneg_lip : ∀ x y, |(-u) x - (-u) y| ≤ norm₂ (x - y) := by
    intro x y
    have : (-u) x - (-u) y = -(u x - u y) := by simp; ring
    rw [this, abs_neg]
    exact hu_lip x y
  have h := stdGauss_lipschitz_tail_upper hneg_lip ht
  have hset : {x | u x < (∫ y, u y ∂(stdGauss N)) - t} =
      {x | (∫ y, (-u) y ∂(stdGauss N)) + t < (-u) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg]
    constructor <;> intro hx <;> linarith
  rwa [hset]

private lemma continuous_finset_sup' {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
        ext x; exact Finset.sup'_insert ht (fun i => f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have heq : (fun x => (insert a t).sup' hs (fun i => f i x)) = f a := by
        ext x; subst ht0; simp
      rw [heq]; exact hf a (Finset.mem_insert_self a t)

private lemma continuous_finset_inf' {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).inf' hs (fun i => f i x)) =
          fun x => min (f a x) (t.inf' ht (fun i => f i x)) := by
        ext x; exact Finset.inf'_insert ht (fun i => f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have heq : (fun x => (insert a t).inf' hs (fun i => f i x)) = f a := by
        ext x; subst ht0; simp
      rw [heq]; exact hf a (Finset.mem_insert_self a t)

private lemma matFlatEquiv_symm_apply {k n : ℕ} (x : Fin (k * n) → ℝ) (i : Fin k) (j : Fin n) :
    (matFlatEquiv k n).symm x i j = x (finProdFinEquiv (i, j)) := by
  have h := matFlatEquiv_apply ((matFlatEquiv k n).symm x) i j
  simpa using h.symm

private def splitAddEquiv (k n : ℕ) : (Fin (k + n) → ℝ) ≃ᵐ ((Fin k → ℝ) × (Fin n → ℝ)) :=
  let p : Fin (k + n) → Prop := fun i => i.1 < k
  let eL : Fin k ≃ {i : Fin (k + n) // p i} :=
    ⟨fun r => ⟨Fin.castAdd n r, r.2⟩, fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let eR : Fin n ≃ {i : Fin (k + n) // ¬ p i} :=
    ⟨fun c => ⟨Fin.natAdd k c, by simp [p]⟩, fun x => ⟨x.1.1 - k, by omega⟩,
      fun c => by ext; simp, fun x => by ext; simp only [Fin.val_natAdd]; have := x.2; dsimp [p] at this; omega⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (k + n) => ℝ) p).trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).symm.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR).symm)

private lemma splitAddEquiv_fst (k n : ℕ) (w : Fin (k + n) → ℝ) (r : Fin k) :
    (splitAddEquiv k n w).1 r = w (Fin.castAdd n r) := rfl

private lemma splitAddEquiv_snd (k n : ℕ) (w : Fin (k + n) → ℝ) (c : Fin n) :
    (splitAddEquiv k n w).2 c = w (Fin.natAdd k c) := rfl

private lemma measurePreserving_splitAdd (k n : ℕ) :
    MeasurePreserving (splitAddEquiv k n) (stdGauss (k + n)) ((stdGauss k).prod (stdGauss n)) := by
  let p : Fin (k + n) → Prop := fun i => i.1 < k
  let eL : Fin k ≃ {i : Fin (k + n) // p i} :=
    ⟨fun r => ⟨Fin.castAdd n r, r.2⟩, fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let eR : Fin n ≃ {i : Fin (k + n) // ¬ p i} :=
    ⟨fun c => ⟨Fin.natAdd k c, by simp [p]⟩, fun x => ⟨x.1.1 - k, by omega⟩,
      fun c => by ext; simp, fun x => by ext; simp only [Fin.val_natAdd]; have := x.2; dsimp [p] at this; omega⟩
  have hmpSub := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (k + n) => gaussianReal 0 1) p
  have hmpL : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).symm
      (Measure.pi fun _ : {i : Fin (k + n) // p i} => gaussianReal 0 1) (stdGauss k) :=
    (measurePreserving_piCongrLeft (fun _ : {i : Fin (k + n) // p i} => gaussianReal 0 1) eL).symm
  have hmpR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR).symm
      (Measure.pi fun _ : {i : Fin (k + n) // ¬ p i} => gaussianReal 0 1) (stdGauss n) :=
    (measurePreserving_piCongrLeft (fun _ : {i : Fin (k + n) // ¬ p i} => gaussianReal 0 1) eR).symm
  exact (hmpL.prod hmpR).comp hmpSub

private lemma integral_prod_fst' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) :
    ∫ p : α × β, f p.1 ∂(μ.prod ν) = ∫ x : α, f x ∂μ := by
  have h := integral_prod_mul (μ := μ) (ν := ν) f (fun _ : β => (1 : ℝ))
  simp [measureReal_def] at h
  exact h

private lemma integral_prod_snd' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : β → ℝ) :
    ∫ p : α × β, g p.2 ∂(μ.prod ν) = ∫ y : β, g y ∂ν := by
  have h := integral_prod_mul (μ := μ) (ν := ν) (fun _ : α => (1 : ℝ)) g
  simp [measureReal_def] at h
  exact h

/-! ### Part 1: Kahane's Gaussian Interpolation Lemma (Angle Parametrization) -/

/-- General Kahane Gaussian interpolation derivative formula along `Z(θ) = cos θ · X + sin θ · Y`
where `X_α = ⟨a_α, W⟩` and `Y_α = ⟨b_α, W'⟩` for independent standard Gaussians `W, W'`. -/
theorem kahane_hasDerivAt {NX NY M : ℕ}
    (a : Fin M → Fin NX → ℝ) (b : Fin M → Fin NY → ℝ)
    {F : (Fin M → ℝ) → ℝ} {dF : (Fin M → ℝ) → Fin M → ℝ}
    {d2F : (Fin M → ℝ) → Fin M → Fin M → ℝ}
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hdF_cont : ∀ α, Continuous (fun z => dF z α))
    (hd2F_cont : ∀ α β, Continuous (fun z => d2F z α β))
    (hdF_bdd : ∀ z α, |dF z α| ≤ C1)
    (hd2F_bdd : ∀ z α β, |d2F z α β| ≤ C2)
    (hF_fd : ∀ z, HasFDerivAt F (gradCLM (dF z)) z)
    (hdF_fd : ∀ α z, HasFDerivAt (fun w => dF w α) (gradCLM (fun β => d2F z α β)) z)
    (θ : ℝ) :
    HasDerivAt
      (fun φ => ∫ p : (Fin NX → ℝ) × (Fin NY → ℝ),
        F (fun α => Real.cos φ * (∑ r, a α r * p.1 r) + Real.sin φ * (∑ r, b α r * p.2 r))
        ∂((stdGauss NX).prod (stdGauss NY)))
      (Real.sin θ * Real.cos θ * ∑ α : Fin M, ∑ β : Fin M,
        ((∑ r, b α r * b β r) - (∑ r, a α r * a β r)) *
          ∫ p : (Fin NX → ℝ) × (Fin NY → ℝ),
            d2F (fun γ => Real.cos θ * (∑ r, a γ r * p.1 r) + Real.sin θ * (∑ r, b γ r * p.2 r)) α β
            ∂((stdGauss NX).prod (stdGauss NY))) θ := by
  let X : (Fin NX → ℝ) → Fin M → ℝ := fun w α => ∑ r, a α r * w r
  let Y : (Fin NY → ℝ) → Fin M → ℝ := fun w α => ∑ r, b α r * w r
  let Z : ℝ → (Fin NX → ℝ) × (Fin NY → ℝ) → Fin M → ℝ :=
    fun φ p α => Real.cos φ * X p.1 α + Real.sin φ * Y p.2 α
  have hX_cont : Continuous X := continuous_pi fun α =>
    continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)
  have hY_cont : Continuous Y := continuous_pi fun α =>
    continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF_fd z).continuousAt
  -- Linear growth of `F`: `|F z| ≤ |F 0| + C1 * ∑ α, |z α|`
  have hF_lip : ∀ z w : Fin M → ℝ, |F z - F w| ≤ C1 * ∑ α : Fin M, |z α - w α| := by
    intro z w
    let γ : ℝ → Fin M → ℝ := fun t α => w α + t * (z α - w α)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt (F ∘ γ) (∑ α, dF (γ t) α * (z α - w α)) t := by
      intro t
      have h1 : HasDerivAt γ (fun α => z α - w α) t := by
        rw [hasDerivAt_pi]; intro α
        exact (((hasDerivAt_id t).mul_const (z α - w α)).const_add (w α)).congr_deriv (one_mul _)
      have hcomp := (hF_fd (γ t)).comp_hasDerivAt t h1
      simpa [gradCLM_apply] using hcomp
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv (F ∘ γ) t‖ ≤ C1 * ∑ α : Fin M, |z α - w α| := by
      intro t _
      rw [(hγ_deriv t).deriv, Real.norm_eq_abs]
      calc |∑ α, dF (γ t) α * (z α - w α)|
          ≤ ∑ α, |dF (γ t) α * (z α - w α)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ α, |dF (γ t) α| * |z α - w α| := by simp_rw [abs_mul]
        _ ≤ ∑ α, C1 * |z α - w α| := Finset.sum_le_sum fun α _ =>
            mul_le_mul_of_nonneg_right (hdF_bdd _ α) (abs_nonneg _)
        _ = C1 * ∑ α, |z α - w α| := (Finset.mul_sum _ _ _).symm
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := F ∘ γ) (s := Set.Icc (0 : ℝ) 1)
      (fun t _ => (hγ_deriv t).differentiableAt) hbound (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hγ1 : γ 1 = z := by ext α; simp [γ]
    have hγ0 : γ 0 = w := by ext α; simp [γ]
    simpa [Function.comp_def, hγ1, hγ0, Real.norm_eq_abs] using hmvt
  -- Integrability of `|X p.1 α|` and `|Y p.2 α|`
  have hX_int : ∀ α, Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) => |X p.1 α|)
      ((stdGauss NX).prod (stdGauss NY)) := by
    intro α
    have hdom : Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) => ∑ r : Fin NX, |a α r| * |p.1 r|)
        ((stdGauss NX).prod (stdGauss NY)) :=
      integrable_finsetSum _ fun r _ =>
        ((integrable_coord_stdGauss r).norm.comp_fst (μ := stdGauss NX) (ν := stdGauss NY)).const_mul |a α r|
    refine hdom.mono' (((continuous_apply α).comp (hX_cont.comp continuous_fst)).abs).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_abs]
    calc |∑ r, a α r * p.1 r| ≤ ∑ r, |a α r * p.1 r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r, |a α r| * |p.1 r| := by simp_rw [abs_mul]
  have hY_int : ∀ α, Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) => |Y p.2 α|)
      ((stdGauss NX).prod (stdGauss NY)) := by
    intro α
    have hdom : Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) => ∑ r : Fin NY, |b α r| * |p.2 r|)
        ((stdGauss NX).prod (stdGauss NY)) :=
      integrable_finsetSum _ fun r _ =>
        ((integrable_coord_stdGauss r).norm.comp_snd (μ := stdGauss NX) (ν := stdGauss NY)).const_mul |b α r|
    refine hdom.mono' (((continuous_apply α).comp (hY_cont.comp continuous_snd)).abs).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_abs]
    calc |∑ r, b α r * p.2 r| ≤ ∑ r, |b α r * p.2 r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r, |b α r| * |p.2 r| := by simp_rw [abs_mul]
  -- Step 1: Differentiate under the integral sign!
  have hderiv_under : HasDerivAt
      (fun φ => ∫ p, F (Z φ p) ∂((stdGauss NX).prod (stdGauss NY)))
      (∫ p, (∑ α, dF (Z θ p) α * (-Real.sin θ * X p.1 α + Real.cos θ * Y p.2 α))
        ∂((stdGauss NX).prod (stdGauss NY))) θ := by
    have hdom : Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) =>
        C1 * ∑ α : Fin M, (|X p.1 α| + |Y p.2 α|)) ((stdGauss NX).prod (stdGauss NY)) :=
      (integrable_finsetSum _ fun α _ => (hX_int α).add (hY_int α)).const_mul C1
    have hF_int : Integrable (fun p => F (Z θ p)) ((stdGauss NX).prod (stdGauss NY)) := by
      have hdomF : Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) =>
          |F 0| + C1 * ∑ α : Fin M, (|X p.1 α| + |Y p.2 α|)) ((stdGauss NX).prod (stdGauss NY)) :=
        (integrable_const |F 0|).add hdom
      refine hdomF.mono' (hF_cont.comp (continuous_pi fun α => by fun_prop)).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
      have h1 := hF_lip (Z θ p) 0
      simp only [Pi.zero_apply, sub_zero] at h1
      have h2 : ∑ α : Fin M, |Z θ p α| ≤ ∑ α : Fin M, (|X p.1 α| + |Y p.2 α|) := by
        refine Finset.sum_le_sum fun α _ => ?_
        calc |Real.cos θ * X p.1 α + Real.sin θ * Y p.2 α|
            ≤ |Real.cos θ * X p.1 α| + |Real.sin θ * Y p.2 α| := abs_add_le _ _
          _ = |Real.cos θ| * |X p.1 α| + |Real.sin θ| * |Y p.2 α| := by simp [abs_mul]
          _ ≤ 1 * |X p.1 α| + 1 * |Y p.2 α| :=
              add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
          _ = |X p.1 α| + |Y p.2 α| := by ring
      have h3 : |F (Z θ p)| ≤ |F 0| + |F (Z θ p) - F 0| := by
        linarith [abs_sub_abs_le_abs_sub (F (Z θ p)) (F 0)]
      change |F (Z θ p)| ≤ |F 0| + C1 * ∑ α : Fin M, (|X p.1 α| + |Y p.2 α|)
      nlinarith
    have hZ_cont : ∀ φ, Continuous (Z φ) := fun φ => continuous_pi fun α =>
      (continuous_const.mul ((continuous_apply α).comp (hX_cont.comp continuous_fst))).add
        (continuous_const.mul ((continuous_apply α).comp (hY_cont.comp continuous_snd)))
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (stdGauss NX).prod (stdGauss NY))
      (F := fun φ p => F (Z φ p))
      (F' := fun φ p => ∑ α, dF (Z φ p) α * (-Real.sin φ * X p.1 α + Real.cos φ * Y p.2 α))
      (s := Set.univ) (x₀ := θ) Filter.univ_mem
      (Eventually.of_forall fun φ => (hF_cont.comp (hZ_cont φ)).aestronglyMeasurable)
      hF_int
      ((continuous_finsetSum _ fun α _ => ((hdF_cont α).comp (hZ_cont θ)).mul
        ((continuous_const.mul ((continuous_apply α).comp (hX_cont.comp continuous_fst))).add
          (continuous_const.mul ((continuous_apply α).comp (hY_cont.comp continuous_snd))))).aestronglyMeasurable)
      (ae_of_all _ fun p φ _ => by
        rw [Real.norm_eq_abs]
        calc |∑ α, dF (Z φ p) α * (-Real.sin φ * X p.1 α + Real.cos φ * Y p.2 α)|
            ≤ ∑ α, |dF (Z φ p) α * (-Real.sin φ * X p.1 α + Real.cos φ * Y p.2 α)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ α, C1 * (|X p.1 α| + |Y p.2 α|) := by
              refine Finset.sum_le_sum fun α _ => ?_
              rw [abs_mul]
              have hsc : |-Real.sin φ * X p.1 α + Real.cos φ * Y p.2 α| ≤ |X p.1 α| + |Y p.2 α| := by
                calc |-Real.sin φ * X p.1 α + Real.cos φ * Y p.2 α|
                    ≤ |-Real.sin φ * X p.1 α| + |Real.cos φ * Y p.2 α| := abs_add_le _ _
                  _ = |Real.sin φ| * |X p.1 α| + |Real.cos φ| * |Y p.2 α| := by simp [abs_mul]
                  _ ≤ 1 * |X p.1 α| + 1 * |Y p.2 α| :=
                      add_le_add (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one φ) (abs_nonneg _))
                        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) (abs_nonneg _))
                  _ = |X p.1 α| + |Y p.2 α| := by ring
              exact mul_le_mul (hdF_bdd _ α) hsc (abs_nonneg _) hC1
          _ = C1 * ∑ α, (|X p.1 α| + |Y p.2 α|) := (Finset.mul_sum _ _ _).symm)
      hdom
      (ae_of_all _ fun p φ _ => by
        have hγ : HasDerivAt (fun s => Z s p) (fun α => -Real.sin φ * X p.1 α + Real.cos φ * Y p.2 α) φ := by
          rw [hasDerivAt_pi]; intro α
          exact ((Real.hasDerivAt_cos φ).mul_const (X p.1 α)).add ((Real.hasDerivAt_sin φ).mul_const (Y p.2 α))
        have hcomp := (hF_fd (Z φ p)).comp_hasDerivAt φ hγ
        simpa [Function.comp_def, gradCLM_apply] using hcomp)
    exact hres.2
  -- Step 2: Evaluate each coordinate term via `integral_coord_mul_stdGauss`!
  refine hderiv_under.congr_deriv ?_
  have hZ_cont : Continuous (Z θ) := continuous_pi fun α =>
    (continuous_const.mul ((continuous_apply α).comp (hX_cont.comp continuous_fst))).add
      (continuous_const.mul ((continuous_apply α).comp (hY_cont.comp continuous_snd)))
  have hd2_int : ∀ α β, Integrable (fun p => d2F (Z θ p) α β) ((stdGauss NX).prod (stdGauss NY)) :=
    fun α β => (integrable_const C2).mono' ((hd2F_cont α β).comp hZ_cont).aestronglyMeasurable
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hd2F_bdd _ α β)
  -- Coordinate IBP on `p.1` (for `X`)
  have hIBP_X : ∀ (α : Fin M) (r : Fin NX),
      ∫ p : (Fin NX → ℝ) × (Fin NY → ℝ), p.1 r * dF (Z θ p) α ∂((stdGauss NX).prod (stdGauss NY)) =
        Real.cos θ * ∑ β : Fin M, a β r *
          ∫ p : (Fin NX → ℝ) × (Fin NY → ℝ), d2F (Z θ p) α β ∂((stdGauss NX).prod (stdGauss NY)) := by
    intro α r
    have hint_l : Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) => p.1 r * dF (Z θ p) α)
        ((stdGauss NX).prod (stdGauss NY)) := by
      refine (((integrable_coord_stdGauss r).norm.comp_fst (μ := stdGauss NX) (ν := stdGauss NY)).const_mul C1).mono'
        (((continuous_apply r).comp continuous_fst).mul ((hdF_cont α).comp hZ_cont)).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, mul_comm C1]
      exact mul_le_mul_of_nonneg_left (hdF_bdd _ α) (abs_nonneg _)
    rw [integral_prod_symm _ hint_l]
    have hslice : ∀ y : Fin NY → ℝ,
        ∫ x : Fin NX → ℝ, x r * dF (Z θ (x, y)) α ∂(stdGauss NX) =
          ∫ x : Fin NX → ℝ, (Real.cos θ * ∑ β : Fin M, a β r * d2F (Z θ (x, y)) α β) ∂(stdGauss NX) := by
      intro y
      let f : (Fin NX → ℝ) → ℝ := fun x => dF (Z θ (x, y)) α
      let f' : (Fin NX → ℝ) → ℝ := fun x => Real.cos θ * ∑ β : Fin M, a β r * d2F (Z θ (x, y)) α β
      have hf_cont : Continuous f := (hdF_cont α).comp (hZ_cont.comp (continuous_id.prodMk continuous_const))
      have hf'_cont : Continuous f' := continuous_const.mul
        (continuous_finsetSum _ fun β _ => continuous_const.mul
          ((hd2F_cont α β).comp (hZ_cont.comp (continuous_id.prodMk continuous_const))))
      have hf_deriv : ∀ x, HasDerivAt (fun t => f (Function.update x r t)) (f' x) (x r) := by
        intro x
        have hγ : HasDerivAt (fun t => Z θ (Function.update x r t, y))
            (fun β => Real.cos θ * a β r) (x r) := by
          rw [hasDerivAt_pi]; intro β
          have hsum_d : HasDerivAt (fun t => ∑ s : Fin NX, a β s * Function.update x r t s) (a β r) (x r) := by
            have h1 := HasDerivAt.fun_sum (u := Finset.univ)
              (A := fun s t => a β s * Function.update x r t s)
              (A' := fun s => if s = r then a β s else 0) (x := x r) fun s _ => by
                by_cases hsr : s = r
                · subst hsr
                  have heq : (fun t => a β s * Function.update x s t s) = fun t => a β s * t := by
                    funext t; simp
                  rw [heq, if_pos rfl]
                  simpa using (hasDerivAt_id (x s)).const_mul (a β s)
                · have heq : (fun t => a β s * Function.update x r t s) = fun _ => a β s * x s := by
                    funext t; simp [Function.update_of_ne hsr]
                  rw [heq, if_neg hsr]
                  exact hasDerivAt_const (x r) _
            simpa [Finset.sum_ite_eq'] using h1
          have h2 := (hsum_d.const_mul (Real.cos θ)).add_const (Real.sin θ * Y y β)
          simpa [Z, X] using h2
        have hfd' : HasFDerivAt (fun w => dF w α) (gradCLM fun β => d2F (Z θ (x, y)) α β)
            (Z θ (Function.update x r (x r), y)) := by
          rw [Function.update_eq_self]; exact hdF_fd α (Z θ (x, y))
        have hcomp := hfd'.comp_hasDerivAt (x r) hγ
        refine (show HasDerivAt (fun t => f (Function.update x r t)) _ (x r) from hcomp).congr_deriv ?_
        simp only [gradCLM_apply, f', Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      exact integral_coord_mul_stdGauss r hf_cont.aestronglyMeasurable hf'_cont.aestronglyMeasurable
        hf_deriv
        ⟨C1, fun x => (hdF_bdd _ α).trans (by nlinarith [norm₂_nonneg x])⟩
        ⟨∑ β : Fin M, |a β r| * C2, fun x => by
          have h1 : |f' x| ≤ ∑ β : Fin M, |a β r| * C2 := by
            simp only [f', abs_mul]
            calc |Real.cos θ| * |∑ β, a β r * d2F (Z θ (x, y)) α β|
                ≤ 1 * ∑ β, |a β r * d2F (Z θ (x, y)) α β| :=
                  mul_le_mul (Real.abs_cos_le_one θ) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
              _ = ∑ β, |a β r| * |d2F (Z θ (x, y)) α β| := by rw [one_mul]; simp_rw [abs_mul]
              _ ≤ ∑ β, |a β r| * C2 := Finset.sum_le_sum fun β _ =>
                  mul_le_mul_of_nonneg_left (hd2F_bdd _ α β) (abs_nonneg _)
          have hnn : 0 ≤ ∑ β : Fin M, |a β r| * C2 := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hC2
          nlinarith [norm₂_nonneg x]⟩
    simp_rw [hslice]
    have hint_r : Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) =>
        Real.cos θ * ∑ β : Fin M, a β r * d2F (Z θ p) α β) ((stdGauss NX).prod (stdGauss NY)) :=
      (integrable_finsetSum _ fun β _ => (hd2_int α β).const_mul (a β r)).const_mul (Real.cos θ)
    rw [← integral_prod_symm _ hint_r, integral_const_mul,
      integral_finsetSum _ fun β _ => (hd2_int α β).const_mul (a β r)]
    congr 1; refine Finset.sum_congr rfl fun β _ => integral_const_mul _ _
  -- Coordinate IBP on `p.2` (for `Y`)
  have hIBP_Y : ∀ (α : Fin M) (r : Fin NY),
      ∫ p : (Fin NX → ℝ) × (Fin NY → ℝ), p.2 r * dF (Z θ p) α ∂((stdGauss NX).prod (stdGauss NY)) =
        Real.sin θ * ∑ β : Fin M, b β r *
          ∫ p : (Fin NX → ℝ) × (Fin NY → ℝ), d2F (Z θ p) α β ∂((stdGauss NX).prod (stdGauss NY)) := by
    intro α r
    have hint_l : Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) => p.2 r * dF (Z θ p) α)
        ((stdGauss NX).prod (stdGauss NY)) := by
      refine (((integrable_coord_stdGauss r).norm.comp_snd (μ := stdGauss NX) (ν := stdGauss NY)).const_mul C1).mono'
        (((continuous_apply r).comp continuous_snd).mul ((hdF_cont α).comp hZ_cont)).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, mul_comm C1]
      exact mul_le_mul_of_nonneg_left (hdF_bdd _ α) (abs_nonneg _)
    rw [integral_prod _ hint_l]
    have hslice : ∀ x : Fin NX → ℝ,
        ∫ y : Fin NY → ℝ, y r * dF (Z θ (x, y)) α ∂(stdGauss NY) =
          ∫ y : Fin NY → ℝ, (Real.sin θ * ∑ β : Fin M, b β r * d2F (Z θ (x, y)) α β) ∂(stdGauss NY) := by
      intro x
      let f : (Fin NY → ℝ) → ℝ := fun y => dF (Z θ (x, y)) α
      let f' : (Fin NY → ℝ) → ℝ := fun y => Real.sin θ * ∑ β : Fin M, b β r * d2F (Z θ (x, y)) α β
      have hf_cont : Continuous f := (hdF_cont α).comp (hZ_cont.comp (continuous_const.prodMk continuous_id))
      have hf'_cont : Continuous f' := continuous_const.mul
        (continuous_finsetSum _ fun β _ => continuous_const.mul
          ((hd2F_cont α β).comp (hZ_cont.comp (continuous_const.prodMk continuous_id))))
      have hf_deriv : ∀ y, HasDerivAt (fun t => f (Function.update y r t)) (f' y) (y r) := by
        intro y
        have hγ : HasDerivAt (fun t => Z θ (x, Function.update y r t))
            (fun β => Real.sin θ * b β r) (y r) := by
          rw [hasDerivAt_pi]; intro β
          have hsum_d : HasDerivAt (fun t => ∑ s : Fin NY, b β s * Function.update y r t s) (b β r) (y r) := by
            have h1 := HasDerivAt.fun_sum (u := Finset.univ)
              (A := fun s t => b β s * Function.update y r t s)
              (A' := fun s => if s = r then b β s else 0) (x := y r) fun s _ => by
                by_cases hsr : s = r
                · subst hsr
                  have heq : (fun t => b β s * Function.update y s t s) = fun t => b β s * t := by
                    funext t; simp
                  rw [heq, if_pos rfl]
                  simpa using (hasDerivAt_id (y s)).const_mul (b β s)
                · have heq : (fun t => b β s * Function.update y r t s) = fun _ => b β s * y s := by
                    funext t; simp [Function.update_of_ne hsr]
                  rw [heq, if_neg hsr]
                  exact hasDerivAt_const (y r) _
            simpa [Finset.sum_ite_eq'] using h1
          have h2 := (hsum_d.const_mul (Real.sin θ)).const_add (Real.cos θ * X x β)
          simpa [Z, Y] using h2
        have hfd' : HasFDerivAt (fun w => dF w α) (gradCLM fun β => d2F (Z θ (x, y)) α β)
            (Z θ (x, Function.update y r (y r))) := by
          rw [Function.update_eq_self]; exact hdF_fd α (Z θ (x, y))
        have hcomp := hfd'.comp_hasDerivAt (y r) hγ
        refine (show HasDerivAt (fun t => f (Function.update y r t)) _ (y r) from hcomp).congr_deriv ?_
        simp only [gradCLM_apply, f', Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      exact integral_coord_mul_stdGauss r hf_cont.aestronglyMeasurable hf'_cont.aestronglyMeasurable
        hf_deriv
        ⟨C1, fun y => (hdF_bdd _ α).trans (by nlinarith [norm₂_nonneg y])⟩
        ⟨∑ β : Fin M, |b β r| * C2, fun y => by
          have h1 : |f' y| ≤ ∑ β : Fin M, |b β r| * C2 := by
            simp only [f', abs_mul]
            calc |Real.sin θ| * |∑ β, b β r * d2F (Z θ (x, y)) α β|
                ≤ 1 * ∑ β, |b β r * d2F (Z θ (x, y)) α β| :=
                  mul_le_mul (Real.abs_sin_le_one θ) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
              _ = ∑ β, |b β r| * |d2F (Z θ (x, y)) α β| := by rw [one_mul]; simp_rw [abs_mul]
              _ ≤ ∑ β, |b β r| * C2 := Finset.sum_le_sum fun β _ =>
                  mul_le_mul_of_nonneg_left (hd2F_bdd _ α β) (abs_nonneg _)
          have hnn : 0 ≤ ∑ β : Fin M, |b β r| * C2 := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hC2
          nlinarith [norm₂_nonneg y]⟩
    simp_rw [hslice]
    have hint_r : Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) =>
        Real.sin θ * ∑ β : Fin M, b β r * d2F (Z θ p) α β) ((stdGauss NX).prod (stdGauss NY)) :=
      (integrable_finsetSum _ fun β _ => (hd2_int α β).const_mul (b β r)).const_mul (Real.sin θ)
    rw [← integral_prod _ hint_r, integral_const_mul,
      integral_finsetSum _ fun β _ => (hd2_int α β).const_mul (b β r)]
    congr 1; refine Finset.sum_congr rfl fun β _ => integral_const_mul _ _
  -- Combine all coordinate IBP terms!
  have hterm_int_α : ∀ α : Fin M,
      Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) =>
        dF (Z θ p) α * (-Real.sin θ * X p.1 α + Real.cos θ * Y p.2 α)) ((stdGauss NX).prod (stdGauss NY)) := by
    intro α
    refine (((hX_int α).add (hY_int α)).const_mul C1).mono'
      (((hdF_cont α).comp hZ_cont).mul
        ((continuous_const.mul ((continuous_apply α).comp (hX_cont.comp continuous_fst))).add
          (continuous_const.mul ((continuous_apply α).comp (hY_cont.comp continuous_snd))))).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul]
    have hsc : |-Real.sin θ * X p.1 α + Real.cos θ * Y p.2 α| ≤ |X p.1 α| + |Y p.2 α| := by
      calc |-Real.sin θ * X p.1 α + Real.cos θ * Y p.2 α|
          ≤ |-Real.sin θ * X p.1 α| + |Real.cos θ * Y p.2 α| := abs_add_le _ _
        _ = |Real.sin θ| * |X p.1 α| + |Real.cos θ| * |Y p.2 α| := by simp [abs_mul]
        _ ≤ 1 * |X p.1 α| + 1 * |Y p.2 α| :=
            add_le_add (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
        _ = |X p.1 α| + |Y p.2 α| := by ring
    exact mul_le_mul (hdF_bdd _ α) hsc (abs_nonneg _) hC1
  rw [integral_finsetSum _ fun α _ => hterm_int_α α, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsplit : (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) =>
      dF (Z θ p) α * (-Real.sin θ * X p.1 α + Real.cos θ * Y p.2 α)) =
      fun p => (-Real.sin θ * ∑ r : Fin NX, a α r * (p.1 r * dF (Z θ p) α)) +
        (Real.cos θ * ∑ r : Fin NY, b α r * (p.2 r * dF (Z θ p) α)) := by
    ext p
    dsimp only [X, Y]
    rw [mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => by ring
  have hint_px : ∀ r : Fin NX, Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) =>
      a α r * (p.1 r * dF (Z θ p) α)) ((stdGauss NX).prod (stdGauss NY)) := by
    intro r
    refine ((((integrable_coord_stdGauss r).norm.comp_fst (μ := stdGauss NX) (ν := stdGauss NY)).const_mul C1).mono'
      (((continuous_apply r).comp continuous_fst).mul ((hdF_cont α).comp hZ_cont)).aestronglyMeasurable ?_).const_mul (a α r)
    filter_upwards with p
    change |p.1 r * dF (Z θ p) α| ≤ C1 * |p.1 r|
    rw [abs_mul, mul_comm C1]
    exact mul_le_mul_of_nonneg_left (hdF_bdd _ α) (abs_nonneg _)
  have hint_py : ∀ r : Fin NY, Integrable (fun p : (Fin NX → ℝ) × (Fin NY → ℝ) =>
      b α r * (p.2 r * dF (Z θ p) α)) ((stdGauss NX).prod (stdGauss NY)) := by
    intro r
    refine ((((integrable_coord_stdGauss r).norm.comp_snd (μ := stdGauss NX) (ν := stdGauss NY)).const_mul C1).mono'
      (((continuous_apply r).comp continuous_snd).mul ((hdF_cont α).comp hZ_cont)).aestronglyMeasurable ?_).const_mul (b α r)
    filter_upwards with p
    change |p.2 r * dF (Z θ p) α| ≤ C1 * |p.2 r|
    rw [abs_mul, mul_comm C1]
    exact mul_le_mul_of_nonneg_left (hdF_bdd _ α) (abs_nonneg _)
  rw [hsplit,
    integral_add ((integrable_finsetSum _ fun r _ => hint_px r).const_mul _)
      ((integrable_finsetSum _ fun r _ => hint_py r).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun r _ => hint_px r, integral_finsetSum _ fun r _ => hint_py r]
  simp_rw [integral_const_mul, hIBP_X, hIBP_Y]
  -- Swap sums over `r` and `β`!
  set D : Fin M → ℝ := fun β => ∫ p, d2F (Z θ p) α β ∂((stdGauss NX).prod (stdGauss NY))
  have h1 : ∑ r : Fin NX, a α r * (Real.cos θ * ∑ β : Fin M, a β r * D β) =
      Real.cos θ * ∑ β : Fin M, (∑ r : Fin NX, a α r * a β r) * D β := by
    simp_rw [mul_left_comm (a α _) (Real.cos θ), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun r _ => by ring
  have h2 : ∑ r : Fin NY, b α r * (Real.sin θ * ∑ β : Fin M, b β r * D β) =
      Real.sin θ * ∑ β : Fin M, (∑ r : Fin NY, b α r * b β r) * D β := by
    simp_rw [mul_left_comm (b α _) (Real.sin θ), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun r _ => by ring
  rw [h1, h2]
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
  ring

/-- Kahane comparison (upper bound): if `(covY - covX) * d2F ≥ 0` everywhere, then `E[F(X)] ≤ E[F(Y)]`. -/
theorem kahane_le {NX NY M : ℕ}
    (a : Fin M → Fin NX → ℝ) (b : Fin M → Fin NY → ℝ)
    {F : (Fin M → ℝ) → ℝ} {dF : (Fin M → ℝ) → Fin M → ℝ}
    {d2F : (Fin M → ℝ) → Fin M → Fin M → ℝ}
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hdF_cont : ∀ α, Continuous (fun z => dF z α))
    (hd2F_cont : ∀ α β, Continuous (fun z => d2F z α β))
    (hdF_bdd : ∀ z α, |dF z α| ≤ C1)
    (hd2F_bdd : ∀ z α β, |d2F z α β| ≤ C2)
    (hF_fd : ∀ z, HasFDerivAt F (gradCLM (dF z)) z)
    (hdF_fd : ∀ α z, HasFDerivAt (fun w => dF w α) (gradCLM (fun β => d2F z α β)) z)
    (hsign : ∀ z α β, 0 ≤ ((∑ r, b α r * b β r) - (∑ r, a α r * a β r)) * d2F z α β) :
    ∫ w : Fin NX → ℝ, F (fun α => ∑ r, a α r * w r) ∂(stdGauss NX) ≤
      ∫ w : Fin NY → ℝ, F (fun α => ∑ r, b α r * w r) ∂(stdGauss NY) := by
  let ψ : ℝ → ℝ := fun φ => ∫ p : (Fin NX → ℝ) × (Fin NY → ℝ),
    F (fun α => Real.cos φ * (∑ r, a α r * p.1 r) + Real.sin φ * (∑ r, b α r * p.2 r))
    ∂((stdGauss NX).prod (stdGauss NY))
  have hderiv : ∀ θ, HasDerivAt ψ _ θ :=
    fun θ => kahane_hasDerivAt a b hC1 hC2 hdF_cont hd2F_cont hdF_bdd hd2F_bdd hF_fd hdF_fd θ
  have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt).continuousOn
    · exact fun θ _ => (hderiv θ).differentiableAt.differentiableWithinAt
    · intro θ hθ
      have hθcc := interior_subset hθ
      rw [(hderiv θ).deriv]
      have hsc : 0 ≤ Real.sin θ * Real.cos θ :=
        mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθcc.1, by linarith [hθcc.2, Real.pi_pos]⟩)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθcc.1, Real.pi_pos], hθcc.2⟩)
      refine mul_nonneg hsc (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => ?_)
      rw [← integral_const_mul]
      exact integral_nonneg fun p => hsign _ α β
  have h0_le : ψ 0 ≤ ψ (Real.pi / 2) :=
    hmono (Set.left_mem_Icc.mpr (by positivity)) (Set.right_mem_Icc.mpr (by positivity)) (by positivity)
  have hψ0 : ψ 0 = ∫ w : Fin NX → ℝ, F (fun α => ∑ r, a α r * w r) ∂(stdGauss NX) := by
    simp only [ψ, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
    exact integral_prod_fst' (fun w : Fin NX → ℝ => F fun α => ∑ r, a α r * w r)
  have hψpi : ψ (Real.pi / 2) = ∫ w : Fin NY → ℝ, F (fun α => ∑ r, b α r * w r) ∂(stdGauss NY) := by
    simp only [ψ, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add]
    exact integral_prod_snd' (fun w : Fin NY → ℝ => F fun α => ∑ r, b α r * w r)
  linarith

/-- Kahane comparison (lower bound): if `(covY - covX) * d2F ≤ 0` everywhere, then `E[F(Y)] ≤ E[F(X)]`. -/
theorem kahane_ge {NX NY M : ℕ}
    (a : Fin M → Fin NX → ℝ) (b : Fin M → Fin NY → ℝ)
    {F : (Fin M → ℝ) → ℝ} {dF : (Fin M → ℝ) → Fin M → ℝ}
    {d2F : (Fin M → ℝ) → Fin M → Fin M → ℝ}
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hdF_cont : ∀ α, Continuous (fun z => dF z α))
    (hd2F_cont : ∀ α β, Continuous (fun z => d2F z α β))
    (hdF_bdd : ∀ z α, |dF z α| ≤ C1)
    (hd2F_bdd : ∀ z α β, |d2F z α β| ≤ C2)
    (hF_fd : ∀ z, HasFDerivAt F (gradCLM (dF z)) z)
    (hdF_fd : ∀ α z, HasFDerivAt (fun w => dF w α) (gradCLM (fun β => d2F z α β)) z)
    (hsign : ∀ z α β, ((∑ r, b α r * b β r) - (∑ r, a α r * a β r)) * d2F z α β ≤ 0) :
    ∫ w : Fin NY → ℝ, F (fun α => ∑ r, b α r * w r) ∂(stdGauss NY) ≤
      ∫ w : Fin NX → ℝ, F (fun α => ∑ r, a α r * w r) ∂(stdGauss NX) := by
  have hneg := kahane_le a b hC1 hC2
    (F := fun z => -F z) (dF := fun z α => -dF z α) (d2F := fun z α β => -d2F z α β)
    (fun α => (hdF_cont α).neg) (fun α β => (hd2F_cont α β).neg)
    (fun z α => by simpa using hdF_bdd z α) (fun z α β => by simpa using hd2F_bdd z α β)
    (fun z => (hF_fd z).neg.congr_fderiv (by ext w; simp [gradCLM_apply, Finset.sum_neg_distrib]))
    (fun α z => (hdF_fd α z).neg.congr_fderiv (by ext w; simp [gradCLM_apply, Finset.sum_neg_distrib]))
    (fun z α β => by linarith [hsign z α β])
  simp only [integral_neg] at hneg
  linarith

/-! ### Part 2: Smooth Max & Smooth Min-Max Approximations -/

private lemma hasFDerivAt_inv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {z : E} (hf : HasFDerivAt f f' z) (hz : f z ≠ 0) :
    HasFDerivAt (fun w => (f w)⁻¹) ((-(f z ^ 2)⁻¹) • f') z :=
  ((hasDerivAt_inv hz).comp_hasFDerivAt z hf).congr_fderiv
    (by ext w; simp [smul_eq_mul])

private lemma hasFDerivAt_div' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {z : E} (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z)
    (hz : g z ≠ 0) :
    HasFDerivAt (fun w => f w / g w) (((g z)⁻¹ • f') - ((f z / g z ^ 2) • g')) z := by
  have heq : (f * fun w => (g w)⁻¹) = fun w => f w / g w := by
    funext w; exact (div_eq_mul_inv _ _).symm
  have h := hf.mul (hasFDerivAt_inv' hg hz)
  rw [heq] at h
  refine h.congr_fderiv ?_
  ext w; simp [smul_eq_mul, div_eq_mul_inv]; ring

/-- Log-sum-exp smooth approximation of `max_α z_α`. -/
noncomputable def smoothMax {M : ℕ} (β : ℝ) (z : Fin M → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ α : Fin M, Real.exp (β * z α))

lemma smoothMax_bounds {M : ℕ} (hM : 0 < M) {β : ℝ} (hβ : 0 < β) (z : Fin M → ℝ) :
    (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ z) ≤ smoothMax β z ∧
    smoothMax β z ≤ (Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ z) + Real.log M / β := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  set m : ℝ := Finset.univ.sup' hne z
  have hsum_pos : 0 < ∑ α : Fin M, Real.exp (β * z α) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) hne
  constructor
  · obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_sup' hne z
    have hle : Real.exp (β * m) ≤ ∑ α : Fin M, Real.exp (β * z α) := by
      change Real.exp (β * Finset.univ.sup' hne z) ≤ _
      rw [hα₀]
      exact Finset.single_le_sum (f := fun α => Real.exp (β * z α))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ α₀)
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    unfold smoothMax
    have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at this
  · have hle : ∑ α : Fin M, Real.exp (β * z α) ≤ (M : ℝ) * Real.exp (β * m) := by
      calc ∑ α : Fin M, Real.exp (β * z α)
          ≤ ∑ _α : Fin M, Real.exp (β * m) := Finset.sum_le_sum fun α _ =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.le_sup' z (Finset.mem_univ α)) hβ.le)
        _ = (M : ℝ) * Real.exp (β * m) := by simp
    have hlog := Real.log_le_log hsum_pos hle
    rw [Real.log_mul (Nat.cast_ne_zero.mpr hM.ne') (Real.exp_pos _).ne', Real.log_exp] at hlog
    unfold smoothMax
    have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at this
    linarith [div_eq_inv_mul (Real.log M) β]

lemma smoothMax_derivs {M : ℕ} (hM : 0 < M) {β : ℝ} (hβ : 0 < β) :
    let p : (Fin M → ℝ) → Fin M → ℝ := fun z α =>
      Real.exp (β * z α) / ∑ γ : Fin M, Real.exp (β * z γ)
    let d2 : (Fin M → ℝ) → Fin M → Fin M → ℝ := fun z α α' =>
      β * ((if α = α' then p z α else 0) - p z α * p z α')
    (∀ α, Continuous (fun z => p z α)) ∧
    (∀ α α', Continuous (fun z => d2 z α α')) ∧
    (∀ z α, |p z α| ≤ 1) ∧
    (∀ z α α', |d2 z α α'| ≤ β) ∧
    (∀ z α α', α ≠ α' → d2 z α α' ≤ 0) ∧
    (∀ z, HasFDerivAt (smoothMax β) (gradCLM (p z)) z) ∧
    (∀ α z, HasFDerivAt (fun w => p w α) (gradCLM (fun α' => d2 z α α')) z) := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let S : (Fin M → ℝ) → ℝ := fun z => ∑ γ : Fin M, Real.exp (β * z γ)
  have hS_pos : ∀ z, 0 < S z := fun z => Finset.sum_pos (fun _ _ => Real.exp_pos _) hne
  have hS_cont : Continuous S := continuous_finsetSum _ fun γ _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply γ))
  let p : (Fin M → ℝ) → Fin M → ℝ := fun z α => Real.exp (β * z α) / S z
  let d2 : (Fin M → ℝ) → Fin M → Fin M → ℝ := fun z α α' =>
    β * ((if α = α' then p z α else 0) - p z α * p z α')
  have hp_cont : ∀ α, Continuous (fun z => p z α) := fun α =>
    (Real.continuous_exp.comp (continuous_const.mul (continuous_apply α))).div hS_cont fun z => (hS_pos z).ne'
  have hp_mem : ∀ z α, 0 ≤ p z α ∧ p z α ≤ 1 := by
    intro z α
    refine ⟨div_nonneg (Real.exp_pos _).le (hS_pos z).le, (div_le_one (hS_pos z)).mpr ?_⟩
    exact Finset.single_le_sum (f := fun γ => Real.exp (β * z γ))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ α)
  have hS_fd : ∀ z, HasFDerivAt S (gradCLM (fun γ => β * Real.exp (β * z γ))) z := by
    intro z
    have hterm : ∀ γ : Fin M, HasFDerivAt (fun w : Fin M → ℝ => Real.exp (β * w γ))
        ((β * Real.exp (β * z γ)) • ContinuousLinearMap.proj (R := ℝ) γ) z := by
      intro γ
      have h1 : HasFDerivAt (fun w : Fin M → ℝ => β * w γ)
          (β • ContinuousLinearMap.proj (R := ℝ) γ) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) γ).hasFDerivAt).const_mul β
      refine h1.exp.congr_fderiv ?_
      ext w; simp [smul_eq_mul]; ring
    exact HasFDerivAt.fun_sum fun γ _ => hterm γ
  refine ⟨hp_cont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α α'
    by_cases h : α = α'
    · subst h; simp only [↓reduceIte]
      exact continuous_const.mul ((hp_cont α).sub ((hp_cont α).mul (hp_cont α)))
    · simp only [if_neg h, zero_sub]
      exact continuous_const.mul (((hp_cont α).mul (hp_cont α')).neg)
  · intro z α
    rw [abs_of_nonneg (hp_mem z α).1]; exact (hp_mem z α).2
  · intro z α α'
    simp only [abs_mul, abs_of_pos hβ]
    have h1 := hp_mem z α
    have h2 := hp_mem z α'
    have hab : |(if α = α' then p z α else 0) - p z α * p z α'| ≤ 1 := by
      split_ifs
      · rw [abs_le]; constructor <;> nlinarith
      · rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg h1.1 h2.1)]; nlinarith
    nlinarith
  · intro z α α' hne'
    simp only [if_neg hne', zero_sub]
    have := mul_nonneg (hp_mem z α).1 (hp_mem z α').1
    nlinarith
  · intro z
    have h1 := ((hS_fd z).log (hS_pos z).ne').const_mul β⁻¹
    refine h1.congr_fderiv ?_
    ext w
    simp only [gradCLM_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    change β⁻¹ * ((S z)⁻¹ * (β * Real.exp (β * z γ) * w γ)) = Real.exp (β * z γ) / S z * w γ
    field_simp [hβ.ne', (hS_pos z).ne']
  · intro α z
    have hnum : HasFDerivAt (fun w : Fin M → ℝ => Real.exp (β * w α))
        ((β * Real.exp (β * z α)) • ContinuousLinearMap.proj (R := ℝ) α) z := by
      have h1 : HasFDerivAt (fun w : Fin M → ℝ => β * w α)
          (β • ContinuousLinearMap.proj (R := ℝ) α) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) α).hasFDerivAt).const_mul β
      refine h1.exp.congr_fderiv ?_
      ext w; simp [smul_eq_mul]; ring
    have hdiv := hasFDerivAt_div' hnum (hS_fd z) (hS_pos z).ne'
    refine hdiv.congr_fderiv ?_
    ext w
    simp only [gradCLM_apply, sub_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
    have hSz : S z ≠ 0 := (hS_pos z).ne'
    have hsum1 : ∑ x : Fin M, β * ((if α = x then Real.exp (β * z α) / S z else 0) -
        Real.exp (β * z α) / S z * (Real.exp (β * z x) / S z)) * w x =
        β * (Real.exp (β * z α) / S z) * w α -
        (Real.exp (β * z α) / S z ^ 2) * ∑ x : Fin M, β * Real.exp (β * z x) * w x := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · simp [mul_ite, ite_mul]
      · refine Finset.sum_congr rfl fun x _ => ?_; ring
    rw [hsum1]
    field_simp [hSz]

/-- Smooth min-max approximation of `min_{i : Fin a} max_{j : Fin b} z (i, j)`. -/
noncomputable def smoothMinMax (a b : ℕ) (β : ℝ) (z : Fin (a * b) → ℝ) : ℝ :=
  -(β⁻¹) * Real.log (∑ i : Fin a, (∑ j : Fin b, Real.exp (β * z (finProdFinEquiv (i, j))))⁻¹)

private noncomputable def mmVal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (z : Fin (a * b) → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, ha⟩, Finset.mem_univ _⟩ fun i =>
    Finset.univ.sup' ⟨⟨0, hb⟩, Finset.mem_univ _⟩ fun j => z (finProdFinEquiv (i, j))

lemma smoothMinMax_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {β : ℝ} (hβ : 0 < β)
    (z : Fin (a * b) → ℝ) :
    mmVal ha hb z - Real.log a / β ≤ smoothMinMax a b β z ∧
    smoothMinMax a b β z ≤ mmVal ha hb z + Real.log b / β := by
  have hneA : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hneB : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  let Mrow : Fin a → ℝ := fun i => Finset.univ.sup' hneB fun j => z (finProdFinEquiv (i, j))
  set mm : ℝ := mmVal ha hb z
  let S : Fin a → ℝ := fun i => ∑ j : Fin b, Real.exp (β * z (finProdFinEquiv (i, j)))
  have hS_pos : ∀ i, 0 < S i := fun i => Finset.sum_pos (fun _ _ => Real.exp_pos _) hneB
  have hS_bounds : ∀ i, Real.exp (β * Mrow i) ≤ S i ∧ S i ≤ (b : ℝ) * Real.exp (β * Mrow i) := by
    intro i
    constructor
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hneB fun j => z (finProdFinEquiv (i, j))
      rw [show Mrow i = z (finProdFinEquiv (i, j₀)) from hj₀]
      exact Finset.single_le_sum (f := fun j => Real.exp (β * z (finProdFinEquiv (i, j))))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j₀)
    · calc S i ≤ ∑ _j : Fin b, Real.exp (β * Mrow i) := Finset.sum_le_sum fun j _ =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j => z (finProdFinEquiv (i, j))) (Finset.mem_univ j)) hβ.le)
        _ = (b : ℝ) * Real.exp (β * Mrow i) := by simp
  let Z : ℝ := ∑ i : Fin a, (S i)⁻¹
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => inv_pos.mpr (hS_pos i)) hneA
  have hZ_lo : (b : ℝ)⁻¹ * Real.exp (-β * mm) ≤ Z := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hneA Mrow
    have h1 : ((b : ℝ) * Real.exp (β * Mrow i₀))⁻¹ ≤ (S i₀)⁻¹ :=
      inv_anti₀ (hS_pos i₀) (hS_bounds i₀).2
    have h2 : (S i₀)⁻¹ ≤ Z :=
      Finset.single_le_sum (f := fun i => (S i)⁻¹) (fun i _ => (inv_pos.mpr (hS_pos i)).le) (Finset.mem_univ i₀)
    have hrew : ((b : ℝ) * Real.exp (β * Mrow i₀))⁻¹ = (b : ℝ)⁻¹ * Real.exp (-β * mm) := by
      rw [mul_inv, ← Real.exp_neg, show Mrow i₀ = mm from hi₀.symm]; ring_nf
    linarith
  have hZ_hi : Z ≤ (a : ℝ) * Real.exp (-β * mm) := by
    calc Z ≤ ∑ _i : Fin a, Real.exp (-β * mm) := Finset.sum_le_sum fun i _ => by
            have h1 : (S i)⁻¹ ≤ (Real.exp (β * Mrow i))⁻¹ := inv_anti₀ (Real.exp_pos _) (hS_bounds i).1
            have h2 : (Real.exp (β * Mrow i))⁻¹ = Real.exp (-β * Mrow i) := by rw [← Real.exp_neg]; ring_nf
            have h3 : Real.exp (-β * Mrow i) ≤ Real.exp (-β * mm) :=
              Real.exp_le_exp.mpr (by
                have : mm ≤ Mrow i := Finset.inf'_le Mrow (Finset.mem_univ i)
                nlinarith)
            linarith
      _ = (a : ℝ) * Real.exp (-β * mm) := by simp
  constructor
  · have hlog := Real.log_le_log hZ_pos hZ_hi
    rw [Real.log_mul (Nat.cast_ne_zero.mpr ha.ne') (Real.exp_pos _).ne', Real.log_exp] at hlog
    unfold smoothMinMax
    change mm - Real.log a / β ≤ -(β⁻¹) * Real.log Z
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    rw [mul_add] at hmul
    have hcancel : β⁻¹ * (-β * mm) = -mm := by field_simp [hβ.ne']
    rw [hcancel] at hmul
    have hdiv : β⁻¹ * Real.log a = Real.log a / β := by ring
    linarith
  · have hlog := Real.log_le_log (by positivity) hZ_lo
    rw [Real.log_mul (inv_ne_zero (Nat.cast_ne_zero.mpr hb.ne')) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp] at hlog
    unfold smoothMinMax
    change -(β⁻¹) * Real.log Z ≤ mm + Real.log b / β
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    rw [mul_add] at hmul
    have hcancel : β⁻¹ * (-β * mm) = -mm := by field_simp [hβ.ne']
    rw [hcancel] at hmul
    have hdiv : β⁻¹ * (-Real.log b) = -(Real.log b / β) := by ring
    linarith

private noncomputable def smmRowSum (a b : ℕ) (β : ℝ) (z : Fin (a * b) → ℝ) (i : Fin a) : ℝ :=
  ∑ j : Fin b, Real.exp (β * z (finProdFinEquiv (i, j)))

private noncomputable def smmZ (a b : ℕ) (β : ℝ) (z : Fin (a * b) → ℝ) : ℝ :=
  ∑ i : Fin a, (smmRowSum a b β z i)⁻¹

private noncomputable def smmQ (a b : ℕ) (β : ℝ) (z : Fin (a * b) → ℝ) (i : Fin a) : ℝ :=
  (smmRowSum a b β z i)⁻¹ / smmZ a b β z

private noncomputable def smmR (a b : ℕ) (β : ℝ) (z : Fin (a * b) → ℝ) (i : Fin a) (j : Fin b) : ℝ :=
  Real.exp (β * z (finProdFinEquiv (i, j))) / smmRowSum a b β z i

private noncomputable def smmGrad (a b : ℕ) (β : ℝ) (z : Fin (a * b) → ℝ) (α : Fin (a * b)) : ℝ :=
  let p := finProdFinEquiv.symm α
  smmQ a b β z p.1 * smmR a b β z p.1 p.2

private noncomputable def smmHess (a b : ℕ) (β : ℝ) (z : Fin (a * b) → ℝ) (α α' : Fin (a * b)) : ℝ :=
  let p := finProdFinEquiv.symm α
  let p' := finProdFinEquiv.symm α'
  if p.1 = p'.1 then
    β * smmQ a b β z p.1 * ((smmQ a b β z p.1 - 1) * smmR a b β z p.1 p.2 * smmR a b β z p'.1 p'.2 +
      ((if p.2 = p'.2 then smmR a b β z p.1 p.2 else 0) - smmR a b β z p.1 p.2 * smmR a b β z p'.1 p'.2))
  else
    β * smmQ a b β z p.1 * smmQ a b β z p'.1 * smmR a b β z p.1 p.2 * smmR a b β z p'.1 p'.2

lemma smoothMinMax_derivs {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {β : ℝ} (hβ : 0 < β) :
    (∀ α, Continuous (fun z => smmGrad a b β z α)) ∧
    (∀ α α', Continuous (fun z => smmHess a b β z α α')) ∧
    (∀ z α, |smmGrad a b β z α| ≤ 1) ∧
    (∀ z α α', |smmHess a b β z α α'| ≤ 2 * β) ∧
    (∀ z α α', (finProdFinEquiv.symm α).1 ≠ (finProdFinEquiv.symm α').1 → 0 ≤ smmHess a b β z α α') ∧
    (∀ z, HasFDerivAt (smoothMinMax a b β) (gradCLM (smmGrad a b β z)) z) ∧
    (∀ α z, HasFDerivAt (fun w => smmGrad a b β w α) (gradCLM (fun α' => smmHess a b β z α α')) z) := by
  have hneA : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hneB : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  let S := smmRowSum a b β
  let Z := smmZ a b β
  let q := smmQ a b β
  let r := smmR a b β
  let dF := smmGrad a b β
  let d2F := smmHess a b β
  have hS_pos : ∀ z i, 0 < S z i := fun z i => Finset.sum_pos (fun _ _ => Real.exp_pos _) hneB
  have hZ_pos : ∀ z, 0 < Z z := fun z => Finset.sum_pos (fun i _ => inv_pos.mpr (hS_pos z i)) hneA
  have hS_cont : ∀ i, Continuous (fun z => S z i) := fun i =>
    continuous_finsetSum _ fun j _ => Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))
  have hZ_cont : Continuous Z :=
    continuous_finsetSum _ fun i _ => (hS_cont i).inv₀ fun z => (hS_pos z i).ne'
  have hq_cont : ∀ i, Continuous (fun z => q z i) := fun i =>
    ((hS_cont i).inv₀ fun z => (hS_pos z i).ne').div hZ_cont fun z => (hZ_pos z).ne'
  have hr_cont : ∀ i j, Continuous (fun z => r z i j) := fun i j =>
    (Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).div (hS_cont i) fun z => (hS_pos z i).ne'
  have hq_mem : ∀ z i, 0 ≤ q z i ∧ q z i ≤ 1 := by
    intro z i
    refine ⟨div_nonneg (inv_pos.mpr (hS_pos z i)).le (hZ_pos z).le, (div_le_one (hZ_pos z)).mpr ?_⟩
    exact Finset.single_le_sum (fun i' _ => (inv_pos.mpr (hS_pos z i')).le) (Finset.mem_univ i)
  have hr_mem : ∀ z i j, 0 ≤ r z i j ∧ r z i j ≤ 1 := by
    intro z i j
    refine ⟨div_nonneg (Real.exp_pos _).le (hS_pos z i).le, (div_le_one (hS_pos z i)).mpr ?_⟩
    exact Finset.single_le_sum (f := fun j' => Real.exp (β * z (finProdFinEquiv (i, j'))))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
  -- Fréchet derivatives of `S · i`, `Z`, `q · i`, `r · i j`!
  have hS_fd : ∀ i z, HasFDerivAt (fun w => S w i)
      (gradCLM (fun α' => if (finProdFinEquiv.symm α').1 = i then
        β * Real.exp (β * z α') else 0)) z := by
    intro i z
    have hterm : ∀ j : Fin b, HasFDerivAt (fun w : Fin (a * b) → ℝ => Real.exp (β * w (finProdFinEquiv (i, j))))
        ((β * Real.exp (β * z (finProdFinEquiv (i, j)))) •
          ContinuousLinearMap.proj (R := ℝ) (finProdFinEquiv (i, j))) z := by
      intro j
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (a * b) => ℝ)
        (finProdFinEquiv (i, j))).hasFDerivAt (x := z)).const_mul β
      refine h1.exp.congr_fderiv ?_
      ext w; simp [smul_eq_mul]; ring
    refine (HasFDerivAt.fun_sum fun j _ => hterm j).congr_fderiv ?_
    ext w
    simp only [gradCLM_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ite_mul, zero_mul]
    have hinner : ∀ x : Fin a, (∑ y : Fin b, if x = i then
        β * Real.exp (β * z (finProdFinEquiv (x, y))) * w (finProdFinEquiv (x, y)) else 0) =
        if x = i then ∑ y : Fin b, β * Real.exp (β * z (finProdFinEquiv (x, y))) * w (finProdFinEquiv (x, y)) else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [hinner]
    simp
  have hZ_fd : ∀ z, HasFDerivAt Z
      (gradCLM (fun α' =>
        (-(β * (S z (finProdFinEquiv.symm α').1)⁻¹ *
          r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2)))) z := by
    intro z
    have hinv_fd : ∀ i : Fin a, HasFDerivAt (fun w => (S w i)⁻¹)
        ((-(S z i ^ 2)⁻¹) • gradCLM (fun α' => if (finProdFinEquiv.symm α').1 = i then
          β * Real.exp (β * z α') else 0)) z := fun i =>
      hasFDerivAt_inv' (hS_fd i z) (hS_pos z i).ne'
    refine (HasFDerivAt.fun_sum fun i _ => hinv_fd i).congr_fderiv ?_
    ext w
    simp only [gradCLM_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α' _ => ?_
    have h1 : ∑ i : Fin a, -(S z i ^ 2)⁻¹ * ((if (finProdFinEquiv.symm α').1 = i then
        β * Real.exp (β * z α') else 0) * w α') =
        -(S z (finProdFinEquiv.symm α').1 ^ 2)⁻¹ * (β * Real.exp (β * z α') * w α') := by
      simp [mul_ite, ite_mul]
    rw [h1]
    have heq : finProdFinEquiv ((finProdFinEquiv.symm α').1, (finProdFinEquiv.symm α').2) = α' := by
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    simp only [r, smmR, heq]
    have hSp : smmRowSum a b β z (finProdFinEquiv.symm α').1 ≠ 0 := (hS_pos z _).ne'
    dsimp only [S]
    field_simp [hSp]
  have hq_fd : ∀ i z, HasFDerivAt (fun w => q w i)
      (gradCLM (fun α' =>
        let p' := finProdFinEquiv.symm α'
        β * q z i * (q z p'.1 - (if p'.1 = i then 1 else 0)) * r z p'.1 p'.2)) z := by
    intro i z
    have hinv_fd : HasFDerivAt (fun w => (S w i)⁻¹)
        ((-(S z i ^ 2)⁻¹) • gradCLM (fun α' => if (finProdFinEquiv.symm α').1 = i then
          β * Real.exp (β * z α') else 0)) z :=
      hasFDerivAt_inv' (hS_fd i z) (hS_pos z i).ne'
    have hdiv := hasFDerivAt_div' hinv_fd (hZ_fd z) (hZ_pos z).ne'
    refine hdiv.congr_fderiv ?_
    ext w
    simp only [gradCLM_apply, sub_apply, smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α' _ => ?_
    have hZp : smmZ a b β z ≠ 0 := (hZ_pos z).ne'
    have hSi : smmRowSum a b β z i ≠ 0 := (hS_pos z i).ne'
    have hSp : smmRowSum a b β z (finProdFinEquiv.symm α').1 ≠ 0 := (hS_pos z _).ne'
    have heq : finProdFinEquiv ((finProdFinEquiv.symm α').1, (finProdFinEquiv.symm α').2) = α' := by
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    simp only [q, smmQ, r, smmR, S, Z]
    rw [heq]
    by_cases h : (finProdFinEquiv.symm α').1 = i
    · simp only [h, ↓reduceIte]
      field_simp [hZp, hSi]; ring
    · simp only [if_neg h, sub_zero, zero_mul, mul_zero, zero_sub]
      field_simp [hZp, hSi, hSp]
  have hr_fd : ∀ i j z, HasFDerivAt (fun w => r w i j)
      (gradCLM (fun α' =>
        let p' := finProdFinEquiv.symm α'
        if p'.1 = i then β * ((if j = p'.2 then r z i j else 0) - r z i j * r z i p'.2) else 0)) z := by
    intro i j z
    have hnum : HasFDerivAt (fun w : Fin (a * b) → ℝ => Real.exp (β * w (finProdFinEquiv (i, j))))
        ((β * Real.exp (β * z (finProdFinEquiv (i, j)))) •
          ContinuousLinearMap.proj (R := ℝ) (finProdFinEquiv (i, j))) z := by
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (a * b) => ℝ)
        (finProdFinEquiv (i, j))).hasFDerivAt (x := z)).const_mul β
      refine h1.exp.congr_fderiv ?_
      ext w; simp [smul_eq_mul]; ring
    have hdiv := hasFDerivAt_div' hnum (hS_fd i z) (hS_pos z i).ne'
    refine hdiv.congr_fderiv ?_
    ext w
    simp only [gradCLM_apply, sub_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
    have hSi : S z i ≠ 0 := (hS_pos z i).ne'
    have hsum1 : ∑ x : Fin (a * b),
        (if (finProdFinEquiv.symm x).1 = i then
          β * ((if j = (finProdFinEquiv.symm x).2 then r z i j else 0) -
            r z i j * r z i (finProdFinEquiv.symm x).2) else 0) * w x =
        β * r z i j * w (finProdFinEquiv (i, j)) -
        r z i j * ∑ x : Fin (a * b),
          (if (finProdFinEquiv.symm x).1 = i then β * Real.exp (β * z x) / S z i else 0) * w x := by
      have hterm : ∀ x : Fin (a * b),
          (if (finProdFinEquiv.symm x).1 = i then
            β * ((if j = (finProdFinEquiv.symm x).2 then r z i j else 0) -
              r z i j * r z i (finProdFinEquiv.symm x).2) else 0) * w x =
          (if x = finProdFinEquiv (i, j) then β * r z i j * w x else 0) -
          r z i j * ((if (finProdFinEquiv.symm x).1 = i then β * Real.exp (β * z x) / S z i else 0) * w x) := by
        intro x
        by_cases h1 : (finProdFinEquiv.symm x).1 = i
        · by_cases h2 : j = (finProdFinEquiv.symm x).2
          · have hx : x = finProdFinEquiv (i, j) := by
              rw [← Equiv.apply_symm_apply finProdFinEquiv x, ← Prod.mk.eta (p := finProdFinEquiv.symm x), h1, ← h2]
            subst hx
            simp only [Equiv.symm_apply_apply, ↓reduceIte, r, smmR]; ring
          · have hx : x ≠ finProdFinEquiv (i, j) := by
              intro heq; apply h2; have := congr_arg (fun t => (finProdFinEquiv.symm t).2) heq
              simpa using this.symm
            have hpair : finProdFinEquiv (i, (finProdFinEquiv.symm x).2) = x := by
              rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]
            rw [if_pos h1, if_pos h1, if_neg h2, if_neg hx]
            simp only [zero_sub, r, smmR, hpair]; ring
        · have hx : x ≠ finProdFinEquiv (i, j) := by
            intro heq; apply h1; have := congr_arg (fun t => (finProdFinEquiv.symm t).1) heq
            simpa using this
          simp only [if_neg h1, if_neg hx, zero_mul, mul_zero, sub_self]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
      simp
    rw [hsum1]
    have hsum2 : ∑ x : Fin (a * b),
        (if (finProdFinEquiv.symm x).1 = i then β * Real.exp (β * z x) / S z i else 0) * w x =
        (∑ x : Fin (a * b), (if (finProdFinEquiv.symm x).1 = i then β * Real.exp (β * z x) else 0) * w x) / S z i := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hsum2]
    have hSi' : smmRowSum a b β z i ≠ 0 := hSi
    simp only [r, smmR, S]
    field_simp [hSi']
  -- Assemble all 7 goals!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    exact (hq_cont _).mul (hr_cont _ _)
  · intro α α'
    dsimp only [smmHess]
    split_ifs
    · exact (continuous_const.mul (hq_cont _)).mul
        (((((hq_cont _).sub continuous_const).mul (hr_cont _ _)).mul (hr_cont _ _)).add
          ((hr_cont _ _).sub ((hr_cont _ _).mul (hr_cont _ _))))
    · exact (continuous_const.mul (hq_cont _)).mul
        (((((hq_cont _).sub continuous_const).mul (hr_cont _ _)).mul (hr_cont _ _)).add
          (continuous_const.sub ((hr_cont _ _).mul (hr_cont _ _))))
    · exact ((((continuous_const.mul (hq_cont _)).mul (hq_cont _)).mul (hr_cont _ _)).mul (hr_cont _ _))
  · intro z α
    have hq1 := hq_mem z (finProdFinEquiv.symm α).1
    have hr1 := hr_mem z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2
    dsimp only [smmGrad]
    rw [abs_of_nonneg (mul_nonneg hq1.1 hr1.1)]
    nlinarith
  · intro z α α'
    have hq1 := hq_mem z (finProdFinEquiv.symm α).1
    have hq2 := hq_mem z (finProdFinEquiv.symm α').1
    have hr1 := hr_mem z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2
    have hr2 := hr_mem z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2
    dsimp only [smmHess]
    split_ifs with h1 h2
    · rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg hq1.1]
      have hmid : |(q z (finProdFinEquiv.symm α).1 - 1) * r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
          r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 +
          (r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 -
            r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
            r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2)| ≤ 2 := by
        have hrr : 0 ≤ r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
            r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 ∧
            r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
            r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 ≤ 1 :=
          ⟨mul_nonneg hr1.1 hr2.1, by nlinarith⟩
        rw [abs_le]; constructor <;> nlinarith
      dsimp only [q, r] at hmid hq1 ⊢
      have hbq : β * smmQ a b β z (finProdFinEquiv.symm α).1 ≤ β := by nlinarith
      have hbq0 : 0 ≤ β * smmQ a b β z (finProdFinEquiv.symm α).1 := mul_nonneg hβ.le hq1.1
      nlinarith [abs_nonneg ((smmQ a b β z (finProdFinEquiv.symm α).1 - 1) *
        smmR a b β z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
        smmR a b β z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 +
        (smmR a b β z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 -
          smmR a b β z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
          smmR a b β z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2))]
    · rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg hq1.1]
      have hmid : |(q z (finProdFinEquiv.symm α).1 - 1) * r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
          r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 +
          (0 - r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
            r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2)| ≤ 2 := by
        have hrr : 0 ≤ r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
            r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 ∧
            r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
            r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 ≤ 1 :=
          ⟨mul_nonneg hr1.1 hr2.1, by nlinarith⟩
        rw [abs_le]; constructor <;> nlinarith
      dsimp only [q, r] at hmid hq1 ⊢
      have hbq : β * smmQ a b β z (finProdFinEquiv.symm α).1 ≤ β := by nlinarith
      have hbq0 : 0 ≤ β * smmQ a b β z (finProdFinEquiv.symm α).1 := mul_nonneg hβ.le hq1.1
      nlinarith [abs_nonneg ((smmQ a b β z (finProdFinEquiv.symm α).1 - 1) *
        smmR a b β z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
        smmR a b β z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 +
        (0 - smmR a b β z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
          smmR a b β z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2))]
    · have hnn : 0 ≤ β * q z (finProdFinEquiv.symm α).1 * q z (finProdFinEquiv.symm α').1 *
          r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
          r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ.le hq1.1) hq2.1) hr1.1) hr2.1
      rw [abs_of_nonneg hnn]
      have hprod : q z (finProdFinEquiv.symm α).1 * q z (finProdFinEquiv.symm α').1 *
          r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
          r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 ≤ 1 := by
        have h12 : q z (finProdFinEquiv.symm α).1 * q z (finProdFinEquiv.symm α').1 ≤ 1 := by nlinarith
        have h34 : r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
            r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 ≤ 1 := by nlinarith
        have h12nn : 0 ≤ q z (finProdFinEquiv.symm α).1 * q z (finProdFinEquiv.symm α').1 :=
          mul_nonneg hq1.1 hq2.1
        have h34nn : 0 ≤ r z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 *
            r z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 :=
          mul_nonneg hr1.1 hr2.1
        nlinarith
      nlinarith
  · intro z α α' hne'
    dsimp only [smmHess]
    rw [if_neg hne']
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ.le (hq_mem z _).1) (hq_mem z _).1)
      (hr_mem z _ _).1) (hr_mem z _ _).1
  · intro z
    have h1 := ((hZ_fd z).log (hZ_pos z).ne').const_mul (-(β⁻¹))
    refine h1.congr_fderiv ?_
    ext w
    simp only [gradCLM_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ => ?_
    dsimp only [smmGrad, smmQ, S, Z, r]
    have hZp : smmZ a b β z ≠ 0 := (hZ_pos z).ne'
    field_simp [hβ.ne', hZp]
  · intro α z
    have hmul := (hq_fd (finProdFinEquiv.symm α).1 z).mul
      (hr_fd (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α).2 z)
    refine hmul.congr_fderiv ?_
    ext w
    simp only [gradCLM_apply, add_apply, smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α' _ => ?_
    dsimp only [smmHess, q, r]
    by_cases h : (finProdFinEquiv.symm α).1 = (finProdFinEquiv.symm α').1
    · have h' : (finProdFinEquiv.symm α').1 = (finProdFinEquiv.symm α).1 := h.symm
      rw [if_pos h, if_pos h', if_pos h']
      have hreq : smmR a b β z (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm α').2 =
          smmR a b β z (finProdFinEquiv.symm α').1 (finProdFinEquiv.symm α').2 := by rw [h']
      have hqeq : smmQ a b β z (finProdFinEquiv.symm α').1 =
          smmQ a b β z (finProdFinEquiv.symm α).1 := by rw [h']
      rw [hreq, hqeq]
      ring
    · have h' : (finProdFinEquiv.symm α').1 ≠ (finProdFinEquiv.symm α).1 := Ne.symm h
      simp only [if_neg h, if_neg h']
      ring

/-! ### Part 3: Finite Gordon Upper & Lower Bounds -/

private def gordonAVec {k n a b : ℕ} (u : Fin a → Fin k → ℝ) (v : Fin b → Fin n → ℝ)
    (α : Fin (a * b)) (s : Fin (k * n + 1)) : ℝ :=
  let p := finProdFinEquiv.symm α
  if hs : s.1 < k * n then
    let rc := finProdFinEquiv.symm ⟨s.1, hs⟩
    u p.1 rc.1 * v p.2 rc.2
  else 1

private def gordonBVec {k n a b : ℕ} (u : Fin a → Fin k → ℝ) (v : Fin b → Fin n → ℝ)
    (α : Fin (a * b)) (s : Fin (k + n)) : ℝ :=
  let p := finProdFinEquiv.symm α
  if hs : s.1 < k then u p.1 ⟨s.1, hs⟩
  else v p.2 ⟨s.1 - k, by omega⟩

private lemma gordon_cov_diff {k n a b : ℕ} (u : Fin a → Fin k → ℝ) (v : Fin b → Fin n → ℝ)
    (α β : Fin (a * b)) :
    (∑ s : Fin (k + n), gordonBVec u v α s * gordonBVec u v β s) -
      (∑ s : Fin (k * n + 1), gordonAVec u v α s * gordonAVec u v β s) =
      -((1 - ∑ r : Fin k, u (finProdFinEquiv.symm α).1 r * u (finProdFinEquiv.symm β).1 r) *
        (1 - ∑ c : Fin n, v (finProdFinEquiv.symm α).2 c * v (finProdFinEquiv.symm β).2 c)) := by
  have hX : ∑ s : Fin (k * n + 1), gordonAVec u v α s * gordonAVec u v β s =
      (∑ r : Fin k, u (finProdFinEquiv.symm α).1 r * u (finProdFinEquiv.symm β).1 r) *
        (∑ c : Fin n, v (finProdFinEquiv.symm α).2 c * v (finProdFinEquiv.symm β).2 c) + 1 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : gordonAVec u v α (Fin.last (k * n)) * gordonAVec u v β (Fin.last (k * n)) = 1 := by
      simp [gordonAVec]
    rw [hlast]; congr 1
    have hcast : ∀ t : Fin (k * n), gordonAVec u v α t.castSucc * gordonAVec u v β t.castSucc =
        let rc := finProdFinEquiv.symm t
        (u (finProdFinEquiv.symm α).1 rc.1 * u (finProdFinEquiv.symm β).1 rc.1) *
          (v (finProdFinEquiv.symm α).2 rc.2 * v (finProdFinEquiv.symm β).2 rc.2) := by
      intro t; simp only [gordonAVec, Fin.val_castSucc, t.isLt, ↓reduceDIte, Fin.eta]; ring
    simp_rw [hcast]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  have hY : ∑ s : Fin (k + n), gordonBVec u v α s * gordonBVec u v β s =
      (∑ r : Fin k, u (finProdFinEquiv.symm α).1 r * u (finProdFinEquiv.symm β).1 r) +
        (∑ c : Fin n, v (finProdFinEquiv.symm α).2 c * v (finProdFinEquiv.symm β).2 c) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => by simp [gordonBVec]
    · refine Finset.sum_congr rfl fun c _ => by
        have hnot : ¬ (k + c.1 < k) := by omega
        simp [gordonBVec, hnot]
  rw [hX, hY]; ring

private lemma gordon_cov_nonpos {k n a b : ℕ} (u : Fin a → Fin k → ℝ) (v : Fin b → Fin n → ℝ)
    (hu : ∀ i, ∑ r : Fin k, u i r ^ 2 = 1) (hv : ∀ j, ∑ c : Fin n, v j c ^ 2 = 1)
    (α β : Fin (a * b)) :
    (∑ s : Fin (k + n), gordonBVec u v α s * gordonBVec u v β s) -
      (∑ s : Fin (k * n + 1), gordonAVec u v α s * gordonAVec u v β s) ≤ 0 := by
  rw [gordon_cov_diff]
  have h1 : ∑ r : Fin k, u (finProdFinEquiv.symm α).1 r * u (finProdFinEquiv.symm β).1 r ≤ 1 := by
    have hcs := abs_sum_mul_le_norm₂ (u (finProdFinEquiv.symm α).1) (u (finProdFinEquiv.symm β).1)
    have hn1 : norm₂ (u (finProdFinEquiv.symm α).1) = 1 := by unfold norm₂; rw [hu, Real.sqrt_one]
    have hn2 : norm₂ (u (finProdFinEquiv.symm β).1) = 1 := by unfold norm₂; rw [hu, Real.sqrt_one]
    rw [hn1, hn2, mul_one] at hcs; exact (le_abs_self _).trans hcs
  have h2 : ∑ c : Fin n, v (finProdFinEquiv.symm α).2 c * v (finProdFinEquiv.symm β).2 c ≤ 1 := by
    have hcs := abs_sum_mul_le_norm₂ (v (finProdFinEquiv.symm α).2) (v (finProdFinEquiv.symm β).2)
    have hn1 : norm₂ (v (finProdFinEquiv.symm α).2) = 1 := by unfold norm₂; rw [hv, Real.sqrt_one]
    have hn2 : norm₂ (v (finProdFinEquiv.symm β).2) = 1 := by unfold norm₂; rw [hv, Real.sqrt_one]
    rw [hn1, hn2, mul_one] at hcs; exact (le_abs_self _).trans hcs
  have := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  linarith

/-- Finite Gordon upper bound for a standard Gaussian matrix `A : Mat k n`:
`E[max_{i, j} ⟨u_i, A v_j⟩] ≤ chiMean k + chiMean n` for any finite collections of unit vectors. -/
theorem gordon_finite_max {k n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (u : Fin a → Fin k → ℝ) (v : Fin b → Fin n → ℝ)
    (hu : ∀ i, ∑ r : Fin k, u i r ^ 2 = 1) (hv : ∀ j, ∑ c : Fin n, v j c ^ 2 = 1) :
    let hne : (Finset.univ : Finset (Fin (a * b))).Nonempty := ⟨⟨0, Nat.mul_pos ha hb⟩, Finset.mem_univ _⟩
    ∫ A : Mat k n, Finset.univ.sup' hne
        (fun α =>
          let p := finProdFinEquiv.symm α
          ∑ r : Fin k, ∑ c : Fin n, u p.1 r * A r c * v p.2 c) ∂(gaussianMatrix k n) ≤
      chiMean k + chiMean n := by
  have hM : 0 < a * b := Nat.mul_pos ha hb
  have hne : (Finset.univ : Finset (Fin (a * b))).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let aVec := gordonAVec u v
  let bVec := gordonBVec u v
  have hcov_nonpos : ∀ α β : Fin (a * b),
      (∑ s : Fin (k + n), bVec α s * bVec β s) - (∑ s : Fin (k * n + 1), aVec α s * aVec β s) ≤ 0 :=
    gordon_cov_nonpos u v hu hv
  have hcov_diag : ∀ α : Fin (a * b),
      (∑ s : Fin (k + n), bVec α s * bVec α s) - (∑ s : Fin (k * n + 1), aVec α s * aVec α s) = 0 := by
    intro α; rw [gordon_cov_diff]
    have h1 : ∑ r : Fin k, u (finProdFinEquiv.symm α).1 r * u (finProdFinEquiv.symm α).1 r = 1 := by
      simpa [sq] using hu (finProdFinEquiv.symm α).1
    rw [h1]; ring
  -- Apply `kahane_le` to `smoothMax β` for every `β > 0`!
  have hbeta : ∀ β : ℝ, 0 < β →
      ∫ w : Fin (k * n + 1) → ℝ, Finset.univ.sup' hne (fun α => ∑ s, aVec α s * w s) ∂(stdGauss (k * n + 1)) ≤
        ∫ w : Fin (k + n) → ℝ, Finset.univ.sup' hne (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + n)) +
          Real.log (a * b : ℕ) / β := by
    intro β hβ
    obtain ⟨hd_cont, hd2_cont, hd_bdd, hd2_bdd, hd2_off, hF_fd, hdF_fd⟩ := smoothMax_derivs hM hβ
    have hkah := kahane_le aVec bVec zero_le_one hβ.le hd_cont hd2_cont hd_bdd hd2_bdd hF_fd hdF_fd
      (fun z α α' => by
        by_cases h : α = α'
        · subst h; rw [hcov_diag, zero_mul]
        · exact mul_nonneg_of_nonpos_of_nonpos (hcov_nonpos α α') (hd2_off z α α' h))
    have hsupX_int : Integrable (fun w : Fin (k * n + 1) → ℝ => Finset.univ.sup' hne fun α => ∑ s, aVec α s * w s)
        (stdGauss (k * n + 1)) := by
      have hdom : Integrable (fun w : Fin (k * n + 1) → ℝ => ∑ α : Fin (a * b), ∑ s : Fin (k * n + 1), |aVec α s| * |w s|)
          (stdGauss (k * n + 1)) :=
        integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun s _ =>
          (integrable_coord_stdGauss s).norm.const_mul |aVec α s|
      have hcont : Continuous (fun w : Fin (k * n + 1) → ℝ => Finset.univ.sup' hne fun α => ∑ s, aVec α s * w s) :=
        continuous_finset_sup' Finset.univ hne (fun α (w : Fin (k * n + 1) → ℝ) => ∑ s, aVec α s * w s) fun α _ =>
          continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs]
      obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_sup' hne fun α => ∑ s, aVec α s * w s
      rw [hα₀]
      calc |∑ s, aVec α₀ s * w s| ≤ ∑ s, |aVec α₀ s * w s| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s, |aVec α₀ s| * |w s| := by simp_rw [abs_mul]
        _ ≤ ∑ α : Fin (a * b), ∑ s, |aVec α s| * |w s| :=
            Finset.single_le_sum (f := fun α => ∑ s, |aVec α s| * |w s|)
              (fun α _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (Finset.mem_univ α₀)
    have hsupY_int : Integrable (fun w : Fin (k + n) → ℝ => Finset.univ.sup' hne fun α => ∑ s, bVec α s * w s)
        (stdGauss (k + n)) := by
      have hdom : Integrable (fun w : Fin (k + n) → ℝ => ∑ α : Fin (a * b), ∑ s : Fin (k + n), |bVec α s| * |w s|)
          (stdGauss (k + n)) :=
        integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun s _ =>
          (integrable_coord_stdGauss s).norm.const_mul |bVec α s|
      have hcont : Continuous (fun w : Fin (k + n) → ℝ => Finset.univ.sup' hne fun α => ∑ s, bVec α s * w s) :=
        continuous_finset_sup' Finset.univ hne (fun α (w : Fin (k + n) → ℝ) => ∑ s, bVec α s * w s) fun α _ =>
          continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs]
      obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_sup' hne fun α => ∑ s, bVec α s * w s
      rw [hα₀]
      calc |∑ s, bVec α₀ s * w s| ≤ ∑ s, |bVec α₀ s * w s| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s, |bVec α₀ s| * |w s| := by simp_rw [abs_mul]
        _ ≤ ∑ α : Fin (a * b), ∑ s, |bVec α s| * |w s| :=
            Finset.single_le_sum (f := fun α => ∑ s, |bVec α s| * |w s|)
              (fun α _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (Finset.mem_univ α₀)
    have hsm_cont : Continuous (smoothMax β) :=
      continuous_iff_continuousAt.mpr fun z => (hF_fd z).continuousAt
    have hsmX_int : Integrable (fun w : Fin (k * n + 1) → ℝ => smoothMax β fun α => ∑ s, aVec α s * w s)
        (stdGauss (k * n + 1)) := by
      refine (hsupX_int.abs.add (integrable_const |Real.log (a * b : ℕ) / β|)).mono'
        (hsm_cont.comp (continuous_pi fun α => continuous_finsetSum _ fun s _ =>
          continuous_const.mul (continuous_apply s))).aestronglyMeasurable ?_
      filter_upwards with w
      have hb := smoothMax_bounds hM hβ (fun α => ∑ s, aVec α s * w s)
      rw [Real.norm_eq_abs]
      change |smoothMax β _| ≤ |Finset.univ.sup' hne _| + |Real.log (a * b : ℕ) / β|
      rw [abs_le]; constructor <;> linarith [neg_abs_le (Finset.univ.sup' hne fun α => ∑ s, aVec α s * w s),
        le_abs_self (Finset.univ.sup' hne fun α => ∑ s, aVec α s * w s),
        le_abs_self (Real.log (a * b : ℕ) / β), neg_abs_le (Real.log (a * b : ℕ) / β)]
    have hsmY_int : Integrable (fun w : Fin (k + n) → ℝ => smoothMax β fun α => ∑ s, bVec α s * w s)
        (stdGauss (k + n)) := by
      refine (hsupY_int.abs.add (integrable_const |Real.log (a * b : ℕ) / β|)).mono'
        (hsm_cont.comp (continuous_pi fun α => continuous_finsetSum _ fun s _ =>
          continuous_const.mul (continuous_apply s))).aestronglyMeasurable ?_
      filter_upwards with w
      have hb := smoothMax_bounds hM hβ (fun α => ∑ s, bVec α s * w s)
      rw [Real.norm_eq_abs]
      change |smoothMax β _| ≤ |Finset.univ.sup' hne _| + |Real.log (a * b : ℕ) / β|
      rw [abs_le]; constructor <;> linarith [neg_abs_le (Finset.univ.sup' hne fun α => ∑ s, bVec α s * w s),
        le_abs_self (Finset.univ.sup' hne fun α => ∑ s, bVec α s * w s),
        le_abs_self (Real.log (a * b : ℕ) / β), neg_abs_le (Real.log (a * b : ℕ) / β)]
    have hlo : ∫ w, Finset.univ.sup' hne (fun α => ∑ s, aVec α s * w s) ∂(stdGauss (k * n + 1)) ≤
        ∫ w, smoothMax β (fun α => ∑ s, aVec α s * w s) ∂(stdGauss (k * n + 1)) :=
      integral_mono hsupX_int hsmX_int fun w => (smoothMax_bounds hM hβ _).1
    have hhi : ∫ w, smoothMax β (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + n)) ≤
        ∫ w, Finset.univ.sup' hne (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + n)) + Real.log (a * b : ℕ) / β := by
      have h1 := integral_mono hsmY_int
        (hsupY_int.add (integrable_const (Real.log (a * b : ℕ) / β)))
        fun w => (smoothMax_bounds hM hβ _).2
      change ∫ w, smoothMax β (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + n)) ≤
        ∫ w, ((Finset.univ.sup' hne fun α => ∑ s, bVec α s * w s) + Real.log (a * b : ℕ) / β) ∂(stdGauss (k + n)) at h1
      rw [integral_add hsupY_int (integrable_const _), integral_const] at h1
      simpa [measureReal_def] using h1
    linarith
  -- Let `β → ∞`!
  have hcmp : ∫ w : Fin (k * n + 1) → ℝ, Finset.univ.sup' hne (fun α => ∑ s, aVec α s * w s) ∂(stdGauss (k * n + 1)) ≤
      ∫ w : Fin (k + n) → ℝ, Finset.univ.sup' hne (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + n)) := by
    have hlim : Tendsto (fun m : ℕ =>
        (∫ w : Fin (k + n) → ℝ, Finset.univ.sup' hne (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + n))) +
          Real.log (a * b : ℕ) / ((m : ℝ) + 1))
        atTop (𝓝 (∫ w : Fin (k + n) → ℝ, Finset.univ.sup' hne (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + n)))) := by
      have hdiv0 : Tendsto (fun m : ℕ => Real.log (a * b : ℕ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [add_zero] using tendsto_const_nhds.add hdiv0
    exact ge_of_tendsto hlim (Eventually.of_forall fun m => hbeta ((m : ℝ) + 1) (by positivity))
  -- Identify LHS with `∫ A, sup' ⟨u_i, A v_j⟩ ∂(gaussianMatrix k n)` (since `E[w_last] = 0`)!
  have hlhs_eq : ∫ w : Fin (k * n + 1) → ℝ, Finset.univ.sup' hne (fun α => ∑ s, aVec α s * w s) ∂(stdGauss (k * n + 1)) =
      ∫ A : Mat k n, Finset.univ.sup' hne (fun α =>
        let p := finProdFinEquiv.symm α
        ∑ r : Fin k, ∑ c : Fin n, u p.1 r * A r c * v p.2 c) ∂(gaussianMatrix k n) := by
    let eLast := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k * n + 1) => ℝ) (Fin.last (k * n))).symm
    have hmpLast : MeasurePreserving eLast
        ((gaussianReal 0 1).prod (stdGauss (k * n))) (stdGauss (k * n + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k * n + 1) => gaussianReal 0 1) (Fin.last (k * n))).symm
    rw [← hmpLast.integral_comp']
    have hdecomp : ∀ (t : ℝ) (y : Fin (k * n) → ℝ),
        Finset.univ.sup' hne (fun α => ∑ s : Fin (k * n + 1), aVec α s * eLast (t, y) s) =
        Finset.univ.sup' hne (fun α =>
          let p := finProdFinEquiv.symm α
          ∑ r : Fin k, ∑ c : Fin n, u p.1 r * ((matFlatEquiv k n).symm y r c) * v p.2 c) + t := by
      intro t y
      have harg : ∀ α : Fin (a * b),
          ∑ s : Fin (k * n + 1), aVec α s * eLast (t, y) s =
          (let p := finProdFinEquiv.symm α
           ∑ r : Fin k, ∑ c : Fin n, u p.1 r * ((matFlatEquiv k n).symm y r c) * v p.2 c) + t := by
        intro α
        rw [Fin.sum_univ_castSucc]
        have hlast : aVec α (Fin.last (k * n)) * eLast (t, y) (Fin.last (k * n)) = t := by
          have : eLast (t, y) (Fin.last (k * n)) = t := by
            change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k * n + 1) => ℝ) (Fin.last (k * n))).symm (t, y)
              (Fin.last (k * n)) = t
            rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
            exact Fin.insertNth_apply_same (α := fun _ : Fin (k * n + 1) => ℝ) (Fin.last (k * n)) t y
          rw [this]; simp [aVec, gordonAVec]
        rw [hlast]; congr 1
        have hcast : ∀ s : Fin (k * n), aVec α s.castSucc * eLast (t, y) s.castSucc =
            let rc := finProdFinEquiv.symm s
            u (finProdFinEquiv.symm α).1 rc.1 * ((matFlatEquiv k n).symm y rc.1 rc.2) *
              v (finProdFinEquiv.symm α).2 rc.2 := by
          intro s
          have hes : eLast (t, y) s.castSucc = y s := by
            change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k * n + 1) => ℝ) (Fin.last (k * n))).symm (t, y)
              s.castSucc = y s
            rw [MeasurableEquiv.piFinSuccAbove_symm_apply, ← Fin.succAbove_last]
            exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (k * n + 1) => ℝ) (Fin.last (k * n)) t y s
          have hy : y s = (matFlatEquiv k n).symm y (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 := by
            rw [matFlatEquiv_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
          simp only [aVec, gordonAVec, Fin.val_castSucc, s.isLt, ↓reduceDIte, Fin.eta, hes, hy]
          ring
        simp_rw [hcast]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
      simp_rw [harg]
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun α _ => by
          have h1 := Finset.le_sup' (fun α => let p := finProdFinEquiv.symm α
            ∑ r : Fin k, ∑ c : Fin n, u p.1 r * ((matFlatEquiv k n).symm y r c) * v p.2 c) (Finset.mem_univ α)
          linarith
      · obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_sup' hne (fun α =>
            let p := finProdFinEquiv.symm α
            ∑ r : Fin k, ∑ c : Fin n, u p.1 r * ((matFlatEquiv k n).symm y r c) * v p.2 c)
        rw [hα₀]
        exact Finset.le_sup' (fun α => (let p := finProdFinEquiv.symm α
            ∑ r : Fin k, ∑ c : Fin n, u p.1 r * ((matFlatEquiv k n).symm y r c) * v p.2 c) + t) (Finset.mem_univ α₀)
    have hrew : (fun p : ℝ × (Fin (k * n) → ℝ) =>
        Finset.univ.sup' hne fun α => ∑ s, aVec α s * eLast p s) =
        fun p => Finset.univ.sup' hne (fun α =>
          let q := finProdFinEquiv.symm α
          ∑ r : Fin k, ∑ c : Fin n, u q.1 r * ((matFlatEquiv k n).symm p.2 r c) * v q.2 c) + p.1 := by
      ext ⟨t, y⟩; exact hdecomp t y
    rw [hrew]
    have h1_int : Integrable (fun y : Fin (k * n) → ℝ => Finset.univ.sup' hne (fun α =>
        let q := finProdFinEquiv.symm α
        ∑ r : Fin k, ∑ c : Fin n, u q.1 r * ((matFlatEquiv k n).symm y r c) * v q.2 c)) (stdGauss (k * n)) := by
      have hdom : Integrable (fun y : Fin (k * n) → ℝ => norm₂ y) (stdGauss (k * n)) := integrable_norm₂ (k * n)
      have hcont : Continuous (fun y : Fin (k * n) → ℝ => Finset.univ.sup' hne (fun α =>
          let q := finProdFinEquiv.symm α
          ∑ r : Fin k, ∑ c : Fin n, u q.1 r * ((matFlatEquiv k n).symm y r c) * v q.2 c)) :=
        continuous_finset_sup' Finset.univ hne (fun α (y : Fin (k * n) → ℝ) =>
          ∑ r : Fin k, ∑ c : Fin n, u (finProdFinEquiv.symm α).1 r *
            ((matFlatEquiv k n).symm y r c) * v (finProdFinEquiv.symm α).2 c) fun α _ =>
          continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun c _ => by
            simp_rw [matFlatEquiv_symm_apply]; fun_prop
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs]
      obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_sup' hne fun α =>
        ∑ r : Fin k, ∑ c : Fin n, u (finProdFinEquiv.symm α).1 r *
          ((matFlatEquiv k n).symm y r c) * v (finProdFinEquiv.symm α).2 c
      rw [hα₀]
      let A : Fin k → Fin n → ℝ := (matFlatEquiv k n).symm y
      have hcs1 : |∑ r : Fin k, ∑ c : Fin n, u (finProdFinEquiv.symm α₀).1 r * A r c * v (finProdFinEquiv.symm α₀).2 c| ≤
          norm₂ y := by
        let wvec : Fin (k * n) → ℝ := fun idx =>
          let rc := finProdFinEquiv.symm idx
          u (finProdFinEquiv.symm α₀).1 rc.1 * v (finProdFinEquiv.symm α₀).2 rc.2
        have heq_sum : ∑ r : Fin k, ∑ c : Fin n, u (finProdFinEquiv.symm α₀).1 r * A r c * v (finProdFinEquiv.symm α₀).2 c =
            ∑ idx : Fin (k * n), wvec idx * y idx := by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
          have hy : y (finProdFinEquiv (r, c)) = A r c := (matFlatEquiv_symm_apply y r c).symm
          simp only [wvec, Equiv.symm_apply_apply, hy]; ring
        have hw_norm : norm₂ wvec = 1 := by
          unfold norm₂
          have hsq : ∑ idx : Fin (k * n), wvec idx ^ 2 = 1 := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
            simp only [wvec, Equiv.symm_apply_apply, mul_pow]
            rw [← Finset.sum_mul_sum, hu, hv, mul_one]
          rw [hsq, Real.sqrt_one]
        rw [heq_sum]
        simpa [hw_norm] using abs_sum_mul_le_norm₂ wvec y
      exact hcs1
    have hadd_eq : ∫ p : ℝ × (Fin (k * n) → ℝ),
        (Finset.univ.sup' hne (fun α => let q := finProdFinEquiv.symm α
          ∑ r : Fin k, ∑ c : Fin n, u q.1 r * ((matFlatEquiv k n).symm p.2 r c) * v q.2 c) + p.1)
        ∂((gaussianReal 0 1).prod (stdGauss (k * n))) =
        (∫ p : ℝ × (Fin (k * n) → ℝ), Finset.univ.sup' hne (fun α => let q := finProdFinEquiv.symm α
          ∑ r : Fin k, ∑ c : Fin n, u q.1 r * ((matFlatEquiv k n).symm p.2 r c) * v q.2 c)
          ∂((gaussianReal 0 1).prod (stdGauss (k * n)))) +
        (∫ p : ℝ × (Fin (k * n) → ℝ), p.1 ∂((gaussianReal 0 1).prod (stdGauss (k * n)))) :=
      integral_add (h1_int.comp_snd (μ := gaussianReal 0 1) (ν := stdGauss (k * n)))
        (IsGaussian.integrable_id.comp_fst (μ := gaussianReal 0 1) (ν := stdGauss (k * n)))
    rw [hadd_eq,
      integral_prod_snd' (fun y : Fin (k * n) → ℝ => Finset.univ.sup' hne fun α => let q := finProdFinEquiv.symm α
        ∑ r : Fin k, ∑ c : Fin n, u q.1 r * ((matFlatEquiv k n).symm y r c) * v q.2 c),
      integral_prod_fst' (fun t : ℝ => t), integral_id_gaussianReal, add_zero]
    have hmp := (measurePreserving_matFlat k n).symm
    exact hmp.integral_comp' (g := fun A : Mat k n => Finset.univ.sup' hne fun α =>
        let p := finProdFinEquiv.symm α
        ∑ r : Fin k, ∑ c : Fin n, u p.1 r * A r c * v p.2 c)
  -- Upper bound RHS by `chiMean k + chiMean n`!
  have hrhs_le : ∫ w : Fin (k + n) → ℝ, Finset.univ.sup' hne (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + n)) ≤
      chiMean k + chiMean n := by
    let eAdd := splitAddEquiv k n
    have hmpAdd : MeasurePreserving eAdd (stdGauss (k + n)) ((stdGauss k).prod (stdGauss n)) :=
      measurePreserving_splitAdd k n
    have hpt : ∀ w : Fin (k + n) → ℝ,
        Finset.univ.sup' hne (fun α => ∑ s, bVec α s * w s) ≤
          norm₂ (eAdd w).1 + norm₂ (eAdd w).2 := by
      intro w
      refine Finset.sup'_le _ _ fun α _ => ?_
      rw [Fin.sum_univ_add]
      have h1 : ∑ r : Fin k, bVec α (Fin.castAdd n r) * w (Fin.castAdd n r) ≤ norm₂ (eAdd w).1 := by
        have heq : ∑ r : Fin k, bVec α (Fin.castAdd n r) * w (Fin.castAdd n r) =
            ∑ r : Fin k, u (finProdFinEquiv.symm α).1 r * (eAdd w).1 r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [splitAddEquiv_fst]; simp [bVec, gordonBVec]
        rw [heq]
        have hcs := abs_sum_mul_le_norm₂ (u (finProdFinEquiv.symm α).1) (eAdd w).1
        have hnu : norm₂ (u (finProdFinEquiv.symm α).1) = 1 := by unfold norm₂; rw [hu, Real.sqrt_one]
        rw [hnu, one_mul] at hcs
        exact (le_abs_self _).trans hcs
      have h2 : ∑ c : Fin n, bVec α (Fin.natAdd k c) * w (Fin.natAdd k c) ≤ norm₂ (eAdd w).2 := by
        have heq : ∑ c : Fin n, bVec α (Fin.natAdd k c) * w (Fin.natAdd k c) =
            ∑ c : Fin n, v (finProdFinEquiv.symm α).2 c * (eAdd w).2 c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hnot : ¬ (k + c.1 < k) := by omega
          rw [splitAddEquiv_snd]; simp [bVec, gordonBVec, hnot]
        rw [heq]
        have hcs := abs_sum_mul_le_norm₂ (v (finProdFinEquiv.symm α).2) (eAdd w).2
        have hnv : norm₂ (v (finProdFinEquiv.symm α).2) = 1 := by unfold norm₂; rw [hv, Real.sqrt_one]
        rw [hnv, one_mul] at hcs
        exact (le_abs_self _).trans hcs
      linarith
    have hint_rhs : Integrable (fun w : Fin (k + n) → ℝ => norm₂ (eAdd w).1 + norm₂ (eAdd w).2) (stdGauss (k + n)) := by
      have hprod_int : Integrable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => norm₂ p.1 + norm₂ p.2)
          ((stdGauss k).prod (stdGauss n)) :=
        ((integrable_norm₂ k).comp_fst (μ := stdGauss k) (ν := stdGauss n)).add
          ((integrable_norm₂ n).comp_snd (μ := stdGauss k) (ν := stdGauss n))
      exact (hmpAdd.integrable_comp_emb eAdd.measurableEmbedding).mpr hprod_int
    have hint_lhs : Integrable (fun w : Fin (k + n) → ℝ => Finset.univ.sup' hne fun α => ∑ s, bVec α s * w s)
        (stdGauss (k + n)) := by
      have hdom : Integrable (fun w : Fin (k + n) → ℝ => ∑ α : Fin (a * b), ∑ s : Fin (k + n), |bVec α s| * |w s|)
          (stdGauss (k + n)) :=
        integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun s _ =>
          (integrable_coord_stdGauss s).norm.const_mul |bVec α s|
      have hcont : Continuous (fun w : Fin (k + n) → ℝ => Finset.univ.sup' hne fun α => ∑ s, bVec α s * w s) :=
        continuous_finset_sup' Finset.univ hne (fun α (w : Fin (k + n) → ℝ) => ∑ s, bVec α s * w s) fun α _ =>
          continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs]
      obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_sup' hne fun α => ∑ s, bVec α s * w s
      rw [hα₀]
      calc |∑ s, bVec α₀ s * w s| ≤ ∑ s, |bVec α₀ s * w s| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s, |bVec α₀ s| * |w s| := by simp_rw [abs_mul]
        _ ≤ ∑ α : Fin (a * b), ∑ s, |bVec α s| * |w s| :=
            Finset.single_le_sum (f := fun α => ∑ s, |bVec α s| * |w s|)
              (fun α _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (Finset.mem_univ α₀)
    calc ∫ w : Fin (k + n) → ℝ, Finset.univ.sup' hne (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + n))
        ≤ ∫ w : Fin (k + n) → ℝ, (norm₂ (eAdd w).1 + norm₂ (eAdd w).2) ∂(stdGauss (k + n)) :=
          integral_mono hint_lhs hint_rhs hpt
      _ = ∫ p : (Fin k → ℝ) × (Fin n → ℝ), (norm₂ p.1 + norm₂ p.2) ∂((stdGauss k).prod (stdGauss n)) :=
          hmpAdd.integral_comp' (g := fun p => norm₂ p.1 + norm₂ p.2)
      _ = chiMean k + chiMean n := by
          have hadd' : ∫ p : (Fin k → ℝ) × (Fin n → ℝ), (norm₂ p.1 + norm₂ p.2)
              ∂((stdGauss k).prod (stdGauss n)) =
              (∫ p : (Fin k → ℝ) × (Fin n → ℝ), norm₂ p.1 ∂((stdGauss k).prod (stdGauss n))) +
              (∫ p : (Fin k → ℝ) × (Fin n → ℝ), norm₂ p.2 ∂((stdGauss k).prod (stdGauss n))) :=
            integral_add ((integrable_norm₂ k).comp_fst (μ := stdGauss k) (ν := stdGauss n))
              ((integrable_norm₂ n).comp_snd (μ := stdGauss k) (ν := stdGauss n))
          rw [hadd', integral_prod_fst' (norm₂ (n := k)), integral_prod_snd' (norm₂ (n := n))]
          rfl
  linarith

private lemma mmVal_continuous {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (mmVal ha hb) :=
  continuous_finset_inf' Finset.univ ⟨⟨0, ha⟩, Finset.mem_univ _⟩
    (fun i (z : Fin (a * b) → ℝ) => Finset.univ.sup' ⟨⟨0, hb⟩, Finset.mem_univ _⟩ fun j => z (finProdFinEquiv (i, j)))
    fun i _ => continuous_finset_sup' Finset.univ ⟨⟨0, hb⟩, Finset.mem_univ _⟩
      (fun j (z : Fin (a * b) → ℝ) => z (finProdFinEquiv (i, j))) fun _j _ => continuous_apply _

private lemma gordon_minMax_rhs_eq {k m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (u : Fin a → Fin k → ℝ) (v : Fin b → Fin m → ℝ)
    (hu : ∀ i, ∑ r : Fin k, u i r ^ 2 = 1) (hv : ∀ j, ∑ c : Fin m, v j c ^ 2 = 1) :
    ∫ w : Fin (k * m + 1) → ℝ, mmVal ha hb (fun α => ∑ s, gordonAVec u v α s * w s) ∂(stdGauss (k * m + 1)) =
      ∫ B : Mat k m, Finset.univ.inf' ⟨⟨0, ha⟩, Finset.mem_univ _⟩ (fun i =>
        Finset.univ.sup' ⟨⟨0, hb⟩, Finset.mem_univ _⟩ (fun j =>
          ∑ r : Fin k, ∑ c : Fin m, u i r * B r c * v j c)) ∂(gaussianMatrix k m) := by
  have hneA : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hneB : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  let eLast := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k * m + 1) => ℝ) (Fin.last (k * m))).symm
  have hmpLast : MeasurePreserving eLast
      ((gaussianReal 0 1).prod (stdGauss (k * m))) (stdGauss (k * m + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k * m + 1) => gaussianReal 0 1) (Fin.last (k * m))).symm
  rw [← hmpLast.integral_comp']
  have hdecomp : ∀ (t : ℝ) (y : Fin (k * m) → ℝ),
      mmVal ha hb (fun α => ∑ s : Fin (k * m + 1), gordonAVec u v α s * eLast (t, y) s) =
      Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB (fun j =>
        ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c)) + t := by
    intro t y
    have harg : ∀ (i : Fin a) (j : Fin b),
        ∑ s : Fin (k * m + 1), gordonAVec u v (finProdFinEquiv (i, j)) s * eLast (t, y) s =
        (∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) + t := by
      intro i j
      rw [Fin.sum_univ_castSucc]
      have hlast : gordonAVec u v (finProdFinEquiv (i, j)) (Fin.last (k * m)) * eLast (t, y) (Fin.last (k * m)) = t := by
        have : eLast (t, y) (Fin.last (k * m)) = t := by
          change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k * m + 1) => ℝ) (Fin.last (k * m))).symm (t, y)
            (Fin.last (k * m)) = t
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
          exact Fin.insertNth_apply_same (α := fun _ : Fin (k * m + 1) => ℝ) (Fin.last (k * m)) t y
        rw [this]; simp [gordonAVec]
      rw [hlast]; congr 1
      have hcast : ∀ s : Fin (k * m), gordonAVec u v (finProdFinEquiv (i, j)) s.castSucc * eLast (t, y) s.castSucc =
          let rc := finProdFinEquiv.symm s
          u i rc.1 * ((matFlatEquiv k m).symm y rc.1 rc.2) * v j rc.2 := by
        intro s
        have hes : eLast (t, y) s.castSucc = y s := by
          change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k * m + 1) => ℝ) (Fin.last (k * m))).symm (t, y)
            s.castSucc = y s
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, ← Fin.succAbove_last]
          exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (k * m + 1) => ℝ) (Fin.last (k * m)) t y s
        have hy : y s = (matFlatEquiv k m).symm y (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 := by
          rw [matFlatEquiv_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
        simp only [gordonAVec, Equiv.symm_apply_apply, Fin.val_castSucc, s.isLt, ↓reduceDIte, Fin.eta, hes, hy]
        ring
      simp_rw [hcast]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
    dsimp only [mmVal]
    simp_rw [harg]
    have hsup_add : ∀ i : Fin a,
        Finset.univ.sup' hneB (fun j =>
          (∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) + t) =
        Finset.univ.sup' hneB (fun j =>
          ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) + t := by
      intro i
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun j _ => by
          have h1 := Finset.le_sup' (fun j =>
            ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) (Finset.mem_univ j)
          linarith
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hneB (fun j =>
            ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c)
        rw [hj₀]
        exact Finset.le_sup' (fun j =>
          (∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) + t) (Finset.mem_univ j₀)
    simp_rw [hsup_add]
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hneA (fun i =>
          Finset.univ.sup' hneB (fun j =>
            ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c))
      rw [hi₀]
      exact Finset.inf'_le (fun i =>
        (Finset.univ.sup' hneB fun j =>
          ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) + t) (Finset.mem_univ i₀)
    · exact Finset.le_inf' _ _ fun i _ => by
        have h1 := Finset.inf'_le (fun i => Finset.univ.sup' hneB fun j =>
          ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) (Finset.mem_univ i)
        linarith
  have hrew : (fun p : ℝ × (Fin (k * m) → ℝ) =>
      mmVal ha hb fun α => ∑ s, gordonAVec u v α s * eLast p s) =
      fun p => Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB (fun j =>
        ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm p.2 r c) * v j c)) + p.1 := by
    ext ⟨t, y⟩; exact hdecomp t y
  rw [hrew]
  have h1_int : Integrable (fun y : Fin (k * m) → ℝ =>
      Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB (fun j =>
        ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c))) (stdGauss (k * m)) := by
    have hcont : Continuous (fun y : Fin (k * m) → ℝ =>
        Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB (fun j =>
          ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c))) :=
      continuous_finset_inf' Finset.univ hneA (fun i (y : Fin (k * m) → ℝ) => Finset.univ.sup' hneB fun j =>
        ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) fun i _ =>
        continuous_finset_sup' Finset.univ hneB (fun j (y : Fin (k * m) → ℝ) =>
          ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) fun j _ =>
          continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun c _ => by
            simp_rw [matFlatEquiv_symm_apply]; fun_prop
    refine (integrable_norm₂ (k * m)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hneA (fun i =>
        Finset.univ.sup' hneB fun j => ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hneB (fun j =>
        ∑ r : Fin k, ∑ c : Fin m, u i₀ r * ((matFlatEquiv k m).symm y r c) * v j c)
    rw [hi₀, hj₀]
    let A : Fin k → Fin m → ℝ := (matFlatEquiv k m).symm y
    let wvec : Fin (k * m) → ℝ := fun idx =>
      let rc := finProdFinEquiv.symm idx
      u i₀ rc.1 * v j₀ rc.2
    have heq_sum : ∑ r : Fin k, ∑ c : Fin m, u i₀ r * A r c * v j₀ c = ∑ idx : Fin (k * m), wvec idx * y idx := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      have hy : y (finProdFinEquiv (r, c)) = A r c := (matFlatEquiv_symm_apply y r c).symm
      simp only [wvec, Equiv.symm_apply_apply, hy]; ring
    have hw_norm : norm₂ wvec = 1 := by
      unfold norm₂
      have hsq : ∑ idx : Fin (k * m), wvec idx ^ 2 = 1 := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [wvec, Equiv.symm_apply_apply, mul_pow]
        rw [← Finset.sum_mul_sum, hu, hv, mul_one]
      rw [hsq, Real.sqrt_one]
    rw [heq_sum]; simpa [hw_norm] using abs_sum_mul_le_norm₂ wvec y
  have hadd_eq : ∫ p : ℝ × (Fin (k * m) → ℝ),
      (Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB (fun j =>
        ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm p.2 r c) * v j c)) + p.1)
      ∂((gaussianReal 0 1).prod (stdGauss (k * m))) =
      (∫ p : ℝ × (Fin (k * m) → ℝ), Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB (fun j =>
        ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm p.2 r c) * v j c))
        ∂((gaussianReal 0 1).prod (stdGauss (k * m)))) +
      (∫ p : ℝ × (Fin (k * m) → ℝ), p.1 ∂((gaussianReal 0 1).prod (stdGauss (k * m)))) :=
    integral_add (h1_int.comp_snd (μ := gaussianReal 0 1) (ν := stdGauss (k * m)))
      (IsGaussian.integrable_id.comp_fst (μ := gaussianReal 0 1) (ν := stdGauss (k * m)))
  rw [hadd_eq,
    integral_prod_snd' (fun y : Fin (k * m) → ℝ => Finset.univ.inf' hneA fun i => Finset.univ.sup' hneB fun j =>
      ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c),
    integral_prod_fst' (fun t : ℝ => t), integral_id_gaussianReal, add_zero]
  have hmp := (measurePreserving_matFlat k m).symm
  exact hmp.integral_comp' (g := fun B : Mat k m =>
      Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB (fun j =>
        ∑ r : Fin k, ∑ c : Fin m, u i r * B r c * v j c)))

/-- Finite Gordon lower bound (min-max) for a standard Gaussian matrix `B : Mat k m`:
`∫ h, max_j ⟨h, v_j⟩ - chiMean k ≤ E[min_i max_j ⟨u_i, B v_j⟩]`. -/
theorem gordon_finite_minMax {k m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (u : Fin a → Fin k → ℝ) (v : Fin b → Fin m → ℝ)
    (hu : ∀ i, ∑ r : Fin k, u i r ^ 2 = 1) (hv : ∀ j, ∑ c : Fin m, v j c ^ 2 = 1) :
    let hneA : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
    let hneB : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
    (∫ h : Fin m → ℝ, Finset.univ.sup' hneB (fun j => ∑ c : Fin m, v j c * h c) ∂(stdGauss m)) - chiMean k ≤
      ∫ B : Mat k m, Finset.univ.inf' hneA (fun i =>
        Finset.univ.sup' hneB (fun j =>
          ∑ r : Fin k, ∑ c : Fin m, u i r * B r c * v j c)) ∂(gaussianMatrix k m) := by
  have hneA : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  have hneB : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  let aVec := gordonAVec u v
  let bVec := gordonBVec u v
  have hcov_nonpos : ∀ α β : Fin (a * b),
      (∑ s : Fin (k + m), bVec α s * bVec β s) - (∑ s : Fin (k * m + 1), aVec α s * aVec β s) ≤ 0 :=
    gordon_cov_nonpos u v hu hv
  have hcov_same_row : ∀ α β : Fin (a * b),
      (finProdFinEquiv.symm α).1 = (finProdFinEquiv.symm β).1 →
      (∑ s : Fin (k + m), bVec α s * bVec β s) - (∑ s : Fin (k * m + 1), aVec α s * aVec β s) = 0 := by
    intro α β hrow
    rw [gordon_cov_diff, hrow]
    have h1 : ∑ r : Fin k, u (finProdFinEquiv.symm β).1 r * u (finProdFinEquiv.symm β).1 r = 1 := by
      simpa [sq] using hu (finProdFinEquiv.symm β).1
    rw [h1]; ring
  let mm : (Fin (a * b) → ℝ) → ℝ := mmVal ha hb
  have hmm_cont : Continuous mm := mmVal_continuous ha hb
  have hmm_abs_le : ∀ z : Fin (a * b) → ℝ, |mm z| ≤ ∑ α : Fin (a * b), |z α| := by
    intro z
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hneA fun i =>
      Finset.univ.sup' hneB fun j => z (finProdFinEquiv (i, j))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hneB fun j => z (finProdFinEquiv (i₀, j))
    change |Finset.univ.inf' hneA _| ≤ _
    rw [hi₀, hj₀]
    exact Finset.single_le_sum (f := fun α => |z α|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (finProdFinEquiv (i₀, j₀)))
  have hlinX : Continuous (fun w : Fin (k * m + 1) → ℝ => fun α : Fin (a * b) => ∑ s, aVec α s * w s) :=
    continuous_pi fun α => continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_apply s)
  have hlinY : Continuous (fun w : Fin (k + m) → ℝ => fun α : Fin (a * b) => ∑ s, bVec α s * w s) :=
    continuous_pi fun α => continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_apply s)
  have hmmX_int : Integrable (fun w : Fin (k * m + 1) → ℝ => mm fun α => ∑ s, aVec α s * w s)
      (stdGauss (k * m + 1)) := by
    have hdom : Integrable (fun w : Fin (k * m + 1) → ℝ => ∑ α : Fin (a * b), ∑ s : Fin (k * m + 1), |aVec α s| * |w s|)
        (stdGauss (k * m + 1)) :=
      integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun s _ =>
        (integrable_coord_stdGauss s).norm.const_mul |aVec α s|
    refine hdom.mono' (hmm_cont.comp hlinX).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs]
    refine (hmm_abs_le (fun α => ∑ s, aVec α s * w s)).trans (Finset.sum_le_sum fun α _ => ?_)
    calc |∑ s, aVec α s * w s| ≤ ∑ s, |aVec α s * w s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, |aVec α s| * |w s| := by simp_rw [abs_mul]
  have hmmY_int : Integrable (fun w : Fin (k + m) → ℝ => mm fun α => ∑ s, bVec α s * w s)
      (stdGauss (k + m)) := by
    have hdom : Integrable (fun w : Fin (k + m) → ℝ => ∑ α : Fin (a * b), ∑ s : Fin (k + m), |bVec α s| * |w s|)
        (stdGauss (k + m)) :=
      integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun s _ =>
        (integrable_coord_stdGauss s).norm.const_mul |bVec α s|
    refine hdom.mono' (hmm_cont.comp hlinY).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs]
    refine (hmm_abs_le (fun α => ∑ s, bVec α s * w s)).trans (Finset.sum_le_sum fun α _ => ?_)
    calc |∑ s, bVec α s * w s| ≤ ∑ s, |bVec α s * w s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, |bVec α s| * |w s| := by simp_rw [abs_mul]
  -- Apply `kahane_ge` to `smoothMinMax a b β` for every `β > 0`!
  have hbeta : ∀ β : ℝ, 0 < β →
      (∫ w : Fin (k + m) → ℝ, mm (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + m))) -
          (Real.log a + Real.log b) / β ≤
        ∫ w : Fin (k * m + 1) → ℝ, mm (fun α => ∑ s, aVec α s * w s) ∂(stdGauss (k * m + 1)) := by
    intro β hβ
    obtain ⟨hd_cont, hd2_cont, hd_bdd, hd2_bdd, hd2_off, hF_fd, hdF_fd⟩ := smoothMinMax_derivs ha hb hβ
    have hkah := kahane_ge aVec bVec zero_le_one (by positivity : 0 ≤ 2 * β)
      hd_cont hd2_cont hd_bdd hd2_bdd hF_fd hdF_fd
      (fun z α α' => by
        by_cases hrow : (finProdFinEquiv.symm α).1 = (finProdFinEquiv.symm α').1
        · rw [hcov_same_row α α' hrow, zero_mul]
        · exact mul_nonpos_of_nonpos_of_nonneg (hcov_nonpos α α') (hd2_off z α α' hrow))
    have hsm_cont : Continuous (smoothMinMax a b β) :=
      continuous_iff_continuousAt.mpr fun z => (hF_fd z).continuousAt
    have hsmX_int : Integrable (fun w : Fin (k * m + 1) → ℝ => smoothMinMax a b β fun α => ∑ s, aVec α s * w s)
        (stdGauss (k * m + 1)) := by
      refine (hmmX_int.abs.add (integrable_const (max |Real.log a / β| |Real.log b / β|))).mono'
        (hsm_cont.comp hlinX).aestronglyMeasurable ?_
      filter_upwards with w
      have hb' := smoothMinMax_bounds ha hb hβ (fun α => ∑ s, aVec α s * w s)
      rw [Real.norm_eq_abs]
      change |smoothMinMax a b β (fun α => ∑ s, aVec α s * w s)| ≤
        |mm (fun α => ∑ s, aVec α s * w s)| + max |Real.log a / β| |Real.log b / β|
      rw [abs_le]
      constructor <;> linarith [hb'.1, hb'.2, neg_abs_le (mm fun α => ∑ s, aVec α s * w s),
        le_abs_self (mm fun α => ∑ s, aVec α s * w s),
        le_abs_self (Real.log a / β), le_abs_self (Real.log b / β),
        le_max_left |Real.log a / β| |Real.log b / β|, le_max_right |Real.log a / β| |Real.log b / β|]
    have hsmY_int : Integrable (fun w : Fin (k + m) → ℝ => smoothMinMax a b β fun α => ∑ s, bVec α s * w s)
        (stdGauss (k + m)) := by
      refine (hmmY_int.abs.add (integrable_const (max |Real.log a / β| |Real.log b / β|))).mono'
        (hsm_cont.comp hlinY).aestronglyMeasurable ?_
      filter_upwards with w
      have hb' := smoothMinMax_bounds ha hb hβ (fun α => ∑ s, bVec α s * w s)
      rw [Real.norm_eq_abs]
      change |smoothMinMax a b β (fun α => ∑ s, bVec α s * w s)| ≤
        |mm (fun α => ∑ s, bVec α s * w s)| + max |Real.log a / β| |Real.log b / β|
      rw [abs_le]
      constructor <;> linarith [hb'.1, hb'.2, neg_abs_le (mm fun α => ∑ s, bVec α s * w s),
        le_abs_self (mm fun α => ∑ s, bVec α s * w s),
        le_abs_self (Real.log a / β), le_abs_self (Real.log b / β),
        le_max_left |Real.log a / β| |Real.log b / β|, le_max_right |Real.log a / β| |Real.log b / β|]
    have hlo : (∫ w, mm (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + m))) - Real.log a / β ≤
        ∫ w, smoothMinMax a b β (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + m)) := by
      have h1 := integral_mono (hmmY_int.sub (integrable_const (Real.log a / β))) hsmY_int
        fun w => (smoothMinMax_bounds ha hb hβ _).1
      change ∫ w, (mm (fun α => ∑ s, bVec α s * w s) - Real.log a / β) ∂(stdGauss (k + m)) ≤ _ at h1
      rw [integral_sub hmmY_int (integrable_const _), integral_const] at h1
      simpa [measureReal_def] using h1
    have hhi : ∫ w, smoothMinMax a b β (fun α => ∑ s, aVec α s * w s) ∂(stdGauss (k * m + 1)) ≤
        (∫ w, mm (fun α => ∑ s, aVec α s * w s) ∂(stdGauss (k * m + 1))) + Real.log b / β := by
      have h1 := integral_mono hsmX_int (hmmX_int.add (integrable_const (Real.log b / β)))
        fun w => (smoothMinMax_bounds ha hb hβ _).2
      change _ ≤ ∫ w, (mm (fun α => ∑ s, aVec α s * w s) + Real.log b / β) ∂(stdGauss (k * m + 1)) at h1
      rw [integral_add hmmX_int (integrable_const _), integral_const] at h1
      simpa [measureReal_def] using h1
    have hdiv : (Real.log a + Real.log b) / β = Real.log a / β + Real.log b / β := add_div _ _ _
    linarith
  have hcmp : ∫ w : Fin (k + m) → ℝ, mm (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + m)) ≤
      ∫ w : Fin (k * m + 1) → ℝ, mm (fun α => ∑ s, aVec α s * w s) ∂(stdGauss (k * m + 1)) := by
    have hlim : Tendsto (fun t : ℕ =>
        (∫ w : Fin (k + m) → ℝ, mm (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + m))) -
          (Real.log a + Real.log b) / ((t : ℝ) + 1))
        atTop (𝓝 (∫ w : Fin (k + m) → ℝ, mm (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + m)))) := by
      have hdiv0 : Tendsto (fun t : ℕ => (Real.log a + Real.log b) / ((t : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [sub_zero] using tendsto_const_nhds.sub hdiv0
    exact le_of_tendsto hlim (Eventually.of_forall fun t => hbeta ((t : ℝ) + 1) (by positivity))
  have hrhs_eq := gordon_minMax_rhs_eq ha hb u v hu hv
  -- Lower bound LHS by `(∫ h, sup'_j ⟨v_j, h⟩) - chiMean k`!
  have hlhs_ge : (∫ h : Fin m → ℝ, Finset.univ.sup' hneB (fun j => ∑ c : Fin m, v j c * h c) ∂(stdGauss m)) -
      chiMean k ≤ ∫ w : Fin (k + m) → ℝ, mm (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + m)) := by
    let eAdd := splitAddEquiv k m
    have hmpAdd : MeasurePreserving eAdd (stdGauss (k + m)) ((stdGauss k).prod (stdGauss m)) :=
      measurePreserving_splitAdd k m
    have hpt : ∀ w : Fin (k + m) → ℝ,
        (Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * (eAdd w).2 c) - norm₂ (eAdd w).1 ≤
          mm (fun α => ∑ s, bVec α s * w s) := by
      intro w
      dsimp only [mm, mmVal]
      refine Finset.le_inf' _ _ fun i _ => ?_
      have hu_ge : -(norm₂ (eAdd w).1) ≤ ∑ r : Fin k, u i r * (eAdd w).1 r := by
        have hcs := abs_sum_mul_le_norm₂ (u i) (eAdd w).1
        have hnu : norm₂ (u i) = 1 := by unfold norm₂; rw [hu, Real.sqrt_one]
        rw [hnu, one_mul] at hcs
        linarith [neg_abs_le (∑ r : Fin k, u i r * (eAdd w).1 r)]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hneB fun j => ∑ c : Fin m, v j c * (eAdd w).2 c
      rw [hj₀]
      have hterm : ∑ s : Fin (k + m), bVec (finProdFinEquiv (i, j₀)) s * w s =
          (∑ r : Fin k, u i r * (eAdd w).1 r) + (∑ c : Fin m, v j₀ c * (eAdd w).2 c) := by
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [splitAddEquiv_fst]; simp [bVec, gordonBVec]
        · refine Finset.sum_congr rfl fun c _ => ?_
          have hnot : ¬ (k + c.1 < k) := by omega
          rw [splitAddEquiv_snd]; simp [bVec, gordonBVec, hnot]
      have hle := Finset.le_sup' (fun j => ∑ s : Fin (k + m), bVec (finProdFinEquiv (i, j)) s * w s) (Finset.mem_univ j₀)
      linarith
    have hsuph_int : Integrable (fun h : Fin m → ℝ => Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * h c)
        (stdGauss m) := by
      have hcont : Continuous (fun h : Fin m → ℝ => Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * h c) :=
        continuous_finset_sup' Finset.univ hneB (fun j (h : Fin m → ℝ) => ∑ c : Fin m, v j c * h c) fun j _ =>
          continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
      refine (integrable_norm₂ m).mono' hcont.aestronglyMeasurable ?_
      filter_upwards with h
      rw [Real.norm_eq_abs]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hneB fun j => ∑ c : Fin m, v j c * h c
      rw [hj₀]
      have hnv : norm₂ (v j₀) = 1 := by unfold norm₂; rw [hv, Real.sqrt_one]
      simpa [hnv] using abs_sum_mul_le_norm₂ (v j₀) h
    have hint_lo : Integrable (fun w : Fin (k + m) → ℝ =>
        (Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * (eAdd w).2 c) - norm₂ (eAdd w).1) (stdGauss (k + m)) := by
      have hprod_int : Integrable (fun p : (Fin k → ℝ) × (Fin m → ℝ) =>
          (Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * p.2 c) - norm₂ p.1)
          ((stdGauss k).prod (stdGauss m)) :=
        (hsuph_int.comp_snd (μ := stdGauss k) (ν := stdGauss m)).sub
          ((integrable_norm₂ k).comp_fst (μ := stdGauss k) (ν := stdGauss m))
      exact (hmpAdd.integrable_comp_emb eAdd.measurableEmbedding).mpr hprod_int
    calc (∫ h : Fin m → ℝ, Finset.univ.sup' hneB (fun j => ∑ c : Fin m, v j c * h c) ∂(stdGauss m)) - chiMean k
        = ∫ p : (Fin k → ℝ) × (Fin m → ℝ),
            ((Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * p.2 c) - norm₂ p.1)
            ∂((stdGauss k).prod (stdGauss m)) := by
          have hsub' : ∫ p : (Fin k → ℝ) × (Fin m → ℝ),
              ((Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * p.2 c) - norm₂ p.1)
              ∂((stdGauss k).prod (stdGauss m)) =
              (∫ p : (Fin k → ℝ) × (Fin m → ℝ), (Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * p.2 c)
                ∂((stdGauss k).prod (stdGauss m))) -
              (∫ p : (Fin k → ℝ) × (Fin m → ℝ), norm₂ p.1 ∂((stdGauss k).prod (stdGauss m))) :=
            integral_sub (hsuph_int.comp_snd (μ := stdGauss k) (ν := stdGauss m))
              ((integrable_norm₂ k).comp_fst (μ := stdGauss k) (ν := stdGauss m))
          rw [hsub',
            integral_prod_snd' (fun h : Fin m → ℝ => Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * h c),
            integral_prod_fst' (norm₂ (n := k))]
          rfl
      _ = ∫ w : Fin (k + m) → ℝ,
            ((Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * (eAdd w).2 c) - norm₂ (eAdd w).1)
            ∂(stdGauss (k + m)) := (hmpAdd.integral_comp' (g := fun p =>
              (Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * p.2 c) - norm₂ p.1)).symm
      _ ≤ ∫ w : Fin (k + m) → ℝ, mm (fun α => ∑ s, bVec α s * w s) ∂(stdGauss (k + m)) :=
          integral_mono hint_lo hmmY_int hpt
  linarith

/-! ### Part 4: Singular Values `sMax`, `sMin`, Sphere `ε`-Nets, and Expectation Bounds -/

/-- Largest singular value (operator 2-norm) of a `k × n` matrix. -/
noncomputable def sMax {k n : ℕ} (A : Mat k n) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, norm₂ x = 1 ∧ r = norm₂ (A.mulVec x)}

/-- Smallest singular value of `Bᵀ` (i.e., `inf_{‖u‖₂ = 1} ‖Bᵀ u‖₂`). -/
noncomputable def sMin {k m : ℕ} (B : Mat k m) : ℝ :=
  sInf {r : ℝ | ∃ u : Fin k → ℝ, norm₂ u = 1 ∧ r = norm₂ (B.transpose.mulVec u)}

/-- Frobenius norm of a `k × n` matrix. -/
noncomputable def frobNorm {k n : ℕ} (A : Mat k n) : ℝ :=
  norm₂ (matFlatEquiv k n A)

lemma frobNorm_nonneg {k n : ℕ} (A : Mat k n) : 0 ≤ frobNorm A :=
  norm₂_nonneg _

lemma frobNorm_sq {k n : ℕ} (A : Mat k n) :
    frobNorm A ^ 2 = ∑ i : Fin k, ∑ j : Fin n, A i j ^ 2 := by
  unfold frobNorm
  rw [norm₂_sq]
  exact matFlatEquiv_sum_sq (A := (A : Fin k → Fin n → ℝ))

lemma norm₂_mulVec_le_frob {k n : ℕ} (A : Mat k n) (x : Fin n → ℝ) :
    norm₂ (A.mulVec x) ≤ frobNorm A * norm₂ x := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (frobNorm_nonneg A) (norm₂_nonneg x))
  rw [norm₂_sq, mul_pow, frobNorm_sq, norm₂_sq]
  have hrow : ∀ i : Fin k, (A.mulVec x i) ^ 2 ≤ (∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, x j ^ 2) := by
    intro i
    have hcs := abs_sum_mul_le_norm₂ (fun j => A i j) x
    have hsq : (∑ j : Fin n, A i j * x j) ^ 2 ≤ ((norm₂ fun j => A i j) * norm₂ x) ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (mul_nonneg (norm₂_nonneg _) (norm₂_nonneg _))] using hcs)
    rw [mul_pow, norm₂_sq, norm₂_sq] at hsq
    simpa [Matrix.mulVec, dotProduct] using hsq
  calc ∑ i : Fin k, (A.mulVec x i) ^ 2
      ≤ ∑ i : Fin k, (∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, x j ^ 2) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin k, ∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, x j ^ 2) := (Finset.sum_mul _ _ _).symm

lemma norm₂_transpose_mulVec_le_frob {k m : ℕ} (B : Mat k m) (u : Fin k → ℝ) :
    norm₂ (B.transpose.mulVec u) ≤ frobNorm B * norm₂ u := by
  have h := norm₂_mulVec_le_frob B.transpose u
  have hf : frobNorm B.transpose = frobNorm B := by
    have hsq : frobNorm B.transpose ^ 2 = frobNorm B ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq, Finset.sum_comm]; rfl
    nlinarith [frobNorm_nonneg B.transpose, frobNorm_nonneg B]
  rwa [hf] at h

lemma sMax_bddAbove {k n : ℕ} (A : Mat k n) :
    BddAbove {r : ℝ | ∃ x : Fin n → ℝ, norm₂ x = 1 ∧ r = norm₂ (A.mulVec x)} := by
  refine ⟨frobNorm A, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  simpa [hx] using norm₂_mulVec_le_frob A x

lemma sMax_nonempty {k n : ℕ} (hn : 0 < n) (A : Mat k n) :
    {r : ℝ | ∃ x : Fin n → ℝ, norm₂ x = 1 ∧ r = norm₂ (A.mulVec x)}.Nonempty := by
  let e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have he0 : norm₂ e0 = 1 := by
    unfold norm₂; simp [e0, Pi.single_apply]
  exact ⟨norm₂ (A.mulVec e0), e0, he0, rfl⟩

lemma sMin_bddBelow {k m : ℕ} (B : Mat k m) :
    BddBelow {r : ℝ | ∃ u : Fin k → ℝ, norm₂ u = 1 ∧ r = norm₂ (B.transpose.mulVec u)} :=
  ⟨0, by rintro r ⟨u, _, rfl⟩; exact norm₂_nonneg _⟩

lemma sMin_nonempty {k m : ℕ} (hk : 0 < k) (B : Mat k m) :
    {r : ℝ | ∃ u : Fin k → ℝ, norm₂ u = 1 ∧ r = norm₂ (B.transpose.mulVec u)}.Nonempty := by
  let e0 : Fin k → ℝ := Pi.single ⟨0, hk⟩ 1
  have he0 : norm₂ e0 = 1 := by unfold norm₂; simp [e0, Pi.single_apply]
  exact ⟨norm₂ (B.transpose.mulVec e0), e0, he0, rfl⟩

lemma norm₂_mulVec_le_sMax {k n : ℕ} (A : Mat k n) (x : Fin n → ℝ) :
    norm₂ (A.mulVec x) ≤ sMax A * norm₂ x := by
  by_cases hx : norm₂ x = 0
  · have hx0 : x = 0 := by
      ext j
      have h1 := norm₂_coord_le x j
      rw [hx] at h1
      exact abs_nonpos_iff.mp h1
    simp [hx0, norm₂_zero]
  · have hx_pos : 0 < norm₂ x := lt_of_le_of_ne (norm₂_nonneg x) (Ne.symm hx)
    let u : Fin n → ℝ := (norm₂ x)⁻¹ • x
    have hu : norm₂ u = 1 := by
      rw [norm₂_smul, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx]
    have hle : norm₂ (A.mulVec u) ≤ sMax A :=
      le_csSup (sMax_bddAbove A) ⟨u, hu, rfl⟩
    have hsmul : A.mulVec u = (norm₂ x)⁻¹ • A.mulVec x := by
      simp [u, Matrix.mulVec_smul]
    rw [hsmul, norm₂_smul, abs_of_pos (inv_pos.mpr hx_pos)] at hle
    have := mul_le_mul_of_nonneg_right hle hx_pos.le
    rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hx, one_mul] at this

lemma sMin_mul_le_norm₂_transpose_mulVec {k m : ℕ} (B : Mat k m) (u : Fin k → ℝ) :
    sMin B * norm₂ u ≤ norm₂ (B.transpose.mulVec u) := by
  by_cases hu : norm₂ u = 0
  · rw [hu, mul_zero]; exact norm₂_nonneg _
  · have hu_pos : 0 < norm₂ u := lt_of_le_of_ne (norm₂_nonneg u) (Ne.symm hu)
    let w : Fin k → ℝ := (norm₂ u)⁻¹ • u
    have hw : norm₂ w = 1 := by
      rw [norm₂_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu]
    have hle : sMin B ≤ norm₂ (B.transpose.mulVec w) :=
      csInf_le (sMin_bddBelow B) ⟨w, hw, rfl⟩
    have hsmul : B.transpose.mulVec w = (norm₂ u)⁻¹ • B.transpose.mulVec u := by
      simp [w, Matrix.mulVec_smul]
    rw [hsmul, norm₂_smul, abs_of_pos (inv_pos.mpr hu_pos)] at hle
    have := mul_le_mul_of_nonneg_right hle hu_pos.le
    rwa [mul_comm ((norm₂ u)⁻¹), mul_assoc, inv_mul_cancel₀ hu, mul_one] at this

lemma sMax_lip {k n : ℕ} (hn : 0 < n) (A₁ A₂ : Mat k n) :
    |sMax A₁ - sMax A₂| ≤ frobNorm (A₁ - A₂) := by
  have h1 : ∀ M₁ M₂ : Mat k n, sMax M₁ - sMax M₂ ≤ frobNorm (M₁ - M₂) := by
    intro M₁ M₂
    have hle : sMax M₁ ≤ sMax M₂ + frobNorm (M₁ - M₂) := by
      refine csSup_le (sMax_nonempty hn M₁) ?_
      rintro r ⟨x, hx, rfl⟩
      have htri : norm₂ (M₁.mulVec x) ≤ norm₂ (M₂.mulVec x) + norm₂ ((M₁ - M₂).mulVec x) := by
        have heq : M₁.mulVec x = M₂.mulVec x + (M₁ - M₂).mulVec x := by
          rw [Matrix.sub_mulVec]; abel
        rw [heq]; exact norm₂_add_le _ _
      have h2 : norm₂ (M₂.mulVec x) ≤ sMax M₂ := le_csSup (sMax_bddAbove M₂) ⟨x, hx, rfl⟩
      have h3 : norm₂ ((M₁ - M₂).mulVec x) ≤ frobNorm (M₁ - M₂) := by
        simpa [hx] using norm₂_mulVec_le_frob (M₁ - M₂) x
      linarith
    linarith
  have hneg : frobNorm (A₂ - A₁) = frobNorm (A₁ - A₂) := by
    have hsq : frobNorm (A₂ - A₁) ^ 2 = frobNorm (A₁ - A₂) ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Matrix.sub_apply]; ring
    nlinarith [frobNorm_nonneg (A₂ - A₁), frobNorm_nonneg (A₁ - A₂)]
  rw [abs_le]
  exact ⟨by linarith [h1 A₂ A₁, hneg], h1 A₁ A₂⟩

lemma sMin_lip {k m : ℕ} (hk : 0 < k) (B₁ B₂ : Mat k m) :
    |sMin B₁ - sMin B₂| ≤ frobNorm (B₁ - B₂) := by
  have h1 : ∀ M₁ M₂ : Mat k m, sMin M₁ - sMin M₂ ≤ frobNorm (M₁ - M₂) := by
    intro M₁ M₂
    have hle : sMin M₁ - frobNorm (M₁ - M₂) ≤ sMin M₂ := by
      refine le_csInf (sMin_nonempty hk M₂) ?_
      rintro r ⟨u, hu, rfl⟩
      have htri : norm₂ (M₁.transpose.mulVec u) ≤
          norm₂ (M₂.transpose.mulVec u) + norm₂ ((M₁ - M₂).transpose.mulVec u) := by
        have heq : M₁.transpose.mulVec u =
            M₂.transpose.mulVec u + (M₁ - M₂).transpose.mulVec u := by
          rw [Matrix.transpose_sub, Matrix.sub_mulVec]; abel
        rw [heq]; exact norm₂_add_le _ _
      have h2 : sMin M₁ ≤ norm₂ (M₁.transpose.mulVec u) := csInf_le (sMin_bddBelow M₁) ⟨u, hu, rfl⟩
      have h3 : norm₂ ((M₁ - M₂).transpose.mulVec u) ≤ frobNorm (M₁ - M₂) := by
        simpa [hu] using norm₂_transpose_mulVec_le_frob (M₁ - M₂) u
      linarith
    linarith
  have hneg : frobNorm (B₂ - B₁) = frobNorm (B₁ - B₂) := by
    have hsq : frobNorm (B₂ - B₁) ^ 2 = frobNorm (B₁ - B₂) ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Matrix.sub_apply]; ring
    nlinarith [frobNorm_nonneg (B₂ - B₁), frobNorm_nonneg (B₁ - B₂)]
  rw [abs_le]
  exact ⟨by linarith [h1 B₂ B₁, hneg], h1 B₁ B₂⟩

/-- Existence of a finite `ε`-net on the Euclidean unit sphere `S^{d-1}` for `d > 0`, `ε > 0`. -/
lemma exists_sphere_eps_net {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ), 0 < N ∧ ∃ (w : Fin N → Fin d → ℝ),
      (∀ i, ∑ r : Fin d, w i r ^ 2 = 1) ∧
      (∀ x : Fin d → ℝ, norm₂ x = 1 → ∃ i : Fin N, norm₂ (x - w i) ≤ ε) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover
    (fun y : S => Metric.ball (y : EuclideanSpace ℝ (Fin d)) ε)
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩)
  have hS_ne : S.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, ← norm₂_eq_norm_toLp]
    unfold norm₂; simp [Pi.single_apply]
  have hF_ne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hS_ne
    have hmem := hF hx
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hy, _⟩ := hmem
    exact ⟨y, hy⟩
  have hcard : 0 < F.card := Finset.card_pos.mpr hF_ne
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, hcard, fun i => ((e i : S) : EuclideanSpace ℝ (Fin d)).ofLp, ?_, ?_⟩
  · intro i
    have hmem : ((e i : S) : EuclideanSpace ℝ (Fin d)) ∈ S := (e i : S).2
    rw [Metric.mem_sphere, dist_zero_right, ← norm₂_eq_norm_toLp] at hmem
    have := norm₂_sq ((e i : S) : EuclideanSpace ℝ (Fin d)).ofLp
    rw [hmem] at this; linarith
  · intro x hx
    have hxS : WithLp.toLp 2 x ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, ← norm₂_eq_norm_toLp]; exact hx
    have hcov := hF hxS
    simp only [Set.mem_iUnion, Metric.mem_ball] at hcov
    obtain ⟨y, hy, hdist⟩ := hcov
    let yF : F := ⟨y, hy⟩
    refine ⟨e.symm yF, ?_⟩
    have heq : ((e (e.symm yF) : S) : EuclideanSpace ℝ (Fin d)) = (y : EuclideanSpace ℝ (Fin d)) := by
      simp [yF]
    dsimp only
    rw [heq, norm₂_eq_norm_toLp]
    have hsub : WithLp.toLp 2 (x - (y : EuclideanSpace ℝ (Fin d)).ofLp) =
        WithLp.toLp 2 x - (y : EuclideanSpace ℝ (Fin d)) := rfl
    rw [hsub, ← dist_eq_norm]
    exact hdist.le

/-- **Gordon upper bound on `E[sMax A]`:** `E[sMax A] ≤ √n + √k` for `0 < k`, `0 < n`. -/
theorem integral_sMax_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ∫ A : Mat k n, sMax A ∂(gaussianMatrix k n) ≤ Real.sqrt n + Real.sqrt k := by
  have hsMax_lip_flat : ∀ x y : Fin (k * n) → ℝ,
      |sMax ((matFlatEquiv k n).symm x) - sMax ((matFlatEquiv k n).symm y)| ≤ norm₂ (x - y) := by
    intro x y
    have h := sMax_lip hn ((matFlatEquiv k n).symm x) ((matFlatEquiv k n).symm y)
    have hf : frobNorm (k := k) (n := n) ((matFlatEquiv k n).symm x - (matFlatEquiv k n).symm y) =
        norm₂ (x - y) := by
      unfold frobNorm
      congr 1
      ext p
      have hp := Equiv.apply_symm_apply finProdFinEquiv p
      set rc := finProdFinEquiv.symm p
      have heq : p = finProdFinEquiv (rc.1, rc.2) := hp.symm
      rw [heq, matFlatEquiv_apply]
      change ((matFlatEquiv k n).symm x) rc.1 rc.2 - ((matFlatEquiv k n).symm y) rc.1 rc.2 =
        x (finProdFinEquiv (rc.1, rc.2)) - y (finProdFinEquiv (rc.1, rc.2))
      rw [matFlatEquiv_symm_apply, matFlatEquiv_symm_apply]
    exact h.trans_eq hf
  have hsMax_int : Integrable (sMax (k := k) (n := n)) (gaussianMatrix k n) := by
    have hmp := (measurePreserving_matFlat k n).symm
    have h1 : Integrable (fun x : Fin (k * n) → ℝ => sMax ((matFlatEquiv k n).symm x)) (stdGauss (k * n)) := by
      have hcont : Continuous (fun x : Fin (k * n) → ℝ => sMax ((matFlatEquiv k n).symm x)) := by
        rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro δ hδ
        have hkn : 0 < ((k * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hn)
        have hsn : 0 < Real.sqrt ((k * n : ℕ) : ℝ) := Real.sqrt_pos.mpr hkn
        refine ⟨δ / Real.sqrt ((k * n : ℕ) : ℝ), div_pos hδ hsn, fun y hy => ?_⟩
        rw [Real.dist_eq]
        have hnorm : norm₂ (y - x) ≤ Real.sqrt ((k * n : ℕ) : ℝ) * dist y x := by
          refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          rw [norm₂_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          calc ∑ i : Fin (k * n), (y i - x i) ^ 2 ≤ ∑ _i : Fin (k * n), dist y x ^ 2 :=
                Finset.sum_le_sum fun i _ => by
                  have hci : |y i - x i| ≤ dist y x := by simpa [Real.dist_eq] using dist_le_pi_dist y x i
                  nlinarith [sq_abs (y i - x i), abs_nonneg (y i - x i), dist_nonneg (x := y) (y := x)]
            _ = ((k * n : ℕ) : ℝ) * dist y x ^ 2 := by simp
        exact (hsMax_lip_flat y x).trans_lt (hnorm.trans_lt (by rwa [mul_comm, ← lt_div_iff₀ hsn]))
      refine ((integrable_const |sMax ((matFlatEquiv k n).symm 0)|).add (integrable_norm₂ (k * n))).mono'
        hcont.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      change |sMax _| ≤ |sMax _| + norm₂ x
      have h := hsMax_lip_flat x 0; rw [sub_zero] at h
      linarith [abs_sub_abs_le_abs_sub (sMax ((matFlatEquiv k n).symm x)) (sMax ((matFlatEquiv k n).symm 0))]
    exact (hmp.integrable_comp_emb (matFlatEquiv k n).symm.measurableEmbedding).mp h1
  have hfrob_int : Integrable (frobNorm (k := k) (n := n)) (gaussianMatrix k n) :=
    ((measurePreserving_matFlat k n).integrable_comp_emb (matFlatEquiv k n).measurableEmbedding).mpr
      (integrable_norm₂ (k * n))
  -- Show `E[sMax A] ≤ chiMean k + chiMean n + 2 ε E[frobNorm A]` for every `ε > 0`!
  have heps : ∀ ε : ℝ, 0 < ε →
      ∫ A : Mat k n, sMax A ∂(gaussianMatrix k n) ≤
        chiMean k + chiMean n + 2 * ε * ∫ A : Mat k n, frobNorm A ∂(gaussianMatrix k n) := by
    intro ε hε
    obtain ⟨a, ha, u, hu, hu_cov⟩ := exists_sphere_eps_net hk hε
    obtain ⟨b, hb, v, hv, hv_cov⟩ := exists_sphere_eps_net hn hε
    have hne : (Finset.univ : Finset (Fin (a * b))).Nonempty := ⟨⟨0, Nat.mul_pos ha hb⟩, Finset.mem_univ _⟩
    have hpt : ∀ A : Mat k n, sMax A ≤
        Finset.univ.sup' hne (fun α =>
          let p := finProdFinEquiv.symm α
          ∑ r : Fin k, ∑ c : Fin n, u p.1 r * A r c * v p.2 c) + 2 * ε * frobNorm A := by
      intro A
      refine csSup_le (sMax_nonempty hn A) ?_
      rintro val ⟨x, hx, rfl⟩
      by_cases hAx : norm₂ (A.mulVec x) = 0
      · -- Even simpler: for any `x` with `‖x‖ = 1`, pick `y` with `‖y‖ = 1` such that `⟨y, A x⟩ = ‖A x‖`!
        rw [hAx]
        obtain ⟨j, hj⟩ := hv_cov x hx
        have h0 : 0 ≤ (Finset.univ.sup' hne (fun α =>
            let p := finProdFinEquiv.symm α
            ∑ r : Fin k, ∑ c : Fin n, u p.1 r * A r c * v p.2 c)) + 2 * ε * frobNorm A := by
          -- Wait: when `A x = 0`, pick `u_0, v_j`: `⟨u_0, A v_j⟩ = ⟨u_0, A (v_j - x)⟩ ≥ -ε ‖A‖_F`!
          have h1 : |∑ r : Fin k, ∑ c : Fin n, u ⟨0, ha⟩ r * A r c * v j c| ≤ ε * frobNorm A := by
            have hsum_eq : ∑ r : Fin k, ∑ c : Fin n, u ⟨0, ha⟩ r * A r c * v j c =
                ∑ r : Fin k, u ⟨0, ha⟩ r * (A.mulVec (v j - x) r) := by
              have hAx0 : A.mulVec x = 0 := by
                ext r; have := norm₂_coord_le (A.mulVec x) r; rw [hAx] at this; exact abs_nonpos_iff.mp this
              have hsub : A.mulVec (v j - x) = A.mulVec (v j) := by rw [Matrix.mulVec_sub, hAx0, sub_zero]
              rw [hsub]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [hsum_eq]
            have hnu : norm₂ (u ⟨0, ha⟩) = 1 := by unfold norm₂; rw [hu, Real.sqrt_one]
            calc |∑ r : Fin k, u ⟨0, ha⟩ r * A.mulVec (v j - x) r|
                ≤ norm₂ (u ⟨0, ha⟩) * norm₂ (A.mulVec (v j - x)) := abs_sum_mul_le_norm₂ _ _
              _ = norm₂ (A.mulVec (v j - x)) := by rw [hnu, one_mul]
              _ ≤ frobNorm A * norm₂ (v j - x) := norm₂_mulVec_le_frob A _
              _ = frobNorm A * norm₂ (x - v j) := by
                  have : v j - x = -(x - v j) := by abel
                  rw [this, norm₂_neg]
              _ ≤ frobNorm A * ε := mul_le_mul_of_nonneg_left hj (frobNorm_nonneg A)
              _ = ε * frobNorm A := mul_comm _ _
          have hle := Finset.le_sup' (fun α => let p := finProdFinEquiv.symm α
              ∑ r : Fin k, ∑ c : Fin n, u p.1 r * A r c * v p.2 c) (Finset.mem_univ (finProdFinEquiv (⟨0, ha⟩, j)))
          simp only [Equiv.symm_apply_apply] at hle
          linarith [neg_abs_le (∑ r : Fin k, ∑ c : Fin n, u ⟨0, ha⟩ r * A r c * v j c),
            mul_nonneg hε.le (frobNorm_nonneg A)]
        exact h0
      · have hAx_pos : 0 < norm₂ (A.mulVec x) := lt_of_le_of_ne (norm₂_nonneg _) (Ne.symm hAx)
        let y : Fin k → ℝ := (norm₂ (A.mulVec x))⁻¹ • A.mulVec x
        have hy : norm₂ y = 1 := by
          rw [norm₂_smul, abs_of_pos (inv_pos.mpr hAx_pos), inv_mul_cancel₀ hAx]
        obtain ⟨i, hi⟩ := hu_cov y hy
        obtain ⟨j, hj⟩ := hv_cov x hx
        have hdot_eq : ∑ r : Fin k, y r * A.mulVec x r = norm₂ (A.mulVec x) := by
          simp only [y, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← sq, ← norm₂_sq]
          field_simp [hAx]
        have hdiff1 : |∑ r : Fin k, (y r - u i r) * A.mulVec x r| ≤ ε * frobNorm A := by
          calc |∑ r : Fin k, (y r - u i r) * A.mulVec x r|
              ≤ norm₂ (y - u i) * norm₂ (A.mulVec x) := abs_sum_mul_le_norm₂ _ _
            _ ≤ ε * (frobNorm A * 1) := by
                refine mul_le_mul hi (by simpa [hx] using norm₂_mulVec_le_frob A x) (norm₂_nonneg _) hε.le
            _ = ε * frobNorm A := by ring
        have hdiff2 : |∑ r : Fin k, u i r * A.mulVec (x - v j) r| ≤ ε * frobNorm A := by
          have hnu : norm₂ (u i) = 1 := by unfold norm₂; rw [hu, Real.sqrt_one]
          calc |∑ r : Fin k, u i r * A.mulVec (x - v j) r|
              ≤ norm₂ (u i) * norm₂ (A.mulVec (x - v j)) := abs_sum_mul_le_norm₂ _ _
            _ = norm₂ (A.mulVec (x - v j)) := by rw [hnu, one_mul]
            _ ≤ frobNorm A * norm₂ (x - v j) := norm₂_mulVec_le_frob A _
            _ ≤ frobNorm A * ε := mul_le_mul_of_nonneg_left hj (frobNorm_nonneg A)
            _ = ε * frobNorm A := mul_comm _ _
        have hsplit : norm₂ (A.mulVec x) - (∑ r : Fin k, ∑ c : Fin n, u i r * A r c * v j c) =
            (∑ r : Fin k, (y r - u i r) * A.mulVec x r) +
              (∑ r : Fin k, u i r * A.mulVec (x - v j) r) := by
          rw [← hdot_eq]
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, sub_mul, mul_sub,
            Finset.sum_sub_distrib, Finset.mul_sum]
          have heq : ∑ r : Fin k, ∑ c : Fin n, u i r * (A r c * v j c) =
              ∑ r : Fin k, ∑ c : Fin n, u i r * A r c * v j c :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
          rw [heq]; ring
        have hle := Finset.le_sup' (fun α => let p := finProdFinEquiv.symm α
            ∑ r : Fin k, ∑ c : Fin n, u p.1 r * A r c * v p.2 c) (Finset.mem_univ (finProdFinEquiv (i, j)))
        simp only [Equiv.symm_apply_apply] at hle
        linarith [le_abs_self (∑ r : Fin k, (y r - u i r) * A.mulVec x r),
          le_abs_self (∑ r : Fin k, u i r * A.mulVec (x - v j) r)]
    have hsup_int : Integrable (fun A : Mat k n => Finset.univ.sup' hne fun α =>
        let p := finProdFinEquiv.symm α
        ∑ r : Fin k, ∑ c : Fin n, u p.1 r * A r c * v p.2 c) (gaussianMatrix k n) := by
      have hmp := (measurePreserving_matFlat k n).symm
      have h1 : Integrable (fun y : Fin (k * n) → ℝ => Finset.univ.sup' hne fun α =>
          let p := finProdFinEquiv.symm α
          ∑ r : Fin k, ∑ c : Fin n, u p.1 r * ((matFlatEquiv k n).symm y r c) * v p.2 c) (stdGauss (k * n)) := by
        have hcont : Continuous (fun y : Fin (k * n) → ℝ => Finset.univ.sup' hne fun α =>
            let p := finProdFinEquiv.symm α
            ∑ r : Fin k, ∑ c : Fin n, u p.1 r * ((matFlatEquiv k n).symm y r c) * v p.2 c) :=
          continuous_finset_sup' Finset.univ hne (fun α (y : Fin (k * n) → ℝ) =>
            ∑ r : Fin k, ∑ c : Fin n, u (finProdFinEquiv.symm α).1 r *
              ((matFlatEquiv k n).symm y r c) * v (finProdFinEquiv.symm α).2 c) fun α _ =>
            continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun c _ => by
              simp_rw [matFlatEquiv_symm_apply]; fun_prop
        refine (integrable_norm₂ (k * n)).mono' hcont.aestronglyMeasurable ?_
        filter_upwards with y
        rw [Real.norm_eq_abs]
        obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_sup' hne fun α =>
          ∑ r : Fin k, ∑ c : Fin n, u (finProdFinEquiv.symm α).1 r *
            ((matFlatEquiv k n).symm y r c) * v (finProdFinEquiv.symm α).2 c
        rw [hα₀]
        let A : Fin k → Fin n → ℝ := (matFlatEquiv k n).symm y
        let wvec : Fin (k * n) → ℝ := fun idx =>
          let rc := finProdFinEquiv.symm idx
          u (finProdFinEquiv.symm α₀).1 rc.1 * v (finProdFinEquiv.symm α₀).2 rc.2
        have heq_sum : ∑ r : Fin k, ∑ c : Fin n, u (finProdFinEquiv.symm α₀).1 r * A r c *
            v (finProdFinEquiv.symm α₀).2 c = ∑ idx : Fin (k * n), wvec idx * y idx := by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
          have hy : y (finProdFinEquiv (r, c)) = A r c := (matFlatEquiv_symm_apply y r c).symm
          simp only [wvec, Equiv.symm_apply_apply, hy]; ring
        have hw_norm : norm₂ wvec = 1 := by
          unfold norm₂
          have hsq : ∑ idx : Fin (k * n), wvec idx ^ 2 = 1 := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
            simp only [wvec, Equiv.symm_apply_apply, mul_pow]
            rw [← Finset.sum_mul_sum, hu, hv, mul_one]
          rw [hsq, Real.sqrt_one]
        rw [heq_sum]; simpa [hw_norm] using abs_sum_mul_le_norm₂ wvec y
      exact (hmp.integrable_comp_emb (matFlatEquiv k n).symm.measurableEmbedding).mp h1
    have hint := integral_mono hsMax_int (hsup_int.add (hfrob_int.const_mul (2 * ε))) hpt
    change _ ≤ ∫ A : Mat k n, ((Finset.univ.sup' hne fun α => let p := finProdFinEquiv.symm α
        ∑ r : Fin k, ∑ c : Fin n, u p.1 r * A r c * v p.2 c) + 2 * ε * frobNorm A) ∂(gaussianMatrix k n) at hint
    rw [integral_add hsup_int (hfrob_int.const_mul (2 * ε)), integral_const_mul] at hint
    have hg := gordon_finite_max ha hb u v hu hv
    linarith
  have hle_chi : ∫ A : Mat k n, sMax A ∂(gaussianMatrix k n) ≤ chiMean k + chiMean n := by
    have hlim : Tendsto (fun t : ℕ => chiMean k + chiMean n +
        2 * (1 / ((t : ℝ) + 1)) * ∫ A : Mat k n, frobNorm A ∂(gaussianMatrix k n))
        atTop (𝓝 (chiMean k + chiMean n)) := by
      have h0 : Tendsto (fun t : ℕ => 2 * (1 / ((t : ℝ) + 1)) *
          ∫ A : Mat k n, frobNorm A ∂(gaussianMatrix k n)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (hinv.const_mul 2).mul_const (∫ A : Mat k n, frobNorm A ∂(gaussianMatrix k n))
      simpa [add_zero] using tendsto_const_nhds.add h0
    exact ge_of_tendsto hlim (Eventually.of_forall fun t => heps (1 / ((t : ℝ) + 1)) (by positivity))
  linarith [chiMean_le_sqrt k, chiMean_le_sqrt n]

/-- **Gordon lower bound on `E[sMin B]`:** `√m - √k ≤ E[sMin B]` for `0 < k ≤ m`. -/
theorem integral_sMin_ge {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    Real.sqrt m - Real.sqrt k ≤ ∫ B : Mat k m, sMin B ∂(gaussianMatrix k m) := by
  have hm : 0 < m := lt_of_lt_of_le hk hkm
  have hsMin_lip_flat : ∀ x y : Fin (k * m) → ℝ,
      |sMin ((matFlatEquiv k m).symm x) - sMin ((matFlatEquiv k m).symm y)| ≤ norm₂ (x - y) := by
    intro x y
    have h := sMin_lip hk ((matFlatEquiv k m).symm x) ((matFlatEquiv k m).symm y)
    have hf : frobNorm (k := k) (n := m) ((matFlatEquiv k m).symm x - (matFlatEquiv k m).symm y) =
        norm₂ (x - y) := by
      unfold frobNorm
      congr 1; ext p
      have hp := Equiv.apply_symm_apply finProdFinEquiv p
      set rc := finProdFinEquiv.symm p
      have heq : p = finProdFinEquiv (rc.1, rc.2) := hp.symm
      rw [heq, matFlatEquiv_apply]
      change ((matFlatEquiv k m).symm x) rc.1 rc.2 - ((matFlatEquiv k m).symm y) rc.1 rc.2 =
        x (finProdFinEquiv (rc.1, rc.2)) - y (finProdFinEquiv (rc.1, rc.2))
      rw [matFlatEquiv_symm_apply, matFlatEquiv_symm_apply]
    exact h.trans_eq hf
  have hsMin_int : Integrable (sMin (k := k) (m := m)) (gaussianMatrix k m) := by
    have hmp := (measurePreserving_matFlat k m).symm
    have h1 : Integrable (fun x : Fin (k * m) → ℝ => sMin ((matFlatEquiv k m).symm x)) (stdGauss (k * m)) := by
      have hcont : Continuous (fun x : Fin (k * m) → ℝ => sMin ((matFlatEquiv k m).symm x)) := by
        rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro δ hδ
        have hkm' : 0 < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hm)
        have hsn : 0 < Real.sqrt ((k * m : ℕ) : ℝ) := Real.sqrt_pos.mpr hkm'
        refine ⟨δ / Real.sqrt ((k * m : ℕ) : ℝ), div_pos hδ hsn, fun y hy => ?_⟩
        rw [Real.dist_eq]
        have hnorm : norm₂ (y - x) ≤ Real.sqrt ((k * m : ℕ) : ℝ) * dist y x := by
          refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          rw [norm₂_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          calc ∑ i : Fin (k * m), (y i - x i) ^ 2 ≤ ∑ _i : Fin (k * m), dist y x ^ 2 :=
                Finset.sum_le_sum fun i _ => by
                  have hci : |y i - x i| ≤ dist y x := by simpa [Real.dist_eq] using dist_le_pi_dist y x i
                  nlinarith [sq_abs (y i - x i), abs_nonneg (y i - x i), dist_nonneg (x := y) (y := x)]
            _ = ((k * m : ℕ) : ℝ) * dist y x ^ 2 := by simp
        exact (hsMin_lip_flat y x).trans_lt (hnorm.trans_lt (by rwa [mul_comm, ← lt_div_iff₀ hsn]))
      refine ((integrable_const |sMin ((matFlatEquiv k m).symm 0)|).add (integrable_norm₂ (k * m))).mono'
        hcont.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      change |sMin _| ≤ |sMin _| + norm₂ x
      have h := hsMin_lip_flat x 0; rw [sub_zero] at h
      linarith [abs_sub_abs_le_abs_sub (sMin ((matFlatEquiv k m).symm x)) (sMin ((matFlatEquiv k m).symm 0))]
    exact (hmp.integrable_comp_emb (matFlatEquiv k m).symm.measurableEmbedding).mp h1
  have hfrob_int : Integrable (frobNorm (k := k) (n := m)) (gaussianMatrix k m) :=
    ((measurePreserving_matFlat k m).integrable_comp_emb (matFlatEquiv k m).measurableEmbedding).mpr
      (integrable_norm₂ (k * m))
  -- Show `(1 - ε) chiMean m - chiMean k ≤ E[sMin B] + ε E[frobNorm B]` for every `ε > 0`!
  have heps : ∀ ε : ℝ, 0 < ε →
      (1 - ε) * chiMean m - chiMean k ≤
        (∫ B : Mat k m, sMin B ∂(gaussianMatrix k m)) +
          ε * ∫ B : Mat k m, frobNorm B ∂(gaussianMatrix k m) := by
    intro ε hε
    obtain ⟨a, ha, u, hu, hu_cov⟩ := exists_sphere_eps_net hk hε
    obtain ⟨b, hb, v, hv, hv_cov⟩ := exists_sphere_eps_net hm hε
    have hneA : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
    have hneB : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
    -- Pointwise upper bound on `min_i max_j ⟨u_i, B v_j⟩ ≤ sMin B + ε frobNorm B`
    have hpt_B : ∀ B : Mat k m,
        Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB fun j =>
          ∑ r : Fin k, ∑ c : Fin m, u i r * B r c * v j c) ≤
          sMin B + ε * frobNorm B := by
      intro B
      -- Use compactness of `S^{k-1}` (or `sInf` approximation `∀ δ > 0`)!
      suffices ∀ δ : ℝ, 0 < δ →
          Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB fun j =>
            ∑ r : Fin k, ∑ c : Fin m, u i r * B r c * v j c) ≤ sMin B + δ + ε * frobNorm B by
        by_contra hlt
        push Not at hlt
        set d := (Finset.univ.inf' hneA (fun i => Finset.univ.sup' hneB fun j =>
            ∑ r : Fin k, ∑ c : Fin m, u i r * B r c * v j c)) - (sMin B + ε * frobNorm B)
        have hd : 0 < d / 2 := by dsimp only [d]; linarith
        linarith [this (d / 2) hd]
      intro δ hδ
      have hlt : sMin B < sMin B + δ := by linarith
      obtain ⟨val, ⟨u0, hu0, rfl⟩, hval_lt⟩ := exists_lt_of_csInf_lt (sMin_nonempty hk B) hlt
      obtain ⟨i, hi⟩ := hu_cov u0 hu0
      refine (Finset.inf'_le (fun i => Finset.univ.sup' hneB fun j =>
          ∑ r : Fin k, ∑ c : Fin m, u i r * B r c * v j c) (Finset.mem_univ i)).trans ?_
      refine Finset.sup'_le _ _ fun j _ => ?_
      have hdot : ∑ r : Fin k, ∑ c : Fin m, u i r * B r c * v j c =
          ∑ c : Fin m, B.transpose.mulVec (u i) c * v j c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hdot]
      have hnv : norm₂ (v j) = 1 := by unfold norm₂; rw [hv, Real.sqrt_one]
      have hcs : ∑ c : Fin m, B.transpose.mulVec (u i) c * v j c ≤ norm₂ (B.transpose.mulVec (u i)) := by
        have := abs_sum_mul_le_norm₂ (B.transpose.mulVec (u i)) (v j)
        rw [hnv, mul_one] at this; exact (le_abs_self _).trans this
      have htri : norm₂ (B.transpose.mulVec (u i)) ≤
          norm₂ (B.transpose.mulVec u0) + norm₂ (B.transpose.mulVec (u i - u0)) := by
        have heq : B.transpose.mulVec (u i) =
            B.transpose.mulVec u0 + B.transpose.mulVec (u i - u0) := by
          rw [Matrix.mulVec_sub]; abel
        rw [heq]; exact norm₂_add_le _ _
      have hdiff : norm₂ (B.transpose.mulVec (u i - u0)) ≤ ε * frobNorm B := by
        calc norm₂ (B.transpose.mulVec (u i - u0))
            ≤ frobNorm B * norm₂ (u i - u0) := norm₂_transpose_mulVec_le_frob B _
          _ = frobNorm B * norm₂ (u0 - u i) := by
              have : u i - u0 = -(u0 - u i) := by abel
              rw [this, norm₂_neg]
          _ ≤ frobNorm B * ε := mul_le_mul_of_nonneg_left hi (frobNorm_nonneg B)
          _ = ε * frobNorm B := mul_comm _ _
      linarith
    -- Pointwise lower bound on `max_j ⟨v_j, h⟩ ≥ (1 - ε) norm₂ h`
    have hpt_h : ∀ h : Fin m → ℝ,
        (1 - ε) * norm₂ h ≤ Finset.univ.sup' hneB (fun j => ∑ c : Fin m, v j c * h c) := by
      intro h
      by_cases hh : norm₂ h = 0
      · have hh0 : h = 0 := by
          ext c; have := norm₂_coord_le h c; rw [hh] at this; exact abs_nonpos_iff.mp this
        simp [hh0, norm₂_zero]
      · have hh_pos : 0 < norm₂ h := lt_of_le_of_ne (norm₂_nonneg h) (Ne.symm hh)
        let w : Fin m → ℝ := (norm₂ h)⁻¹ • h
        have hw : norm₂ w = 1 := by
          rw [norm₂_smul, abs_of_pos (inv_pos.mpr hh_pos), inv_mul_cancel₀ hh]
        obtain ⟨j, hj⟩ := hv_cov w hw
        have hdot : ∑ c : Fin m, w c * h c = norm₂ h := by
          simp only [w, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← sq, ← norm₂_sq]
          field_simp [hh]
        have hdiff : |∑ c : Fin m, (w c - v j c) * h c| ≤ ε * norm₂ h := by
          calc |∑ c : Fin m, (w c - v j c) * h c|
              ≤ norm₂ (w - v j) * norm₂ h := abs_sum_mul_le_norm₂ _ _
            _ ≤ ε * norm₂ h := mul_le_mul_of_nonneg_right hj (norm₂_nonneg h)
        have hsub : ∑ c : Fin m, w c * h c - ∑ c : Fin m, v j c * h c =
            ∑ c : Fin m, (w c - v j c) * h c := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ => by ring
        have hle := Finset.le_sup' (fun j => ∑ c : Fin m, v j c * h c) (Finset.mem_univ j)
        linarith [le_abs_self (∑ c : Fin m, (w c - v j c) * h c)]
    have hsuph_int : Integrable (fun h : Fin m → ℝ => Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * h c)
        (stdGauss m) := by
      have hcont : Continuous (fun h : Fin m → ℝ => Finset.univ.sup' hneB fun j => ∑ c : Fin m, v j c * h c) :=
        continuous_finset_sup' Finset.univ hneB (fun j (h : Fin m → ℝ) => ∑ c : Fin m, v j c * h c) fun j _ =>
          continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
      refine (integrable_norm₂ m).mono' hcont.aestronglyMeasurable ?_
      filter_upwards with h
      rw [Real.norm_eq_abs]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hneB fun j => ∑ c : Fin m, v j c * h c
      rw [hj₀]
      have hnv : norm₂ (v j₀) = 1 := by unfold norm₂; rw [hv, Real.sqrt_one]
      simpa [hnv] using abs_sum_mul_le_norm₂ (v j₀) h
    have hmm_B_int : Integrable (fun B : Mat k m => Finset.univ.inf' hneA fun i =>
        Finset.univ.sup' hneB fun j => ∑ r : Fin k, ∑ c : Fin m, u i r * B r c * v j c) (gaussianMatrix k m) := by
      have hmp := (measurePreserving_matFlat k m).symm
      have h1 : Integrable (fun y : Fin (k * m) → ℝ => Finset.univ.inf' hneA fun i =>
          Finset.univ.sup' hneB fun j => ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c)
          (stdGauss (k * m)) := by
        have hcont : Continuous (fun y : Fin (k * m) → ℝ => Finset.univ.inf' hneA fun i =>
            Finset.univ.sup' hneB fun j => ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) :=
          continuous_finset_inf' Finset.univ hneA (fun i (y : Fin (k * m) → ℝ) => Finset.univ.sup' hneB fun j =>
            ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) fun i _ =>
            continuous_finset_sup' Finset.univ hneB (fun j (y : Fin (k * m) → ℝ) =>
              ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c) fun j _ =>
              continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun c _ => by
                simp_rw [matFlatEquiv_symm_apply]; fun_prop
        refine (integrable_norm₂ (k * m)).mono' hcont.aestronglyMeasurable ?_
        filter_upwards with y
        rw [Real.norm_eq_abs]
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hneA fun i =>
            Finset.univ.sup' hneB fun j => ∑ r : Fin k, ∑ c : Fin m, u i r * ((matFlatEquiv k m).symm y r c) * v j c
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hneB fun j =>
            ∑ r : Fin k, ∑ c : Fin m, u i₀ r * ((matFlatEquiv k m).symm y r c) * v j c
        rw [hi₀, hj₀]
        let A : Fin k → Fin m → ℝ := (matFlatEquiv k m).symm y
        let wvec : Fin (k * m) → ℝ := fun idx =>
          let rc := finProdFinEquiv.symm idx
          u i₀ rc.1 * v j₀ rc.2
        have heq_sum : ∑ r : Fin k, ∑ c : Fin m, u i₀ r * A r c * v j₀ c = ∑ idx : Fin (k * m), wvec idx * y idx := by
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
          have hy : y (finProdFinEquiv (r, c)) = A r c := (matFlatEquiv_symm_apply y r c).symm
          simp only [wvec, Equiv.symm_apply_apply, hy]; ring
        have hw_norm : norm₂ wvec = 1 := by
          unfold norm₂
          have hsq : ∑ idx : Fin (k * m), wvec idx ^ 2 = 1 := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
            simp only [wvec, Equiv.symm_apply_apply, mul_pow]
            rw [← Finset.sum_mul_sum, hu, hv, mul_one]
          rw [hsq, Real.sqrt_one]
        rw [heq_sum]; simpa [hw_norm] using abs_sum_mul_le_norm₂ wvec y
      exact (hmp.integrable_comp_emb (matFlatEquiv k m).symm.measurableEmbedding).mp h1
    have h1 := integral_mono ((integrable_norm₂ m).const_mul (1 - ε)) hsuph_int hpt_h
    rw [integral_const_mul] at h1
    have h2 := gordon_finite_minMax ha hb u v hu hv
    have h3 := integral_mono hmm_B_int (hsMin_int.add (hfrob_int.const_mul ε)) hpt_B
    change _ ≤ ∫ B : Mat k m, (sMin B + ε * frobNorm B) ∂(gaussianMatrix k m) at h3
    rw [integral_add hsMin_int (hfrob_int.const_mul ε), integral_const_mul] at h3
    change (1 - ε) * chiMean m ≤ _ at h1
    linarith
  have hge_chi : chiMean m - chiMean k ≤ ∫ B : Mat k m, sMin B ∂(gaussianMatrix k m) := by
    have hlim : Tendsto (fun t : ℕ =>
        (1 - 1 / ((t : ℝ) + 1)) * chiMean m - chiMean k -
          (1 / ((t : ℝ) + 1)) * ∫ B : Mat k m, frobNorm B ∂(gaussianMatrix k m))
        atTop (𝓝 (chiMean m - chiMean k)) := by
      have hinv : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun t : ℕ => (1 - 1 / ((t : ℝ) + 1)) * chiMean m - chiMean k)
          atTop (𝓝 ((1 - 0) * chiMean m - chiMean k)) :=
        ((tendsto_const_nhds.sub hinv).mul_const _).sub tendsto_const_nhds
      have h2 : Tendsto (fun t : ℕ => (1 / ((t : ℝ) + 1)) * ∫ B : Mat k m, frobNorm B ∂(gaussianMatrix k m))
          atTop (𝓝 (0 * ∫ B : Mat k m, frobNorm B ∂(gaussianMatrix k m))) :=
        hinv.mul_const _
      simpa using h1.sub h2
    exact le_of_tendsto hlim (Eventually.of_forall fun t => by
      have := heps (1 / ((t : ℝ) + 1)) (by positivity)
      linarith)
  exact (sqrt_sub_le_chiMean_sub hk hkm).trans hge_chi

/-! ### Part 1: Spectral Inverse Square Root Reduction (`good_of_sMax_sMin`) -/

/-- If `sMax A ≤ α` and `0 < β ≤ sMin B` (with `0 < k`), then `(A, B)` is `Good` with constant `α / β`. -/
theorem good_of_sMax_sMin {k n m : ℕ} {A : Mat k n} {B : Mat k m} {α β : ℝ}
    (_hk : 0 < k) (_hα : 0 ≤ α) (hβ : 0 < β) (hA : sMax A ≤ α) (hB : β ≤ sMin B) :
    Good A B (α / β) := by
  dsimp only [Good]
  set Q : Mat k k := B * B.transpose
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Q, Matrix.transpose_mul]
  have hQ_quad : ∀ u : Fin k → ℝ, u ⬝ᵥ Q.mulVec u = norm₂ (B.transpose.mulVec u) ^ 2 := by
    intro u
    rw [norm₂_sq]
    change u ⬝ᵥ (B * B.transpose).mulVec u = _
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, sq]
  have hQ_pos : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun u hu => ?_⟩
    have hnu_pos : 0 < norm₂ u := by
      refine lt_of_le_of_ne (norm₂_nonneg u) (Ne.symm fun h0 => hu ?_)
      ext i
      have hci := norm₂_coord_le u i
      rw [h0] at hci
      exact abs_nonpos_iff.mp hci
    have hlow : β * norm₂ u ≤ norm₂ (B.transpose.mulVec u) :=
      (mul_le_mul_of_nonneg_right hB (norm₂_nonneg u)).trans (sMin_mul_le_norm₂_transpose_mulVec B u)
    have hpos : 0 < β * norm₂ u := mul_pos hβ hnu_pos
    have hsq : 0 < norm₂ (B.transpose.mulVec u) ^ 2 := by nlinarith
    simpa [star_trivial, hQ_quad u] using hsq
  have hdet_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_pos.det_pos.ne'
  refine ⟨hdet_unit, ?_⟩
  -- Spectral decomposition of `Q`: `Q = U * diagonal ev * Uᵀ`
  let U : Mat k k := (hQ_herm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let ev : Fin k → ℝ := hQ_herm.eigenvalues
  have hU_star : star U = U.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hU_orth1 : U * U.transpose = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff.mp hQ_herm.eigenvectorUnitary.prop)
    simpa [U, hU_star] using h
  have hU_orth2 : U.transpose * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff'.mp hQ_herm.eigenvectorUnitary.prop)
    simpa [U, hU_star] using h
  have hspec : Q = U * Matrix.diagonal ev * U.transpose := by
    have h := hQ_herm.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, hU_star, Matrix.mul_assoc] using h
  -- Orthogonality preserves Euclidean norm
  have hU_norm : ∀ v : Fin k → ℝ, norm₂ (U.mulVec v) = norm₂ v := by
    intro v
    have hsq : norm₂ (U.mulVec v) ^ 2 = norm₂ v ^ 2 := by
      rw [norm₂_sq, norm₂_sq]
      have h1 : ∑ i : Fin k, (U.mulVec v i) ^ 2 = U.mulVec v ⬝ᵥ U.mulVec v := by
        simp [dotProduct, sq]
      have h2 : U.mulVec v ⬝ᵥ U.mulVec v = v ⬝ᵥ (U.transpose * U).mulVec v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
      rw [h1, h2, hU_orth2, Matrix.one_mulVec]
      simp [dotProduct, sq]
    nlinarith [norm₂_nonneg (U.mulVec v), norm₂_nonneg v]
  have hUt_norm : ∀ w : Fin k → ℝ, norm₂ (U.transpose.mulVec w) = norm₂ w := by
    intro w
    have h := hU_norm (U.transpose.mulVec w)
    rw [Matrix.mulVec_mulVec, hU_orth1, Matrix.one_mulVec] at h
    exact h.symm
  -- Every eigenvalue satisfies `β ^ 2 ≤ ev i` (and hence `0 < ev i`)
  have hev_ge : ∀ i : Fin k, β ^ 2 ≤ ev i := by
    intro i
    let ei : Fin k → ℝ := Pi.single i 1
    let ui : Fin k → ℝ := U.mulVec ei
    have hei_norm : norm₂ ei = 1 := by unfold norm₂; simp [ei, Pi.single_apply]
    have hui_norm : norm₂ ui = 1 := by rw [hU_norm, hei_norm]
    have hQui : Q.mulVec ui = ev i • ui := by
      have h1 : (U.transpose * U).mulVec ei = ei := by rw [hU_orth2, Matrix.one_mulVec]
      calc Q.mulVec ui
          = (U * Matrix.diagonal ev * U.transpose).mulVec (U.mulVec ei) := by rw [hspec]
        _ = U.mulVec ((Matrix.diagonal ev).mulVec ((U.transpose * U).mulVec ei)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U.mulVec ((Matrix.diagonal ev).mulVec ei) := by rw [h1]
        _ = U.mulVec (ev i • ei) := by
            congr 1; ext r; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ei, Pi.single_apply]
            split_ifs with h <;> simp [h]
        _ = ev i • ui := by simp [ui, Matrix.mulVec_smul]
    have hquad_ui : ui ⬝ᵥ Q.mulVec ui = ev i := by
      rw [hQui, dotProduct_smul, smul_eq_mul]
      have hdot : ui ⬝ᵥ ui = 1 := by
        have hsq := norm₂_sq ui
        rw [hui_norm, one_pow] at hsq
        simpa [dotProduct, sq] using hsq.symm
      rw [hdot, mul_one]
    have hlow : β ≤ norm₂ (B.transpose.mulVec ui) := by
      have h1 := (mul_le_mul_of_nonneg_right hB (norm₂_nonneg ui)).trans
        (sMin_mul_le_norm₂_transpose_mulVec B ui)
      simpa [hui_norm] using h1
    have hsq : β ^ 2 ≤ norm₂ (B.transpose.mulVec ui) ^ 2 := by nlinarith
    rwa [← hQ_quad ui, hquad_ui] at hsq
  have hev_pos : ∀ i : Fin k, 0 < ev i := fun i => lt_of_lt_of_le (sq_pos_of_pos hβ) (hev_ge i)
  -- Construct `S = U * diagonal (1 / √(ev i)) * Uᵀ`
  let dS : Fin k → ℝ := fun i => (Real.sqrt (ev i))⁻¹
  let S : Mat k k := U * Matrix.diagonal dS * U.transpose
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  have hS_pos : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_herm, fun w hw => ?_⟩
    let v : Fin k → ℝ := U.transpose.mulVec w
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hw
      have h1 : U.mulVec v = w := by rw [Matrix.mulVec_mulVec, hU_orth1, Matrix.one_mulVec]
      rw [hv0, Matrix.mulVec_zero] at h1
      exact h1.symm
    have hquad : star w ⬝ᵥ S.mulVec w = ∑ i : Fin k, dS i * v i ^ 2 := by
      rw [star_trivial]
      have h1 : S.mulVec w = U.mulVec ((Matrix.diagonal dS).mulVec v) := by
        simp only [S, v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [v, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    refine Finset.sum_pos' (fun i _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)) ?_
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hev_pos i₀))) (sq_pos_of_ne_zero hi₀)
  have hSS : S * S = U * Matrix.diagonal (fun i => (ev i)⁻¹) * U.transpose := by
    have h1 : S * S = U * (Matrix.diagonal dS * (U.transpose * U) * Matrix.diagonal dS) * U.transpose := by
      simp only [S, Matrix.mul_assoc]
    have hd : (fun i : Fin k => dS i * dS i) = fun i => (ev i)⁻¹ := by
      funext i; simp only [dS, ← sq, inv_pow, Real.sq_sqrt (hev_pos i).le]
    rw [h1, hU_orth2, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hd]
  have hSS_Q : (S * S) * Q = 1 := by
    have h1 : (S * S) * Q =
        U * (Matrix.diagonal (fun i => (ev i)⁻¹) * (U.transpose * U) * Matrix.diagonal ev) * U.transpose := by
      rw [hSS, hspec]; simp only [Matrix.mul_assoc]
    rw [h1, hU_orth2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun i : Fin k => (ev i)⁻¹ * ev i) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; ext i; exact inv_mul_cancel₀ (hev_pos i).ne'
    rw [hdiag1, Matrix.mul_one, hU_orth1]
  have hSS_inv : S * S = Q⁻¹ := (Matrix.inv_eq_left_inv hSS_Q).symm
  -- Operator norm bound on `S`: `‖S w‖₂ ≤ β⁻¹ ‖w‖₂`
  have hS_op : ∀ w : Fin k → ℝ, norm₂ (S.mulVec w) ≤ β⁻¹ * norm₂ w := by
    intro w
    let v : Fin k → ℝ := U.transpose.mulVec w
    have hSw : S.mulVec w = U.mulVec (fun i => dS i * v i) := by
      dsimp only [S, v]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext i; simp [Matrix.mulVec_diagonal]
    have hsq : norm₂ (S.mulVec w) ^ 2 ≤ (β⁻¹ * norm₂ w) ^ 2 := by
      rw [hSw, hU_norm, norm₂_sq, mul_pow, ← hUt_norm w, norm₂_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow]
      have hdS_sq : dS i ^ 2 = (ev i)⁻¹ := by
        simp only [dS, inv_pow, Real.sq_sqrt (hev_pos i).le]
      rw [hdS_sq, inv_pow]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hβ) (hev_ge i)) (sq_nonneg _)
    nlinarith [norm₂_nonneg (S.mulVec w), mul_nonneg (inv_nonneg.mpr hβ.le) (norm₂_nonneg w)]
  refine ⟨S, hS_pos, hSS_inv, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc norm₂ (S.mulVec (A.mulVec x))
      ≤ β⁻¹ * norm₂ (A.mulVec x) := hS_op _
    _ ≤ β⁻¹ * (sMax A * norm₂ x) := mul_le_mul_of_nonneg_left (norm₂_mulVec_le_sMax A x) (inv_nonneg.mpr hβ.le)
    _ ≤ β⁻¹ * (α * norm₂ x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm₂_nonneg x)) (inv_nonneg.mpr hβ.le)
    _ = α / β * norm₂ x := by ring

/-! ### Part 2: Continuity & Measurability of `sMax` and `sMin`, plus Tail Bounds via Concentration -/

private lemma matFlatEquiv_symm_entry {k n : ℕ} (x : Fin (k * n) → ℝ) (i : Fin k) (j : Fin n) :
    (matFlatEquiv k n).symm x i j = x (finProdFinEquiv (i, j)) := by
  have h := matFlatEquiv_apply ((matFlatEquiv k n).symm x) i j
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

lemma continuous_sMax_flat {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Continuous (fun x : Fin (k * n) → ℝ => sMax ((matFlatEquiv k n).symm x)) := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro δ hδ
  have hkn : 0 < ((k * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hn)
  have hsn : 0 < Real.sqrt ((k * n : ℕ) : ℝ) := Real.sqrt_pos.mpr hkn
  refine ⟨δ / Real.sqrt ((k * n : ℕ) : ℝ), div_pos hδ hsn, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have hlip : |sMax ((matFlatEquiv k n).symm y) - sMax ((matFlatEquiv k n).symm x)| ≤ norm₂ (y - x) := by
    have h := sMax_lip hn ((matFlatEquiv k n).symm y) ((matFlatEquiv k n).symm x)
    have hf : frobNorm (k := k) (n := n) ((matFlatEquiv k n).symm y - (matFlatEquiv k n).symm x) =
        norm₂ (y - x) := by
      unfold frobNorm; congr 1; ext p
      have hp := Equiv.apply_symm_apply finProdFinEquiv p
      set rc := finProdFinEquiv.symm p
      have heq : p = finProdFinEquiv (rc.1, rc.2) := hp.symm
      rw [heq, matFlatEquiv_apply]
      change ((matFlatEquiv k n).symm y) rc.1 rc.2 - ((matFlatEquiv k n).symm x) rc.1 rc.2 =
        y (finProdFinEquiv (rc.1, rc.2)) - x (finProdFinEquiv (rc.1, rc.2))
      rw [matFlatEquiv_symm_entry, matFlatEquiv_symm_entry]
    exact h.trans_eq hf
  have hnorm : norm₂ (y - x) ≤ Real.sqrt ((k * n : ℕ) : ℝ) * dist y x := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [norm₂_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : Fin (k * n), (y i - x i) ^ 2 ≤ ∑ _i : Fin (k * n), dist y x ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have hci : |y i - x i| ≤ dist y x := by simpa [Real.dist_eq] using dist_le_pi_dist y x i
            nlinarith [sq_abs (y i - x i), abs_nonneg (y i - x i), dist_nonneg (x := y) (y := x)]
      _ = ((k * n : ℕ) : ℝ) * dist y x ^ 2 := by simp
  exact hlip.trans_lt (hnorm.trans_lt (by rwa [mul_comm, ← lt_div_iff₀ hsn]))

lemma continuous_sMin_flat {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    Continuous (fun x : Fin (k * m) → ℝ => sMin ((matFlatEquiv k m).symm x)) := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro δ hδ
  have hkm : 0 < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hm)
  have hsn : 0 < Real.sqrt ((k * m : ℕ) : ℝ) := Real.sqrt_pos.mpr hkm
  refine ⟨δ / Real.sqrt ((k * m : ℕ) : ℝ), div_pos hδ hsn, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have hlip : |sMin ((matFlatEquiv k m).symm y) - sMin ((matFlatEquiv k m).symm x)| ≤ norm₂ (y - x) := by
    have h := sMin_lip hk ((matFlatEquiv k m).symm y) ((matFlatEquiv k m).symm x)
    have hf : frobNorm (k := k) (n := m) ((matFlatEquiv k m).symm y - (matFlatEquiv k m).symm x) =
        norm₂ (y - x) := by
      unfold frobNorm; congr 1; ext p
      have hp := Equiv.apply_symm_apply finProdFinEquiv p
      set rc := finProdFinEquiv.symm p
      have heq : p = finProdFinEquiv (rc.1, rc.2) := hp.symm
      rw [heq, matFlatEquiv_apply]
      change ((matFlatEquiv k m).symm y) rc.1 rc.2 - ((matFlatEquiv k m).symm x) rc.1 rc.2 =
        y (finProdFinEquiv (rc.1, rc.2)) - x (finProdFinEquiv (rc.1, rc.2))
      rw [matFlatEquiv_symm_entry, matFlatEquiv_symm_entry]
    exact h.trans_eq hf
  have hnorm : norm₂ (y - x) ≤ Real.sqrt ((k * m : ℕ) : ℝ) * dist y x := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [norm₂_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : Fin (k * m), (y i - x i) ^ 2 ≤ ∑ _i : Fin (k * m), dist y x ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have hci : |y i - x i| ≤ dist y x := by simpa [Real.dist_eq] using dist_le_pi_dist y x i
            nlinarith [sq_abs (y i - x i), abs_nonneg (y i - x i), dist_nonneg (x := y) (y := x)]
      _ = ((k * m : ℕ) : ℝ) * dist y x ^ 2 := by simp
  exact hlip.trans_lt (hnorm.trans_lt (by rwa [mul_comm, ← lt_div_iff₀ hsn]))

lemma measurable_sMax {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Measurable (sMax (k := k) (n := n)) := by
  have heq : (sMax (k := k) (n := n)) =
      (fun x : Fin (k * n) → ℝ => sMax ((matFlatEquiv k n).symm x)) ∘ matFlatEquiv k n := by
    funext A; exact (congr_arg (sMax (k := k) (n := n)) (MeasurableEquiv.symm_apply_apply (matFlatEquiv k n) A)).symm
  rw [heq]
  exact (continuous_sMax_flat hk hn).measurable.comp (matFlatEquiv k n).measurable

lemma measurable_sMin {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    Measurable (sMin (k := k) (m := m)) := by
  have heq : (sMin (k := k) (m := m)) =
      (fun x : Fin (k * m) → ℝ => sMin ((matFlatEquiv k m).symm x)) ∘ matFlatEquiv k m := by
    funext B; exact (congr_arg (sMin (k := k) (m := m)) (MeasurableEquiv.symm_apply_apply (matFlatEquiv k m) B)).symm
  rw [heq]
  exact (continuous_sMin_flat hk hm).measurable.comp (matFlatEquiv k m).measurable

/-- Upper tail bound for `sMax A`: `P(sMax A > √n + √k + t) ≤ exp(-t² / 2)`. -/
theorem gaussianMatrix_sMax_tail {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    gaussianMatrix k n {A : Mat k n | Real.sqrt n + Real.sqrt k + t < sMax A} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  let u : (Fin (k * n) → ℝ) → ℝ := fun x => sMax ((matFlatEquiv k n).symm x)
  have hu_lip : ∀ x y : Fin (k * n) → ℝ, |u x - u y| ≤ norm₂ (x - y) := by
    intro x y
    have h := sMax_lip hn ((matFlatEquiv k n).symm x) ((matFlatEquiv k n).symm y)
    have hf : frobNorm (k := k) (n := n) ((matFlatEquiv k n).symm x - (matFlatEquiv k n).symm y) =
        norm₂ (x - y) := by
      unfold frobNorm; congr 1; ext p
      have hp := Equiv.apply_symm_apply finProdFinEquiv p
      set rc := finProdFinEquiv.symm p
      have heq : p = finProdFinEquiv (rc.1, rc.2) := hp.symm
      rw [heq, matFlatEquiv_apply]
      change ((matFlatEquiv k n).symm x) rc.1 rc.2 - ((matFlatEquiv k n).symm y) rc.1 rc.2 =
        x (finProdFinEquiv (rc.1, rc.2)) - y (finProdFinEquiv (rc.1, rc.2))
      rw [matFlatEquiv_symm_entry, matFlatEquiv_symm_entry]
    exact h.trans_eq hf
  have hmean : ∫ x : Fin (k * n) → ℝ, u x ∂(stdGauss (k * n)) ≤ Real.sqrt n + Real.sqrt k := by
    have hmp := (measurePreserving_matFlat k n).symm
    have heq := hmp.integral_comp' (g := sMax (k := k) (n := n))
    change ∫ x : Fin (k * n) → ℝ, u x ∂(stdGauss (k * n)) =
      ∫ A : Mat k n, sMax A ∂(gaussianMatrix k n) at heq
    rw [heq]
    exact integral_sMax_le hk hn
  have hconc := stdGauss_lipschitz_tail_upper (N := k * n) hu_lip ht
  have hpre : {A : Fin k → Fin n → ℝ | Real.sqrt n + Real.sqrt k + t < sMax (Matrix.of A)} =
      (matFlatEquiv k n) ⁻¹' {x : Fin (k * n) → ℝ | Real.sqrt n + Real.sqrt k + t < u x} := by
    ext A; simp only [Set.mem_preimage, Set.mem_ofPred_eq, u]
    rw [MeasurableEquiv.symm_apply_apply]; rfl
  have hmpF : MeasurePreserving (matFlatEquiv k n) (Measure.pi fun _ : Fin k => stdGauss n) (stdGauss (k * n)) :=
    measurePreserving_matFlat k n
  have hstep : (Measure.pi fun _ : Fin k => stdGauss n)
      {A : Fin k → Fin n → ℝ | Real.sqrt n + Real.sqrt k + t < sMax (Matrix.of A)} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    rw [hpre, hmpF.measure_preimage
      ((measurableSet_lt measurable_const (continuous_sMax_flat hk hn).measurable).nullMeasurableSet)]
    refine (measure_mono ?_).trans hconc
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  exact hstep

/-- Lower tail bound for `sMin B`: `P(sMin B < √m - √k - s) ≤ exp(-s² / 2)` for `0 < k ≤ m`. -/
theorem gaussianMatrix_sMin_tail {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) {s : ℝ} (hs : 0 < s) :
    gaussianMatrix k m {B : Mat k m | sMin B < Real.sqrt m - Real.sqrt k - s} ≤
      ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) := by
  have hm : 0 < m := lt_of_lt_of_le hk hkm
  let u : (Fin (k * m) → ℝ) → ℝ := fun x => sMin ((matFlatEquiv k m).symm x)
  have hu_lip : ∀ x y : Fin (k * m) → ℝ, |u x - u y| ≤ norm₂ (x - y) := by
    intro x y
    have h := sMin_lip hk ((matFlatEquiv k m).symm x) ((matFlatEquiv k m).symm y)
    have hf : frobNorm (k := k) (n := m) ((matFlatEquiv k m).symm x - (matFlatEquiv k m).symm y) =
        norm₂ (x - y) := by
      unfold frobNorm; congr 1; ext p
      have hp := Equiv.apply_symm_apply finProdFinEquiv p
      set rc := finProdFinEquiv.symm p
      have heq : p = finProdFinEquiv (rc.1, rc.2) := hp.symm
      rw [heq, matFlatEquiv_apply]
      change ((matFlatEquiv k m).symm x) rc.1 rc.2 - ((matFlatEquiv k m).symm y) rc.1 rc.2 =
        x (finProdFinEquiv (rc.1, rc.2)) - y (finProdFinEquiv (rc.1, rc.2))
      rw [matFlatEquiv_symm_entry, matFlatEquiv_symm_entry]
    exact h.trans_eq hf
  have hmean : Real.sqrt m - Real.sqrt k ≤ ∫ x : Fin (k * m) → ℝ, u x ∂(stdGauss (k * m)) := by
    have hmp := (measurePreserving_matFlat k m).symm
    have heq := hmp.integral_comp' (g := sMin (k := k) (m := m))
    change ∫ x : Fin (k * m) → ℝ, u x ∂(stdGauss (k * m)) =
      ∫ B : Mat k m, sMin B ∂(gaussianMatrix k m) at heq
    rw [heq]
    exact integral_sMin_ge hk hkm
  have hconc := stdGauss_lipschitz_tail_lower (N := k * m) hu_lip hs
  have hpre : {B : Fin k → Fin m → ℝ | sMin (Matrix.of B) < Real.sqrt m - Real.sqrt k - s} =
      (matFlatEquiv k m) ⁻¹' {x : Fin (k * m) → ℝ | u x < Real.sqrt m - Real.sqrt k - s} := by
    ext B; simp only [Set.mem_preimage, Set.mem_ofPred_eq, u]
    rw [MeasurableEquiv.symm_apply_apply]; rfl
  have hmpF : MeasurePreserving (matFlatEquiv k m) (Measure.pi fun _ : Fin k => stdGauss m) (stdGauss (k * m)) :=
    measurePreserving_matFlat k m
  have hstep : (Measure.pi fun _ : Fin k => stdGauss m)
      {B : Fin k → Fin m → ℝ | sMin (Matrix.of B) < Real.sqrt m - Real.sqrt k - s} ≤
      ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) := by
    rw [hpre, hmpF.measure_preimage
      ((measurableSet_lt (continuous_sMin_flat hk hm).measurable measurable_const).nullMeasurableSet)]
    refine (measure_mono ?_).trans hconc
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  exact hstep

/-! ### Part 3: Square Submatrix Cofactor-Distance Bound (Conjunct 2) -/

/-- 1D standard Gaussian mass of `(-R, R)` is at most `R` for `R ≥ 0`. -/
private lemma gaussianReal_Ioo_le {R : ℝ} (hR : 0 ≤ R) :
    gaussianReal 0 1 (Set.Ioo (-R) R) ≤ ENNReal.ofReal R := by
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hmul := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
    simpa [mul_one, neg_div] using hmul
  have hint_le : ∫ x in Set.Ioo (-R) R, gaussianPDFReal 0 1 x ≤
      ∫ _x in Set.Ioo (-R) R, (Real.sqrt (2 * Real.pi))⁻¹ := by
    refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo (fun x _ => hpdf_le x)
    exact (integrable_gaussianPDFReal 0 1).integrableOn
  have hconst : ∫ _x in Set.Ioo (-R) R, (Real.sqrt (2 * Real.pi))⁻¹ =
      (2 * R) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo, smul_eq_mul]
    have hlen : (ENNReal.ofReal (R - -R)).toReal = 2 * R := by
      rw [ENNReal.toReal_ofReal (by linarith)]; ring
    rw [hlen]
  have hsqrt : 2 ≤ Real.sqrt (2 * Real.pi) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith [Real.pi_gt_three]
  have hinv : 2 * (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    have hpos : 0 < Real.sqrt (2 * Real.pi) := lt_of_lt_of_le two_pos hsqrt
    rw [← div_eq_mul_inv, div_le_one hpos]
    exact hsqrt
  calc ∫ x in Set.Ioo (-R) R, gaussianPDFReal 0 1 x
      ≤ (2 * R) * (Real.sqrt (2 * Real.pi))⁻¹ := hconst ▸ hint_le
    _ = R * (2 * (Real.sqrt (2 * Real.pi))⁻¹) := by ring
    _ ≤ R * 1 := mul_le_mul_of_nonneg_left hinv hR
    _ = R := mul_one R

/-- Row/column coordinate projection `Fin k ↪ Fin m` preserves `stdGauss`. -/
private lemma measurePreserving_projCols {k m : ℕ} (hkm : k ≤ m) :
    MeasurePreserving (fun v : Fin m → ℝ => fun j : Fin k => v ⟨j.1, lt_of_lt_of_le j.2 hkm⟩)
      (stdGauss m) (stdGauss k) := by
  have heq_m : k + (m - k) = m := Nat.add_sub_of_le hkm
  let eCongr : Fin (k + (m - k)) ≃ Fin m := finCongr heq_m
  let e1 : (Fin m → ℝ) ≃ᵐ (Fin (k + (m - k)) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eCongr).symm
  have hmp1 : MeasurePreserving e1 (stdGauss m) (stdGauss (k + (m - k))) :=
    (measurePreserving_piCongrLeft (fun _ : Fin m => gaussianReal 0 1) eCongr).symm
  let p : Fin (k + (m - k)) → Prop := fun i => i.1 < k
  let eL : Fin k ≃ {i : Fin (k + (m - k)) // p i} :=
    ⟨fun r => ⟨Fin.castAdd (m - k) r, r.2⟩, fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let eR : Fin (m - k) ≃ {i : Fin (k + (m - k)) // ¬ p i} :=
    ⟨fun c => ⟨Fin.natAdd k c, by simp [p]⟩, fun x => ⟨x.1.1 - k, by omega⟩,
      fun c => by ext; simp, fun x => by ext; simp only [Fin.val_natAdd]; have := x.2; dsimp [p] at this; omega⟩
  have hmpSub := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin (k + (m - k)) => gaussianReal 0 1) p
  have hmpL : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).symm
      (Measure.pi fun _ : {i : Fin (k + (m - k)) // p i} => gaussianReal 0 1) (stdGauss k) :=
    (measurePreserving_piCongrLeft (fun _ : {i : Fin (k + (m - k)) // p i} => gaussianReal 0 1) eL).symm
  have hmpR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR).symm
      (Measure.pi fun _ : {i : Fin (k + (m - k)) // ¬ p i} => gaussianReal 0 1) (stdGauss (m - k)) :=
    (measurePreserving_piCongrLeft (fun _ : {i : Fin (k + (m - k)) // ¬ p i} => gaussianReal 0 1) eR).symm
  have hmpSplit := ((hmpL.prod hmpR).comp hmpSub).comp hmp1
  have hmpFst : MeasurePreserving Prod.fst ((stdGauss k).prod (stdGauss (m - k))) (stdGauss k) :=
    MeasureTheory.measurePreserving_fst
  have hcomp := hmpFst.comp hmpSplit
  have hfun : (Prod.fst ∘ ⇑((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).symm.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR).symm) ∘
      ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (k + (m - k)) => ℝ) p) ∘ ⇑e1) =
      fun v : Fin m → ℝ => fun j : Fin k => v ⟨j.1, lt_of_lt_of_le j.2 hkm⟩ := by
    ext v j
    rfl
  exact hfun ▸ hcomp

/-- Deleting one row and one column of a `(d + 1) × (d + 1)` Gaussian matrix yields a `d × d` Gaussian matrix. -/
private lemma measurePreserving_submatrix_succAbove {d : ℕ} (j : Fin (d + 1)) :
    MeasurePreserving (fun M : Mat (d + 1) (d + 1) => M.submatrix j.succAbove j.succAbove)
      (gaussianMatrix (d + 1) (d + 1) : Measure (Mat (d + 1) (d + 1)))
      (gaussianMatrix d d : Measure (Mat d d)) := by
  have hrow_del : MeasurePreserving (fun v : Fin (d + 1) → ℝ => fun c : Fin d => v (j.succAbove c))
      (stdGauss (d + 1)) (stdGauss d) := by
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussianReal 0 1) j
    have h2 : MeasurePreserving Prod.snd ((gaussianReal 0 1).prod (stdGauss d)) (stdGauss d) :=
      MeasureTheory.measurePreserving_snd
    exact h2.comp h1
  have h1 := measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => stdGauss (d + 1)) j
  have h2 : MeasurePreserving Prod.snd
      ((stdGauss (d + 1)).prod (Measure.pi fun _ : Fin d => stdGauss (d + 1)))
      (Measure.pi fun _ : Fin d => stdGauss (d + 1)) :=
    MeasureTheory.measurePreserving_snd
  have h3 : MeasurePreserving (fun (M : Fin d → Fin (d + 1) → ℝ) (i : Fin d) (c : Fin d) => M i (j.succAbove c))
      (Measure.pi fun _ : Fin d => stdGauss (d + 1)) (Measure.pi fun _ : Fin d => stdGauss d) :=
    MeasureTheory.measurePreserving_pi _ _ (fun _ => hrow_del)
  exact h3.comp (h2.comp h1)

/-- Diagonal adjugate entry equals the principal minor obtained by deleting row `j` and column `j`. -/
private lemma adjugate_diag_eq_det_submatrix {d : ℕ} (M : Mat (d + 1) (d + 1)) (j : Fin (d + 1)) :
    M.adjugate j j = (M.submatrix j.succAbove j.succAbove).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ j]
  have hterm : ∀ c : Fin (d + 1),
      (-1 : ℝ) ^ ((j : ℕ) + (c : ℕ)) * (M.updateRow j (Pi.single j 1) j c) *
        ((M.updateRow j (Pi.single j 1)).submatrix j.succAbove c.succAbove).det =
      if c = j then (M.submatrix j.succAbove j.succAbove).det else 0 := by
    intro c
    rw [Matrix.updateRow_self]
    by_cases hcj : c = j
    · subst hcj
      rw [Pi.single_eq_same, if_pos rfl]
      have hsign : (-1 : ℝ) ^ ((c : ℕ) + (c : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hsub : (M.updateRow c (Pi.single c 1)).submatrix c.succAbove c.succAbove =
          M.submatrix c.succAbove c.succAbove := by
        ext i r
        simp [Matrix.submatrix]
      rw [hsign, hsub, one_mul, one_mul]
    · rw [Pi.single_eq_of_ne hcj, if_neg hcj]; ring
  simp_rw [hterm]
  simp

private lemma continuous_det_fn (d : ℕ) :
    Continuous (fun M : Fin d → Fin d → ℝ => (Matrix.of M).det) := by
  have heq : (fun M : Fin d → Fin d → ℝ => (Matrix.of M).det) =
      fun M => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, M (σ i) i := by
    funext M; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => (continuous_apply i).comp (continuous_apply (σ i)))

private lemma measurable_det_mat (d : ℕ) :
    Measurable (Matrix.det (n := Fin d) (R := ℝ)) :=
  (continuous_det_fn d).measurable

/-- A square standard Gaussian matrix is almost surely nonsingular (`det M ≠ 0`). -/
private lemma gaussianMatrix_det_eq_zero : ∀ d : ℕ,
    (gaussianMatrix d d : Measure (Mat d d)) {M : Mat d d | M.det = 0} = 0
  | 0 => by
    have hempty : {M : Mat 0 0 | M.det = 0} = ∅ := by
      ext M; simp [Matrix.det_fin_zero]
    rw [hempty, measure_empty]
  | d + 1 => by
    have ih := gaussianMatrix_det_eq_zero d
    let j0 : Fin (d + 1) := 0
    have hdiag0 : (gaussianMatrix (d + 1) (d + 1) : Measure (Mat (d + 1) (d + 1)))
        {M : Mat (d + 1) (d + 1) | M.adjugate j0 j0 = 0} = 0 := by
      have hpre : {M : Mat (d + 1) (d + 1) | M.adjugate j0 j0 = 0} =
          (fun M : Mat (d + 1) (d + 1) => M.submatrix j0.succAbove j0.succAbove) ⁻¹'
            {N : Mat d d | N.det = 0} := by
        ext M; simp [adjugate_diag_eq_det_submatrix]
      rw [hpre]
      rw [(measurePreserving_submatrix_succAbove j0).measure_preimage
        ((measurableSet_eq_fun (measurable_det_mat d) measurable_const).nullMeasurableSet)]
      exact ih
    -- Split off row `0` via `piFinSuccAbove` and integrate the 0-measure fibers
    let eRow := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j0).symm
    have hmpRow : MeasurePreserving eRow
        ((stdGauss (d + 1)).prod (Measure.pi fun _ : Fin d => stdGauss (d + 1)))
        (Measure.pi fun _ : Fin (d + 1) => stdGauss (d + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => stdGauss (d + 1)) j0).symm
    let cof : (Fin d → Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun M' r =>
      ((Matrix.of (eRow (0, M'))).updateRow j0 (Pi.single r 1)).det
    have hcof_eq : ∀ (v : Fin (d + 1) → ℝ) (M' : Fin d → Fin (d + 1) → ℝ) (r : Fin (d + 1)),
        (Matrix.of (eRow (v, M'))).adjugate r j0 = cof M' r := by
      intro v M' r
      rw [Matrix.adjugate_apply]
      congr 1
      ext i c
      by_cases hi : i = j0
      · subst hi; simp
      · simp only [Matrix.updateRow_ne hi]
        obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
        change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j0).symm (v, M')
            (j0.succAbove i') c =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j0).symm (0, M')
            (j0.succAbove i') c
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
        rw [Fin.insertNth_apply_succAbove (α := fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j0 v M' i',
          Fin.insertNth_apply_succAbove (α := fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j0 0 M' i']
    have hdet_dot : ∀ (v : Fin (d + 1) → ℝ) (M' : Fin d → Fin (d + 1) → ℝ),
        (Matrix.of (eRow (v, M'))).det = ∑ r : Fin (d + 1), cof M' r * v r := by
      intro v M'
      have hmul := congr_fun (congr_fun (Matrix.mul_adjugate (Matrix.of (eRow (v, M')))) j0) j0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hmul
      rw [← hmul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hv : (Matrix.of (eRow (v, M'))) j0 r = v r := by
        change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j0).symm (v, M') j0 r = v r
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
        rw [Fin.insertNth_apply_same (α := fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j0 v M']
      rw [hv, hcof_eq, mul_comm]
    -- Show `{M | M.det = 0 ∧ M.adjugate j0 j0 ≠ 0}` has measure 0
    have hgood_zero : (gaussianMatrix (d + 1) (d + 1) : Measure (Mat (d + 1) (d + 1)))
        {M : Mat (d + 1) (d + 1) | M.det = 0 ∧ M.adjugate j0 j0 ≠ 0} = 0 := by
      let S_prod : Set ((Fin (d + 1) → ℝ) × (Fin d → Fin (d + 1) → ℝ)) :=
        {p | (∑ r : Fin (d + 1), cof p.2 r * p.1 r) = 0 ∧ cof p.2 j0 ≠ 0}
      let T_det : Set (Fin (d + 1) → Fin (d + 1) → ℝ) :=
        {M | (Matrix.of M).det = 0 ∧ Matrix.of.symm (Matrix.of M).adjugate j0 j0 ≠ 0}
      have hpre : eRow ⁻¹' T_det = S_prod := by
        ext ⟨v, M'⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, T_det, S_prod, hdet_dot]
        exact and_congr_right fun _ => by
          change (Matrix.of (eRow (v, M'))).adjugate j0 j0 ≠ 0 ↔ cof M' j0 ≠ 0
          rw [hcof_eq]
      have hmeas_S : MeasurableSet S_prod := by
        have hcof_cont : ∀ r : Fin (d + 1), Continuous (fun M' : Fin d → Fin (d + 1) → ℝ => cof M' r) := by
          intro r
          have hupd : Continuous (fun M' : Fin d → Fin (d + 1) → ℝ =>
              ((Matrix.of (eRow (0, M'))).updateRow j0 (Pi.single r 1) : Fin (d + 1) → Fin (d + 1) → ℝ)) := by
            refine continuous_pi fun i => continuous_pi fun c => ?_
            by_cases hi : i = j0
            · subst hi; simp; exact continuous_const
            · simp only [Matrix.updateRow_ne hi]
              obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
              have hval : (fun M' : Fin d → Fin (d + 1) → ℝ =>
                  (Matrix.of (eRow (0, M'))) (j0.succAbove i') c) = fun M' => M' i' c := by
                ext M'
                change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j0).symm (0, M')
                  (j0.succAbove i') c = M' i' c
                rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
                dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
                rw [Fin.insertNth_apply_succAbove (α := fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j0 0 M' i']
              rw [hval]; fun_prop
          exact (continuous_det_fn (d + 1)).comp hupd
        have h1 : Measurable (fun p : (Fin (d + 1) → ℝ) × (Fin d → Fin (d + 1) → ℝ) =>
            ∑ r : Fin (d + 1), cof p.2 r * p.1 r) :=
          (continuous_finsetSum _ fun r _ =>
            ((hcof_cont r).comp continuous_snd).mul ((continuous_apply r).comp continuous_fst)).measurable
        have h2 : Measurable (fun p : (Fin (d + 1) → ℝ) × (Fin d → Fin (d + 1) → ℝ) => cof p.2 j0) :=
          ((hcof_cont j0).comp continuous_snd).measurable
        exact (measurableSet_eq_fun h1 measurable_const).inter (measurableSet_eq_fun h2 measurable_const).compl
      have hstep : (Measure.pi fun _ : Fin (d + 1) => stdGauss (d + 1)) T_det = 0 := by
        rw [← hmpRow.measure_preimage_equiv T_det, hpre, Measure.prod_apply_symm hmeas_S]
        have hfiber : ∀ M' : Fin d → Fin (d + 1) → ℝ,
            stdGauss (d + 1) ((fun v => (v, M')) ⁻¹' S_prod) = 0 := by
          intro M'
          by_cases hc : cof M' j0 = 0
          · have hempty : (fun v => (v, M')) ⁻¹' S_prod = ∅ := by ext v; simp [S_prod, hc]
            rw [hempty, measure_empty]
          · have hnorm_pos : 0 < norm₂ (cof M') := by
              have h1 := norm₂_coord_le (cof M') j0
              exact lt_of_lt_of_le (abs_pos.mpr hc) h1
            let w : Fin (d + 1) → ℝ := (norm₂ (cof M'))⁻¹ • cof M'
            have hw : ∑ r : Fin (d + 1), w r ^ 2 = 1 := by
              have hsq := norm₂_sq w
              have hnw : norm₂ w = 1 := by
                rw [norm₂_smul, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
              rw [hnw, one_pow] at hsq
              exact hsq.symm
            have hpre_w : (fun v => (v, M')) ⁻¹' S_prod = (fun v : Fin (d + 1) → ℝ => ∑ r, w r * v r) ⁻¹' {0} := by
              ext v
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_prod, Set.mem_singleton_iff]
              have hsum_eq : ∑ r : Fin (d + 1), w r * v r = (norm₂ (cof M'))⁻¹ * ∑ r : Fin (d + 1), cof M' r * v r := by
                simp only [w, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
              rw [hsum_eq, mul_eq_zero]
              simp only [inv_ne_zero hnorm_pos.ne', false_or]
              exact and_iff_left hc
            rw [hpre_w]
            have hmeas_dot : Measurable (fun v : Fin (d + 1) → ℝ => ∑ r : Fin (d + 1), w r * v r) :=
              (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)).measurable
            rw [← Measure.map_apply hmeas_dot (measurableSet_singleton 0), stdGauss_map_dotProduct w hw,
              ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero]
            simp
        simp [hfiber]
      exact hstep
    have hsub : {M : Mat (d + 1) (d + 1) | M.det = 0} ⊆
        {M : Mat (d + 1) (d + 1) | M.adjugate j0 j0 = 0} ∪
        {M : Mat (d + 1) (d + 1) | M.det = 0 ∧ M.adjugate j0 j0 ≠ 0} := by
      intro M hM
      by_cases h : M.adjugate j0 j0 = 0
      · exact Or.inl h
      · exact Or.inr ⟨hM, h⟩
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hdiag0, hgood_zero, add_zero])))
      bot_le

/-- Cofactor-distance lower tail bound for a square `k × k` standard Gaussian matrix:
`P(sMin M < s) ≤ k * √k * s` for `0 < k`, `0 < s`. -/
theorem gaussianMatrix_square_sMin_tail {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    (gaussianMatrix k k : Measure (Mat k k)) {M : Mat k k | sMin M < s} ≤
      ENNReal.ofReal ((k : ℝ) * Real.sqrt k * s) := by
  cases k with
  | zero => omega
  | succ d =>
    -- Event `E_j`: row `j`'s distance to span of other rows is `< √(d+1) * s`, or `adjugate j j = 0`
    let R : ℝ := Real.sqrt ((d + 1 : ℕ) : ℝ) * s
    have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) hs.le
    let badRow : Fin (d + 1) → Set (Mat (d + 1) (d + 1)) := fun j =>
      {M | M.adjugate j j = 0} ∪
      {M | M.adjugate j j ≠ 0 ∧ |M.det| < R * norm₂ (fun r => M.adjugate r j)}
    have hcover : {M : Mat (d + 1) (d + 1) | sMin M < s} ⊆ ⋃ j : Fin (d + 1), badRow j := by
      intro M hM
      obtain ⟨val, ⟨u, hu, rfl⟩, hval_lt⟩ := exists_lt_of_csInf_lt (sMin_nonempty (Nat.succ_pos d) M) hM
      -- Pick `j` maximizing `u j ^ 2`, so `1 / (d + 1) ≤ u j ^ 2`, hence `1 / √(d + 1) ≤ |u j|`
      have hsum_u : ∑ j : Fin (d + 1), u j ^ 2 = 1 := by
        have hsq := norm₂_sq u
        rw [hu, one_pow] at hsq
        exact hsq.symm
      obtain ⟨j, hj_ge⟩ : ∃ j : Fin (d + 1), ((d + 1 : ℕ) : ℝ)⁻¹ ≤ u j ^ 2 := by
        by_contra hall
        push Not at hall
        have hlt : ∑ j : Fin (d + 1), u j ^ 2 < ∑ _j : Fin (d + 1), ((d + 1 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun j _ => hall j
        have hpos : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hpos] at hlt
        linarith
      have huj : (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ ≤ |u j| := by
        refine le_of_sq_le_sq ?_ (abs_nonneg _)
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs]
        exact hj_ge
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      by_cases hadj : M.adjugate j j = 0
      · exact Or.inl hadj
      · refine Or.inr ⟨hadj, ?_⟩
        -- Key algebraic identity: `∑ r, (Mᵀ u)_r * adjugate r j = u j * M.det`!
        have hdot_det : ∑ r : Fin (d + 1), (M.transpose.mulVec u r) * M.adjugate r j = u j * M.det := by
          have h1 : ∑ r : Fin (d + 1), (M.transpose.mulVec u r) * M.adjugate r j =
              ∑ i : Fin (d + 1), u i * (∑ r : Fin (d + 1), M i r * M.adjugate r j) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
          have hrow : ∀ i : Fin (d + 1), ∑ r : Fin (d + 1), M i r * M.adjugate r j =
              if i = j then M.det else 0 := by
            intro i
            have hm := congr_fun (congr_fun (Matrix.mul_adjugate M) i) j
            simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
            simpa [mul_ite] using hm
          rw [h1]
          simp_rw [hrow]
          simp [mul_ite]
        have hcs := abs_sum_mul_le_norm₂ (M.transpose.mulVec u) (fun r => M.adjugate r j)
        rw [hdot_det, abs_mul] at hcs
        have hnorm_pos : 0 < norm₂ (fun r => M.adjugate r j) :=
          lt_of_lt_of_le (abs_pos.mpr hadj) (norm₂_coord_le (fun r => M.adjugate r j) j)
        have hsn_pos : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos d))
        have h1 : (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ * |M.det| ≤ |u j| * |M.det| :=
          mul_le_mul_of_nonneg_right huj (abs_nonneg _)
        have h2 : norm₂ (M.transpose.mulVec u) * norm₂ (fun r => M.adjugate r j) <
            s * norm₂ (fun r => M.adjugate r j) :=
          mul_lt_mul_of_pos_right hval_lt hnorm_pos
        have h3 : (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹ * |M.det| < s * norm₂ (fun r => M.adjugate r j) :=
          lt_of_le_of_lt (h1.trans hcs) h2
        have h4 := mul_lt_mul_of_pos_left h3 hsn_pos
        rw [← mul_assoc, mul_inv_cancel₀ hsn_pos.ne', one_mul] at h4
        simpa [R, mul_assoc] using h4
    -- Bound each `badRow j` by `ENNReal.ofReal R`!
    have hrow_bound : ∀ j : Fin (d + 1),
        (gaussianMatrix (d + 1) (d + 1) : Measure (Mat (d + 1) (d + 1))) (badRow j) ≤ ENNReal.ofReal R := by
      intro j
      -- First piece `{M | M.adjugate j j = 0}` has measure 0
      have hdiag0 : (gaussianMatrix (d + 1) (d + 1) : Measure (Mat (d + 1) (d + 1)))
          {M : Mat (d + 1) (d + 1) | M.adjugate j j = 0} = 0 := by
        have hpre : {M : Mat (d + 1) (d + 1) | M.adjugate j j = 0} =
            (fun M : Mat (d + 1) (d + 1) => M.submatrix j.succAbove j.succAbove) ⁻¹'
              {N : Mat d d | N.det = 0} := by
          ext M; simp [adjugate_diag_eq_det_submatrix]
        rw [hpre]
        rw [(measurePreserving_submatrix_succAbove j).measure_preimage
          ((measurableSet_eq_fun (measurable_det_mat d) measurable_const).nullMeasurableSet)]
        exact gaussianMatrix_det_eq_zero d
      -- Second piece via Fubini on row `j` + `stdGauss_map_dotProduct` + `gaussianReal_Ioo_le`
      have hsecond : (gaussianMatrix (d + 1) (d + 1) : Measure (Mat (d + 1) (d + 1)))
          {M : Mat (d + 1) (d + 1) | M.adjugate j j ≠ 0 ∧ |M.det| < R * norm₂ (fun r => M.adjugate r j)} ≤
          ENNReal.ofReal R := by
        let eRow := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j).symm
        have hmpRow : MeasurePreserving eRow
            ((stdGauss (d + 1)).prod (Measure.pi fun _ : Fin d => stdGauss (d + 1)))
            (Measure.pi fun _ : Fin (d + 1) => stdGauss (d + 1)) :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => stdGauss (d + 1)) j).symm
        let cof : (Fin d → Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun M' r =>
          ((Matrix.of (eRow (0, M'))).updateRow j (Pi.single r 1)).det
        have hcof_eq : ∀ (v : Fin (d + 1) → ℝ) (M' : Fin d → Fin (d + 1) → ℝ) (r : Fin (d + 1)),
            (Matrix.of (eRow (v, M'))).adjugate r j = cof M' r := by
          intro v M' r
          rw [Matrix.adjugate_apply]
          congr 1; ext i c
          by_cases hi : i = j
          · subst hi; simp
          · simp only [Matrix.updateRow_ne hi]
            obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
            change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j).symm (v, M')
                (j.succAbove i') c =
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j).symm (0, M')
                (j.succAbove i') c
            rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
            dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
            rw [Fin.insertNth_apply_succAbove (α := fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j v M' i',
              Fin.insertNth_apply_succAbove (α := fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j 0 M' i']
        have hdet_dot : ∀ (v : Fin (d + 1) → ℝ) (M' : Fin d → Fin (d + 1) → ℝ),
            (Matrix.of (eRow (v, M'))).det = ∑ r : Fin (d + 1), cof M' r * v r := by
          intro v M'
          have hmul := congr_fun (congr_fun (Matrix.mul_adjugate (Matrix.of (eRow (v, M')))) j) j
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hmul
          rw [← hmul, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hv : (Matrix.of (eRow (v, M'))) j r = v r := by
            change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j).symm (v, M') j r = v r
            rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
            dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
            rw [Fin.insertNth_apply_same (α := fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j v M']
          rw [hv, hcof_eq, mul_comm]
        let S_prod : Set ((Fin (d + 1) → ℝ) × (Fin d → Fin (d + 1) → ℝ)) :=
          {p | cof p.2 j ≠ 0 ∧ |∑ r : Fin (d + 1), cof p.2 r * p.1 r| < R * norm₂ (cof p.2)}
        let T_row : Set (Fin (d + 1) → Fin (d + 1) → ℝ) :=
          {M | Matrix.of.symm (Matrix.of M).adjugate j j ≠ 0 ∧
            |(Matrix.of M).det| < R * norm₂ (fun r => Matrix.of.symm (Matrix.of M).adjugate r j)}
        have hpre : eRow ⁻¹' T_row = S_prod := by
          ext ⟨v, M'⟩
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, T_row, S_prod]
          change ((Matrix.of (eRow (v, M'))).adjugate j j ≠ 0 ∧
            |(Matrix.of (eRow (v, M'))).det| < R * norm₂ (fun r => (Matrix.of (eRow (v, M'))).adjugate r j)) ↔ _
          simp only [hdet_dot, hcof_eq]
        have hmeas_S : MeasurableSet S_prod := by
          have hcof_cont : ∀ r : Fin (d + 1), Continuous (fun M' : Fin d → Fin (d + 1) → ℝ => cof M' r) := by
            intro r
            have hupd : Continuous (fun M' : Fin d → Fin (d + 1) → ℝ =>
                ((Matrix.of (eRow (0, M'))).updateRow j (Pi.single r 1) : Fin (d + 1) → Fin (d + 1) → ℝ)) := by
              refine continuous_pi fun i => continuous_pi fun c => ?_
              by_cases hi : i = j
              · subst hi; simp; exact continuous_const
              · simp only [Matrix.updateRow_ne hi]
                obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
                have hval : (fun M' : Fin d → Fin (d + 1) → ℝ =>
                    (Matrix.of (eRow (0, M'))) (j.succAbove i') c) = fun M' => M' i' c := by
                  ext M'
                  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j).symm (0, M')
                    (j.succAbove i') c = M' i' c
                  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
                  dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
                  rw [Fin.insertNth_apply_succAbove (α := fun _ : Fin (d + 1) => Fin (d + 1) → ℝ) j 0 M' i']
                rw [hval]; fun_prop
            exact (continuous_det_fn (d + 1)).comp hupd
          have h1 : Measurable (fun p : (Fin (d + 1) → ℝ) × (Fin d → Fin (d + 1) → ℝ) =>
              |∑ r : Fin (d + 1), cof p.2 r * p.1 r|) :=
            ((continuous_finsetSum _ fun r _ =>
              ((hcof_cont r).comp continuous_snd).mul ((continuous_apply r).comp continuous_fst)).abs).measurable
          have h2 : Measurable (fun p : (Fin (d + 1) → ℝ) × (Fin d → Fin (d + 1) → ℝ) =>
              R * norm₂ (cof p.2)) :=
            (continuous_const.mul (Real.continuous_sqrt.comp (continuous_finsetSum _ fun r _ =>
              ((hcof_cont r).comp continuous_snd).pow 2))).measurable
          have h3 : Measurable (fun p : (Fin (d + 1) → ℝ) × (Fin d → Fin (d + 1) → ℝ) => cof p.2 j) :=
            ((hcof_cont j).comp continuous_snd).measurable
          exact (measurableSet_eq_fun h3 measurable_const).compl.inter (measurableSet_lt h1 h2)
        have hstep : (Measure.pi fun _ : Fin (d + 1) => stdGauss (d + 1)) T_row ≤ ENNReal.ofReal R := by
          rw [← hmpRow.measure_preimage_equiv T_row, hpre, Measure.prod_apply_symm hmeas_S]
          have hfiber : ∀ M' : Fin d → Fin (d + 1) → ℝ,
              stdGauss (d + 1) ((fun v => (v, M')) ⁻¹' S_prod) ≤ ENNReal.ofReal R := by
            intro M'
            by_cases hc : cof M' j = 0
            · have hempty : (fun v => (v, M')) ⁻¹' S_prod = ∅ := by ext v; simp [S_prod, hc]
              rw [hempty, measure_empty]; exact bot_le
            · have hnorm_pos : 0 < norm₂ (cof M') :=
                lt_of_lt_of_le (abs_pos.mpr hc) (norm₂_coord_le (cof M') j)
              let w : Fin (d + 1) → ℝ := (norm₂ (cof M'))⁻¹ • cof M'
              have hw : ∑ r : Fin (d + 1), w r ^ 2 = 1 := by
                have hsq := norm₂_sq w
                have hnw : norm₂ w = 1 := by
                  rw [norm₂_smul, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
                rw [hnw, one_pow] at hsq
                exact hsq.symm
              have hpre_w : (fun v => (v, M')) ⁻¹' S_prod =
                  (fun v : Fin (d + 1) → ℝ => ∑ r, w r * v r) ⁻¹' Set.Ioo (-R) R := by
                ext v
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_prod, Set.mem_Ioo, ← abs_lt]
                have hsum_eq : ∑ r : Fin (d + 1), w r * v r =
                    (norm₂ (cof M'))⁻¹ * ∑ r : Fin (d + 1), cof M' r * v r := by
                  simp only [w, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
                rw [hsum_eq, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_lt_iff₀ hnorm_pos,
                  mul_comm (norm₂ (cof M')) R]
                exact and_iff_right hc
              rw [hpre_w]
              have hmeas_dot : Measurable (fun v : Fin (d + 1) → ℝ => ∑ r : Fin (d + 1), w r * v r) :=
                (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)).measurable
              rw [← Measure.map_apply hmeas_dot measurableSet_Ioo, stdGauss_map_dotProduct w hw]
              exact gaussianReal_Ioo_le hR
          calc ∫⁻ M' : Fin d → Fin (d + 1) → ℝ, stdGauss (d + 1) ((fun v => (v, M')) ⁻¹' S_prod)
                ∂(Measure.pi fun _ : Fin d => stdGauss (d + 1))
              ≤ ∫⁻ _M' : Fin d → Fin (d + 1) → ℝ, ENNReal.ofReal R
                ∂(Measure.pi fun _ : Fin d => stdGauss (d + 1)) := lintegral_mono hfiber
            _ = ENNReal.ofReal R := by simp
        exact hstep
      exact (measure_union_le _ _).trans (by rw [hdiag0, zero_add]; exact hsecond)
    -- Union bound over all `d + 1` rows!
    calc (gaussianMatrix (d + 1) (d + 1) : Measure (Mat (d + 1) (d + 1))) {M | sMin M < s}
        ≤ (gaussianMatrix (d + 1) (d + 1) : Measure (Mat (d + 1) (d + 1))) (⋃ j : Fin (d + 1), badRow j) :=
          measure_mono hcover
      _ ≤ ∑ j : Fin (d + 1), (gaussianMatrix (d + 1) (d + 1) : Measure (Mat (d + 1) (d + 1))) (badRow j) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin (d + 1), ENNReal.ofReal R := Finset.sum_le_sum fun j _ => hrow_bound j
      _ = ((d + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal R := by simp
      _ = ENNReal.ofReal (((d + 1 : ℕ) : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ) * s) := by
          rw [← ENNReal.ofReal_natCast (d + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          simp [R, mul_assoc]

/-- Rectangular `k × m` (`0 < k ≤ m`) lower tail bound by truncating to the first `k` columns:
`P(sMin B < s) ≤ k * √k * s`. -/
theorem gaussianMatrix_rect_sMin_tail {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) {s : ℝ} (hs : 0 < s) :
    (gaussianMatrix k m : Measure (Mat k m)) {B : Mat k m | sMin B < s} ≤
      ENNReal.ofReal ((k : ℝ) * Real.sqrt k * s) := by
  let trunc : Mat k m → Mat k k := fun B i j => B i ⟨j.1, lt_of_lt_of_le j.2 hkm⟩
  have hmp : MeasurePreserving trunc
      (gaussianMatrix k m : Measure (Mat k m)) (gaussianMatrix k k : Measure (Mat k k)) :=
    MeasureTheory.measurePreserving_pi _ _ (fun _ => measurePreserving_projCols hkm)
  have hsMin_mono : ∀ B : Mat k m, sMin (trunc B) ≤ sMin B := by
    intro B
    refine le_csInf (sMin_nonempty hk B) ?_
    rintro val ⟨u, hu, rfl⟩
    have hnorm_le : norm₂ ((trunc B).transpose.mulVec u) ≤ norm₂ (B.transpose.mulVec u) := by
      refine le_of_sq_le_sq ?_ (norm₂_nonneg _)
      rw [norm₂_sq, norm₂_sq]
      let f : Fin k ↪ Fin m := ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hkm⟩, fun j₁ j₂ h =>
        Fin.ext (by simpa using congr_arg Fin.val h)⟩
      calc ∑ j : Fin k, ((trunc B).transpose.mulVec u j) ^ 2
          = ∑ j : Fin k, (B.transpose.mulVec u (f j)) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => rfl
        _ = ∑ c ∈ Finset.univ.map f, (B.transpose.mulVec u c) ^ 2 :=
            (Finset.sum_map Finset.univ f (fun c => (B.transpose.mulVec u c) ^ 2)).symm
        _ ≤ ∑ c : Fin m, (B.transpose.mulVec u c) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    exact (csInf_le (sMin_bddBelow (trunc B)) ⟨u, hu, rfl⟩).trans hnorm_le
  have hsub : {B : Mat k m | sMin B < s} ⊆ trunc ⁻¹' {M : Mat k k | sMin M < s} := by
    intro B hB
    exact lt_of_le_of_lt (hsMin_mono B) hB
  have hmeas : MeasurableSet {M : Mat k k | sMin M < s} :=
    measurableSet_lt (measurable_sMin hk hk) measurable_const
  calc (gaussianMatrix k m : Measure (Mat k m)) {B : Mat k m | sMin B < s}
      ≤ (gaussianMatrix k m : Measure (Mat k m)) (trunc ⁻¹' {M : Mat k k | sMin M < s}) := measure_mono hsub
    _ = (gaussianMatrix k k : Measure (Mat k k)) {M : Mat k k | sMin M < s} :=
        hmp.measure_preimage hmeas.nullMeasurableSet
    _ ≤ ENNReal.ofReal ((k : ℝ) * Real.sqrt k * s) := gaussianMatrix_square_sMin_tail hk hs

/-! ### Part 4: Combining Independent Tails into `probabilityGood` -/

private lemma isProbabilityMeasure_gaussianMatrix (k n : ℕ) :
    IsProbabilityMeasure (gaussianMatrix k n : Measure (Mat k n)) := by
  constructor
  change (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => gaussianReal 0 1) Set.univ = 1
  simp

private lemma probabilityGood_ge_of_tails {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (hm : 0 < m)
    {α β pA pB : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hpA : 0 ≤ pA) (hpB : 0 ≤ pB)
    (htA : (gaussianMatrix k n : Measure (Mat k n)) {A : Mat k n | α < sMax A} ≤ ENNReal.ofReal pA)
    (htB : (gaussianMatrix k m : Measure (Mat k m)) {B : Mat k m | sMin B < β} ≤ ENNReal.ofReal pB) :
    1 - pB - pA ≤ probabilityGood k n m (α / β) := by
  let μ : Measure (Mat k n × Mat k m) := (gaussianMatrix k n).prod (gaussianMatrix k m)
  have _ : IsProbabilityMeasure (gaussianMatrix k n : Measure (Mat k n)) :=
    isProbabilityMeasure_gaussianMatrix k n
  have _ : IsProbabilityMeasure (gaussianMatrix k m : Measure (Mat k m)) :=
    isProbabilityMeasure_gaussianMatrix k m
  have _ : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let E : Set (Mat k n × Mat k m) := {z | sMax z.1 ≤ α ∧ β ≤ sMin z.2}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le ((measurable_sMax hk hn).comp measurable_fst) measurable_const).inter
      (measurableSet_le measurable_const ((measurable_sMin hk hm).comp measurable_snd))
  have hE_sub : E ⊆ {z : Mat k n × Mat k m | Good z.1 z.2 (α / β)} := fun z hz =>
    good_of_sMax_sMin hk hα hβ hz.1 hz.2
  have hEc_sub : Eᶜ ⊆
      ({A : Mat k n | α < sMax A} ×ˢ (Set.univ : Set (Mat k m))) ∪
      ((Set.univ : Set (Mat k n)) ×ˢ {B : Mat k m | sMin B < β}) := by
    intro z hz
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hz
    rcases hz with h1 | h2
    · exact Or.inl ⟨h1, trivial⟩
    · exact Or.inr ⟨trivial, h2⟩
  have hEc_le : μ Eᶜ ≤ ENNReal.ofReal pA + ENNReal.ofReal pB := by
    calc μ Eᶜ
        ≤ μ (({A : Mat k n | α < sMax A} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {B : Mat k m | sMin B < β})) :=
          measure_mono hEc_sub
      _ ≤ μ ({A : Mat k n | α < sMax A} ×ˢ Set.univ) + μ (Set.univ ×ˢ {B : Mat k m | sMin B < β}) :=
          measure_union_le _ _
      _ = (gaussianMatrix k n : Measure (Mat k n)) {A | α < sMax A} +
          (gaussianMatrix k m : Measure (Mat k m)) {B | sMin B < β} := by
          dsimp only [μ]
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
      _ ≤ ENNReal.ofReal pA + ENNReal.ofReal pB := add_le_add htA htB
  have hEc_toReal : (μ Eᶜ).toReal ≤ pA + pB := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hEc_le
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpA, ENNReal.toReal_ofReal hpB] at h1
    exact h1
  have hE_toReal : 1 - (μ Eᶜ).toReal = (μ E).toReal := by
    have hcompl : μ E = 1 - μ Eᶜ := by
      have hadd := measure_add_measure_compl hE_meas (μ := μ)
      rw [measure_univ] at hadd
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top μ Eᶜ) hadd
    rw [hcompl, ENNReal.toReal_sub_of_le (prob_le_one (μ := μ)) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hmono : (μ E).toReal ≤ probabilityGood k n m (α / β) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hE_sub)
  linarith

theorem main_proof :
    (∀ (k n m : ℕ) (s t : ℝ), 0 < k → k ≤ n → 0 < s → 0 < t →
      Real.sqrt k + s < Real.sqrt m →
      let C := (Real.sqrt n + Real.sqrt k + t) / (Real.sqrt m - Real.sqrt k - s)
      1 - Real.exp (-(s ^ 2) / 2) - Real.exp (-(t ^ 2) / 2) ≤ probabilityGood k n m C) ∧
    (∀ (k n m : ℕ) (s t : ℝ), 0 < k → k ≤ n → k ≤ m → 0 < s → 0 < t →
      let C := (Real.sqrt n + Real.sqrt k + t) / s
      1 - (k : ℝ) * Real.sqrt k * s - Real.exp (-(t ^ 2) / 2) ≤ probabilityGood k n m C) := by
  constructor
  · -- Conjunct 1: Gordon + Gaussian concentration
    intro k n m s t hk hkn hs ht hsm
    have hn : 0 < n := lt_of_lt_of_le hk hkn
    have hkm : k ≤ m := by
      have hsqrt_lt : Real.sqrt k < Real.sqrt m := by linarith
      have hlt : (k : ℝ) < (m : ℝ) := by
        by_contra h
        push Not at h
        exact not_lt.mpr (Real.sqrt_le_sqrt h) hsqrt_lt
      exact (Nat.cast_lt (α := ℝ).mp hlt).le
    have hm : 0 < m := lt_of_lt_of_le hk hkm
    exact probabilityGood_ge_of_tails hk hn hm
      (α := Real.sqrt n + Real.sqrt k + t) (β := Real.sqrt m - Real.sqrt k - s)
      (by positivity) (by linarith) (Real.exp_pos _).le (Real.exp_pos _).le
      (gaussianMatrix_sMax_tail hk hn ht)
      (gaussianMatrix_sMin_tail hk hkm hs)
  · -- Conjunct 2: Square-submatrix cofactor distance + upper Gaussian concentration
    intro k n m s t hk hkn hkm hs ht
    have hn : 0 < n := lt_of_lt_of_le hk hkn
    have hm : 0 < m := lt_of_lt_of_le hk hkm
    exact probabilityGood_ge_of_tails hk hn hm
      (α := Real.sqrt n + Real.sqrt k + t) (β := s)
      (by positivity) hs (Real.exp_pos _).le (by positivity)
      (gaussianMatrix_sMax_tail hk hn ht)
      (gaussianMatrix_rect_sMin_tail hk hkm hs)

end MO218326

theorem OMA.solution : type_of% @OMA.S_mo_218326.main :=
  MO218326.main_proof
