import OMAReductions.R_wp_bochner_riesz_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wp-bochner-riesz-conjecture.R2. -/

open MeasureTheory Filter Topology
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace BigOperators Pointwise

namespace OAI.BRBridge

private lemma kernel_real_even {n : ℕ} {p : ℝ} (hp : 0 < p) (x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) :
    ∃ r : ℝ, OAI.Analysis.Fourier.Radial.bochnerRieszKernel p x = (r : ℂ) ∧
      OAI.Analysis.Fourier.Radial.bochnerRieszKernel p (-x) = OAI.Analysis.Fourier.Radial.bochnerRieszKernel p x := by
  refine ⟨(((2 * Real.pi) ^ n)⁻¹ : ℝ) *
    OAI.Analysis.Fourier.Radial.ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x, ?_, ?_⟩
  · rw [OAI.Analysis.Fourier.Radial.bochnerRieszKernel_eq_cosine hp x, Complex.real_smul]
    push_cast; rfl
  · rw [OAI.Analysis.Fourier.Radial.bochnerRieszKernel_eq_cosine hp (-x),
        OAI.Analysis.Fourier.Radial.bochnerRieszKernel_eq_cosine hp x]
    congr 2
    simp only [OAI.Analysis.Fourier.Radial.ballCosineKernel, inner_neg_left, Real.cos_neg]
-- ============ ACTUAL H2 BRIDGE CODE ============

noncomputable def scaleCLE {n : ℕ} (c : ℝ) (hc : c ≠ 0) : OMA.S_wp_bochner_riesz_conjecture.Euclidean n ≃L[ℝ] OMA.S_wp_bochner_riesz_conjecture.Euclidean n :=
  { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) c hc
    continuous_toFun := continuous_const_smul c
    continuous_invFun := continuous_const_smul c⁻¹ }

lemma finrank_euclidean (n : ℕ) : Module.finrank ℝ (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) = n :=
  finrank_euclideanSpace_fin

lemma eLpNorm_comp_smul_eq {n : ℕ} {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 0 < q)
    (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) :
    eLpNorm (fun x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => f (c • x)) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (c ^ (-(n : ℝ) / q)) * eLpNorm f (ENNReal.ofReal q) volume := by
  have hcne : c ≠ 0 := hc.ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := by simp [ENNReal.ofReal_eq_zero]; linarith
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop,
      ENNReal.toReal_ofReal hq.le]
  have hsm : Measure.map (fun x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => c • x) volume =
      ENNReal.ofReal (c⁻¹ ^ n) • volume := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul c).measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => c • x) ⁻¹' s = c⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hcne), inv_inv]
    rw [hpre, Measure.addHaar_smul, finrank_euclidean, abs_pow, abs_of_pos (inv_pos.mpr hc)]
  have hcomp : ∫⁻ x, ‖f (c • x)‖ₑ ^ q ∂volume =
      ENNReal.ofReal (c⁻¹ ^ n) * ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by
    let φ : OMA.S_wp_bochner_riesz_conjecture.Euclidean n ≃ᵐ OMA.S_wp_bochner_riesz_conjecture.Euclidean n := (scaleCLE c hcne).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving φ volume (Measure.map φ volume) := ⟨φ.measurable, rfl⟩
    calc
      ∫⁻ x, ‖f (c • x)‖ₑ ^ q ∂volume
          = ∫⁻ x, ‖f (φ x)‖ₑ ^ q ∂volume := rfl
      _ = ∫⁻ x, ‖f x‖ₑ ^ q ∂Measure.map φ volume :=
            hmp.lintegral_comp_emb φ.measurableEmbedding (fun x => ‖f x‖ₑ ^ q)
      _ = ENNReal.ofReal (c⁻¹ ^ n) * ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by
            rw [show Measure.map φ volume = ENNReal.ofReal (c⁻¹ ^ n) • volume from hsm,
                lintegral_smul_measure, smul_eq_mul]
  rw [hcomp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (inv_pos.mpr hc).le n) (by positivity)]
  congr 1
  rw [inv_pow, ← Real.rpow_natCast c n, ← Real.rpow_neg hc.le, ← Real.rpow_mul hc.le]
  congr 1; ring

lemma sBochnerRiesz_eq_oBochnerRiesz {n : ℕ} (δ : ℝ) (f : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ) (x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) :
    let c : ℝ := 2 * Real.pi
    let hc : 0 < c := by positivity
    let f_s : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ :=
      ((c ^ n)⁻¹ : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE c⁻¹ (inv_ne_zero hc.ne')) f
    OMA.S_wp_bochner_riesz_conjecture.bochnerRiesz δ f x = ((c ^ n : ℝ) : ℂ) * OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f_s (c • x) := by
  intro c hc f_s
  have hcne : c ≠ 0 := hc.ne'
  have hcpow : (0 : ℝ) < c ^ n := pow_pos hc n
  have hAF : ∀ ξ : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (f_s : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) ξ = 𝓕 (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) ξ := by
    intro ξ
    unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
    rw [Real.fourier_eq']
    have h1 : ∀ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n,
        Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) * f_s y =
        ((c ^ n)⁻¹ : ℂ) • (Complex.exp (↑(-2 * Real.pi * inner ℝ (c⁻¹ • y) ξ) * Complex.I) • f (c⁻¹ • y)) := by
      intro y
      change _ * (((c ^ n)⁻¹ : ℂ) * f (c⁻¹ • y)) = _
      simp only [smul_eq_mul, real_inner_smul_left]
      have harg : -Complex.I * ((inner ℝ y ξ : ℝ) : ℂ) =
          ↑(-2 * Real.pi * (c⁻¹ * inner ℝ y ξ)) * Complex.I := by
        dsimp [c]; push_cast; field_simp
      rw [harg]; ring
    simp_rw [h1, integral_smul]
    rw [Measure.integral_comp_smul volume
      (fun u : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => Complex.exp (↑(-2 * Real.pi * inner ℝ u ξ) * Complex.I) • f u) c⁻¹]
    rw [finrank_euclidean, inv_pow, inv_inv, abs_of_pos hcpow, Complex.real_smul, smul_eq_mul, ← mul_assoc]
    have hcancel : ((c ^ n : ℂ)⁻¹) * ((c ^ n : ℝ) : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hcpow.ne')
    rw [hcancel, one_mul]
  unfold OMA.S_wp_bochner_riesz_conjecture.bochnerRiesz OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  rw [Real.fourierInv_eq']
  rw [Complex.real_smul, ← mul_assoc]
  have hcancel : ((c ^ n : ℝ) : ℂ) * (((c ^ n)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast; exact mul_inv_cancel₀ (by exact_mod_cast hcpow.ne')
  rw [hcancel, one_mul]
  congr 1; funext ξ
  dsimp only
  rw [hAF ξ]
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol
  rw [div_one, real_inner_smul_left]
  simp only [Complex.real_smul, smul_eq_mul]
  have harg : (↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I =
      Complex.I * ((c * inner ℝ x ξ : ℝ) : ℂ) := by
    dsimp [c]; rw [real_inner_comm ξ x]; push_cast; ring
  rw [harg]

lemma oBochnerRiesz_one_eq_sBochnerRiesz {n : ℕ} (δ : ℝ) (g : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ) (x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) :
    let c : ℝ := 2 * Real.pi
    let hc : 0 < c := by positivity
    let gc : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE c hc.ne') g
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 g x = OMA.S_wp_bochner_riesz_conjecture.bochnerRiesz δ gc (c⁻¹ • x) := by
  intro c hc gc
  have hcne : c ≠ 0 := hc.ne'
  have hcpow : (0 : ℝ) < c ^ n := pow_pos hc n
  have hF : ∀ ξ : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, 𝓕 (gc : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) ξ = ((c ^ n)⁻¹ : ℂ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) ξ := by
    intro ξ
    rw [Real.fourier_eq']
    unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
    have h1 : ∀ u : OMA.S_wp_bochner_riesz_conjecture.Euclidean n,
        Complex.exp (↑(-2 * Real.pi * inner ℝ u ξ) * Complex.I) • gc u =
        Complex.exp (-Complex.I * ((inner ℝ (c • u) ξ : ℝ) : ℂ)) * g (c • u) := by
      intro u
      change _ • g (c • u) = _
      rw [smul_eq_mul, real_inner_smul_left]
      congr 2; dsimp [c]; push_cast; ring
    simp_rw [h1]
    rw [Measure.integral_comp_smul volume
      (fun y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) * g y) c]
    rw [finrank_euclidean, abs_of_pos (inv_pos.mpr hcpow), Complex.real_smul]
    push_cast; rfl
  unfold OMA.S_wp_bochner_riesz_conjecture.bochnerRiesz OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  rw [Real.fourierInv_eq']
  have h2 : ∀ ξ : OMA.S_wp_bochner_riesz_conjecture.Euclidean n,
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ (c⁻¹ • x)) * Complex.I) •
        ((((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (gc : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) ξ) =
      ((c ^ n)⁻¹ : ℂ) * (Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) ξ)) := by
    intro ξ
    rw [hF ξ]
    unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol
    simp only [div_one, smul_eq_mul, Complex.real_smul, real_inner_smul_right]
    have harg : (↑(2 * Real.pi * (c⁻¹ * inner ℝ ξ x)) : ℂ) * Complex.I =
        Complex.I * ((inner ℝ x ξ : ℝ) : ℂ) := by
      dsimp [c]; rw [real_inner_comm ξ x]; push_cast; field_simp
    rw [harg]; ring
  simp_rw [h2, integral_const_mul]
  rw [Complex.real_smul]
  dsimp [c]; push_cast; rfl

-- Elementary power difference bounds for annulus volume
lemma pow_sub_pow_ge {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (n : ℝ) * (b - a) * a ^ (n - 1) ≤ b ^ n - a ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk := ih (by omega)
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hpow_le : a ^ (k + 1) ≤ b ^ (k + 1) := pow_le_pow_left₀ ha hab _
      have hstep : b ^ (k + 2) - a ^ (k + 2) =
          b * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * a ^ (k + 1) := by ring
      rw [hstep]
      have h1 : b * (((k + 1 : ℕ) : ℝ) * (b - a) * a ^ k) ≤ b * (b ^ (k + 1) - a ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hk (ha.trans hab)
      have h3 : ((k + 2 : ℕ) : ℝ) * (b - a) * a ^ (k + 1) =
          a * (((k + 1 : ℕ) : ℝ) * (b - a) * a ^ k) + (b - a) * a ^ (k + 1) := by
        push_cast; ring
      have h2 : a * (((k + 1 : ℕ) : ℝ) * (b - a) * a ^ k) ≤ b * (((k + 1 : ℕ) : ℝ) * (b - a) * a ^ k) :=
        mul_le_mul_of_nonneg_right hab (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hba) (pow_nonneg ha k))
      have hgoal : ((k + 2 : ℕ) : ℝ) * (b - a) * a ^ (k + 1) ≤ b ^ (k + 2) - a ^ (k + 2) := by
        rw [hstep]
        have hk' : ((k + 1 : ℕ) : ℝ) * (b - a) * a ^ k ≤ b ^ (k + 1) - a ^ (k + 1) := by simpa using hk
        have h1' : b * (((k + 1 : ℕ) : ℝ) * (b - a) * a ^ k) ≤ b * (b ^ (k + 1) - a ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hk' (ha.trans hab)
        linarith
      rw [← hstep]; simpa [add_assoc, one_add_one_eq_two] using hgoal

lemma pow_sub_pow_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ n - a ^ n ≤ (n : ℝ) * (b - a) * b ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk := ih (by omega)
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hstep : b ^ (k + 2) - a ^ (k + 2) =
          a * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * b ^ (k + 1) := by ring
      have hk' : b ^ (k + 1) - a ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * (b - a) * b ^ k := by simpa using hk
      have h1 : a * (b ^ (k + 1) - a ^ (k + 1)) ≤ a * (((k + 1 : ℕ) : ℝ) * (b - a) * b ^ k) :=
        mul_le_mul_of_nonneg_left hk' ha
      have h2 : a * (((k + 1 : ℕ) : ℝ) * (b - a) * b ^ k) ≤ b * (((k + 1 : ℕ) : ℝ) * (b - a) * b ^ k) :=
        mul_le_mul_of_nonneg_right hab (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hba) (pow_nonneg (ha.trans hab) k))
      have h3 : ((k + 2 : ℕ) : ℝ) * (b - a) * b ^ (k + 1) =
          b * (((k + 1 : ℕ) : ℝ) * (b - a) * b ^ k) + (b - a) * b ^ (k + 1) := by
        push_cast; ring
      have hgoal : b ^ (k + 2) - a ^ (k + 2) ≤ ((k + 2 : ℕ) : ℝ) * (b - a) * b ^ (k + 1) := by
        rw [hstep]; linarith
      simpa [add_assoc, one_add_one_eq_two] using hgoal

lemma annulus_volume_bounds {n : ℕ} (hn : 1 ≤ n) {r s : ℝ} (_hr : 1 ≤ r) (hs0 : 0 < s) (hs : s ≤ r / 2) :
    let ω := (volume (Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) 1)).toReal
    0 < ω ∧
    (volume (Metric.closedBall (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (r + s) \ Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (r - s))).toReal =
      ω * ((r + s) ^ n - (r - s) ^ n) := by
  intro ω
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) one_pos).ne'
      (measure_ball_lt_top (μ := volume) (x := (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n)) (r := 1)).ne
  refine ⟨hω_pos, ?_⟩
  have hsub : Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (r - s) ⊆ Metric.closedBall (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (r + s) :=
    fun x hx => le_of_lt ((Metric.mem_ball.mp hx).trans (by linarith))
  rw [measure_sdiff hsub Metric.isOpen_ball.measurableSet.nullMeasurableSet
        (measure_ball_lt_top (μ := volume) (x := (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n)) (r := r - s)).ne]
  rw [Measure.addHaar_closedBall volume (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (by linarith : 0 ≤ r + s)]
  by_cases hnt : Nontrivial (OMA.S_wp_bochner_riesz_conjecture.Euclidean n)
  · rw [Measure.addHaar_ball volume (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (by linarith : 0 ≤ r - s), finrank_euclidean]
    rw [ENNReal.toReal_sub_of_le]
    · simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith : 0 ≤ r + s) n),
                 ENNReal.toReal_ofReal (pow_nonneg (by linarith : 0 ≤ r - s) n)]
      dsimp [ω]; ring
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) n)) le_rfl
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ball_lt_top (μ := volume) (x := (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n)) (r := 1)).ne
  · -- Impossible since n ≥ 1
    exfalso
    apply hnt
    exact ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, by
      intro h
      have := congrArg (fun v : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => v ⟨0, by omega⟩) h
      simp at this⟩⟩

-- Smooth radial harmonic-cutoff test function
noncomputable def radialBump : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

lemma smooth_norm_away {n : ℕ} {x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n} (hx : x ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => ‖y‖) x :=
  contDiffAt_norm ℝ hx

lemma annulus_test_smooth_cs {n : ℕ} (q : ℝ) (r : ℝ) (hr : 2 ≤ r) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => (radialBump (‖x‖ - r) : ℝ) * ‖x‖ ^ (-(n : ℝ) / q)) ∧
    HasCompactSupport (fun x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => (radialBump (‖x‖ - r) : ℝ) * ‖x‖ ^ (-(n : ℝ) / q)) := by
  have hsupp : ∀ x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, 1 / 4 ≤ |‖x‖ - r| →
      (radialBump (‖x‖ - r) : ℝ) * ‖x‖ ^ (-(n : ℝ) / q) = 0 := by
    intro x hx
    rw [radialBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx), zero_mul]
  refine ⟨?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < 1 / 2
    · have hopen : IsOpen {y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n | ‖y‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hsupp y (by rw [abs_of_neg (by linarith)]; linarith)
    · have hx_pos : 0 < ‖x‖ := by linarith
      have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
      exact ((radialBump.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp x ((smooth_norm_away hx_ne).sub contDiffAt_const)).mul
        ((Real.contDiffAt_rpow_const_of_ne hx_pos.ne').comp x (smooth_norm_away hx_ne))
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (r + 1 / 4)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hgt : r + 1 / 4 < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
    exact hx (hsupp x (by rw [abs_of_pos (by linarith)]; linarith))

lemma rk_gap (θ : ℝ) {j k : ℕ} (hjk : j ≠ k) :
    2 * Real.pi ≤ |(θ + 2 * Real.pi * (j : ℝ)) - (θ + 2 * Real.pi * (k : ℝ))| := by
  have heq : (θ + 2 * Real.pi * (j : ℝ)) - (θ + 2 * Real.pi * (k : ℝ)) =
      2 * Real.pi * ((j : ℝ) - (k : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
    rcases lt_or_gt_of_ne hjk with h | h
    · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  calc 2 * Real.pi = 2 * Real.pi * 1 := (mul_one _).symm
    _ ≤ 2 * Real.pi * |(j : ℝ) - (k : ℝ)| := mul_le_mul_of_nonneg_left h1 (by positivity)

set_option maxHeartbeats 800000 in
lemma necessity_main {n : ℕ} (hn : 1 ≤ n) {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ)
    (hbd : ∃ C : ℝ≥0, ∀ f : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ,
      eLpNorm (OMA.S_wp_bochner_riesz_conjecture.bochnerRiesz δ f) (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume) :
    max ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 < δ := by
  rw [max_lt_iff]
  refine ⟨?_, hδ⟩
  by_cases hp2 : p = 2
  · subst hp2; norm_num; linarith
  -- Transfer bound to OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1
  obtain ⟨C0, hC0⟩ := hbd
  have hC1 : ∀ g : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ,
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 g) (ENNReal.ofReal p) volume ≤
        (C0 : ℝ≥0∞) * eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume := by
    intro g
    let c : ℝ := 2 * Real.pi
    have hc : 0 < c := by positivity
    let gc : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE c hc.ne') g
    have heq : OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 g = fun x => OMA.S_wp_bochner_riesz_conjecture.bochnerRiesz δ gc (c⁻¹ • x) :=
      funext (oBochnerRiesz_one_eq_sBochnerRiesz δ g)
    rw [heq, eLpNorm_comp_smul_eq (inv_pos.mpr hc) (by linarith : 0 < p)]
    calc
      ENNReal.ofReal (c⁻¹ ^ (-(n : ℝ) / p)) * eLpNorm (OMA.S_wp_bochner_riesz_conjecture.bochnerRiesz δ gc) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal (c⁻¹ ^ (-(n : ℝ) / p)) * ((C0 : ℝ≥0∞) * eLpNorm (gc : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume) :=
            mul_le_mul' le_rfl (hC0 gc)
      _ = ENNReal.ofReal (c⁻¹ ^ (-(n : ℝ) / p)) * ((C0 : ℝ≥0∞) *
            (ENNReal.ofReal (c ^ (-(n : ℝ) / p)) * eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume)) := by
            congr 2; exact eLpNorm_comp_smul_eq hc (by linarith : 0 < p) g
      _ = (ENNReal.ofReal (c⁻¹ ^ (-(n : ℝ) / p)) * ENNReal.ofReal (c ^ (-(n : ℝ) / p))) *
            ((C0 : ℝ≥0∞) * eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume) := by ring
      _ = (C0 : ℝ≥0∞) * eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume := by
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (inv_pos.mpr hc).le hc.le,
                inv_mul_cancel₀ hc.ne', Real.one_rpow, ENNReal.ofReal_one, one_mul]
  -- Choose q so pairing works directly against the L^p bound
  let p' : ℝ := p / (p - 1)
  have hpp' : p.HolderConjugate p' := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hp'_gt1 : 1 < p' := hpp'.symm.lt
  let q : ℝ := if p < 2 then p' else p
  have hq_gt1 : 1 < q := by dsimp [q]; split_ifs <;> assumption
  have hq_pos : 0 < q := by linarith
  -- In both cases, we have an L^p-type bound giving |∫ (T f) g| ≤ C0 * ‖f‖_{q'} * ‖g‖_q
  let q' : ℝ := q / (q - 1)
  have hqq' : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq_gt1).mpr rfl
  have hpair_bound : ∀ f g : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ,
      ‖∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x‖ₑ ≤
        (C0 : ℝ≥0∞) * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal q') volume *
          eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal q) volume := by
    intro f g
    have hKcont : Continuous (OAI.Analysis.Fourier.Radial.bochnerRieszKernel (n := n) δ) := OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hδ
    obtain ⟨M, hM⟩ := OAI.Analysis.Fourier.BochnerRiesz.bddAbove_norm_bochnerRieszKernel (n := n) hn hδ
    have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
    have hconv_f := OAI.Analysis.Fourier.BochnerRiesz.convolveKernel_bochnerRiesz_eq (n := n) hδ (f.integrable)
    have hconv_g := OAI.Analysis.Fourier.BochnerRiesz.convolveKernel_bochnerRiesz_eq (n := n) hδ (g.integrable)
    have hsym : ∀ z : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (-z) = OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ z :=
      fun z => (kernel_real_even hδ z).choose_spec.2
    have hTf_cont : Continuous (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) := by
      rw [← hconv_f]
      unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel
      apply continuous_of_dominated (bound := fun y => ‖f y‖ * M)
      · intro x; exact (f.continuous.smul (hKcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · intro x; refine Eventually.of_forall fun y => ?_
        rw [smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hM ⟨x - y, rfl⟩) (norm_nonneg _)
      · exact f.integrable.norm.mul_const M
      · exact Eventually.of_forall fun y => by
          show Continuous (fun x => f y * OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y))
          exact continuous_const.mul (hKcont.comp (continuous_id.sub continuous_const))
    have hTg_cont : Continuous (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 g) := by
      rw [← hconv_g]
      unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel
      apply continuous_of_dominated (bound := fun y => ‖g y‖ * M)
      · intro x; exact (g.continuous.smul (hKcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · intro x; refine Eventually.of_forall fun y => ?_
        rw [smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hM ⟨x - y, rfl⟩) (norm_nonneg _)
      · exact g.integrable.norm.mul_const M
      · exact Eventually.of_forall fun y => by
          show Continuous (fun x => g y * OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y))
          exact continuous_const.mul (hKcont.comp (continuous_id.sub continuous_const))
    have hhold : ∀ {r s : ℝ} (hrs : r.HolderConjugate s) (u v : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ),
        AEStronglyMeasurable u volume → AEStronglyMeasurable v volume →
        ‖∫ x, u x * v x‖ₑ ≤ eLpNorm u (ENNReal.ofReal r) volume * eLpNorm v (ENNReal.ofReal s) volume := by
      intro r s hrs u v hu hv
      have hr0 : ENNReal.ofReal r ≠ 0 := by simp [ENNReal.ofReal_eq_zero]; linarith [hrs.pos]
      have hs0 : ENNReal.ofReal s ≠ 0 := by simp [ENNReal.ofReal_eq_zero]; linarith [hrs.symm.pos]
      calc
        ‖∫ x, u x * v x‖ₑ ≤ ∫⁻ x, ‖u x * v x‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ := by congr 1; funext x; exact enorm_mul _ _
        _ ≤ (∫⁻ x, ‖u x‖ₑ ^ r) ^ (1 / r) * (∫⁻ x, ‖v x‖ₑ ^ s) ^ (1 / s) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrs hu.enorm hv.enorm
        _ = eLpNorm u (ENNReal.ofReal r) volume * eLpNorm v (ENNReal.ofReal s) volume := by
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ENNReal.ofReal_ne_top,
                eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 ENNReal.ofReal_ne_top,
                ENNReal.toReal_ofReal hrs.pos.le, ENNReal.toReal_ofReal hrs.symm.pos.le]
    by_cases hp_lt : p < 2
    · have hq_eq : q = p' := if_pos hp_lt
      have hq'_eq : q' = p := by
        dsimp [q']; rw [hq_eq]; dsimp [p']
        have : p - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [hq_eq, hq'_eq]
      calc
        ‖∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x‖ₑ
            ≤ eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume *
                eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p') volume :=
              hhold hpp' _ _ hTf_cont.aestronglyMeasurable g.continuous.aestronglyMeasurable
        _ ≤ ((C0 : ℝ≥0∞) * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume) *
              eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p') volume :=
              mul_le_mul' (hC1 f) le_rfl
    · have hq_eq : q = p := if_neg hp_lt
      have hq'_eq : q' = p' := by dsimp [q']; rw [hq_eq]
      rw [hq_eq, hq'_eq]
      have hswap : ∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x = ∫ y, f y * OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 g y := by
        rw [← hconv_f, ← hconv_g]
        unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel
        have hL : ∀ x, (∫ y, f y • OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)) * g x =
            ∫ y, f y * (g x * OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)) := by
          intro x; rw [← integral_mul_const]; congr 1; funext y; simp [smul_eq_mul]; ring
        have hR : ∀ y, f y * ∫ x, g x • OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (y - x) =
            ∫ x, f y * (g x * OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)) := by
          intro y; rw [← integral_const_mul]; congr 1; funext x
          have hsx : OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (y - x) = OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) := by
            rw [← hsym (x - y), neg_sub]
          simp [smul_eq_mul, hsx]
        simp_rw [hL, hR]
        apply integral_integral_swap
        have hdom : Integrable (fun z : OMA.S_wp_bochner_riesz_conjecture.Euclidean n × OMA.S_wp_bochner_riesz_conjecture.Euclidean n => (‖f z.2‖ * ‖g z.1‖) * M) (volume.prod volume) :=
          ((g.integrable.norm.mul_prod f.integrable.norm).congr (Eventually.of_forall fun z => by ring)).mul_const M
        refine hdom.mono' ?_ (Eventually.of_forall fun z => ?_)
        · exact ((f.continuous.comp continuous_snd).mul
            ((g.continuous.comp continuous_fst).mul (hKcont.comp (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
        · change ‖f z.2 * (g z.1 * OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (z.1 - z.2))‖ ≤ ‖f z.2‖ * ‖g z.1‖ * M
          rw [norm_mul, norm_mul]
          have h1 := mul_le_mul_of_nonneg_left (hM ⟨z.1 - z.2, rfl⟩) (norm_nonneg (g z.1))
          have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (f z.2))
          linarith
      rw [hswap]
      calc
        ‖∫ y, f y * OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 g y‖ₑ
            ≤ eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p') volume *
                eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 g) (ENNReal.ofReal p) volume :=
              hhold hpp'.symm _ _ f.continuous.aestronglyMeasurable hTg_cont.aestronglyMeasurable
        _ ≤ eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p') volume *
              ((C0 : ℝ≥0∞) * eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume) :=
              mul_le_mul' le_rfl (hC1 g)
        _ = (C0 : ℝ≥0∞) * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p') volume *
              eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume := by ring
  -- Assume for contradiction that δ ≤ n * |1/p - 1/2| - 1/2
  by_contra hle
  push Not at hle
  let α : ℝ := ((n : ℝ) + 2 * δ + 1) / 2
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α + (n : ℝ) / q ≤ (n : ℝ) := by
    dsimp [α, q]
    by_cases hp_lt : p < 2
    · rw [if_pos hp_lt]
      have habs : |1 / p - 1 / 2| = 1 / p - 1 / 2 :=
        abs_of_pos (by have : 1 / 2 < 1 / p := by rw [one_div_lt_one_div (by norm_num) (by linarith)]; exact hp_lt
                       linarith)
      rw [habs] at hle
      have hp'_inv : (n : ℝ) / p' = (n : ℝ) * (1 - 1 / p) := by
        dsimp [p']; have : p ≠ 0 := by linarith
        have : p - 1 ≠ 0 := by linarith
        field_simp
      rw [hp'_inv]; linarith
    · rw [if_neg hp_lt]
      have hp_gt2 : 2 < p := lt_of_le_of_ne (not_lt.mp hp_lt) (Ne.symm hp2)
      have habs : |1 / p - 1 / 2| = 1 / 2 - 1 / p := by
        rw [abs_of_neg]
        · ring
        · have : 1 / p < 1 / 2 := by rw [one_div_lt_one_div (by linarith) (by norm_num)]; exact hp_gt2
          linarith
      rw [habs] at hle
      have : (n : ℝ) / p = (n : ℝ) * (1 / p) := by ring
      rw [this]; linarith
  -- Kernel asymptotic
  obtain ⟨A, B, C, hC_nn, hAB_pos, hasym⟩ := OAI.Analysis.Fourier.Radial.bochnerRieszKernel_asymptotic (n := n) hn hδ
  let rad : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr hAB_pos
  let z0 : ℂ := ⟨A, B⟩
  have hz0_norm : ‖z0‖ = rad := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hz0_ne : z0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hz0_norm; linarith
  let θ : ℝ := z0.arg
  have hA_eq : A = rad * Real.cos θ := by
    rw [Complex.cos_arg hz0_ne, hz0_norm]; dsimp [z0]; field_simp
  have hB_eq : B = rad * Real.sin θ := by
    rw [Complex.sin_arg z0, hz0_norm]; dsimp [z0]; field_simp
  -- Fixed smooth nonnegative bump f supported in B(0, 1/4)
  let fb : ContDiffBump (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let f : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ :=
    (fb.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp fb.contDiff)
  have hf_val : ∀ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, f y = (fb y : ℂ) := fun _ => rfl
  have hIf_pos : 0 < ∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, fb y := by
    have h1 : (0 : ℝ) < (volume (Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (1 / 8))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (by norm_num)).ne'
        (measure_ball_lt_top (μ := volume) (x := (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n)) (r := 1 / 8)).ne
    have hle' : ∫ y in Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (1 / 8), (1 : ℝ) ≤ ∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, fb y := by
      calc
        ∫ y in Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (1 / 8), (1 : ℝ)
            = ∫ y in Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (1 / 8), fb y := by
              refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
              exact (fb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)).symm
        _ ≤ ∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, fb y :=
              setIntegral_le_integral (fb.continuous.integrable_of_hasCompactSupport fb.hasCompactSupport)
                (Eventually.of_forall fun y => fb.nonneg)
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hle'
    linarith
  -- Choose K0 so r_k = θ + 2πk ≥ R1
  let R1 : ℝ := max 2 (8 * C / rad)
  let K0 : ℕ := Nat.ceil ((R1 - θ) / (2 * Real.pi)) + 1
  let rk : ℕ → ℝ := fun k => θ + 2 * Real.pi * (k : ℝ)
  have hrk_ge : ∀ k : ℕ, K0 ≤ k → R1 ≤ rk k := by
    intro k hk
    dsimp [rk]
    have h1 : (R1 - θ) / (2 * Real.pi) ≤ (k : ℝ) := by
      calc
        (R1 - θ) / (2 * Real.pi) ≤ (Nat.ceil ((R1 - θ) / (2 * Real.pi)) : ℝ) := Nat.le_ceil _
        _ ≤ (K0 : ℝ) := by dsimp [K0]; push_cast; linarith
        _ ≤ (k : ℝ) := by exact_mod_cast hk
    have := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
    linarith
  -- Lower bound on (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re on each annulus |‖x‖ - r_k| ≤ 1/4
  let c0 : ℝ := (rad / 4) * (2 : ℝ) ^ (-α) * (∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, fb y)
  have hc0_pos : 0 < c0 := by positivity
  have hconv_f := OAI.Analysis.Fourier.BochnerRiesz.convolveKernel_bochnerRiesz_eq (n := n) hδ f.integrable
  have hTf_lower : ∀ (k : ℕ) (x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n), K0 ≤ k → |‖x‖ - rk k| ≤ 1 / 4 →
      c0 * ‖x‖ ^ (-α) ≤ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re := by
    intro k x hk hxk
    have hx_ge : R1 ≤ ‖x‖ + 1 / 4 := by linarith [(abs_le.mp hxk).1, hrk_ge k hk]
    have hx_ge2 : 7 / 4 ≤ ‖x‖ := by
      have : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k hk)
      linarith [(abs_le.mp hxk).1]
    have hKreal : ∀ z : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ z).re =
        (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ z).re ∧ OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ z = ((OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ z).re : ℂ) := by
      intro z
      obtain ⟨rv, hrv, _⟩ := kernel_real_even hδ z
      rw [hrv]; simp
    have hpt_re : (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re = ∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re := by
      rw [← hconv_f]; unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel
      have hre_eq : ∀ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n,
          f y • OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) = ((fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℝ) : ℂ) := by
        intro y; rw [hf_val, (hKreal (x - y)).2, smul_eq_mul]; push_cast; rfl
      rw [show (∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, f y • OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)) =
              ∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, ((fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℝ) : ℂ) by
              congr 1; funext y; exact hre_eq y]
      have hre_comm : (∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, ((fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℝ) : ℂ)).re =
          ∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, (Complex.reCLM ((fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℝ) : ℂ)) :=
        (Complex.reCLM.integral_comp_comm (by
          have hint_f : Integrable (fun y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => fb y) volume :=
            fb.continuous.integrable_of_hasCompactSupport fb.hasCompactSupport
          obtain ⟨M, hM⟩ := OAI.Analysis.Fourier.BochnerRiesz.bddAbove_norm_bochnerRieszKernel (n := n) hn hδ
          have hKcont : Continuous (OAI.Analysis.Fourier.Radial.bochnerRieszKernel (n := n) δ) := OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hδ
          refine (hint_f.norm.mul_const M).mono' ?_ (Eventually.of_forall fun y => ?_)
          · exact (Complex.continuous_ofReal.comp (fb.continuous.mul (Complex.continuous_re.comp (hKcont.comp (continuous_const.sub continuous_id))))).aestronglyMeasurable
          · rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg fb.nonneg]
            exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hM ⟨x - y, rfl⟩)) fb.nonneg)).symm
      exact hre_comm
    rw [hpt_re]
    have hK_low : ∀ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, ‖y‖ ≤ 1 / 4 →
        (rad / 4) * (2 : ℝ) ^ (-α) * ‖x‖ ^ (-α) ≤ (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re := by
      intro y hy
      have hnorm_lo : ‖x‖ - 1 / 4 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y; linarith
      have hnorm_hi : ‖x - y‖ ≤ 2 * ‖x‖ := by
        have := norm_sub_le x y; linarith
      have hnorm_half : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith
      have hnorm_1 : 1 ≤ ‖x - y‖ := by linarith
      have hdiff : |‖x - y‖ - rk k| ≤ 1 / 2 := by
        have htri : |‖x - y‖ - ‖x‖| ≤ ‖y‖ := by
          rw [abs_le]; constructor
          · linarith [norm_sub_norm_le x y]
          · have := norm_sub_le x y; linarith
        rw [abs_le] at htri hxk ⊢; constructor <;> linarith
      have hcos_ge : 1 / 2 ≤ Real.cos (‖x - y‖ - θ) := by
        have hper : Real.cos (‖x - y‖ - θ) = Real.cos (‖x - y‖ - rk k) := by
          dsimp [rk]
          have : ‖x - y‖ - θ = (‖x - y‖ - (θ + 2 * Real.pi * (k : ℝ))) + (k : ℝ) * (2 * Real.pi) := by ring
          rw [this, Real.cos_add_nat_mul_two_pi]
        rw [hper]
        have hsq := Real.one_sub_sq_div_two_le_cos (x := ‖x - y‖ - rk k)
        have hbd2 : (‖x - y‖ - rk k) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        linarith
      have htrig : rad / 2 ≤ A * Real.cos ‖x - y‖ + B * Real.sin ‖x - y‖ := by
        rw [hA_eq, hB_eq]
        have heq : rad * Real.cos θ * Real.cos ‖x - y‖ + rad * Real.sin θ * Real.sin ‖x - y‖ =
            rad * Real.cos (‖x - y‖ - θ) := by
          rw [Real.cos_sub]; ring
        rw [heq]; nlinarith
      have hCbound : C / ‖x - y‖ ≤ rad / 4 := by
        have hR1 : 8 * C / rad ≤ rk k := (le_max_right _ _).trans (hrk_ge k hk)
        have hxR1 : 8 * C / rad ≤ 2 * ‖x - y‖ := by linarith [(abs_le.mp hxk).1]
        have h1 : 8 * C ≤ 2 * ‖x - y‖ * rad := by
          have := (div_le_iff₀ hrad_pos).mp hxR1; linarith
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; linarith
      have hraw := hasym (x - y) hnorm_1
      rw [(hKreal (x - y)).2] at hraw
      have hreal : |‖x - y‖ ^ α * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re -
          (A * Real.cos ‖x - y‖ + B * Real.sin ‖x - y‖)| ≤ C / ‖x - y‖ := by
        have hcast : (((‖x - y‖ ^ α * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re -
            (A * Real.cos ‖x - y‖ + B * Real.sin ‖x - y‖)) : ℝ) : ℂ) =
          ((‖x - y‖ ^ (((n : ℝ) + 2 * δ + 1) / 2) : ℝ) : ℂ) * ((OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℂ) -
            ((A * Real.cos ‖x - y‖ + B * Real.sin ‖x - y‖ : ℝ) : ℂ) := by
          dsimp [α]; push_cast; rfl
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
        exact hraw
      have hprod_ge : rad / 4 ≤ ‖x - y‖ ^ α * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re := by
        linarith [(abs_le.mp hreal).1]
      have hpow_pos : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos (by linarith) α
      have hpow_le : ‖x - y‖ ^ α ≤ (2 * ‖x‖) ^ α :=
        Real.rpow_le_rpow (by linarith) hnorm_hi hα_pos.le
      have hK_pos : rad / 4 ≤ (2 * ‖x‖) ^ α * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re := by
        have hKnn : 0 ≤ (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re := by nlinarith
        exact hprod_ge.trans (mul_le_mul_of_nonneg_right hpow_le hKnn)
      calc
        (rad / 4) * (2 : ℝ) ^ (-α) * ‖x‖ ^ (-α)
            = (rad / 4) * ((2 * ‖x‖) ^ α)⁻¹ := by
              rw [Real.mul_rpow (by norm_num) (by linarith), mul_inv,
                  Real.rpow_neg (by norm_num), Real.rpow_neg (by linarith)]; ring
        _ ≤ (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re := by
              rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by linarith) α)]; linarith
    have hint_f : Integrable (fun y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => fb y) volume :=
      fb.continuous.integrable_of_hasCompactSupport fb.hasCompactSupport
    have hKcont : Continuous (OAI.Analysis.Fourier.Radial.bochnerRieszKernel (n := n) δ) := OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hδ
    obtain ⟨M, hM⟩ := OAI.Analysis.Fourier.BochnerRiesz.bddAbove_norm_bochnerRieszKernel (n := n) hn hδ
    have hint_prod : Integrable (fun y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re) volume := by
      refine (hint_f.norm.mul_const M).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact (fb.continuous.mul (Complex.continuous_re.comp (hKcont.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg fb.nonneg]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hM ⟨x - y, rfl⟩)) fb.nonneg
    have hmono : ∀ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n,
        fb y * ((rad / 4) * (2 : ℝ) ^ (-α) * ‖x‖ ^ (-α)) ≤ fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re := by
      intro y
      by_cases hy : ‖y‖ ≤ 1 / 4
      · exact mul_le_mul_of_nonneg_left (hK_low y hy) fb.nonneg
      · have h0 : fb y = 0 := fb.zero_of_le_dist (by rw [dist_zero_right]; change (1 / 4 : ℝ) ≤ ‖y‖; linarith)
        simp [h0]
    calc
      c0 * ‖x‖ ^ (-α) = ∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, fb y * ((rad / 4) * (2 : ℝ) ^ (-α) * ‖x‖ ^ (-α)) := by
        rw [integral_mul_const]; dsimp [c0]; ring
      _ ≤ ∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re :=
        integral_mono (hint_f.mul_const _) hint_prod hmono
  -- Build smooth compactly supported radial test functions g_N for all N ≥ K0
  let ρ : ℝ → ℝ := radialBump
  let ω : ℝ := (volume (Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) 1)).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) one_pos).ne'
      (measure_ball_lt_top (μ := volume) (x := (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n)) (r := 1)).ne
  have hcontradiction : ∀ N : ℕ, K0 ≤ N →
      let H : ℝ := ∑ k ∈ Finset.Icc K0 N, (rk k)⁻¹
      (c0 * ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-α - (n : ℝ) / q)) * H ≤
        (C0 : ℝ) * (∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, ‖f y‖ ^ q') ^ (1 / q') *
          (ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) ^ (1 / q) * H ^ (1 / q) := by
    intro N hN H
    let term : ℕ → OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℝ := fun k x => ρ (‖x‖ - rk k) * ‖x‖ ^ (-(n : ℝ) / q)
    have hterm_supp : ∀ k : ℕ, K0 ≤ k → ∀ x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, 1 / 4 ≤ |‖x‖ - rk k| → term k x = 0 := by
      intro k _ x hx
      dsimp [term, ρ]
      rw [radialBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx), zero_mul]
    have hterm_smooth : ∀ k : ℕ, K0 ≤ k → ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (term k) :=
      fun k hk => (annulus_test_smooth_cs q (rk k) ((le_max_left _ _).trans (hrk_ge k hk))).1
    have hterm_cs : ∀ k : ℕ, K0 ≤ k → HasCompactSupport (term k) :=
      fun k hk => (annulus_test_smooth_cs q (rk k) ((le_max_left _ _).trans (hrk_ge k hk))).2
    let gR : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℝ := fun x => ∑ k ∈ Finset.Icc K0 N, term k x
    have hgR_smooth : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) gR :=
      ContDiff.sum fun k hk => hterm_smooth k (Finset.mem_Icc.mp hk).1
    have hgR_cs : HasCompactSupport gR := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (rk N + 1 / 4)) ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      have hgt : rk N + 1 / 4 < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
      apply hx
      refine Finset.sum_eq_zero fun k hk => hterm_supp k (Finset.mem_Icc.mp hk).1 x ?_
      have hrk_le : rk k ≤ rk N := by
        dsimp [rk]
        have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hm := mul_le_mul_of_nonneg_left hkN (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith
      have hgt' : rk k + 1 / 4 < ‖x‖ := by linarith
      have hrk2 : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k (Finset.mem_Icc.mp hk).1)
      rw [abs_of_pos (by linarith)]; linarith
    let g : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ :=
      (hgR_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hgR_smooth)
    have hdisj : ∀ j k : ℕ, j ≠ k → ∀ x : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, |‖x‖ - rk j| < 1 / 4 → 1 / 4 ≤ |‖x‖ - rk k| := by
      intro j k hjk x hj
      have hgap : 2 * Real.pi ≤ |rk j - rk k| := rk_gap θ hjk
      have htri : |rk j - rk k| ≤ |‖x‖ - rk j| + |‖x‖ - rk k| := by
        have := abs_sub_le (rk j) ‖x‖ (rk k)
        rwa [abs_sub_comm (rk j) ‖x‖] at this
      have hpi := Real.pi_gt_three
      linarith
    have hgR_nn : ∀ x, 0 ≤ gR x := fun x =>
      Finset.sum_nonneg fun k _ => mul_nonneg radialBump.nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    have hKcont : Continuous (OAI.Analysis.Fourier.Radial.bochnerRieszKernel (n := n) δ) := OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hδ
    have hTf_cont : Continuous (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) := by
      obtain ⟨M, hM⟩ := OAI.Analysis.Fourier.BochnerRiesz.bddAbove_norm_bochnerRieszKernel (n := n) hn hδ
      rw [← hconv_f]; unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel
      apply continuous_of_dominated (bound := fun y => ‖f y‖ * M)
      · intro x; exact (f.continuous.smul (hKcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · intro x; refine Eventually.of_forall fun y => ?_
        rw [smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hM ⟨x - y, rfl⟩) (norm_nonneg _)
      · exact f.integrable.norm.mul_const M
      · exact Eventually.of_forall fun y => by
          show Continuous (fun x => f y * OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y))
          exact continuous_const.mul (hKcont.comp (continuous_id.sub continuous_const))
    -- Lower bound on ‖∫ (T_δ f) g‖
    let Ik : ℕ → Set (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) := fun k =>
      Metric.closedBall (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (rk k + 1 / 8) \ Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (rk k - 1 / 8)
    let Ak : ℕ → Set (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) := fun k =>
      Metric.closedBall (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (rk k + 1 / 4) \ Metric.ball (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (rk k - 1 / 4)
    have hI_meas : ∀ k, MeasurableSet (Ik k) := fun k =>
      Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hI_disj : Set.PairwiseDisjoint (Finset.Icc K0 N : Set ℕ) Ik := by
      intro j _ k _ hjk
      change Disjoint (Ik j) (Ik k)
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 : |‖x‖ - rk j| ≤ 1 / 8 := by
        rw [abs_le]; constructor
        · have : rk j - 1 / 8 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx1.2
          linarith
        · have : ‖x‖ ≤ rk j + 1 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx1.1
          linarith
      have h2 : |‖x‖ - rk k| ≤ 1 / 8 := by
        rw [abs_le]; constructor
        · have : rk k - 1 / 8 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx2.2
          linarith
        · have : ‖x‖ ≤ rk k + 1 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx2.1
          linarith
      have := hdisj j k hjk x (by linarith)
      linarith
    have hprod_re_eq : (∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x).re =
        ∫ x, (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x := by
      have hKreal : ∀ z : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ z = ((OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ z).re : ℂ) := by
        intro z; obtain ⟨rv, hrv, _⟩ := kernel_real_even hδ z; rw [hrv]; simp only [Complex.ofReal_re]
      have hpt : ∀ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x = (((OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x : ℝ) : ℂ) := by
        intro x
        have hre_val : OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x = ((OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re : ℂ) := by
          rw [← hconv_f]; unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel
          have he1 : ∀ y, f y • OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) = ((fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℝ) : ℂ) := by
            intro y; rw [hf_val, hKreal (x - y), smul_eq_mul]; push_cast; rfl
          rw [show (∫ y, f y • OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)) =
                ∫ y, ((fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℝ) : ℂ) by congr 1; funext y; exact he1 y]
          have him : (∫ y, ((fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℝ) : ℂ)).im = 0 := by
            have hi : Integrable (fun y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => ((fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℝ) : ℂ)) volume := by
              obtain ⟨M, hM⟩ := OAI.Analysis.Fourier.BochnerRiesz.bddAbove_norm_bochnerRieszKernel (n := n) hn hδ
              refine ((fb.continuous.integrable_of_hasCompactSupport fb.hasCompactSupport).norm.mul_const M).mono' ?_
                (Eventually.of_forall fun y => ?_)
              · exact (Complex.continuous_ofReal.comp (fb.continuous.mul (Complex.continuous_re.comp (hKcont.comp (continuous_const.sub continuous_id))))).aestronglyMeasurable
              · rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg fb.nonneg]
                exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hM ⟨x - y, rfl⟩)) fb.nonneg
            have h := (Complex.imCLM.integral_comp_comm hi).symm
            change (∫ y, ((fb y * (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y)).re : ℝ) : ℂ)).im = _ at h
            rw [h]; simp
          exact Complex.ext rfl (by simpa using him)
        rw [hre_val]; change ((OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re : ℂ) * (gR x : ℂ) = _
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [show (∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x) = ∫ x, (((OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x : ℝ) : ℂ) by
            congr 1; funext x; exact hpt x]
      have hcomm := (Complex.reCLM.integral_comp_comm
        ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hTf_cont).mul hgR_smooth.continuous)).integrable_of_hasCompactSupport (μ := volume)
          (hgR_cs.mul_left.comp_left Complex.ofReal_zero))).symm
      exact hcomm
    have hint_prod : Integrable (fun x => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x) volume :=
      ((Complex.continuous_re.comp hTf_cont).mul hgR_smooth.continuous).integrable_of_hasCompactSupport
        (hgR_cs.mul_left)
    have hprod_nn : ∀ x, 0 ≤ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x := by
      intro x
      by_cases hmem : ∃ k ∈ Finset.Icc K0 N, |‖x‖ - rk k| ≤ 1 / 4
      · obtain ⟨k, hk, hxk⟩ := hmem
        exact mul_nonneg ((by positivity : 0 ≤ c0 * ‖x‖ ^ (-α)).trans (hTf_lower k x (Finset.mem_Icc.mp hk).1 hxk)) (hgR_nn x)
      · push Not at hmem
        have hg0 : gR x = 0 := Finset.sum_eq_zero fun k hk => hterm_supp k (Finset.mem_Icc.mp hk).1 x (hmem k hk).le
        simp [hg0]
    have hLHS : (c0 * ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-α - (n : ℝ) / q)) * H ≤
        (∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x).re := by
      rw [hprod_re_eq]
      calc
        _ = ∑ k ∈ Finset.Icc K0 N,
              (c0 * ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-α - (n : ℝ) / q)) * (rk k)⁻¹ := by
              rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.Icc K0 N, ∫ x in Ik k, (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x := by
              apply Finset.sum_le_sum
              intro k hk
              have hk0 : K0 ≤ k := (Finset.mem_Icc.mp hk).1
              have hrk2 : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k hk0)
              have hpt : ∀ x ∈ Ik k,
                  c0 * (2 : ℝ) ^ (-α - (n : ℝ) / q) * (rk k) ^ (-α - (n : ℝ) / q) ≤
                    (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x := by
                intro x hx
                have hxk : |‖x‖ - rk k| ≤ 1 / 8 := by
                  rw [abs_le]; constructor
                  · have : rk k - 1 / 8 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
                    linarith
                  · have : ‖x‖ ≤ rk k + 1 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
                    linarith
                have hx_hi : ‖x‖ ≤ 2 * rk k := by linarith [(abs_le.mp hxk).2]
                have hx_pos : 0 < ‖x‖ := by linarith [(abs_le.mp hxk).1]
                have hT := hTf_lower k x hk0 (by linarith)
                have hterm_ge : ‖x‖ ^ (-(n : ℝ) / q) ≤ gR x := by
                  have hρ1 : ρ (‖x‖ - rk k) = 1 :=
                    radialBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hxk)
                  have htk : term k x = ‖x‖ ^ (-(n : ℝ) / q) := by dsimp [term]; rw [hρ1, one_mul]
                  calc
                    ‖x‖ ^ (-(n : ℝ) / q) = term k x := htk.symm
                    _ ≤ ∑ j ∈ Finset.Icc K0 N, term j x :=
                        Finset.single_le_sum (f := fun j => term j x)
                          (fun j _ => mul_nonneg radialBump.nonneg (Real.rpow_nonneg (norm_nonneg _) _)) hk
                calc
                  c0 * (2 : ℝ) ^ (-α - (n : ℝ) / q) * (rk k) ^ (-α - (n : ℝ) / q)
                      = c0 * (2 * rk k) ^ (-α - (n : ℝ) / q) := by
                        rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
                  _ ≤ c0 * ‖x‖ ^ (-α - (n : ℝ) / q) :=
                        mul_le_mul_of_nonneg_left
                          (Real.rpow_le_rpow_of_nonpos hx_pos hx_hi (by linarith [div_nonneg (Nat.cast_nonneg n) hq_pos.le])) hc0_pos.le
                  _ = (c0 * ‖x‖ ^ (-α)) * ‖x‖ ^ (-(n : ℝ) / q) := by
                        rw [mul_assoc c0, ← Real.rpow_add hx_pos]; congr 2; ring
                  _ ≤ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x :=
                        mul_le_mul hT hterm_ge (Real.rpow_nonneg hx_pos.le _)
                          ((by positivity : 0 ≤ c0 * ‖x‖ ^ (-α)).trans hT)
              have hvol_lo : ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1) ≤
                  (volume (Ik k)).toReal := by
                have hb := (annulus_volume_bounds (n := n) hn (by linarith : 1 ≤ rk k) (by norm_num : (0 : ℝ) < 1 / 8) (by linarith)).2
                rw [hb]
                have hp1 := pow_sub_pow_ge hn (by linarith : 0 ≤ rk k - 1 / 8) (by linarith : rk k - 1 / 8 ≤ rk k + 1 / 8)
                have hp2 : (rk k / 2) ^ (n - 1) ≤ (rk k - 1 / 8) ^ (n - 1) :=
                  pow_le_pow_left₀ (by linarith) (by linarith) _
                have hp3 : (rk k / 2) ^ (n - 1) = (1 / 2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1) := by
                  rw [div_eq_mul_inv, mul_pow]; ring
                have hdiff_s : rk k + 1 / 8 - (rk k - 1 / 8) = 1 / 4 := by ring
                rw [hdiff_s] at hp1
                have hstep1 : (n : ℝ) * (1 / 4) * ((1 / 2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1)) ≤
                    (rk k + 1 / 8) ^ n - (rk k - 1 / 8) ^ n := by
                  calc (n : ℝ) * (1 / 4) * ((1 / 2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1))
                      = (n : ℝ) * (1 / 4) * (rk k / 2) ^ (n - 1) := by rw [hp3]
                    _ ≤ (n : ℝ) * (1 / 4) * (rk k - 1 / 8) ^ (n - 1) :=
                          mul_le_mul_of_nonneg_left hp2 (by positivity)
                    _ ≤ (rk k + 1 / 8) ^ n - (rk k - 1 / 8) ^ n := hp1
                calc ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1)
                    = ω * ((n : ℝ) * (1 / 4) * ((1 / 2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1))) := by ring
                  _ ≤ ω * ((rk k + 1 / 8) ^ n - (rk k - 1 / 8) ^ n) :=
                        mul_le_mul_of_nonneg_left hstep1 hω_pos.le
              have hfin' : volume (Ik k) ≠ ∞ := by
                exact ((measure_mono Set.sdiff_subset).trans_lt
                  (by rw [Measure.addHaar_closedBall volume (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (by linarith)]
                      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)).ne
              have hI_int := setIntegral_mono_on (integrableOn_const hfin') hint_prod.integrableOn (hI_meas k) hpt
              rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hI_int
              have hexp : (rk k)⁻¹ ≤ (rk k) ^ (-α - (n : ℝ) / q) * (rk k) ^ (n - 1) := by
                rw [← Real.rpow_natCast (rk k) (n - 1), ← Real.rpow_add (by linarith : 0 < rk k),
                    ← Real.rpow_neg_one (rk k)]
                apply Real.rpow_le_rpow_of_exponent_le (by linarith)
                have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
                rw [hcast]; linarith
              calc
                (c0 * ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-α - (n : ℝ) / q)) * (rk k)⁻¹
                    ≤ (c0 * ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-α - (n : ℝ) / q)) *
                        ((rk k) ^ (-α - (n : ℝ) / q) * (rk k) ^ (n - 1)) :=
                      mul_le_mul_of_nonneg_left hexp (by positivity)
                _ = (ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1)) *
                      (c0 * (2 : ℝ) ^ (-α - (n : ℝ) / q) * (rk k) ^ (-α - (n : ℝ) / q)) := by ring
                _ ≤ (volume (Ik k)).toReal *
                      (c0 * (2 : ℝ) ^ (-α - (n : ℝ) / q) * (rk k) ^ (-α - (n : ℝ) / q)) :=
                      mul_le_mul_of_nonneg_right hvol_lo (by positivity)
                _ ≤ ∫ x in Ik k, (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x := hI_int
        _ = ∫ x in ⋃ k ∈ Finset.Icc K0 N, Ik k, (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x :=
              (integral_biUnion_finset (Finset.Icc K0 N) (fun k _ => hI_meas k) hI_disj
                (fun k _ => hint_prod.integrableOn)).symm
        _ ≤ ∫ x, (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x).re * gR x :=
              setIntegral_le_integral hint_prod (Eventually.of_forall hprod_nn)
    -- Upper bound on eLpNorm g q volume
    have hg_Lp : eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal ((ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) ^ (1 / q) * H ^ (1 / q)) := by
      have hq0 : ENNReal.ofReal q ≠ 0 := by simp [ENNReal.ofReal_eq_zero]; linarith
      have hH_nn : 0 ≤ H := Finset.sum_nonneg fun k hk => by
        have : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k (Finset.mem_Icc.mp hk).1)
        exact inv_nonneg.mpr (by linarith)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
      rw [← Real.mul_rpow (by positivity) hH_nn,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      apply ENNReal.rpow_le_rpow _ (by positivity)
      have hA_meas : ∀ k, MeasurableSet (Ak k) := fun k =>
        Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
      have hsupp_sub : ∀ x, gR x ≠ 0 → ∃ k ∈ Finset.Icc K0 N, x ∈ Ak k := by
        intro x hx
        by_contra hno
        push Not at hno
        apply hx
        refine Finset.sum_eq_zero fun k hk => hterm_supp k (Finset.mem_Icc.mp hk).1 x ?_
        have hnotA := hno k hk
        by_contra hlt
        push Not at hlt
        exact hnotA ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith [(abs_lt.mp hlt).2]),
                     by simpa [Metric.mem_ball, dist_zero_right] using (by linarith [(abs_lt.mp hlt).1])⟩
      have hpt_le : ∀ x, ‖(g x : ℂ)‖ₑ ^ q ≤
          ∑ k ∈ Finset.Icc K0 N, (Ak k).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ n * (rk k) ^ (-(n : ℝ)))) x := by
        intro x
        by_cases hg0 : gR x = 0
        · have : ‖(g x : ℂ)‖ₑ = 0 := by change ‖(gR x : ℂ)‖ₑ = 0; simp [hg0]
          rw [this, ENNReal.zero_rpow_of_pos hq_pos]; exact zero_le
        · obtain ⟨k, hk, hxA⟩ := hsupp_sub x hg0
          have hk0 : K0 ≤ k := (Finset.mem_Icc.mp hk).1
          have hrk2 : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k hk0)
          have hxk : |‖x‖ - rk k| < 1 / 4 ∨ |‖x‖ - rk k| = 1 / 4 := by
            refine lt_or_eq_of_le ?_
            rw [abs_le]; constructor
            · have : rk k - 1 / 4 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hxA.2
              linarith
            · have : ‖x‖ ≤ rk k + 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hxA.1
              linarith
          have hg_eq : gR x = term k x := by
            refine Finset.sum_eq_single k (fun j hj hjk => ?_) (fun hnot => absurd hk hnot)
            rcases hxk with hlt | heq
            · exact hterm_supp j (Finset.mem_Icc.mp hj).1 x (hdisj k j (Ne.symm hjk) x hlt)
            · have hgap : 2 * Real.pi ≤ |rk k - rk j| := rk_gap θ (Ne.symm hjk)
              have htri := abs_sub_le (rk k) ‖x‖ (rk j)
              rw [abs_sub_comm (rk k) ‖x‖] at htri
              have hpi := Real.pi_gt_three
              exact hterm_supp j (Finset.mem_Icc.mp hj).1 x (by linarith)
          have hx_lo : rk k / 2 ≤ ‖x‖ := by
            have : rk k - 1 / 4 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hxA.2
            linarith
          have htk_le : term k x ≤ (rk k / 2) ^ (-(n : ℝ) / q) := by
            dsimp [term]
            calc
              ρ (‖x‖ - rk k) * ‖x‖ ^ (-(n : ℝ) / q)
                  ≤ 1 * ‖x‖ ^ (-(n : ℝ) / q) :=
                    mul_le_mul_of_nonneg_right radialBump.le_one (Real.rpow_nonneg (norm_nonneg _) _)
              _ = ‖x‖ ^ (-(n : ℝ) / q) := one_mul _
              _ ≤ (rk k / 2) ^ (-(n : ℝ) / q) :=
                    Real.rpow_le_rpow_of_nonpos (by linarith) hx_lo
                      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hq_pos.le)
          have hnorm_eq : ‖(g x : ℂ)‖ₑ ^ q = ENNReal.ofReal ((term k x) ^ q) := by
            change ‖(gR x : ℂ)‖ₑ ^ q = _
            rw [hg_eq, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg radialBump.nonneg (Real.rpow_nonneg (norm_nonneg _) _)),
                ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg radialBump.nonneg (Real.rpow_nonneg (norm_nonneg _) _)) hq_pos.le]
          rw [hnorm_eq]
          calc
            ENNReal.ofReal ((term k x) ^ q)
                ≤ ENNReal.ofReal (((rk k / 2) ^ (-(n : ℝ) / q)) ^ q) :=
                  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg radialBump.nonneg (Real.rpow_nonneg (norm_nonneg _) _)) htk_le hq_pos.le)
            _ = ENNReal.ofReal ((2 : ℝ) ^ n * (rk k) ^ (-(n : ℝ))) := by
                  congr 1
                  rw [← Real.rpow_mul (by linarith : 0 ≤ rk k / 2), div_mul_cancel₀ _ hq_pos.ne',
                      div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num),
                      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                      inv_inv, Real.rpow_natCast]
                  ring
            _ = (Ak k).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ n * (rk k) ^ (-(n : ℝ)))) x := by
                  rw [Set.indicator_of_mem hxA]
            _ ≤ ∑ j ∈ Finset.Icc K0 N, (Ak j).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ n * (rk j) ^ (-(n : ℝ)))) x :=
                  Finset.single_le_sum
                    (f := fun j => (Ak j).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ n * (rk j) ^ (-(n : ℝ)))) x)
                    (fun _ _ => zero_le) hk
      calc
        ∫⁻ x, ‖(g x : ℂ)‖ₑ ^ q
            ≤ ∫⁻ x, ∑ k ∈ Finset.Icc K0 N, (Ak k).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ n * (rk k) ^ (-(n : ℝ)))) x :=
              lintegral_mono hpt_le
        _ = ∑ k ∈ Finset.Icc K0 N, ENNReal.ofReal ((2 : ℝ) ^ n * (rk k) ^ (-(n : ℝ))) * volume (Ak k) := by
              rw [lintegral_finsetSum _ (fun k _ => measurable_const.indicator (hA_meas k))]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [lintegral_indicator (hA_meas k), setLIntegral_const]
        _ ≤ ∑ k ∈ Finset.Icc K0 N,
              ENNReal.ofReal ((ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) * (rk k)⁻¹) := by
              apply Finset.sum_le_sum
              intro k hk
              have hk0 : K0 ≤ k := (Finset.mem_Icc.mp hk).1
              have hrk2 : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k hk0)
              have hvol_hi : (volume (Ak k)).toReal ≤ ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1) := by
                have hb := (annulus_volume_bounds (n := n) hn (by linarith : 1 ≤ rk k) (by norm_num : (0 : ℝ) < 1 / 4) (by linarith)).2
                rw [hb]
                have hp1 := pow_sub_pow_le hn (by linarith : 0 ≤ rk k - 1 / 4) (by linarith : rk k - 1 / 4 ≤ rk k + 1 / 4)
                have hp2 : (rk k + 1 / 4) ^ (n - 1) ≤ (2 * rk k) ^ (n - 1) :=
                  pow_le_pow_left₀ (by linarith) (by linarith) _
                have hp3 : (2 * rk k) ^ (n - 1) = (2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1) := mul_pow 2 (rk k) (n - 1)
                have hdiff_s : rk k + 1 / 4 - (rk k - 1 / 4) = 1 / 2 := by ring
                rw [hdiff_s] at hp1
                have hstep1 : (rk k + 1 / 4) ^ n - (rk k - 1 / 4) ^ n ≤
                    (n : ℝ) * (1 / 2) * ((2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1)) := by
                  calc (rk k + 1 / 4) ^ n - (rk k - 1 / 4) ^ n
                      ≤ (n : ℝ) * (1 / 2) * (rk k + 1 / 4) ^ (n - 1) := hp1
                    _ ≤ (n : ℝ) * (1 / 2) * (2 * rk k) ^ (n - 1) :=
                          mul_le_mul_of_nonneg_left hp2 (by positivity)
                    _ = (n : ℝ) * (1 / 2) * ((2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1)) := by rw [hp3]
                calc ω * ((rk k + 1 / 4) ^ n - (rk k - 1 / 4) ^ n)
                    ≤ ω * ((n : ℝ) * (1 / 2) * ((2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1))) :=
                        mul_le_mul_of_nonneg_left hstep1 hω_pos.le
                  _ = ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1) := by ring
              have hfinA : volume (Ak k) ≠ ∞ :=
                ((measure_mono Set.sdiff_subset).trans_lt
                  (by rw [Measure.addHaar_closedBall volume (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (by linarith)]
                      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)).ne
              rw [← ENNReal.ofReal_toReal hfinA, ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              calc
                (2 : ℝ) ^ n * (rk k) ^ (-(n : ℝ)) * (volume (Ak k)).toReal
                    ≤ (2 : ℝ) ^ n * (rk k) ^ (-(n : ℝ)) *
                        (ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (rk k) ^ (n - 1)) :=
                      mul_le_mul_of_nonneg_left hvol_hi (by positivity)
                _ = (ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) *
                      ((rk k) ^ (-(n : ℝ)) * (rk k) ^ (n - 1)) := by ring
                _ = (ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) * (rk k)⁻¹ := by
                      congr 1
                      rw [← Real.rpow_natCast (rk k) (n - 1), ← Real.rpow_add (by linarith : 0 < rk k),
                          ← Real.rpow_neg_one (rk k)]
                      congr 1; rw [Nat.cast_sub hn]; ring
        _ = ENNReal.ofReal ((ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) * H) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk => by
                    have : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k (Finset.mem_Icc.mp hk).1)
                    positivity), ← Finset.mul_sum]
    have hf_Lq' : eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal q') volume =
        ENNReal.ofReal ((∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, ‖f y‖ ^ q') ^ (1 / q')) := by
      have hq'0 : ENNReal.ofReal q' ≠ 0 := by simp [ENNReal.ofReal_eq_zero]; linarith [hqq'.symm.pos]
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hqq'.symm.pos.le]
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]
      congr 1
      have hfi : Integrable (fun y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => ‖f y‖ ^ q') volume := by
        have hcont : Continuous (fun y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => ‖f y‖ ^ q') :=
          f.continuous.norm.rpow_const fun _ => Or.inr hqq'.symm.pos.le
        have hcs : HasCompactSupport (fun y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n => ‖f y‖ ^ q') := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : OMA.S_wp_bochner_riesz_conjecture.Euclidean n) (1 / 4)) ?_
          intro y hy
          rw [Function.mem_support] at hy
          by_contra hnot
          have hgt : 1 / 4 < ‖y‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
          have h0 : fb y = 0 := fb.zero_of_le_dist (by rw [dist_zero_right]; change (1 / 4 : ℝ) ≤ ‖y‖; linarith)
          apply hy; rw [hf_val, h0, Complex.ofReal_zero, norm_zero, Real.zero_rpow hqq'.symm.pos.ne']
        exact hcont.integrable_of_hasCompactSupport hcs
      rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1; funext y
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqq'.symm.pos.le]
    have hpb := hpair_bound f g
    have hre_le : ‖∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x‖ₑ =
        ENNReal.ofReal ‖∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x‖ := (ofReal_norm _).symm
    have hcomb : ENNReal.ofReal ((c0 * ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-α - (n : ℝ) / q)) * H) ≤
        ENNReal.ofReal ((C0 : ℝ) * (∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, ‖f y‖ ^ q') ^ (1 / q') *
          (ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) ^ (1 / q) * H ^ (1 / q)) := by
      calc
        _ ≤ ENNReal.ofReal ‖∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x‖ :=
              ENNReal.ofReal_le_ofReal (hLHS.trans (Complex.re_le_norm _))
        _ = ‖∫ x, OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x * g x‖ₑ := hre_le.symm
        _ ≤ (C0 : ℝ≥0∞) * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal q') volume *
              eLpNorm (g : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal q) volume := hpb
        _ ≤ (C0 : ℝ≥0∞) * ENNReal.ofReal ((∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, ‖f y‖ ^ q') ^ (1 / q')) *
              ENNReal.ofReal ((ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) ^ (1 / q) * H ^ (1 / q)) := by
              rw [hf_Lq']; exact mul_le_mul' le_rfl hg_Lp
        _ = _ := by
              rw [← ENNReal.ofReal_coe_nnreal,
                  ← ENNReal.ofReal_mul (NNReal.coe_nonneg C0),
                  ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
    have hpos_rhs : 0 ≤ (C0 : ℝ) * (∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, ‖f y‖ ^ q') ^ (1 / q') *
        (ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) ^ (1 / q) * H ^ (1 / q) :=
      mul_nonneg (mul_nonneg (mul_nonneg (NNReal.coe_nonneg C0)
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)) (by positivity))
        (Real.rpow_nonneg (Finset.sum_nonneg fun k hk => by
          have : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k (Finset.mem_Icc.mp hk).1)
          exact inv_nonneg.mpr (by linarith)) _)
    exact (ENNReal.ofReal_le_ofReal_iff hpos_rhs).mp hcomb
  -- Contradiction as N → ∞ via divergence of harmonic series
  let K1 : ℝ := c0 * ω * (1 / 4 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-α - (n : ℝ) / q)
  have hK1_pos : 0 < K1 := by positivity
  let K2 : ℝ := (C0 : ℝ) * (∫ y : OMA.S_wp_bochner_riesz_conjecture.Euclidean n, ‖f y‖ ^ q') ^ (1 / q') *
      (ω * (1 / 2 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n) ^ (1 / q)
  have hK2_nn : 0 ≤ K2 := by
    dsimp [K2]
    exact mul_nonneg (mul_nonneg (NNReal.coe_nonneg C0)
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)) (by positivity)
  have hbound_H : ∀ N : ℕ, K0 ≤ N → ∑ k ∈ Finset.Icc K0 N, (rk k)⁻¹ ≤ (K2 / K1 + 1) ^ (q / (q - 1)) := by
    intro N hN
    set H := ∑ k ∈ Finset.Icc K0 N, (rk k)⁻¹
    have hH_nn : 0 ≤ H := Finset.sum_nonneg fun k hk => by
      have : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k (Finset.mem_Icc.mp hk).1)
      exact inv_nonneg.mpr (by linarith)
    have hineq : K1 * H ≤ K2 * H ^ (1 / q) := hcontradiction N hN
    by_cases hH0 : H = 0
    · rw [hH0]; positivity
    · have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
      have hexp_pos : 0 < 1 - 1 / q := by
        have : 1 / q < 1 := by rw [div_lt_one hq_pos]; exact hq_gt1
        linarith
      have hdiv : H ^ (1 - 1 / q) ≤ K2 / K1 := by
        have h1 : K1 * H ^ (1 - 1 / q) * H ^ (1 / q) ≤ K2 * H ^ (1 / q) := by
          have : H ^ (1 - 1 / q) * H ^ (1 / q) = H := by
            rw [← Real.rpow_add hH_pos]; simp
          rw [mul_assoc, this]; exact hineq
        have h2 : K1 * H ^ (1 - 1 / q) ≤ K2 :=
          le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hH_pos _)
        exact (le_div_iff₀' hK1_pos).mpr h2
      have hle' : H ^ (1 - 1 / q) ≤ K2 / K1 + 1 := by linarith
      calc
        H = (H ^ (1 - 1 / q)) ^ (q / (q - 1)) := by
              rw [← Real.rpow_mul hH_pos.le]
              have : (1 - 1 / q) * (q / (q - 1)) = 1 := by field_simp [hq_pos.ne', (show q - 1 ≠ 0 by linarith)]
              rw [this, Real.rpow_one]
        _ ≤ (K2 / K1 + 1) ^ (q / (q - 1)) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hH_nn _) hle' (by positivity)
  have hcr : ∀ k : ℕ, K0 ≤ k → (1 / (|θ| + 2 * Real.pi)) * (1 / ((k : ℝ) + 1)) ≤ (rk k)⁻¹ := by
    intro k hk
    have hrk_pos : 0 < rk k := by linarith [(le_max_left _ _).trans (hrk_ge k hk)]
    have hrk_hi : rk k ≤ (|θ| + 2 * Real.pi) * ((k : ℝ) + 1) := by
      dsimp [rk]
      have h1 : θ ≤ |θ| := le_abs_self θ
      nlinarith [abs_nonneg θ, Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
    rw [one_div, one_div, ← mul_inv]
    exact inv_anti₀ hrk_pos hrk_hi
  have htend := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at htend
  let Bnd : ℝ := (K2 / K1 + 1) ^ (q / (q - 1))
  let Target : ℝ := (|θ| + 2 * Real.pi) * Bnd + (∑ k ∈ Finset.range K0, (1 : ℝ) / ((k : ℝ) + 1)) + 1
  obtain ⟨N, hN⟩ := htend Target
  let M := max N K0
  have hM : Target ≤ ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) := hN M (le_max_left _ _)
  have hsplit : ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) =
      ∑ k ∈ Finset.range K0, (1 : ℝ) / ((k : ℝ) + 1) + ∑ k ∈ Finset.Ico K0 M, (1 : ℝ) / ((k : ℝ) + 1) :=
    (Finset.sum_range_add_sum_Ico _ (le_max_right _ _)).symm
  have htail : ∑ k ∈ Finset.Ico K0 M, (1 : ℝ) / ((k : ℝ) + 1) ≤ (|θ| + 2 * Real.pi) * Bnd := by
    have hposC : 0 < |θ| + 2 * Real.pi := by positivity
    calc
      ∑ k ∈ Finset.Ico K0 M, (1 : ℝ) / ((k : ℝ) + 1)
          = (|θ| + 2 * Real.pi) * ∑ k ∈ Finset.Ico K0 M, (1 / (|θ| + 2 * Real.pi)) * (1 / ((k : ℝ) + 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by field_simp
      _ ≤ (|θ| + 2 * Real.pi) * ∑ k ∈ Finset.Ico K0 M, (rk k)⁻¹ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => hcr k (Finset.mem_Ico.mp hk).1) hposC.le
      _ ≤ (|θ| + 2 * Real.pi) * ∑ k ∈ Finset.Icc K0 M, (rk k)⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ hposC.le
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (fun k hk _ => by
              have : 2 ≤ rk k := (le_max_left _ _).trans (hrk_ge k (Finset.mem_Icc.mp hk).1)
              exact inv_nonneg.mpr (by linarith))
      _ ≤ (|θ| + 2 * Real.pi) * Bnd :=
            mul_le_mul_of_nonneg_left (hbound_H M (le_max_right _ _)) hposC.le
  linarith


end OAI.BRBridge

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n hn p δ hp hδ
  constructor
  · exact OAI.BRBridge.necessity_main hn hp hδ
  · intro hidx
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
    have hOAI : ∃ C : ℝ, 0 < C ∧
        ∀ f : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ,
          eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume := by
      by_cases hn1 : n = 1
      · subst hn1
        have hδ' : (((1 : ℕ) : ℝ) - 1) / 2 < δ := by norm_num; exact hδ
        obtain ⟨C, hC, h⟩ := OAI.Analysis.Fourier.Radial.bochnerRiesz_high_order_all_exponents (le_refl 1) hδ'
        exact ⟨C, hC, fun f => (h (ENNReal.ofReal p) hp1 1 one_pos f).2⟩
      · have hn2 : 2 ≤ n := by omega
        have hidx' : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) < δ := by
          unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex
          have hinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
            rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith : 0 ≤ p), one_div]
          rw [hinv]; exact hidx
        obtain ⟨C, hC, h⟩ := OAI.Analysis.Fourier.Radial.localSmoothing_bochnerRieszConjecture
          OAI.Analysis.Fourier.LocalSmoothing.euclidean_local_smoothing n hn2 (ENNReal.ofReal p) hp1 δ hidx'
        exact ⟨C, hC, fun f => (h 1 one_pos f).2⟩
    obtain ⟨C, hC, h⟩ := hOAI
    refine ⟨C.toNNReal, fun f => ?_⟩
    let c : ℝ := 2 * Real.pi
    have hc : 0 < c := by positivity
    have hcpow : 0 < c ^ n := pow_pos hc n
    let f_s : SchwartzMap (OMA.S_wp_bochner_riesz_conjecture.Euclidean n) ℂ :=
      ((c ^ n)⁻¹ : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (OAI.BRBridge.scaleCLE c⁻¹ (inv_ne_zero hc.ne')) f
    have heq : OMA.S_wp_bochner_riesz_conjecture.bochnerRiesz δ f =
        fun x => ((c ^ n : ℝ) : ℂ) * OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f_s (c • x) :=
      funext (OAI.BRBridge.sBochnerRiesz_eq_oBochnerRiesz δ f)
    have hfs_norm : eLpNorm (f_s : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume =
        ENNReal.ofReal ((c ^ n)⁻¹) *
          (ENNReal.ofReal (c⁻¹ ^ (-(n : ℝ) / p)) * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume) := by
      calc
        eLpNorm (f_s : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume
            = eLpNorm (((c ^ n)⁻¹ : ℂ) • fun y => f (c⁻¹ • y)) (ENNReal.ofReal p) volume := by
              congr 1
        _ = ‖((c ^ n)⁻¹ : ℂ)‖ₑ * eLpNorm (fun y => f (c⁻¹ • y)) (ENNReal.ofReal p) volume :=
              eLpNorm_const_smul ((c ^ n)⁻¹ : ℂ) (fun y => f (c⁻¹ • y)) (ENNReal.ofReal p) volume
        _ = ENNReal.ofReal ((c ^ n)⁻¹) *
              (ENNReal.ofReal (c⁻¹ ^ (-(n : ℝ) / p)) * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume) := by
              rw [OAI.BRBridge.eLpNorm_comp_smul_eq (inv_pos.mpr hc) (by linarith : 0 < p) f]
              congr 1
              rw [← ofReal_norm, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    have hcancel_c : ENNReal.ofReal (c ^ n) * ENNReal.ofReal (c ^ (-(n : ℝ) / p)) *
        (ENNReal.ofReal ((c ^ n)⁻¹) * ENNReal.ofReal (c⁻¹ ^ (-(n : ℝ) / p))) = 1 := by
      rw [← ENNReal.ofReal_mul hcpow.le,
          ← ENNReal.ofReal_mul (inv_pos.mpr hcpow).le,
          ← ENNReal.ofReal_mul (mul_nonneg hcpow.le (Real.rpow_nonneg hc.le _))]
      rw [show (c ^ n * c ^ (-(n : ℝ) / p)) * ((c ^ n)⁻¹ * c⁻¹ ^ (-(n : ℝ) / p)) =
            (c ^ n * (c ^ n)⁻¹) * (c ^ (-(n : ℝ) / p) * c⁻¹ ^ (-(n : ℝ) / p)) by ring,
          mul_inv_cancel₀ hcpow.ne', one_mul,
          ← Real.mul_rpow hc.le (inv_pos.mpr hc).le, mul_inv_cancel₀ hc.ne', Real.one_rpow, ENNReal.ofReal_one]
    calc
      eLpNorm (OMA.S_wp_bochner_riesz_conjecture.bochnerRiesz δ f) (ENNReal.ofReal p) volume
          = eLpNorm (((c ^ n : ℝ) : ℂ) • fun x => OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f_s (c • x))
              (ENNReal.ofReal p) volume := by
              rw [heq]; congr 1
      _ = ‖((c ^ n : ℝ) : ℂ)‖ₑ *
            eLpNorm (fun x => OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f_s (c • x))
              (ENNReal.ofReal p) volume :=
              eLpNorm_const_smul ((c ^ n : ℝ) : ℂ) (fun x => OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f_s (c • x)) (ENNReal.ofReal p) volume
      _ = ENNReal.ofReal (c ^ n) * ENNReal.ofReal (c ^ (-(n : ℝ) / p)) *
            eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f_s) (ENNReal.ofReal p) volume := by
            rw [OAI.BRBridge.eLpNorm_comp_smul_eq hc (by linarith : 0 < p), ← mul_assoc]
            congr 2
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpow]
      _ ≤ ENNReal.ofReal (c ^ n) * ENNReal.ofReal (c ^ (-(n : ℝ) / p)) *
            (ENNReal.ofReal C * eLpNorm (f_s : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume) :=
            mul_le_mul' le_rfl (h f_s)
      _ = (ENNReal.ofReal (c ^ n) * ENNReal.ofReal (c ^ (-(n : ℝ) / p)) *
            (ENNReal.ofReal ((c ^ n)⁻¹) * ENNReal.ofReal (c⁻¹ ^ (-(n : ℝ) / p)))) *
            (ENNReal.ofReal C * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume) := by
            rw [hfs_norm]; ring
      _ = (C.toNNReal : ENNReal) * eLpNorm (f : OMA.S_wp_bochner_riesz_conjecture.Euclidean n → ℂ) (ENNReal.ofReal p) volume := by
            rw [hcancel_c, one_mul, ENNReal.ofReal_eq_coe_nnreal hC.le]; congr 2; exact Subtype.ext (by simp [Real.coe_toNNReal C hC.le])
