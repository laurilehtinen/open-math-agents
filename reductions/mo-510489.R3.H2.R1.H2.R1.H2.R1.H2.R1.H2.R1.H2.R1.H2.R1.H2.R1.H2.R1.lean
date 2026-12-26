import OMAReductions.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from yizhizhangxiu/mo-510489 (d463e05d) & alonamaloh/schoenflies-lean (05a43d29); see mo-510489.R3. -/
-- === MOD: Mo510489.BishopBentCrosscuts ===
section
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate InnerProductSpace NNReal
open OMA.S_mo_510489
noncomputable section
private def arcMidpoint (a b : ℝ) : ℝ := (a + b) / 2
public def arcRadius (a b α : ℝ) : ℝ := (b - a) / (2 * Real.sin α)
public def halfPlaneArcCenter (a b α : ℝ) : ℂ :=
  ⟨arcMidpoint a b, -(arcRadius a b α * Real.cos α)⟩
public def halfPlaneBentArc (a b α t : ℝ) : ℂ :=
  let u := α * (2 * t - 1)
  ⟨arcMidpoint a b + arcRadius a b α * Real.sin u,
    arcRadius a b α * (Real.cos u - Real.cos α)⟩
theorem halfPlaneBentArc_eq_exp (a b α t : ℝ) :
    halfPlaneBentArc a b α t = halfPlaneArcCenter a b α +
      (arcRadius a b α : ℂ) * Complex.I * Complex.exp (((-(α * (2 * t - 1)) : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp only [halfPlaneBentArc, halfPlaneArcCenter, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg] <;> ring
theorem arcRadius_pos {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    0 < arcRadius a b α := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  exact div_pos (sub_pos.mpr hab) (by positivity)
theorem halfPlaneBentArc_continuous (a b α : ℝ) : Continuous (halfPlaneBentArc a b α) := by
  change Continuous (fun t => halfPlaneBentArc a b α t)
  simp only [halfPlaneBentArc_eq_exp]
  fun_prop
theorem halfPlaneBentArc_start_end {a b α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    halfPlaneBentArc a b α 0 = a ∧ halfPlaneBentArc a b α 1 = b := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])).ne'
  constructor <;> apply Complex.ext <;>
    norm_num [halfPlaneBentArc, arcMidpoint, arcRadius, Real.cos_neg, Real.sin_neg] <;>
    field_simp [hs] <;> ring
theorem halfPlaneBentArc_mem_sphere (a b α t : ℝ) (hr : 0 ≤ arcRadius a b α) :
    halfPlaneBentArc a b α t ∈ sphere (halfPlaneArcCenter a b α) (arcRadius a b α) := by
  rw [mem_sphere, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [halfPlaneBentArc, halfPlaneArcCenter, Complex.sub_re, Complex.sub_im]
  have he := Real.sin_sq_add_cos_sq (α * (2 * t - 1))
  nlinarith only [congrArg (fun s : ℝ => arcRadius a b α ^ 2 * s) he]
theorem halfPlaneBentArc_im_pos {a b α t : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < (halfPlaneBentArc a b α t).im := by
  have hu : |α * (2 * t - 1)| < α := abs_lt.mpr
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hu' := Real.strictAntiOn_cos ⟨abs_nonneg _, hu.le.trans (by linarith [Real.pi_pos])⟩
    ⟨hα.le, by linarith [Real.pi_pos]⟩ hu
  rw [Real.cos_abs] at hu'
  exact mul_pos (arcRadius_pos hab hα hαπ) (sub_pos.mpr hu')
theorem halfPlaneBentArc_injOn {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    InjOn (halfPlaneBentArc a b α) interval := by
  have hmem (t : ℝ) (ht : t ∈ interval) : α * (2 * t - 1) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hR := arcRadius_pos hab hα hαπ
  intro s hs t ht he
  have hre := congrArg Complex.re he
  change arcMidpoint a b + arcRadius a b α * Real.sin (α * (2 * s - 1)) =
    arcMidpoint a b + arcRadius a b α * Real.sin (α * (2 * t - 1)) at hre
  have h := Real.strictMonoOn_sin.injOn (hmem s hs) (hmem t ht)
    (mul_left_cancel₀ hR.ne' (add_left_cancel hre))
  have heq := mul_left_cancel₀ hα.ne' h
  linarith
theorem halfPlaneBentArc_im_nonneg {a b α t : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) (ht : t ∈ interval) : 0 ≤ (halfPlaneBentArc a b α t).im := by
  obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  rcases eq_or_lt_of_le ht.1 with he | he
  · rw [← he, h₀, Complex.ofReal_im]
  rcases lt_or_eq_of_le ht.2 with he' | he'
  · exact (halfPlaneBentArc_im_pos hab hα hαπ ⟨he, he'⟩).le
  · rw [he', h₁, Complex.ofReal_im]
private theorem ne_neg_I_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z ≠ -Complex.I := by
  rintro rfl
  norm_num at hz
public def planeBentCrosscut (x q : ℂ) (a b α : ℝ) : Curve :=
  fun t => Complex.orthonormalBasisOneI.repr (bishopMobiusInverse x q (halfPlaneBentArc a b α t))
theorem inverse_halfPlaneBentArc_regular {x q : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    ContinuousOn (fun t => bishopMobiusInverse x q (halfPlaneBentArc a b α t)) interval ∧
      InjOn (fun t => bishopMobiusInverse x q (halfPlaneBentArc a b α t)) interval := by
  let f := halfPlaneBentArc a b α
  have hn (t : ℝ) (ht : t ∈ interval) : f t ≠ -Complex.I :=
    ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ ht)
  constructor
  · unfold bishopMobiusInverse
    apply continuousOn_const.sub (continuousOn_const.div ?_ ?_)
    · exact ((halfPlaneBentArc_continuous a b α).add continuous_const).continuousOn
    · exact fun t ht h => hn t ht (eq_neg_of_add_eq_zero_left h)
  · intro s hs t ht he
    have hd := congrArg (bishopMobius x q) he
    rw [bishopMobius_bishopMobiusInverse hq (hn s hs), bishopMobius_bishopMobiusInverse hq (hn t ht)] at hd
    exact halfPlaneBentArc_injOn hab hα hαπ hs ht hd
theorem isCrosscut_planeBentCrosscut {P : Set Plane} {x q z w : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (ha : bishopMobius x q z = a) (hb : bishopMobius x q w = b)
    (hzF : Complex.orthonormalBasisOneI.repr z ∈ frontier P)
    (hwF : Complex.orthonormalBasisOneI.repr w ∈ frontier P)
    (hD : ball (Complex.orthonormalBasisOneI.repr x) ‖q - x‖ ⊆ P) :
    IsCrosscut P (planeBentCrosscut x q a b α) ∧
      MapsTo (planeBentCrosscut x q a b α) (Ioo 0 1) (ball (Complex.orthonormalBasisOneI.repr x) ‖q - x‖) ∧
      planeBentCrosscut x q a b α 0 = Complex.orthonormalBasisOneI.repr z ∧
      planeBentCrosscut x q a b α 1 = Complex.orthonormalBasisOneI.repr w := by
  let f := halfPlaneBentArc a b α
  let e := Complex.orthonormalBasisOneI.repr
  have hn (t : ℝ) (ht : t ∈ interval) : f t ≠ -Complex.I :=
    ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ ht)
  obtain ⟨hcont, hinj⟩ := inverse_halfPlaneBentArc_regular hq hab hα hαπ
  have hi : InjOn (planeBentCrosscut x q a b α) interval := by
    intro s hs t ht he
    exact hinj hs ht (e.injective he)
  obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  have hf₀ : planeBentCrosscut x q a b α 0 = e z := by
    unfold planeBentCrosscut
    rw [h₀, ← ha, bishopMobiusInverse_bishopMobius hq hz]
  have hf₁ : planeBentCrosscut x q a b α 1 = e w := by
    unfold planeBentCrosscut
    rw [h₁, ← hb, bishopMobiusInverse_bishopMobius hq hw]
  have hin : MapsTo (planeBentCrosscut x q a b α) (Ioo 0 1) (ball (e x) ‖q - x‖) := by
    intro t ht
    let y := bishopMobiusInverse x q (f t)
    change e y ∈ ball (e x) ‖q - x‖
    rw [mem_ball, e.isometry.dist_eq, dist_eq_norm, ← bishopMobius_im_pos_iff
      (bishopMobiusInverse_ne_pole hq (hn t (mem_Icc_of_Ioo ht))),
      bishopMobius_bishopMobiusInverse hq (hn t (mem_Icc_of_Ioo ht))]
    exact halfPlaneBentArc_im_pos hab hα hαπ ht
  exact ⟨⟨e.continuous.comp_continuousOn hcont, hi, hf₀.symm ▸ hzF, hf₁.symm ▸ hwF, hin.mono_right hD⟩,
    hin, hf₀, hf₁⟩
theorem norm_inv_sub_circleCenter {A u : ℂ} {R : ℝ} (hR : 0 ≤ R) (hu : u ≠ 0)
    (h : ‖u - A‖ = R) (hΔ : ‖A‖ ^ 2 - R ^ 2 ≠ 0) :
    ‖u⁻¹ - conj A / ((‖A‖ ^ 2 - R ^ 2 : ℝ) : ℂ)‖ = R / |‖A‖ ^ 2 - R ^ 2| := by
  let Δ : ℝ := ‖A‖ ^ 2 - R ^ 2
  have hDc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
  have hid : ‖((Δ : ℂ) - u * conj A)‖ ^ 2 - R ^ 2 * ‖u‖ ^ 2 =
      Δ * (‖u - A‖ ^ 2 - R ^ 2) := by
    dsimp [Δ]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hnorm : ‖((Δ : ℂ) - u * conj A)‖ = R * ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
    rw [h, sub_self, mul_zero] at hid
    nlinarith only [hid]
  have he : u⁻¹ - conj A / (Δ : ℂ) = ((Δ : ℂ) - u * conj A) / ((Δ : ℂ) * u) := by
    field_simp [hDc, hu]
  change ‖u⁻¹ - conj A / (Δ : ℂ)‖ = R / |Δ|
  rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm]
  exact mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hu)
theorem planeBentCrosscut_mapsTo_sphere {x q : ℂ} {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 ≠ arcRadius a b α ^ 2) :
    ∃ c : Plane, ∃ R : ℝ, MapsTo (planeBentCrosscut x q a b α) interval (sphere c R) := by
  let e := Complex.orthonormalBasisOneI.repr
  let A := halfPlaneArcCenter a b α + Complex.I
  let r := arcRadius a b α
  let Δ : ℝ := ‖A‖ ^ 2 - r ^ 2
  let C : ℂ := 2 * Complex.I * (q - x)
  let c : ℂ := q - C * (conj A / (Δ : ℂ))
  refine ⟨e c, ‖C‖ * (r / |Δ|), ?_⟩
  intro t ht
  let w := halfPlaneBentArc a b α t
  let u := w + Complex.I
  have hu : u ≠ 0 := fun he => ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ ht)
    (eq_neg_of_add_eq_zero_left he)
  have h : ‖u - A‖ = r := by
    have he : u - A = w - halfPlaneArcCenter a b α := by dsimp [u, A]; abel
    rw [he, ← dist_eq_norm]
    exact mem_sphere.mp (halfPlaneBentArc_mem_sphere a b α t (arcRadius_pos hab hα hαπ).le)
  have hn := norm_inv_sub_circleCenter (arcRadius_pos hab hα hαπ).le hu h (sub_ne_zero.mpr hΔ)
  change e (bishopMobiusInverse x q w) ∈ sphere (e c) (‖C‖ * (r / |Δ|))
  rw [mem_sphere, e.isometry.dist_eq, dist_eq_norm]
  have heq : bishopMobiusInverse x q w - c = -C * (u⁻¹ - conj A / (Δ : ℂ)) := by
    simp only [bishopMobiusInverse, c, C, u, div_eq_mul_inv]
    ring
  rw [heq, norm_mul, norm_neg, hn]
theorem re_div_eq_half_of_circle_through_zero {A u : ℂ} (hu : u ≠ 0)
    (h : ‖u - A‖ ^ 2 = ‖A‖ ^ 2) : (A / u).re = 1 / 2 := by
  have hN : normSq u ≠ 0 := by rw [← Complex.sq_norm]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  rw [Complex.div_re]
  field_simp [hN]
  rw [Complex.sq_norm, Complex.sq_norm] at h
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h ⊢
  nlinarith only [h]
theorem mapsTo_segment_of_constant_re {f : ℝ → ℂ} {k : ℂ} {c : ℝ}
    (hk : k ≠ 0) (hc : ContinuousOn f interval) (hi : InjOn f interval)
    (hline : ∀ t ∈ interval, (k * f t).re = c) : MapsTo f interval (segment ℝ (f 0) (f 1)) := by
  let g (t : ℝ) := (k * f t).im
  have hgc : ContinuousOn g interval := Complex.continuous_im.comp_continuousOn (continuousOn_const.mul hc)
  have hgi : InjOn g interval := by
    intro s hs t ht he
    apply hi hs ht (mul_left_cancel₀ hk ?_)
    exact Complex.ext ((hline s hs).trans (hline t ht).symm) he
  have h₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  intro t ht
  have hm : g t ∈ uIcc (g 0) (g 1) := by
    rcases hgc.strictMonoOn_of_injOn_Icc' zero_le_one hgi with h | h
    · rw [uIcc_of_le (h.monotoneOn h₀ h₁ zero_le_one)]
      exact ⟨h.monotoneOn h₀ ht ht.1, h.monotoneOn ht h₁ ht.2⟩
    · rw [uIcc_of_ge (h.antitoneOn h₀ h₁ zero_le_one)]
      exact ⟨h.antitoneOn ht h₁ ht.2, h.antitoneOn h₀ ht ht.1⟩
  rw [← segment_eq_uIcc, segment_eq_image_lineMap] at hm
  obtain ⟨s, hs, he⟩ := hm
  rw [segment_eq_image_lineMap]
  refine ⟨s, hs, mul_left_cancel₀ hk ?_⟩
  have he' : k * AffineMap.lineMap (f 0) (f 1) s = AffineMap.lineMap (k * f 0) (k * f 1) s := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', Complex.real_smul, Complex.real_smul]
    ring
  rw [he', AffineMap.lineMap_apply_module', Complex.real_smul]
  apply Complex.ext
  · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      hline 0 h₀, hline 1 h₁, hline t ht]
    ring
  · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
    rw [AffineMap.lineMap_apply_module'] at he
    change s * (g 1 - g 0) + g 0 = g t at he
    change s * (g 1 - g 0) + 0 * (k * f 1 - k * f 0).re + g 0 = g t
    simpa using he
theorem planeBentCrosscut_mapsTo_segment_of_pole_mem {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 = arcRadius a b α ^ 2) :
    MapsTo (planeBentCrosscut x q a b α) interval
      (segment ℝ (planeBentCrosscut x q a b α 0) (planeBentCrosscut x q a b α 1)) := by
  let A := halfPlaneArcCenter a b α + Complex.I
  let r := arcRadius a b α
  change ‖A‖ ^ 2 = r ^ 2 at hΔ
  let C : ℂ := 2 * Complex.I * (q - x)
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  have hA : A ≠ 0 := by
    intro he
    rw [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hΔ
    exact (sq_pos_of_pos (arcRadius_pos hab hα hαπ)).ne' hΔ.symm
  let k := A / C
  let f (t : ℝ) := bishopMobiusInverse x q (halfPlaneBentArc a b α t)
  obtain ⟨hc, hi⟩ := inverse_halfPlaneBentArc_regular hq hab hα hαπ
  have hline (t : ℝ) (ht : t ∈ interval) : (k * f t).re = (k * q).re - 1 / 2 := by
    let u := halfPlaneBentArc a b α t + Complex.I
    have hu : u ≠ 0 := fun he => ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ ht)
      (eq_neg_of_add_eq_zero_left he)
    have hnorm : ‖u - A‖ = r := by
      have he : u - A = halfPlaneBentArc a b α t - halfPlaneArcCenter a b α := by dsimp [u, A]; abel
      rw [he, ← dist_eq_norm]
      exact mem_sphere.mp (halfPlaneBentArc_mem_sphere _ _ _ _ (arcRadius_pos hab hα hαπ).le)
    have hre := re_div_eq_half_of_circle_through_zero hu (by rw [hnorm, hΔ])
    have hf : k * f t = k * q - A / u := by
      change A / C * (q - C / u) = A / C * q - A / u
      field_simp [hC, hu]
    rw [hf, Complex.sub_re, hre]
  let e := Complex.orthonormalBasisOneI.repr
  have hseg := mapsTo_segment_of_constant_re (div_ne_zero hA hC) hc hi hline
  intro t ht
  change e (f t) ∈ segment ℝ (e (f 0)) (e (f 1))
  exact (image_segment ℝ e.toLinearEquiv.toLinearMap.toAffineMap (f 0) (f 1)) ▸
    mem_image_of_mem e (hseg ht)
theorem planeBentCrosscut_mapsTo_sphere_or_segment {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    (∃ c : Plane, ∃ R : ℝ, MapsTo (planeBentCrosscut x q a b α) interval (sphere c R)) ∨
      MapsTo (planeBentCrosscut x q a b α) interval
        (segment ℝ (planeBentCrosscut x q a b α 0) (planeBentCrosscut x q a b α 1)) := by
  by_cases hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 = arcRadius a b α ^ 2
  · exact Or.inr (planeBentCrosscut_mapsTo_segment_of_pole_mem hq hab hα hαπ hΔ)
  · exact Or.inl (planeBentCrosscut_mapsTo_sphere hab hα hαπ hΔ)
private def halfPlaneBentVelocity (a b α t : ℝ) : ℂ :=
  let d := 2 * α * arcRadius a b α
  let u := α * (2 * t - 1)
  ((d * Real.cos u : ℝ) : ℂ) + ((-(d * Real.sin u) : ℝ) : ℂ) * Complex.I
theorem hasDerivAt_halfPlaneBentArc (a b α t : ℝ) :
    HasDerivAt (halfPlaneBentArc a b α) (halfPlaneBentVelocity a b α t) t := by
  let r := arcRadius a b α
  let u (s : ℝ) := α * (2 * s - 1)
  have hu : HasDerivAt u (α * 2) t := by
    convert! (((hasDerivAt_id t).const_mul 2).sub_const 1 |>.const_mul α) using 1
    rw [mul_one]
  have hcos := (Real.hasDerivAt_cos (u t)).comp t hu
  have hsin := (Real.hasDerivAt_sin (u t)).comp t hu
  have hre := (hsin.const_mul r).const_add (arcMidpoint a b)
  have him := (hcos.sub_const (Real.cos α)).const_mul r
  let L := ContinuousLinearMap.toSpanSingleton ℝ Complex.I
  have he := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre).add (L.hasFDerivAt.comp_hasDerivAt t him)
  convert! he using 1
  · funext s
    apply Complex.ext <;>
      simp only [halfPlaneBentArc, L, u, r, Pi.add_apply, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  · apply Complex.ext <;>
      simp only [halfPlaneBentVelocity, L, u, r, ContinuousLinearMap.toSpanSingleton_apply,
        Complex.ofRealCLM_apply, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
private theorem norm_halfPlaneBentVelocity (a b α t : ℝ) (hd : 0 ≤ 2 * α * arcRadius a b α) :
    ‖halfPlaneBentVelocity a b α t‖ = 2 * α * arcRadius a b α := by
  apply (sq_eq_sq₀ (norm_nonneg _) hd).mp
  simp only [halfPlaneBentVelocity, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h := congrArg (fun s : ℝ => (2 * α * arcRadius a b α) ^ 2 * s)
    (Real.sin_sq_add_cos_sq (α * (2 * t - 1)))
  nlinarith only [h]
theorem halfPlaneBentArc_endpoint_angle {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (halfPlaneBentArc a b α) v t ∧ |v.im| / ‖v‖ = Real.sin α := by
  let d := 2 * α * arcRadius a b α
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hα) (arcRadius_pos hab hα hαπ)
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  let v := halfPlaneBentVelocity a b α t
  have hnorm : ‖v‖ = d := norm_halfPlaneBentVelocity a b α t hd.le
  have hv_im : v.im = -(d * Real.sin (α * (2 * t - 1))) := by
    simp only [v, halfPlaneBentVelocity, d, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : |v.im| = d * Real.sin α := by
    rw [hv_im, abs_neg, abs_mul, abs_of_pos hd]
    rcases ht with rfl | rfl <;> norm_num [Real.sin_neg, abs_of_pos hs]
  exact ⟨v, norm_ne_zero_iff.mp (hnorm ▸ hd.ne'), hasDerivAt_halfPlaneBentArc a b α t,
    (by rw [hnorm, him]; exact mul_div_cancel_left₀ _ hd.ne')⟩
theorem planeBentCrosscut_endpoint_angle {x q : ℂ} {a b α t : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) (ht : t = 0 ∨ t = 1) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivWithinAt (fun s => bishopMobius x q
      (Complex.orthonormalBasisOneI.repr.symm (planeBentCrosscut x q a b α s))) v interval t ∧
      |v.im| / ‖v‖ = Real.sin α := by
  have he : EqOn (fun s => bishopMobius x q
      (Complex.orthonormalBasisOneI.repr.symm (planeBentCrosscut x q a b α s)))
      (halfPlaneBentArc a b α) interval := by
    intro s hs
    simp only [planeBentCrosscut, LinearIsometryEquiv.symm_apply_apply]
    exact bishopMobius_bishopMobiusInverse hq
      (ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ hs))
  have hIt : t ∈ interval := ht.elim (fun h => h.symm ▸ (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩))
    (fun h => h.symm ▸ (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩))
  obtain ⟨v, hv, hd, ha⟩ := halfPlaneBentArc_endpoint_angle hab hα hαπ ht
  exact ⟨v, hv, hd.hasDerivWithinAt.congr_of_mem he hIt, ha⟩
theorem planeBentCrosscut_radial_angle {x q : ℂ} {a b α t : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) (ht : t = 0 ∨ t = 1) :
    ∃ v : Plane, v ≠ 0 ∧ HasDerivAt (planeBentCrosscut x q a b α) v t ∧
      |⟪v, planeBentCrosscut x q a b α t - Complex.orthonormalBasisOneI.repr x⟫_ℝ| =
        Real.sin α * ‖v‖ * ‖q - x‖ := by
  let f := halfPlaneBentArc a b α
  let g := fun s => bishopMobiusInverse x q (f s)
  let e := Complex.orthonormalBasisOneI.repr
  have hIt : t ∈ interval := ht.elim (fun h => h.symm ▸ (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩))
    (fun h => h.symm ▸ (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩))
  have hne (s : ℝ) (hs : s ∈ interval) : f s ≠ -Complex.I :=
    ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ hs)
  have he : EqOn (fun s => bishopMobius x q (g s)) f interval :=
    fun s hs => bishopMobius_bishopMobiusInverse hq (hne s hs)
  have hzero : (f t).im = 0 := by
    obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
    rcases ht with rfl | rfl
    · exact congrArg Complex.im h₀
    · exact congrArg Complex.im h₁
  have hp : g t ≠ q := bishopMobiusInverse_ne_pole hq (hne t hIt)
  have hr : ‖g t - x‖ = ‖q - x‖ := (bishopMobius_im_eq_zero_iff hp).mp
    ((congrArg Complex.im (he hIt)).trans hzero)
  obtain ⟨v, hv, hd, ha⟩ := halfPlaneBentArc_endpoint_angle hab hα hαπ ht
  let v' := (((2 * Complex.I * (q - x)) / (f t + Complex.I) ^ 2) * v)
  have hgd : HasDerivAt g v' t := hasDerivAt_bishopMobiusInverse_curve hd (hne t hIt)
  have hnorm := hasDerivAt_bishopMobius_curve (x := x) hgd hp
  have hdiff : UniqueDiffWithinAt ℝ interval t := uniqueDiffOn_Icc_zero_one t hIt
  have hVel : bishopMobiusDeriv x q (g t) * v' = v := by
    have hnd := hnorm.hasDerivWithinAt.congr_of_mem he.symm hIt
    exact (hnd.derivWithin hdiff).symm.trans (hd.hasDerivWithinAt.derivWithin hdiff)
  have hv' : v' ≠ 0 := fun he' => hv (by simpa [he'] using hVel.symm)
  have hangle := bishopTangentSine_eq_radialProjection (v := v') hq hp hr
  rw [bishopTangentSine, hVel, ha, hr] at hangle
  have hangle' := (div_eq_iff (mul_ne_zero (norm_ne_zero_iff.mpr hv')
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq)))).mp hangle.symm
  refine ⟨e v', fun he' => hv' (e.injective (he'.trans e.map_zero.symm)), ?_, ?_⟩
  · exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hgd
  · change |⟪e v', e (g t) - e x⟫_ℝ| = _
    rw [real_inner_comm, ← e.map_sub, e.inner_map_map, Complex.inner, e.norm_map]
    simpa only [mul_assoc] using hangle'
theorem lengthLE_planeBentCrosscut {x q : ℂ} {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    LengthLE (planeBentCrosscut x q a b α) (2 * ‖q - x‖ * (2 * α * arcRadius a b α)) := by
  let d := 2 * α * arcRadius a b α
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hα) (arcRadius_pos hab hα hαπ)
  let K : ℝ≥0 := ⟨2 * ‖q - x‖ * d, by positivity⟩
  apply length_le_of_lipschitz (K := K)
  let e := Complex.orthonormalBasisOneI.repr
  let f := halfPlaneBentArc a b α
  let v (t : ℝ) : ℂ := (2 * Complex.I * (q - x)) / (f t + Complex.I) ^ 2 * halfPlaneBentVelocity a b α t
  have him (t : ℝ) (ht : t ∈ interval) : 0 ≤ (f t).im := halfPlaneBentArc_im_nonneg hab hα hαπ ht
  have hD (t : ℝ) (ht : t ∈ interval) : HasDerivAt (planeBentCrosscut x q a b α) (e (v t)) t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_bishopMobiusInverse_curve (hasDerivAt_halfPlaneBentArc a b α t) (ne_neg_I_of_im_nonneg (him t ht)))
  apply (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (hD t ht).hasDerivWithinAt)
  intro t ht
  have hnorm : 1 ≤ ‖f t + Complex.I‖ := by
    have he : 1 ≤ (f t + Complex.I).im := by rw [Complex.add_im, Complex.I_im]; linarith [him t ht]
    exact he.trans (Complex.im_le_norm _)
  have hv : ‖e (v t)‖ ≤ (K : ℝ) := by
    rw [e.norm_map]
    change ‖(2 * Complex.I * (q - x)) / (f t + Complex.I) ^ 2 * halfPlaneBentVelocity a b α t‖ ≤ _
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, norm_pow,
      norm_halfPlaneBentVelocity a b α t hd.le]
    have hsq : 1 ≤ ‖f t + Complex.I‖ ^ 2 := by nlinarith [norm_nonneg (f t + Complex.I)]
    exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hsq) hd.le
  exact_mod_cast hv
theorem exists_bishopSupportedCut_planeBentCrosscut {P : Set Plane} {x q z w : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (ha : bishopMobius x q z = a) (hb : bishopMobius x q w = b)
    (hzF : Complex.orthonormalBasisOneI.repr z ∈ frontier P)
    (hwF : Complex.orthonormalBasisOneI.repr w ∈ frontier P)
    (hD : ball (Complex.orthonormalBasisOneI.repr x) ‖q - x‖ ⊆ P) :
    IsCrosscut P (planeBentCrosscut x q a b α) ∧
      ∃ M > 0, BishopSupportedCut P (planeBentCrosscut x q a b α) M (Real.sin α) := by
  let e := Complex.orthonormalBasisOneI.repr
  let γ := planeBentCrosscut x q a b α
  obtain ⟨hγ, hgeom, h₀, h₁⟩ := isCrosscut_planeBentCrosscut hq hz hw hab hα hαπ ha hb hzF hwF hD
  have hchord : 0 < dist (γ 0) (γ 1) := dist_pos.mpr (fun he => zero_ne_one
    (hγ.2.1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he))
  let L := 2 * ‖q - x‖ * (2 * α * arcRadius a b α)
  have hL : 0 < L := by
    have hrad := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
    have hR := arcRadius_pos hab hα hαπ
    dsimp [L]
    positivity
  let M := L / dist (γ 0) (γ 1)
  have hM : M * dist (γ 0) (γ 1) = L := div_mul_cancel₀ _ hchord.ne'
  have hnorm {p : ℂ} {c : ℝ} (hp : p ≠ q) (he : bishopMobius x q p = c) : ‖p - x‖ = ‖q - x‖ :=
    (bishopMobius_im_eq_zero_iff hp).mp (he ▸ Complex.ofReal_im c)
  obtain ⟨v, hv, hd, hangle⟩ := planeBentCrosscut_radial_angle hq hab hα hαπ (t := 0) (Or.inl rfl)
  refine ⟨hγ, M, div_pos hL hchord, ⟨e x, ‖q - x‖⟩, hD, ?_, ?_, hgeom, ?_, ?_,
    v, hv, hd.hasDerivWithinAt, hangle.ge⟩
  · rw [h₀, EuclideanGeometry.mem_sphere, e.isometry.dist_eq, dist_eq_norm]
    exact hnorm hz ha
  · rw [h₁, EuclideanGeometry.mem_sphere, e.isometry.dist_eq, dist_eq_norm]
    exact hnorm hw hb
  · rcases planeBentCrosscut_mapsTo_sphere_or_segment hq hab hα hαπ with ⟨c, R, h⟩ | h
    · exact Or.inr ⟨⟨c, R⟩, h⟩
    · exact Or.inl h
  · rw [hM]
    exact lengthLE_planeBentCrosscut hab hα hαπ
theorem exists_bentCrosscut_of_medialContacts {P : Set Plane} {x a b q : Plane} {α : ℝ}
    (ho : IsOpen P) (hproper : P ≠ univ) (hx : x ∈ P)
    (ha : a ∈ medialContacts P x) (hb : b ∈ medialContacts P x) (hab : a ≠ b)
    (hq : q ∈ sphere x (clearance P x)) (hqa : a ≠ q) (hqb : b ≠ q)
    (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    ∃ γ : Curve, IsCrosscut P γ ∧ (γ 0 = a ∧ γ 1 = b ∨ γ 0 = b ∧ γ 1 = a) ∧
      ∃ M > 0, BishopSupportedCut P γ M (Real.sin α) := by
  let e := Complex.orthonormalBasisOneI.repr
  let x' := e.symm x
  let q' := e.symm q
  let a' := e.symm a
  let b' := e.symm b
  have hr := clearance_pos ho hproper hx
  have hnorm (z : Plane) (hz : z ∈ sphere x (clearance P x)) : ‖e.symm z - x'‖ = clearance P x := by
    rw [← dist_eq_norm, e.symm.isometry.dist_eq]
    exact mem_sphere.mp hz
  have hq' : q' ≠ x' := by
    intro he
    have hn := hnorm q hq
    rw [show e.symm q = x' from he, sub_self, norm_zero] at hn
    exact hr.ne' hn.symm
  have ha' : a' ≠ q' := fun he => hqa (e.symm.injective he)
  have hb' : b' ≠ q' := fun he => hqb (e.symm.injective he)
  let f := bishopMobius x' q'
  have hreal {z : Plane} (hz : z ∈ sphere x (clearance P x)) (hne : e.symm z ≠ q') :
      f (e.symm z) = ((f (e.symm z)).re : ℂ) := by
    have him := (bishopMobius_im_eq_zero_iff hne).mpr ((hnorm z hz).trans (hnorm q hq).symm)
    exact Complex.ext (by simp) (by simpa using him)
  have hdistinct : (f a').re ≠ (f b').re := by
    intro he
    have heq : f a' = f b' := (hreal ha.2 ha').trans ((congrArg Complex.ofReal he).trans (hreal hb.2 hb').symm)
    have hab' : a' = b' := calc
      _ = bishopMobiusInverse x' q' (f a') := (bishopMobiusInverse_bishopMobius hq' ha').symm
      _ = bishopMobiusInverse x' q' (f b') := congrArg (bishopMobiusInverse x' q') heq
      _ = _ := bishopMobiusInverse_bishopMobius hq' hb'
    exact hab (e.symm.injective hab')
  have hball : ball (e x') ‖q' - x'‖ ⊆ P := by
    rw [hnorm q hq, e.apply_symm_apply]
    exact ball_clearance_subset P x
  have hcut {s t : Plane} (hs : s ∈ medialContacts P x) (ht : t ∈ medialContacts P x)
      (hsq : e.symm s ≠ q') (htq : e.symm t ≠ q') (hst : (f (e.symm s)).re < (f (e.symm t)).re) :
      ∃ γ, IsCrosscut P γ ∧ γ 0 = s ∧ γ 1 = t ∧ ∃ M > 0, BishopSupportedCut P γ M (Real.sin α) := by
    have hsF : e (e.symm s) ∈ frontier P := by simpa using hs.1
    have htF : e (e.symm t) ∈ frontier P := by simpa using ht.1
    have haS := hreal hs.2 hsq
    have hbS := hreal ht.2 htq
    let γ := planeBentCrosscut x' q' (f (e.symm s)).re (f (e.symm t)).re α
    obtain ⟨hγ, hcert⟩ := exists_bishopSupportedCut_planeBentCrosscut hq' hsq htq hst hα hαπ
      haS hbS hsF htF hball
    obtain ⟨_, _, h₀, h₁⟩ := isCrosscut_planeBentCrosscut hq' hsq htq hst hα hαπ haS hbS hsF htF hball
    exact ⟨γ, hγ, h₀.trans (e.apply_symm_apply s), h₁.trans (e.apply_symm_apply t), hcert⟩
  rcases lt_or_gt_of_ne hdistinct with h | h
  · obtain ⟨γ, hγ, h₀, h₁, hcert⟩ := hcut ha hb ha' hb' h
    exact ⟨γ, hγ, Or.inl ⟨h₀, h₁⟩, hcert⟩
  · obtain ⟨γ, hγ, h₀, h₁, hcert⟩ := hcut hb ha hb' ha' h
    exact ⟨γ, hγ, Or.inr ⟨h₀, h₁⟩, hcert⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopBentArcLength ===
section
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate InnerProductSpace
open OMA.S_mo_510489
noncomputable section
private def bentArcPhase (a b α t : ℝ) : ℝ :=
  -(α * (2 * t - 1)) - 2 * Complex.arg (-Complex.I * (halfPlaneBentArc a b α t + Complex.I))
private theorem arg_negI_mul_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    Complex.arg (-Complex.I * u) = Real.arctan (-u.re / u.im) := by
  let v := -Complex.I * u
  have hr : v.re = u.im := by simp [v, Complex.mul_re]
  have hi : v.im = -u.re := by simp [v, Complex.mul_im]
  have hleft : -(Real.pi / 2) < Complex.arg v := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (hr ▸ hu))
  have hright : Complex.arg v < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hr ▸ hu))
  rw [← Real.arctan_tan hleft hright, Complex.tan_arg, hr, hi]
private theorem conj_div_eq_exp_phase {u : ℂ} (hu : u ≠ 0) :
    conj u / u = -Complex.exp (((-2 * Complex.arg (-Complex.I * u) : ℝ) : ℂ) * Complex.I) := by
  let v := -Complex.I * u
  let χ : ℂ := (Complex.arg v : ℂ) * Complex.I
  have hv : v ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu
  have hreal : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have hpolar : u = (‖v‖ : ℂ) * Complex.I * Complex.exp χ := by
    calc
      u = Complex.I * v := by
        rw [show v = -Complex.I * u by rfl, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      _ = _ := by rw [mul_right_comm, show (‖v‖ : ℂ) * Complex.exp χ = v from Complex.norm_mul_exp_arg_mul_I v, mul_comm]
  have hc : conj u = -(‖v‖ : ℂ) * Complex.I * Complex.exp (-χ) := by
    rw [hpolar, map_mul, map_mul, ← Complex.exp_conj]
    simp only [χ, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg]
    ring
  have harg : (((-2 * Complex.arg v : ℝ) : ℂ) * Complex.I) = -(χ + χ) := by dsimp [χ]; push_cast; ring
  change conj u / u = -Complex.exp (((-2 * Complex.arg v : ℝ) : ℂ) * Complex.I)
  rw [hc, hpolar, harg]
  simp only [Complex.exp_neg, Complex.exp_add]
  field_simp [hreal, Complex.I_ne_zero, Complex.exp_ne_zero χ]
private theorem bentArcPhase_continuousOn {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) : ContinuousOn (bentArcPhase a b α) interval := by
  let u := fun t => halfPlaneBentArc a b α t + Complex.I
  have hc : Continuous u := (halfPlaneBentArc_continuous a b α).add continuous_const
  have him (t : ℝ) (ht : t ∈ interval) : 0 < (u t).im := by
    have := halfPlaneBentArc_im_nonneg hab hα hαπ ht
    change 0 < (halfPlaneBentArc a b α t + Complex.I).im
    rw [Complex.add_im, Complex.I_im]
    linarith
  have hdiv : ContinuousOn (fun t => -(u t).re / (u t).im) interval :=
    ((Complex.continuous_re.comp hc).neg.continuousOn).div (Complex.continuous_im.comp hc).continuousOn
      (fun t ht => (him t ht).ne')
  have heq : EqOn (fun t => Complex.arg (-Complex.I * u t)) (fun t => Real.arctan (-(u t).re / (u t).im)) interval :=
    fun t ht => arg_negI_mul_of_im_pos (him t ht)
  have harg := (Real.continuous_arctan.comp_continuousOn hdiv).congr heq
  exact (show Continuous (fun t : ℝ => -(α * (2 * t - 1))) by fun_prop).continuousOn.sub
    (continuousOn_const.mul harg)
private theorem bentArcPhase_differentiableOn {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) : DifferentiableOn ℝ (bentArcPhase a b α) interval := by
  let u := fun t => halfPlaneBentArc a b α t + Complex.I
  have hu : Differentiable ℝ u := fun t =>
    (hasDerivAt_halfPlaneBentArc a b α t).differentiableAt.add_const _
  have him (t : ℝ) (ht : t ∈ interval) : 0 < (u t).im := by
    have := halfPlaneBentArc_im_nonneg hab hα hαπ ht
    change 0 < (halfPlaneBentArc a b α t + Complex.I).im
    rw [Complex.add_im, Complex.I_im]
    linarith
  have hquot : DifferentiableOn ℝ (fun t => -(u t).re / (u t).im) interval :=
    ((Complex.reCLM.differentiable.comp hu).neg.differentiableOn).div
      (Complex.imCLM.differentiable.comp hu).differentiableOn (fun t ht => (him t ht).ne')
  have heq : EqOn (fun t => Complex.arg (-Complex.I * u t))
      (fun t => Real.arctan (-(u t).re / (u t).im)) interval :=
    fun t ht => arg_negI_mul_of_im_pos (him t ht)
  have hArc : DifferentiableOn ℝ (fun t => Real.arctan (-(u t).re / (u t).im)) interval :=
    fun t ht => (Real.differentiableAt_arctan _).comp_differentiableWithinAt t (hquot t ht)
  have harg : DifferentiableOn ℝ (fun t => Complex.arg (-Complex.I * u t)) interval := hArc.congr heq
  exact (show Differentiable ℝ (fun t : ℝ => -(α * (2 * t - 1))) by fun_prop).differentiableOn.sub
    (harg.const_mul 2)
private theorem bentArcPhase_sweep {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) :
    -2 * α < bentArcPhase a b α 1 - bentArcPhase a b α 0 ∧
      bentArcPhase a b α 1 - bentArcPhase a b α 0 < 2 * Real.pi - 2 * α := by
  obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  have har (t : ℝ) : Complex.arg (-Complex.I * ((t : ℂ) + Complex.I)) = Real.arctan (-t) := by
    rw [arg_negI_mul_of_im_pos (by simp)]
    simp
  unfold bentArcPhase
  rw [h₀, h₁, har, har]
  have h := Real.arctan_strictMono (show -b < -a by linarith)
  constructor <;> linarith [Real.arctan_lt_pi_div_two (-a), Real.neg_pi_div_two_lt_arctan (-b)]
private theorem inverse_arc_phase {x q : ℂ} {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2)
    (hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 ≠ arcRadius a b α ^ 2) :
    ∃ c k : ℂ, ∀ t ∈ interval,
      bishopMobiusInverse x q (halfPlaneBentArc a b α t) =
        c + k * Complex.exp ((bentArcPhase a b α t : ℂ) * Complex.I) := by
  let A := halfPlaneArcCenter a b α + Complex.I
  let r := arcRadius a b α
  let Δ : ℝ := ‖A‖ ^ 2 - r ^ 2
  let C : ℂ := 2 * Complex.I * (q - x)
  let c := q - C * (conj A / (Δ : ℂ))
  let k := -(C / (Δ : ℂ)) * (r : ℂ) * Complex.I
  have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hΔ
  refine ⟨c, k, ?_⟩
  intro t ht
  let w := halfPlaneBentArc a b α t
  let u := w + Complex.I
  have hu : u ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    have hp := halfPlaneBentArc_im_nonneg hab hα hαπ ht
    simp only [u, Complex.add_im, Complex.I_im, Complex.zero_im, w] at hi
    linarith
  have hw : ‖u - A‖ = r := by
    have he : u - A = w - halfPlaneArcCenter a b α := by dsimp [u, A]; abel
    rw [he, ← dist_eq_norm]
    exact mem_sphere.mp (halfPlaneBentArc_mem_sphere a b α t (arcRadius_pos hab hα hαπ).le)
  have hcircle : (u - A) * conj (u - A) = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hw]
  have hdelta : (Δ : ℂ) - u * conj A = (A - u) * conj u := by
    rw [show Δ = ‖A‖ ^ 2 - r ^ 2 by rfl, Complex.ofReal_sub, Complex.sq_norm, ← Complex.mul_conj]
    rw [map_sub] at hcircle
    linear_combination (norm := ring_nf) hcircle
  have hradial : bishopMobiusInverse x q w - c = (C / (Δ : ℂ)) * (u - A) * (conj u / u) := by
    calc
      _ = -C * (((Δ : ℂ) - u * conj A) / ((Δ : ℂ) * u)) := by
        change q - C / u - (q - C * (conj A / (Δ : ℂ))) = _
        field_simp [hu, hΔc]
        ring
      _ = _ := by
        rw [hdelta]
        field_simp [hu, hΔc]
        ring
  have hcircleParam : u - A = (r : ℂ) * Complex.I *
      Complex.exp (((-(α * (2 * t - 1)) : ℝ) : ℂ) * Complex.I) := by
    dsimp [u, A, w, r]
    rw [halfPlaneBentArc_eq_exp]
    abel
  apply sub_eq_iff_eq_add'.mp
  change bishopMobiusInverse x q w - c = k * Complex.exp ((bentArcPhase a b α t : ℂ) * Complex.I)
  rw [hradial, hcircleParam, conj_div_eq_exp_phase hu]
  have he : ((bentArcPhase a b α t : ℝ) : ℂ) * Complex.I =
      (((-(α * (2 * t - 1)) : ℝ) : ℂ) * Complex.I) +
        (((-2 * Complex.arg (-Complex.I * u) : ℝ) : ℂ) * Complex.I) := by
    unfold bentArcPhase
    change ((-(α * (2 * t - 1)) - 2 * Complex.arg (-Complex.I * u) : ℝ) : ℂ) * Complex.I = _
    push_cast
    ring
  rw [he, Complex.exp_add]
  dsimp [k]
  ring
theorem exists_turningArc_reparam_planeBentCrosscut_circular {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 ≠ arcRadius a b α ^ 2) :
    ∃ (p : ArcParameters) (s : ℝ → ℝ), |p.2.2| ≤ 2 * Real.pi - 2 * α ∧
      DifferentiableWithinAt ℝ s interval 0 ∧ ContinuousOn s interval ∧ StrictMonoOn s interval ∧ s 0 = 0 ∧ s 1 = 1 ∧
      EqOn (planeBentCrosscut x q a b α) (planeTurningArc p ∘ s) interval := by
  let φ := bentArcPhase a b α
  let ω := φ 1 - φ 0
  let g := fun t => bishopMobiusInverse x q (halfPlaneBentArc a b α t)
  have h₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨c, k, hpolar⟩ := inverse_arc_phase (x := x) (q := q) hab hα hαπ hΔ
  have hpol {t : ℝ} (ht : t ∈ interval) : g t = c + k * Complex.exp ((φ t : ℂ) * Complex.I) :=
    hpolar t ht
  have hginj := (inverse_halfPlaneBentArc_regular hq hab hα hαπ).2
  have hφinj : InjOn φ interval := by
    intro s hs t ht he
    apply hginj hs ht
    change g s = g t
    rw [hpol hs, hpol ht, he]
  have hω : ω ≠ 0 := fun h => zero_ne_one (hφinj h₀ h₁ (sub_eq_zero.mp h).symm)
  have hωc : (ω : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
  let s (t : ℝ) := (φ t - φ 0) / ω
  have hcont := bentArcPhase_continuousOn hab hα hαπ
  have hs : ContinuousOn s interval := (hcont.sub continuousOn_const).div_const ω
  have hmono : StrictMonoOn s interval := by
    rcases hcont.strictMonoOn_of_injOn_Icc' zero_le_one hφinj with hm | hm
    · have hp : 0 < ω := sub_pos.mpr (hm h₀ h₁ zero_lt_one)
      exact fun _ ht _ ht' he => div_lt_div_of_pos_right (sub_lt_sub_right (hm ht ht' he) _) hp
    · have hn : ω < 0 := sub_neg.mpr (hm h₀ h₁ zero_lt_one)
      exact fun _ ht _ ht' he => div_lt_div_of_neg_of_lt hn (sub_lt_sub_right (hm ht ht' he) _)
  let p : ArcParameters := (g 0, (k * Complex.exp ((φ 0 : ℂ) * Complex.I)) * ((ω : ℂ) * Complex.I), ω)
  have hbound : |ω| ≤ 2 * Real.pi - 2 * α := by
    obtain ⟨hl, hu⟩ := bentArcPhase_sweep hab hα hαπ
    change -2 * α < ω at hl
    change ω < 2 * Real.pi - 2 * α at hu
    exact abs_le.mpr ⟨by linarith, hu.le⟩
  have hds : DifferentiableWithinAt ℝ s interval 0 :=
    ((bentArcPhase_differentiableOn hab hα hαπ 0 h₀).sub_const _).div_const _
  refine ⟨p, s, hbound, hds, hs, hmono, by simp [s], by simp [s, ω, hω], ?_⟩
  intro t ht
  let e := Complex.orthonormalBasisOneI.repr
  change e (g t) = e (turningArc p (s t))
  congr 1
  change g t = turningArc (g 0, _ * ((ω : ℂ) * Complex.I), ω) (s t)
  rw [turningArc_eq_exp hω, mul_div_cancel_right₀ _ hωc, hpol ht, hpol h₀]
  have hre : ω * s t = φ t - φ 0 := by
    dsimp [s]
    field_simp [hω]
  have harg : ((φ 0 : ℂ) * Complex.I) + ((ω : ℂ) * Complex.I) * (s t : ℂ) =
      (φ t : ℂ) * Complex.I := by
    have hcast : (ω : ℂ) * (s t : ℂ) = (φ t : ℂ) - (φ 0 : ℂ) := by exact_mod_cast hre
    rw [mul_right_comm (ω : ℂ), hcast]
    ring
  rw [← harg, Complex.exp_add]
  ring
private theorem exists_turningArc_reparam_segment {γ : Curve} (hc : ContinuousOn γ interval)
    (hi : InjOn γ interval) (hγ : DifferentiableWithinAt ℝ γ interval 0)
    (hf : MapsTo γ interval (segment ℝ (γ 0) (γ 1))) :
    ∃ (p : ArcParameters) (s : ℝ → ℝ), p.2.2 = 0 ∧
      DifferentiableWithinAt ℝ s interval 0 ∧ ContinuousOn s interval ∧ StrictMonoOn s interval ∧ s 0 = 0 ∧ s 1 = 1 ∧
      EqOn γ (planeTurningArc p ∘ s) interval := by
  let d := γ 1 - γ 0
  have h₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hd : d ≠ 0 := fun h => one_ne_zero (hi h₁ h₀ (sub_eq_zero.mp h))
  let s (t : ℝ) := ⟪γ t - γ 0, d⟫_ℝ / ‖d‖ ^ 2
  let f : ℝ → Plane := AffineMap.lineMap (γ 0) (γ 1)
  have hproj (t r : ℝ) (heq : f r = γ t) : s t = r := by
    have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    dsimp [s]
    rw [← heq]
    change ⟪AffineMap.lineMap (γ 0) (γ 1) r - γ 0, d⟫_ℝ / ‖d‖ ^ 2 = r
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change r * ‖d‖ ^ 2 / ‖d‖ ^ 2 = r
    exact mul_div_cancel_right₀ r (pow_ne_zero _ hn)
  have hparam (t : ℝ) (ht : t ∈ interval) : f (s t) = γ t := by
    have hg := hf ht
    rw [segment_eq_image_lineMap] at hg
    obtain ⟨r, _, heq⟩ := hg
    exact hproj t r heq ▸ heq
  have hs₀ : s 0 = 0 := hproj 0 0 (AffineMap.lineMap_apply_zero _ _)
  have hs₁ : s 1 = 1 := hproj 1 1 (AffineMap.lineMap_apply_one _ _)
  have hs : ContinuousOn s interval := ((hc.sub continuousOn_const).inner continuousOn_const).div_const _
  have hds : DifferentiableWithinAt ℝ s interval 0 :=
    ((hγ.sub_const _).inner ℝ (differentiableWithinAt_const d)).div_const _
  have hmono : StrictMonoOn s interval :=
    hs.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hs₀, hs₁]; exact zero_le_one)
      (fun t ht u hu he => hi ht hu ((hparam t ht).symm.trans ((congrArg f he).trans (hparam u hu))))
  let e := Complex.orthonormalBasisOneI.repr
  let p : ArcParameters := (e.symm (γ 0), e.symm d, 0)
  refine ⟨p, s, rfl, hds, hs, hmono, hs₀, hs₁, ?_⟩
  intro t ht
  rw [← hparam t ht]
  change AffineMap.lineMap (γ 0) (γ 1) (s t) = e (turningArc (e.symm (γ 0), e.symm d, 0) (s t))
  rw [turningArc_straight, AffineMap.lineMap_apply_module', mul_comm, ← Complex.real_smul,
    e.map_add, e.map_smul, e.apply_symm_apply, e.apply_symm_apply, add_comm]
theorem exists_turningArc_reparam_planeBentCrosscut {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    ∃ (p : ArcParameters) (s : ℝ → ℝ), |p.2.2| ≤ 2 * Real.pi - 2 * α ∧
      DifferentiableWithinAt ℝ s interval 0 ∧ ContinuousOn s interval ∧ StrictMonoOn s interval ∧ s 0 = 0 ∧ s 1 = 1 ∧
      EqOn (planeBentCrosscut x q a b α) (planeTurningArc p ∘ s) interval := by
  by_cases hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 = arcRadius a b α ^ 2
  · have hseg := planeBentCrosscut_mapsTo_segment_of_pole_mem hq hab hα hαπ hΔ
    obtain ⟨hc, hi⟩ := inverse_halfPlaneBentArc_regular hq hab hα hαπ
    let e := Complex.orthonormalBasisOneI.repr
    have hc' : ContinuousOn (planeBentCrosscut x q a b α) interval := e.continuous.comp_continuousOn hc
    have hi' : InjOn (planeBentCrosscut x q a b α) interval := fun _ ht _ hu he =>
      hi ht hu (e.injective he)
    obtain ⟨v, _, hd, _⟩ := planeBentCrosscut_radial_angle hq hab hα hαπ (t := 0) (Or.inl rfl)
    obtain ⟨p, s, hp, hs⟩ := exists_turningArc_reparam_segment hc' hi' hd.differentiableAt.differentiableWithinAt hseg
    refine ⟨p, s, ?_, hs⟩
    rw [hp, abs_zero]
    linarith [Real.pi_pos]
  · exact exists_turningArc_reparam_planeBentCrosscut_circular hq hab hα hαπ hΔ
private theorem lengthLE_of_increasing_reparam {γ σ : Curve} {s : ℝ → ℝ} {L : ℝ}
    (hs : StrictMonoOn s interval) (h₀ : s 0 = 0) (h₁ : s 1 = 1)
    (he : EqOn γ (σ ∘ s) interval) (hL : LengthLE σ L) : LengthLE γ L := by
  intro n t ht ht₀ ht₁
  have hmem (i : Fin (n + 1)) : t i ∈ interval :=
    ⟨ht₀ ▸ ht.monotone (Fin.zero_le i), ht₁ ▸ ht.monotone (Fin.le_last i)⟩
  have hn : StrictMono (s ∘ t) := fun i j hij => hs (hmem i) (hmem j) (ht hij)
  calc
    _ = ∑ i : Fin n, dist (σ ((s ∘ t) i.castSucc)) (σ ((s ∘ t) i.succ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he (hmem i.castSucc), he (hmem i.succ)]
      rfl
    _ ≤ L := hL n (s ∘ t) hn (by simp [ht₀, h₀]) (by simp [ht₁, h₁])
theorem lengthLE_planeBentCrosscut_uniform {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    LengthLE (planeBentCrosscut x q a b α)
      ((Real.pi ^ 2 / (2 * α)) *
        dist (planeBentCrosscut x q a b α 0) (planeBentCrosscut x q a b α 1)) := by
  obtain ⟨p, s, hω, _, _, hs, h₀, h₁, he⟩ := exists_turningArc_reparam_planeBentCrosscut hq hab hα hαπ
  have hL := lengthLE_turningArc_of_sweep_gap p (show 0 < 2 * α by positivity)
    (show 2 * α ≤ Real.pi by linarith) hω
  have he₀ := he (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
  have he₁ := he (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩)
  change planeBentCrosscut x q a b α 0 = planeTurningArc p (s 0) at he₀
  change planeBentCrosscut x q a b α 1 = planeTurningArc p (s 1) at he₁
  rw [he₀, he₁, h₀, h₁]
  exact lengthLE_of_increasing_reparam hs h₀ h₁ he hL
theorem exists_normalized_planeBentCrosscut {P : Set Plane} {x q z w : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (ha : bishopMobius x q z = a) (hb : bishopMobius x q w = b)
    (hzF : Complex.orthonormalBasisOneI.repr z ∈ frontier P)
    (hwF : Complex.orthonormalBasisOneI.repr w ∈ frontier P)
    (hD : ball (Complex.orthonormalBasisOneI.repr x) ‖q - x‖ ⊆ P) :
    ∃ σ : Curve, IsCrosscut P σ ∧
      Nonempty (NormalizedCut P σ (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
      cutInterior σ = cutInterior (planeBentCrosscut x q a b α) := by
  let γ := planeBentCrosscut x q a b α
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨hγ, _, _, S, hDisk, hfirst, hlast, hin, _, _, v, hv, hvd, hangle⟩ :=
    exists_bishopSupportedCut_planeBentCrosscut hq hz hw hab hα hαπ ha hb hzF hwF hD
  obtain ⟨p, s, hω, hds, hc, hs, h₀, h₁, he⟩ := exists_turningArc_reparam_planeBentCrosscut hq hab hα hαπ
  let σ := planeTurningArc p
  have hI₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have hI₁ : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hσ₀ : σ 0 = γ 0 := by have h := he hI₀; change γ 0 = σ (s 0) at h; rwa [h₀, eq_comm] at h
  have hσ₁ : σ 1 = γ 1 := by have h := he hI₁; change γ 1 = σ (s 1) at h; rwa [h₁, eq_comm] at h
  have honto (r : ℝ) (hr : r ∈ interval) : ∃ t ∈ interval, s t = r := by
    have hr' : r ∈ Icc (s 0) (s 1) := by rwa [h₀, h₁]
    exact intermediate_value_Icc zero_le_one hc hr'
  have hO (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ∃ t ∈ Ioo (0 : ℝ) 1, s t = r := by
    obtain ⟨t, ht, he'⟩ := honto r (mem_Icc_of_Ioo hr)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he'⟩
    · intro h
      exact (lt_irrefl (0 : ℝ)) (by simpa [← he', ← h, h₀] using hr.1)
    · intro h
      exact (lt_irrefl (1 : ℝ)) (by simpa [← he', h, h₁] using hr.2)
  have hσin : MapsTo σ (Ioo 0 1) (ball S.center S.radius) := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := hO r hr
    have he' : γ t = σ (s t) := he (mem_Icc_of_Ioo ht)
    change σ (s t) ∈ ball S.center S.radius
    rw [← he']
    exact hin ht
  have hσcont : ContinuousOn σ interval := (lipschitzWith_planeTurningArc p).continuous.continuousOn
  have hσinj : InjOn σ interval := by
    intro r hr r' hr' heq
    obtain ⟨t, ht, rfl⟩ := honto r hr
    obtain ⟨t', ht', rfl⟩ := honto r' hr'
    exact congrArg s (hγ.2.1 ht ht' ((he ht).trans (heq.trans (he ht').symm)))
  let w' := e p.2.1
  have hdσ : HasDerivAt σ w' 0 := by
    have h := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_turningArc p 0)
    convert! h using 1
    simp [w']
  let u := derivWithin s interval 0
  have hderiv : HasDerivWithinAt γ (u • w') interval 0 :=
    (hdσ.scomp_hasDerivWithinAt_of_eq 0 hds.hasDerivWithinAt h₀.symm).congr_of_mem he hI₀
  have hdiff : UniqueDiffWithinAt ℝ interval 0 := uniqueDiffOn_Icc_zero_one 0 hI₀
  have hvel : v = u • w' := (hvd.derivWithin hdiff).symm.trans (hderiv.derivWithin hdiff)
  have hu : u ≠ 0 := by intro heq; apply hv; simp [hvel, heq]
  have ha' : Real.sin α * ‖p.2.1‖ * S.radius ≤ |⟪w', σ 0 - S.center⟫_ℝ| := by
    change Real.sin α * ‖v‖ * S.radius ≤ |⟪v, γ 0 - S.center⟫_ℝ| at hangle
    rw [hvel, norm_smul, Real.norm_eq_abs, real_inner_smul_left, abs_mul, ← hσ₀] at hangle
    have hh : |u| * (Real.sin α * ‖w'‖ * S.radius) ≤ |u| * |⟪w', σ 0 - S.center⟫_ℝ| := by
      calc
        _ = Real.sin α * (|u| * ‖w'‖) * S.radius := by ring
        _ ≤ _ := hangle
    exact (e.norm_map p.2.1) ▸ (le_of_mul_le_mul_left hh (abs_pos.mpr hu))
  have hsf : σ 0 ∈ sphere S.center S.radius := hσ₀.symm ▸ hfirst
  have hsl : σ 1 ∈ sphere S.center S.radius := hσ₁.symm ▸ hlast
  refine ⟨σ, ⟨hσcont, hσinj, hσ₀.symm ▸ hγ.2.2.1, hσ₁.symm ▸ hγ.2.2.2.1, hσin.mono_right hDisk⟩,
    ⟨{ params := p
       center := S.center
       radius := S.radius
       parametrization := fun _ _ => rfl
       sweep := hω.trans (sub_le_self _ (by positivity))
       support := hDisk
       contained := ?_
       first_mem := hsf
       last_mem := hsl
       speed := turningArc_speed_le_of_sweep_gap p (by positivity) (by linarith) hω
       angle := ha' }⟩, ?_⟩
  · intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · exact h ▸ sphere_subset_closedBall hsf
    rcases lt_or_eq_of_le hr.2 with h' | h'
    · exact ball_subset_closedBall (hσin ⟨h, h'⟩)
    · exact h'.symm ▸ sphere_subset_closedBall hsl
  · apply subset_antisymm
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hO r hr
      exact ⟨t, ht, he (mem_Icc_of_Ioo ht)⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨s t, ⟨h₀ ▸ hs hI₀ (mem_Icc_of_Ioo ht) ht.1,
        h₁ ▸ hs (mem_Icc_of_Ioo ht) hI₁ ht.2⟩, (he (mem_Icc_of_Ioo ht)).symm⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopBranchArrival ===
section
namespace Mo510489
open Set Metric Filter
open scoped Topology InnerProductSpace
open OMA.S_mo_510489 (Plane)
noncomputable section
set_option maxHeartbeats 500000 in
private theorem dist_sq_shift (x y z : Plane) :
    dist y z ^ 2 =
      dist x z ^ 2 + ‖y - x‖ ^ 2 - 2 * ⟪y - x, z - x⟫_ℝ := by
  rw [dist_eq_norm, dist_eq_norm x z, show y - z = (y - x) - (z - x) by abel,
    norm_sub_sq_real, norm_sub_rev x z]
  ring
set_option maxHeartbeats 500000 in
private theorem contact_dist_eq {P : Set Plane} {x a : Plane}
    (ha : a ∈ medialContacts P x) : dist x a = clearance P x :=
  (dist_comm _ _).trans (mem_sphere.mp ha.2)
set_option maxHeartbeats 500000 in
private theorem le_dist_of_mem_frontier {P : Set Plane} (ho : IsOpen P)
    {x a : Plane} (ha : a ∈ frontier P) : clearance P x ≤ dist x a :=
  infDist_le_dist_of_mem (fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha h)
set_option maxHeartbeats 500000 in
theorem medialContact_displacement_inner_ge {P : Set Plane} (ho : IsOpen P)
    {x y a b : Plane} (ha : a ∈ medialContacts P x) (hb : b ∈ medialContacts P y) :
    ⟪y - x, a - x⟫_ℝ ≤ ⟪y - x, b - x⟫_ℝ := by
  have h₁ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
    (show dist y b ≤ dist y a from (contact_dist_eq hb).trans_le (le_dist_of_mem_frontier ho ha.1))
  have h₂ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
    (show dist x a ≤ dist x b from (contact_dist_eq ha).trans_le (le_dist_of_mem_frontier ho hb.1))
  rw [dist_sq_shift x y b, dist_sq_shift x y a] at h₁
  linarith
set_option maxHeartbeats 500000 in
theorem mem_ball_of_medialContact_displacement_inner_lt {P : Set Plane} (ho : IsOpen P)
    {x y b w : Plane} (hb : b ∈ medialContacts P y)
    (hw : w ∈ sphere x (clearance P x))
    (h : ⟪y - x, b - x⟫_ℝ < ⟪y - x, w - x⟫_ℝ) :
    w ∈ ball y (clearance P y) := by
  have hwb : dist x w ≤ dist x b :=
    ((dist_comm _ _).trans (mem_sphere.mp hw)).trans_le (le_dist_of_mem_frontier ho hb.1)
  have hdist : dist y w < dist y b := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_shift x y w, dist_sq_shift x y b]
    linarith [(sq_le_sq₀ dist_nonneg dist_nonneg).mpr hwb]
  exact mem_ball.mpr ((dist_comm _ _).trans_lt (hdist.trans_eq (contact_dist_eq hb)))
set_option maxHeartbeats 500000 in
theorem medialContact_limit_maximizes_direction {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (ho : IsOpen P) {x z v : Plane}
    {y a d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto y L (𝓝 x)) (ha : Tendsto a L (𝓝 z))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i))
    (hdir : ∀ᶠ i in L, 0 < k i ∧ y i - x = k i • d i) :
    z ∈ medialContacts P x ∧ ∀ w ∈ medialContacts P x,
      ⟪v, w - x⟫_ℝ ≤ ⟪v, z - x⟫_ℝ := by
  have hzF : z ∈ frontier P := isClosed_frontier.mem_of_tendsto ha
    (hcontact.mono fun _ h => h.1)
  have hr : Tendsto (fun i => clearance P (y i)) L (𝓝 (clearance P x)) :=
    ((continuous_infDist_pt Pᶜ).tendsto x).comp hy
  have hdist : dist z x = clearance P x := tendsto_nhds_unique_of_eventuallyEq
    (ha.dist hy) hr (hcontact.mono fun _ h => mem_sphere.mp h.2)
  refine ⟨⟨hzF, mem_sphere.mpr hdist⟩, fun w hw => ?_⟩
  have hineq : ∀ᶠ i in L, ⟪d i, w - x⟫_ℝ ≤ ⟪d i, a i - x⟫_ℝ := by
    filter_upwards [hcontact, hdir] with i hc hk
    have h := medialContact_displacement_inner_ge ho hw hc
    rw [hk.2, real_inner_smul_left, real_inner_smul_left] at h
    exact (mul_le_mul_iff_of_pos_left hk.1).mp h
  have hw' : Tendsto (fun _ : ι => w - x) L (𝓝 (w - x)) := tendsto_const_nhds
  have ha' : Tendsto (fun i => a i - x) L (𝓝 (z - x)) := ha.sub tendsto_const_nhds
  exact le_of_tendsto_of_tendsto (hd.inner hw') (hd.inner ha') hineq
set_option maxHeartbeats 500000 in
theorem eventually_mem_ball_of_direction_inner_lt {ι : Type*} {L : Filter ι}
    {P : Set Plane} (ho : IsOpen P) {x z v w : Plane}
    {y a d : ι → Plane} {k : ι → ℝ}
    (ha : Tendsto a L (𝓝 z)) (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i))
    (hdir : ∀ᶠ i in L, 0 < k i ∧ y i - x = k i • d i)
    (hw : w ∈ sphere x (clearance P x)) (h : ⟪v, z - x⟫_ℝ < ⟪v, w - x⟫_ℝ) :
    ∀ᶠ i in L, w ∈ ball (y i) (clearance P (y i)) := by
  have hlt : ∀ᶠ i in L, ⟪d i, a i - x⟫_ℝ < ⟪d i, w - x⟫_ℝ :=
    (hd.inner (ha.sub tendsto_const_nhds)).eventually_lt (hd.inner tendsto_const_nhds) h
  filter_upwards [hcontact, hdir, hlt] with i hc hk hi
  apply mem_ball_of_medialContact_displacement_inner_lt ho hc hw
  rw [hk.2, real_inner_smul_left, real_inner_smul_left]
  exact mul_lt_mul_of_pos_left hi hk.1
set_option maxHeartbeats 500000 in
private theorem sphere_level_eq_endpoints {x a b w v : Plane} {r : ℝ}
    (hv : v ≠ 0) (hab : a ≠ b)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hw : w ∈ sphere x r)
    (hbv : ⟪v, b - x⟫_ℝ = ⟪v, a - x⟫_ℝ)
    (hwv : ⟪v, w - x⟫_ℝ = ⟪v, a - x⟫_ℝ) :
    w = a ∨ w = b := by
  let : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  have hsub (z : Plane) (hz : ⟪v, z - x⟫_ℝ = ⟪v, a - x⟫_ℝ) :
      ⟪v, z - a⟫_ℝ = 0 := by
    rw [show z - a = (z - x) - (a - x) by abel, inner_sub_right, hz, sub_self]
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hv
      (sub_ne_zero.mpr hab.symm) (hsub w hwv) (hsub b hbv))
  have hnorm {z : Plane} (hz : z ∈ sphere x r) : ‖z - x‖ = r :=
    (dist_eq_norm _ _).symm.trans (mem_sphere.mp hz)
  have hd : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  have hlin : ‖b - a‖ ^ 2 + 2 * ⟪a - x, b - a⟫_ℝ = 0 := by
    have he : ‖(a - x) + (b - a)‖ ^ 2 = r ^ 2 := by
      rw [show (a - x) + (b - a) = b - x by abel, hnorm hb]
    rw [norm_add_sq_real, hnorm ha] at he
    linarith
  have hquad : t ^ 2 * ‖b - a‖ ^ 2 + 2 * t * ⟪a - x, b - a⟫_ℝ = 0 := by
    have he : ‖(a - x) + t • (b - a)‖ ^ 2 = r ^ 2 := by
      rw [ht, show (a - x) + (w - a) = w - x by abel, hnorm hw]
    rw [norm_add_sq_real, hnorm ha, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at he
    linarith
  have hm : (t * (t - 1)) * ‖b - a‖ ^ 2 = 0 := by
    linear_combination hquad - t * hlin
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hd) with h | h
  · left
    rw [h, zero_smul] at ht
    exact sub_eq_zero.mp ht.symm
  · right
    rw [sub_eq_zero.mp h, one_smul] at ht
    exact sub_left_injective ht.symm
set_option maxHeartbeats 500000 in
private theorem exposed_cap_nonempty {x a b v : Plane} {r : ℝ}
    (hr : 0 < r) (hv : ‖v‖ = 1) (hab : a ≠ b)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r)
    (he : ⟪v, b - x⟫_ℝ = ⟪v, a - x⟫_ℝ) :
    (sphere x r ∩ {w | ⟪v, a - x⟫_ℝ < ⟪v, w - x⟫_ℝ}).Nonempty := by
  let w := x + r • v
  have haN : ‖a - x‖ = r := (dist_eq_norm _ _).symm.trans (mem_sphere.mp ha)
  have hbN : ‖b - x‖ = r := (dist_eq_norm _ _).symm.trans (mem_sphere.mp hb)
  have hle : ⟪v, a - x⟫_ℝ ≤ r := by
    simpa [hv, haN] using real_inner_le_norm v (a - x)
  have hlt : ⟪v, a - x⟫_ℝ < r := by
    refine lt_of_le_of_ne hle (fun h => hab ?_)
    have heq (z : Plane) (hz : ‖z - x‖ = r) (hi : ⟪v, z - x⟫_ℝ = r) : z - x = r • v := by
      have hn : ‖(z - x) - r • v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one,
          real_inner_smul_right, real_inner_comm v (z - x), hi, hz]
        ring
      have hn' : ‖(z - x) - r • v‖ = 0 := by nlinarith only [hn]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn')
    have hh := (heq a haN h).trans (heq b hbN (he.trans h)).symm
    exact sub_left_injective hh
  refine ⟨w, ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm]
    change ‖x + r • v - x‖ = r
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one]
  · change ⟪v, a - x⟫_ℝ < ⟪v, x + r • v - x⟫_ℝ
    rwa [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
set_option maxHeartbeats 500000 in
private theorem connectedComponentIn_subset_exposed_cap {x a b v p : Plane} {r : ℝ}
    {C : Set Plane} (hv : v ≠ 0) (hab : a ≠ b)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (haC : a ∈ C) (hbC : b ∈ C)
    (he : ⟪v, b - x⟫_ℝ = ⟪v, a - x⟫_ℝ)
    (hp : p ∈ sphere x r \ C) (hpv : ⟪v, a - x⟫_ℝ < ⟪v, p - x⟫_ℝ) :
    connectedComponentIn (sphere x r \ C) p ⊆
      sphere x r ∩ {w | ⟪v, a - x⟫_ℝ < ⟪v, w - x⟫_ℝ} := by
  let K := connectedComponentIn (sphere x r \ C) p
  let f (w : Plane) := ⟪v, w - x⟫_ℝ
  have hf : Continuous f := by unfold f; fun_prop
  have hin : IsPreconnected (f '' K) :=
    isPreconnected_connectedComponentIn.image f hf.continuousOn
  intro w hw
  have hwS := connectedComponentIn_subset _ _ hw
  refine ⟨hwS.1, ?_⟩
  change f a < f w
  by_contra! hwv
  have hβ := hin.Icc_subset (mem_image_of_mem f hw)
    (mem_image_of_mem f (mem_connectedComponentIn hp)) ⟨hwv, hpv.le⟩
  obtain ⟨z, hz, heq⟩ := hβ
  have hzS := connectedComponentIn_subset _ _ hz
  rcases sphere_level_eq_endpoints hv hab ha hb hzS.1 he heq with h | h
  · exact hzS.2 (h.symm ▸ haC)
  · exact hzS.2 (h.symm ▸ hbC)
set_option maxHeartbeats 500000 in
theorem medialNearArc_eq_exposed_cap_of_arrival {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (hp : JordanPolygon P) {x root a₀ b₀ v : Plane}
    (hx : x ∈ medialAxis P) (hroot : root ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hv : ‖v‖ = 1) (hab : a₀ ≠ b₀) {y a b d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto y L (𝓝 x)) (ha : Tendsto a L (𝓝 a₀)) (hb : Tendsto b L (𝓝 b₀))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i) ∧ b i ∈ medialContacts P (y i))
    (hdir : ∀ᶠ i in L, 0 < k i ∧ y i - x = k i • d i)
    (hbranch : ∀ᶠ i in L, y i ∈ connectedComponentIn (medialAxis P \ {x}) root) :
    let S := sphere x (clearance P x)
    let A := S ∩ {w | ⟪v, a₀ - x⟫_ℝ < ⟪v, w - x⟫_ℝ}
    a₀ ∈ medialContacts P x ∧ b₀ ∈ medialContacts P x ∧ A.Nonempty ∧
    medialNearArc hp hx hroot hproper = A ∧
    ∀ p ∈ A, connectedComponentIn (S \ ({a₀, b₀} : Set Plane)) p = A := by
  let S := sphere x (clearance P x)
  let C := medialContacts P x
  let A := S ∩ {w | ⟪v, a₀ - x⟫_ℝ < ⟪v, w - x⟫_ℝ}
  have hrv := clearance_pos hp.1 hproper hx.1
  have hvn : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  obtain ⟨ha₀, hmaxA⟩ := medialContact_limit_maximizes_direction hp.1 hy ha hd
    (hcontact.mono fun _ h => h.1) hdir
  obtain ⟨hb₀, hmaxB⟩ := medialContact_limit_maximizes_direction hp.1 hy hb hd
    (hcontact.mono fun _ h => h.2) hdir
  have hlevel := le_antisymm (hmaxA b₀ hb₀) (hmaxB a₀ ha₀)
  have hAne : A.Nonempty := exposed_cap_nonempty hrv hv hab ha₀.2 hb₀.2 hlevel
  have hAS : A ⊆ S \ C := fun w hw => ⟨hw.1, fun hc => hw.2.not_ge (hmaxA w hc)⟩
  have hAN : A ⊆ medialNearArc hp hx hroot hproper := by
    intro w hw
    have hhit := eventually_mem_ball_of_direction_inner_lt hp.1 ha hd
      (hcontact.mono fun _ h => h.1) hdir hw.1 hw.2
    obtain ⟨i, hiB, hiw⟩ := (hbranch.and hhit).exists
    have hi := connectedComponentIn_subset _ _ hiB
    have hne : x ≠ y i := fun h => hi.2 h.symm
    have hdist : dist x (y i) < clearance P x + clearance P (y i) := by
      have ht := dist_triangle x w (y i)
      rw [dist_comm x w, mem_sphere.mp hw.1] at ht
      exact ht.trans_lt (add_lt_add_right (mem_ball.mp hiw) _)
    let z : overlappingMedialCenters P x := ⟨y i, hi.1, hne, hdist⟩
    have hN := (medialNearArc_eq_iff_puncturedMedialComponent hp hx hroot hi hproper).mpr hiB
    rw [hN, medialNearArc_eq_overlapNearArc hp hx hproper z hi]
    have hu := existsUnique_nearArc_of_medialDisks_overlap hp.1 hproper hx hi.1 hne hdist
    have hEq := hu.unique (overlapNearArc_spec hp.1 hproper hx z)
      ⟨⟨w, hAS hw, rfl⟩, ⟨w, mem_connectedComponentIn (hAS hw), hiw⟩⟩
    rw [hEq]
    exact mem_connectedComponentIn (hAS hw)
  obtain ⟨p, hpA⟩ := hAne
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hroot hproper
  obtain ⟨⟨s, _, hs⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  have hN : medialNearArc hp hx hroot hproper = connectedComponentIn (S \ C) p := by
    have hps := hAN hpA
    rw [← he, hs] at hps ⊢
    exact connectedComponentIn_eq hps
  have hNA : medialNearArc hp hx hroot hproper ⊆ A := by
    rw [hN]
    exact connectedComponentIn_subset_exposed_cap hvn hab ha₀.2 hb₀.2 ha₀ hb₀
      hlevel (hAS hpA) hpA.2
  refine ⟨ha₀, hb₀, ⟨p, hpA⟩, hNA.antisymm hAN, fun q hq => ?_⟩
  have hpair : ({a₀, b₀} : Set Plane) ⊆ C := by
    intro w hw
    rcases mem_insert_iff.mp hw with h | h
    · exact h.symm ▸ ha₀
    · exact (mem_singleton_iff.mp h).symm ▸ hb₀
  have hsPair : S \ C ⊆ S \ ({a₀, b₀} : Set Plane) :=
    fun _ h => ⟨h.1, fun he => h.2 (hpair he)⟩
  refine (connectedComponentIn_subset_exposed_cap hvn hab ha₀.2 hb₀.2 (by simp) (by simp)
    hlevel (hsPair (hAS hq)) hq.2).antisymm ?_
  have hqN := hAN hq
  rw [hN] at hqN
  intro w hw
  apply connectedComponentIn_mono q hsPair
  rw [← connectedComponentIn_eq hqN, ← hN]
  exact hAN hw
set_option maxHeartbeats 500000 in
private theorem medialNearArc_subset_contactFreeCircle {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    medialNearArc hp hx hy hproper ⊆ sphere x (clearance P x) \ medialContacts P x := by
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨p, _, hp'⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  rw [← he, hp']
  exact connectedComponentIn_subset _ _
set_option maxHeartbeats 500000 in
theorem rootMedialFarArc_point_approximated_of_arrival {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) {x : ↥(medialAxis P \ {root})} {y : ι → ↥(medialAxis P \ {root})}
    {a₀ b₀ v : Plane} (hv : ‖v‖ = 1) (hab : a₀ ≠ b₀)
    {a b d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto (fun i => (y i).val) L (𝓝 x.val))
    (ha : Tendsto a L (𝓝 a₀)) (hb : Tendsto b L (𝓝 b₀))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i).val ∧
      b i ∈ medialContacts P (y i).val)
    (hdir : ∀ᶠ i in L, 0 < k i ∧ (y i).val - x.val = k i • d i)
    (hbranch : ∀ᶠ i in L, (y i).val ∈ connectedComponentIn (medialAxis P \ {x.val}) root)
    {w : Plane} (hw : w ∈ rootMedialFarArc hp hroot hproper x) :
    ∃ z : ι → Plane, Tendsto z L (𝓝 w) ∧
      ∀ᶠ i in L, z i ∈ rootMedialFarArc hp hroot hproper (y i) := by
  let c (i : ι) : Plane := (y i).val
  let r := clearance P x.val
  let R (i : ι) := clearance P (c i)
  have hr : 0 < r := clearance_pos hp.1 hproper x.property.1.1
  have hR (i : ι) : 0 < R i := clearance_pos hp.1 hproper (y i).property.1.1
  have hxroot : root ∈ medialAxis P \ {x.val} := ⟨hroot, fun h => x.property.2 h.symm⟩
  have hyroot (i : ι) : root ∈ medialAxis P \ {c i} := ⟨hroot, fun h => (y i).property.2 h.symm⟩
  let N (i : ι) := medialNearArc hp (y i).property.1 (hyroot i) hproper
  obtain ⟨ha₀, hb₀, ⟨p, hp'⟩, heN, _⟩ := medialNearArc_eq_exposed_cap_of_arrival
    hp x.property.1 hxroot hproper hv hab hy ha hb hd hcontact hdir hbranch
  obtain ⟨_, hmaxA⟩ := medialContact_limit_maximizes_direction hp.1 hy ha hd
    (hcontact.mono fun _ h => h.1) hdir
  obtain ⟨_, hmaxB⟩ := medialContact_limit_maximizes_direction hp.1 hy hb hd
    (hcontact.mono fun _ h => h.2) hdir
  have hlevel := le_antisymm (hmaxA b₀ hb₀) (hmaxB a₀ ha₀)
  have hwle : ⟪v, w - x.val⟫_ℝ ≤ ⟪v, a₀ - x.val⟫_ℝ := le_of_not_gt fun h =>
    hw.2 (show w ∈ medialNearArc hp x.property.1 hxroot hproper by rw [heN]; exact ⟨hw.1, h⟩)
  rcases lt_or_eq_of_le hwle with hlt | he
  · let e (i : ι) := b i - a i
    let e₀ := b₀ - a₀
    let n (i : ι) := v - (⟪v, e i⟫_ℝ / ‖e i‖ ^ 2) • e i
    have he₀ : e₀ ≠ 0 := sub_ne_zero.mpr hab.symm
    have horth : ⟪v, e₀⟫_ℝ = 0 := by
      change ⟪v, b₀ - a₀⟫_ℝ = 0
      rw [show b₀ - a₀ = (b₀ - x.val) - (a₀ - x.val) by abel,
        inner_sub_right, hlevel, sub_self]
    have heT : Tendsto e L (𝓝 e₀) := hb.sub ha
    have hnT : Tendsto n L (𝓝 v) := by
      let f (u : Plane) := v - (⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u
      have hd : ContinuousAt (fun u : Plane => ⟪v, u⟫_ℝ / ‖u‖ ^ 2) e₀ :=
        (continuous_const.inner continuous_id).continuousAt.div (by fun_prop)
          (pow_ne_zero _ (norm_ne_zero_iff.mpr he₀))
      have hf : ContinuousAt f e₀ :=
        continuousAt_const.sub (hd.smul continuousAt_id)
      have hf₀ : f e₀ = v := by simp [f, horth]
      have h := hf.tendsto.comp heT
      rw [hf₀] at h
      exact h
    have hnz : ∀ᶠ i in L, n i ≠ 0 := hnT
      (isOpen_ne.mem_nhds (norm_ne_zero_iff.mp (hv ▸ one_ne_zero)))
    have hez : ∀ᶠ i in L, e i ≠ 0 := heT (isOpen_ne.mem_nhds he₀)
    let move (z : Plane) (i : ι) := c i + (R i / r) • (z - x.val)
    have hmove (z : Plane) : Tendsto (move z) L (𝓝 z) := by
      have hRT : Tendsto R L (𝓝 r) := ((continuous_infDist_pt Pᶜ).tendsto x.val).comp hy
      have hratio : Tendsto (fun i => R i / r) L (𝓝 (r / r)) :=
        hRT.div_const r
      have h := hy.add (hratio.smul (show Tendsto (fun _ : ι => z - x.val) L (𝓝 (z - x.val))
        from tendsto_const_nhds))
      rw [div_self hr.ne', one_smul, show x.val + (z - x.val) = z by abel] at h
      exact h
    have hms (z : Plane) (hz : z ∈ sphere x.val r) (i : ι) :
        move z i ∈ sphere (c i) (R i) := by
      have hnorm : ‖z - x.val‖ = r := (dist_eq_norm _ _).symm.trans (mem_sphere.mp hz)
      rw [mem_sphere, dist_eq_norm]
      change ‖c i + (R i / r) • (z - x.val) - c i‖ = R i
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (hR i) hr), hnorm, div_mul_cancel₀ _ hr.ne']
    have hpN : p ∈ medialNearArc hp x.property.1 hxroot hproper := heN.symm ▸ hp'
    obtain ⟨δ, hδ, hstable⟩ := hp.exists_neighborhood_mem_medialNearArc x.property.1 hxroot hproper hpN
    have hcp : ∀ᶠ i in L, c i ∈ ball x.val δ := hy (ball_mem_nhds _ hδ)
    have hmp : ∀ᶠ i in L, move p i ∈ ball p δ := hmove p (ball_mem_nhds _ hδ)
    have hpNear : ∀ᶠ i in L, move p i ∈ N i := by
      filter_upwards [hcp, hmp] with i hi hj
      exact hstable (y i).property.1 (hyroot i) (mem_ball.mp hi) (mem_ball.mp hj) (hms p hp'.1 i)
    have hbase : Tendsto (fun i => ⟪n i, a i - c i⟫_ℝ) L (𝓝 ⟪v, a₀ - x.val⟫_ℝ) :=
      hnT.inner (ha.sub hy)
    have hpHi : ∀ᶠ i in L, ⟪n i, a i - c i⟫_ℝ < ⟪n i, move p i - c i⟫_ℝ :=
      hbase.eventually_lt (hnT.inner ((hmove p).sub hy)) hp'.2
    have hwLo : ∀ᶠ i in L, ⟪n i, move w i - c i⟫_ℝ < ⟪n i, a i - c i⟫_ℝ :=
      (hnT.inner ((hmove w).sub hy)).eventually_lt hbase hlt
    refine ⟨move w, hmove w, ?_⟩
    filter_upwards [hcontact, hez, hnz, hpNear, hpHi, hwLo] with i hi hie hin hpN' hpHi' hwLo'
    refine ⟨hms w hw.1 i, fun hwN => ?_⟩
    have hnorm : ⟪n i, e i⟫_ℝ = 0 := by
      change ⟪v - (⟪v, e i⟫_ℝ / ‖e i‖ ^ 2) • e i, e i⟫_ℝ = 0
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hie)), sub_self]
    have hequal : ⟪n i, b i - c i⟫_ℝ = ⟪n i, a i - c i⟫_ℝ := by
      rw [show b i - c i = e i + (a i - c i) by dsimp [e]; abel, inner_add_right, hnorm, zero_add]
    let g (z : Plane) := ⟪n i, z - c i⟫_ℝ
    have hg : Continuous g := by unfold g; fun_prop
    obtain ⟨o, _, heo⟩ := medialNearArc_spec hp (y i).property.1 (hyroot i) hproper
    obtain ⟨⟨s, _, heo'⟩, _⟩ := overlapNearArc_spec hp.1 hproper (y i).property.1 o
    have hNpre : IsPreconnected (N i) := by
      change IsPreconnected (medialNearArc hp (y i).property.1 (hyroot i) hproper)
      rw [← heo, heo']
      exact isPreconnected_connectedComponentIn
    have hgpre := hNpre.image g hg.continuousOn
    have hwimg : g (move w i) ∈ g '' N i := mem_image_of_mem g hwN
    have hpimg : g (move p i) ∈ g '' N i := mem_image_of_mem g hpN'
    obtain ⟨z, hz, hze⟩ := hgpre.Icc_subset hwimg hpimg
      (show g (a i) ∈ Icc (g (move w i)) (g (move p i)) from ⟨hwLo'.le, hpHi'.le⟩)
    have hzS := medialNearArc_subset_contactFreeCircle hp (y i).property.1 (hyroot i) hproper hz
    rcases sphere_level_eq_endpoints hin (sub_ne_zero.mp hie).symm hi.1.2 hi.2.2 hzS.1
      hequal hze with h | h
    · exact hzS.2 (h.symm ▸ hi.1)
    · exact hzS.2 (h.symm ▸ hi.2)
  · rcases sphere_level_eq_endpoints (norm_ne_zero_iff.mp (hv ▸ one_ne_zero)) hab
      ha₀.2 hb₀.2 hw.1 hlevel he with rfl | rfl
    · exact ⟨a, ha, hcontact.mono fun _ hi =>
        ⟨hi.1.2, fun h => (medialNearArc_subset_contactFreeCircle hp _ _ hproper h).2 hi.1⟩⟩
    · exact ⟨b, hb, hcontact.mono fun _ hi =>
        ⟨hi.2.2, fun h => (medialNearArc_subset_contactFreeCircle hp _ _ hproper h).2 hi.2⟩⟩
set_option maxHeartbeats 500000 in
theorem tendsto_rootFarArcSineMax_of_arrival {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {root})) {x : T} {y : ι → T}
    {a₀ b₀ v : Plane} (hv : ‖v‖ = 1) (hab : a₀ ≠ b₀)
    {a b d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto y L (𝓝 x))
    (ha : Tendsto a L (𝓝 a₀)) (hb : Tendsto b L (𝓝 b₀))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i).val.val ∧
      b i ∈ medialContacts P (y i).val.val)
    (hdir : ∀ᶠ i in L, 0 < k i ∧ (y i).val.val - x.val.val = k i • d i)
    (hbranch : ∀ᶠ i in L, (y i).val.val ∈
      connectedComponentIn (medialAxis P \ {x.val.val}) root)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm root)
    (hq : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hroot hproper t.val) :
    Tendsto (fun i => rootFarArcSineMax hp hroot hproper q (y i).val) L
      (𝓝 (rootFarArcSineMax hp hroot hproper q x.val)) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F (s : T) := rootMedialFarArc hp hroot hproper s.val
  let M (s : T) := rootFarArcSineMax hp hroot hproper q s.val
  let g (s : T) (z : Plane) := bishopTangentSine (e root) q (e z)
    (Complex.I * (e z - e s.val.val))
  change Tendsto (fun i => M (y i)) L (𝓝 (M x))
  have hmax (s : T) : ∃ z ∈ F s, M s = g s z ∧ ∀ w ∈ F s, g s w ≤ M s := by
    have hr : root ∈ medialAxis P \ {s.val.val} :=
      ⟨hroot, fun h => s.val.property.2 h.symm⟩
    obtain ⟨z, hz, h⟩ := exists_isMaxOn_bishopFarArcSine hp s.val.property.1 hr hproper hqu (hq s)
    have he : IsGreatest (g s '' F s) (g s z) := by
      refine ⟨mem_image_of_mem _ hz, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact h hw
    refine ⟨z, hz, he.csSup_eq, fun w hw => ?_⟩
    change g s w ≤ sSup (g s '' F s)
    rw [he.csSup_eq]
    exact h hw
  apply tendsto_order.mpr
  constructor
  · intro B hB
    obtain ⟨w, hw, hew, _⟩ := hmax x
    have hy' : Tendsto (fun i => (y i).val.val) L (𝓝 x.val.val) :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.comp hy
    obtain ⟨z, hz, hzfar⟩ := rootMedialFarArc_point_approximated_of_arrival hp hroot hproper
      (x := x.val) (y := fun i => (y i).val) hv hab hy' ha hb hd hcontact hdir hbranch hw
    let Q (i : ι) := (e root, q, e (z i), Complex.I * (e (z i) - e (y i).val.val))
    let Q₀ := (e root, q, e w, Complex.I * (e w - e x.val.val))
    have hze : Tendsto (fun i => e (z i)) L (𝓝 (e w)) := (e.continuous.tendsto w).comp hz
    have hye : Tendsto (fun i => e (y i).val.val) L (𝓝 (e x.val.val)) :=
      (e.continuous.tendsto x.val.val).comp hy'
    have hQ : Tendsto Q L (𝓝 Q₀) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (hze.prodMk_nhds (tendsto_const_nhds.mul (hze.sub hye))))
    let S : Set (ℂ × ℂ × ℂ × ℂ) :=
      {p | p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2 ≠ 0}
    have hS : IsOpen S :=
      (isClosed_eq continuous_snd.fst continuous_fst).isOpen_compl.inter
      ((isClosed_eq continuous_snd.snd.fst continuous_snd.fst).isOpen_compl.inter
        (isClosed_eq continuous_snd.snd.snd continuous_const).isOpen_compl)
    have hQ₀ : Q₀ ∈ S := by
      change q ≠ e root ∧ e w ≠ q ∧ Complex.I * (e w - e x.val.val) ≠ 0
      refine ⟨hqu, fun h => hq x ⟨w, hw, h⟩,
        mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ?_)⟩
      intro h
      have hdw := mem_sphere.mp hw.1
      rw [e.injective h, dist_self] at hdw
      exact (clearance_pos hp.1 hproper x.val.property.1.1).ne' hdw.symm
    let f (p : ℂ × ℂ × ℂ × ℂ) := bishopTangentSine p.1 p.2.1 p.2.2.1 p.2.2.2
    have hf : ContinuousAt f Q₀ :=
      continuousOn_bishopTangentSine.continuousAt (hS.mem_nhds hQ₀)
    have hG : Tendsto (fun i => g (y i) (z i)) L (𝓝 (g x w)) := by
      change Tendsto (f ∘ Q) L (𝓝 (f Q₀))
      exact hf.tendsto.comp hQ
    have hBG : B < g x w := by rwa [← hew]
    have hev : ∀ᶠ i in L, B < g (y i) (z i) := hG (Ioi_mem_nhds hBG)
    filter_upwards [hev, hzfar] with i hi hzi
    obtain ⟨_, _, _, hm⟩ := hmax (y i)
    exact hi.trans_le (hm (z i) hzi)
  · intro B hB
    have hclosed := isClosed_superlevel_rootFarArcSineMax hp hroot hproper hqu T hq B
    have hh : {s : T | M s < B} ∈ 𝓝 x :=
      Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds (not_le.mpr hB))
        (fun s hs => lt_of_not_ge (show ¬ B ≤ M s from hs))
    exact hy hh
set_option maxHeartbeats 500000 in
theorem JordanPolygon.exists_subseq_distinct_contact_limits {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ P) {y a b : ℕ → Plane}
    (hy : Tendsto y atTop (𝓝 x))
    (ha : ∀ n, a n ∈ medialContacts P (y n))
    (hb : ∀ n, b n ∈ medialContacts P (y n))
    (hab : ∀ n, a n ≠ b n) :
    ∃ a₀ b₀ : Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧ a₀ ≠ b₀ ∧
      Tendsto (a ∘ φ) atTop (𝓝 a₀) ∧ Tendsto (b ∘ φ) atTop (𝓝 b₀) := by
  have hF : IsCompact (frontier P) := hp.2.1.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hK : IsCompact (frontier P ×ˢ frontier P) := hF.prod hF
  obtain ⟨p, hpK, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun n => (a n, b n)) (fun n => ⟨(ha n).1, (hb n).1⟩)
  have hA : Tendsto (a ∘ φ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hB : Tendsto (b ∘ φ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  obtain ⟨ε, hε, hsep⟩ := hp.exists_local_medialContact_separation hx
  have hnear : ∀ᶠ n in atTop, ε ≤ dist (a (φ n)) (b (φ n)) := by
    have hv := (hy.comp hφ.tendsto_atTop) hsep
    filter_upwards [hv] with n hn
    exact hn (a (φ n)) (ha (φ n)) (b (φ n)) (hb (φ n)) (hab (φ n))
  have hdist : ε ≤ dist p.1 p.2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hA.dist hB) hnear
  exact ⟨p.1, p.2, φ, hφ, dist_pos.mp (hε.trans_le hdist), hA, hB⟩
set_option maxHeartbeats 500000 in
theorem tendsto_rootFarArcSineMax_of_directed_sequence {P : Set Plane}
    (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {root})) {x : T} {y : ℕ → T}
    {v : Plane} (hv : ‖v‖ = 1) {d : ℕ → Plane} {k : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 v))
    (hdir : ∀ᶠ i in atTop, 0 < k i ∧ (y i).val.val - x.val.val = k i • d i)
    (hbranch : ∀ᶠ i in atTop, (y i).val.val ∈
      connectedComponentIn (medialAxis P \ {x.val.val}) root)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm root)
    (hq : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hroot hproper t.val) :
    Tendsto (fun i => rootFarArcSineMax hp hroot hproper q (y i).val) atTop
      (𝓝 (rootFarArcSineMax hp hroot hproper q x.val)) := by
  classical
  let M (t : T) := rootFarArcSineMax hp hroot hproper q t.val
  change Tendsto (M ∘ y) atTop (𝓝 (M x))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  have hbad : ∃ᶠ i in atTop, ε ≤ dist (M (y i)) (M x) := by
    apply (not_eventually.mp he).mono
    intro i hi
    exact not_lt.mp hi
  obtain ⟨ψ, hψ, hψbad⟩ := extraction_of_frequently_atTop hbad
  have hcontacts (n : ℕ) : ∃ a b, a ∈ medialContacts P (y (ψ n)).val.val ∧
      b ∈ medialContacts P (y (ψ n)).val.val ∧ a ≠ b := by
    obtain ⟨a, ha, b, hb, hne⟩ := (y (ψ n)).val.property.1.2
    exact ⟨a, b, ha, hb, hne⟩
  choose a b ha hb hab using hcontacts
  have hy' : Tendsto (fun i => (y (ψ i)).val.val) atTop (𝓝 x.val.val) :=
    ((continuous_subtype_val.comp continuous_subtype_val).tendsto x).comp
      (hy.comp hψ.tendsto_atTop)
  obtain ⟨a₀, b₀, φ, hφ, hab₀, ha₀, hb₀⟩ :=
    hp.exists_subseq_distinct_contact_limits x.val.property.1.1 hy' ha hb hab
  have hφψ : Tendsto (ψ ∘ φ) atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  have hlimit := tendsto_rootFarArcSineMax_of_arrival hp hroot hproper T
    (x := x) (y := y ∘ ψ ∘ φ) hv hab₀ (hy.comp hφψ) ha₀ hb₀ (hd.comp hφψ)
    (Filter.Eventually.of_forall (fun n => ⟨ha (φ n), hb (φ n)⟩))
    (hφψ hdir) (hφψ hbranch) hqu hq
  have hnear := Metric.tendsto_nhds.mp hlimit ε hε
  obtain ⟨n, hn⟩ := hnear.exists
  exact (hψbad (φ n)).not_gt hn
set_option maxHeartbeats 500000 in
theorem lowerSemicontinuous_rootFarArc_infDist {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) :
    LowerSemicontinuous (fun x => infDist q (rootMedialFarArc hp hr hproper x)) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  let X := ↥(medialAxis P \ {root})
  let B := closedBall q r
  let G : Set (X × B) := {p | p.2.val ∈ rootMedialFarArc hp hr hproper p.1}
  have hG : IsClosed G := (isClosed_graph_rootMedialFarArc hp hr hproper).preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall q r)
  convert isClosedMap_fst_of_compactSpace G hG using 1
  ext x
  constructor
  · intro hx
    obtain ⟨hc, hn⟩ := medialFarArc_compact_nonempty hp x.property.1
      (show root ∈ medialAxis P \ {x.val} from ⟨hr, fun h => x.property.2 h.symm⟩) hproper
    obtain ⟨w, hw, he⟩ := hc.exists_infDist_eq_dist hn q
    have hB : w ∈ B := by
      change dist w q ≤ r
      rw [dist_comm, ← he]
      exact hx
    exact ⟨(x, ⟨w,hB⟩), hw, rfl⟩
  · rintro ⟨⟨x, w⟩, hw, rfl⟩
    change infDist q _ ≤ r
    change w.val ∈ rootMedialFarArc hp hr hproper x at hw
    exact (infDist_le_dist_of_mem hw).trans ((dist_comm q w.val).le.trans w.property)
set_option maxHeartbeats 500000 in
public def rootFarArcScale {P : Set Plane} (hp : JordanPolygon P) {root : Plane}
    (hr : root ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane)
    (x : ↥(medialAxis P \ {root})) : ℝ :=
  min (clearance P x.val) (infDist q (rootMedialFarArc hp hr hproper x))
set_option maxHeartbeats 500000 in
theorem lowerSemicontinuous_rootFarArcScale {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) :
    LowerSemicontinuous (rootFarArcScale hp hr hproper q) :=
  ((continuous_infDist_pt Pᶜ).comp continuous_subtype_val).lowerSemicontinuous.inf
    (lowerSemicontinuous_rootFarArc_infDist hp hr hproper q)
set_option maxHeartbeats 500000 in
theorem exists_uniform_rootFarArcScale_on_compact {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane)
    {K : Set ↥(medialAxis P \ {root})} (hc : IsCompact K)
    (hq : ∀ x ∈ K, q ∉ rootMedialFarArc hp hr hproper x) :
    ∃ δ > 0, ∀ x ∈ K, δ ≤ rootFarArcScale hp hr hproper q x := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨1, zero_lt_one, by simp⟩
  obtain ⟨x, hx, hm⟩ := LowerSemicontinuousOn.exists_isMinOn hn hc
    ((lowerSemicontinuous_rootFarArcScale hp hr hproper q).lowerSemicontinuousOn K)
  obtain ⟨hF, hne⟩ := medialFarArc_compact_nonempty hp x.property.1
    (show root ∈ medialAxis P \ {x.val} from ⟨hr, fun h => x.property.2 h.symm⟩) hproper
  exact ⟨_, lt_min (clearance_pos hp.1 hproper x.property.1.1)
    ((hF.isClosed.notMem_iff_infDist_pos hne).mp (hq x hx)), fun _ hz => hm hz⟩
set_option maxHeartbeats 500000 in
theorem tendsto_rootFarArcScale_of_arrival {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {root})) {x : T} {y : ι → T}
    {a₀ b₀ v : Plane} (hv : ‖v‖ = 1) (hab : a₀ ≠ b₀)
    {a b d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto y L (𝓝 x))
    (ha : Tendsto a L (𝓝 a₀)) (hb : Tendsto b L (𝓝 b₀))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i).val.val ∧
      b i ∈ medialContacts P (y i).val.val)
    (hdir : ∀ᶠ i in L, 0 < k i ∧ (y i).val.val - x.val.val = k i • d i)
    (hbranch : ∀ᶠ i in L, (y i).val.val ∈
      connectedComponentIn (medialAxis P \ {x.val.val}) root)
    (q : Plane) :
    Tendsto (fun i => rootFarArcScale hp hroot hproper q (y i).val) L
      (𝓝 (rootFarArcScale hp hroot hproper q x.val)) := by
  let F (s : T) := rootMedialFarArc hp hroot hproper s.val
  have hy' := (continuous_subtype_val.tendsto x).comp hy
  have hyc := (continuous_subtype_val.tendsto x.val).comp hy'
  obtain ⟨hc, hn⟩ := medialFarArc_compact_nonempty hp x.val.property.1
    (show root ∈ medialAxis P \ {x.val.val} from ⟨hroot, fun h => x.val.property.2 h.symm⟩) hproper
  obtain ⟨w, hw, he⟩ := hc.exists_infDist_eq_dist hn q
  obtain ⟨z, hz, hzF⟩ := rootMedialFarArc_point_approximated_of_arrival hp hroot hproper
    (x := x.val) (y := fun i => (y i).val) hv hab hyc ha hb hd hcontact hdir hbranch hw
  have hdist : Tendsto (fun i => infDist q (F (y i))) L (𝓝 (infDist q (F x))) := by
    apply tendsto_order.mpr
    constructor
    · intro B hB
      exact hy' ((lowerSemicontinuous_rootFarArc_infDist hp hroot hproper q) x.val B hB)
    · intro B hB
      rw [show infDist q (F x) = dist q w from he] at hB
      have hlim : Tendsto (fun i => dist q (z i)) L (𝓝 (dist q w)) := tendsto_const_nhds.dist hz
      filter_upwards [hlim (Iio_mem_nhds hB), hzF] with i hi hiF
      exact (infDist_le_dist_of_mem hiF).trans_lt hi
  exact (((continuous_infDist_pt Pᶜ).tendsto x.val.val).comp hyc).min hdist
set_option maxHeartbeats 500000 in
theorem tendsto_rootFarArcScale_of_directed_sequence {P : Set Plane}
    (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {root})) {x : T} {y : ℕ → T}
    {v : Plane} (hv : ‖v‖ = 1) {d : ℕ → Plane} {k : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 v))
    (hdir : ∀ᶠ i in atTop, 0 < k i ∧ (y i).val.val - x.val.val = k i • d i)
    (hbranch : ∀ᶠ i in atTop, (y i).val.val ∈
      connectedComponentIn (medialAxis P \ {x.val.val}) root)
    (q : Plane) :
    Tendsto (fun i => rootFarArcScale hp hroot hproper q (y i).val) atTop
      (𝓝 (rootFarArcScale hp hroot hproper q x.val)) := by
  classical
  let M (t : T) := rootFarArcScale hp hroot hproper q t.val
  change Tendsto (M ∘ y) atTop (𝓝 (M x))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  have hbad : ∃ᶠ i in atTop, ε ≤ dist (M (y i)) (M x) := by
    apply (not_eventually.mp he).mono
    intro i hi
    exact not_lt.mp hi
  obtain ⟨ψ, hψ, hψbad⟩ := extraction_of_frequently_atTop hbad
  have hcontacts (n : ℕ) : ∃ a b, a ∈ medialContacts P (y (ψ n)).val.val ∧
      b ∈ medialContacts P (y (ψ n)).val.val ∧ a ≠ b := by
    obtain ⟨a, ha, b, hb, hne⟩ := (y (ψ n)).val.property.1.2
    exact ⟨a, b, ha, hb, hne⟩
  choose a b ha hb hab using hcontacts
  have hy' : Tendsto (fun i => (y (ψ i)).val.val) atTop (𝓝 x.val.val) :=
    ((continuous_subtype_val.comp continuous_subtype_val).tendsto x).comp
      (hy.comp hψ.tendsto_atTop)
  obtain ⟨a₀, b₀, φ, hφ, hab₀, ha₀, hb₀⟩ :=
    hp.exists_subseq_distinct_contact_limits x.val.property.1.1 hy' ha hb hab
  have hφψ : Tendsto (ψ ∘ φ) atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  have hlimit := tendsto_rootFarArcScale_of_arrival hp hroot hproper T
    (x := x) (y := y ∘ ψ ∘ φ) hv hab₀ (hy.comp hφψ) ha₀ hb₀ (hd.comp hφψ)
    (Filter.Eventually.of_forall (fun n => ⟨ha (φ n), hb (φ n)⟩))
    (hφψ hdir) (hφψ hbranch) q
  have hnear := Metric.tendsto_nhds.mp hlimit ε hε
  obtain ⟨n, hn⟩ := hnear.exists
  exact (hψbad (φ n)).not_gt hn
end
end Mo510489
end

-- === MOD: Mo510489.EmbeddedArcGraph ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
public structure EmbeddedArcGraph (K : Set Plane) where
  vertices : Finset Plane
  Edge : Type
  finite_edge : Finite Edge
  curve : Edge → Curve
  left : Edge → ℝ
  right : Edge → ℝ
  continuous_curve : ∀ j, Continuous (curve j)
  injective_curve : ∀ j, Function.Injective (curve j)
  left_lt_right : ∀ j, left j < right j
  left_mem : ∀ j, curve j (left j) ∈ vertices
  right_mem : ∀ j, curve j (right j) ∈ vertices
  interior_disjoint_vertices : ∀ j, Disjoint (curve j '' Ioo (left j) (right j)) (vertices : Set Plane)
  interior_pairwise_disjoint : Pairwise (fun i j =>
    Disjoint (curve i '' Ioo (left i) (right i)) (curve j '' Ioo (left j) (right j)))
  cover : K = (vertices : Set Plane) ∪ ⋃ j : Edge, curve j '' Icc (left j) (right j)
namespace EmbeddedArcGraph
variable {K : Set Plane} (E : EmbeddedArcGraph K)
public abbrev Vertex := ↥E.vertices
public def source (j : E.Edge) : E.Vertex := ⟨E.curve j (E.left j), E.left_mem j⟩
public def target (j : E.Edge) : E.Vertex := ⟨E.curve j (E.right j), E.right_mem j⟩
public def closedArc (j : E.Edge) : Set Plane := E.curve j '' Icc (E.left j) (E.right j)
public def openArc (j : E.Edge) : Set Plane := E.curve j '' Ioo (E.left j) (E.right j)
theorem source_ne_target (j : E.Edge) : E.source j ≠ E.target j := by
  intro h
  exact (E.left_lt_right j).ne (E.injective_curve j (congrArg Subtype.val h))
theorem closedArc_subset (j : E.Edge) : E.closedArc j ⊆ K := by
  intro x hx
  exact E.cover.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, hx⟩)
theorem vertices_subset : (E.vertices : Set Plane) ⊆ K := by
  intro x hx
  exact E.cover.symm ▸ Or.inl hx
theorem mem_closedArc_iff (j : E.Edge) (x : Plane) :
    x ∈ E.closedArc j ↔ x = (E.source j).val ∨ x = (E.target j).val ∨ x ∈ E.openArc j := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl (congrArg (E.curve j) h.symm)
    rcases lt_or_eq_of_le ht.2 with h' | h'
    · exact Or.inr (Or.inr ⟨t, ⟨h, h'⟩, rfl⟩)
    · exact Or.inr (Or.inl (congrArg (E.curve j) h'))
  · rintro (rfl | rfl | h)
    · exact mem_image_of_mem _ ⟨le_rfl, (E.left_lt_right j).le⟩
    · exact mem_image_of_mem _ ⟨(E.left_lt_right j).le, le_rfl⟩
    · exact image_mono Ioo_subset_Icc_self h
theorem openArc_disjoint_closedArc {i j : E.Edge} (hij : i ≠ j) :
    Disjoint (E.openArc i) (E.closedArc j) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases (E.mem_closedArc_iff j x).mp hy with h | h | h
  · exact disjoint_left.mp (E.interior_disjoint_vertices i) hx (h.symm ▸ E.left_mem j)
  · exact disjoint_left.mp (E.interior_disjoint_vertices i) hx (h.symm ▸ E.right_mem j)
  · exact disjoint_left.mp (E.interior_pairwise_disjoint hij) hx h
public def graph : SimpleGraph E.Vertex where
  Adj u v := ∃ j, (E.source j = u ∧ E.target j = v) ∨ (E.source j = v ∧ E.target j = u)
  symm := ⟨fun _ _ ⟨j, h⟩ => ⟨j, h.symm⟩⟩
  loopless := ⟨fun _ ⟨j, h⟩ => E.source_ne_target j (h.elim
    (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))⟩
theorem adj_endpoints (j : E.Edge) : E.graph.Adj (E.source j) (E.target j) :=
  ⟨j, Or.inl ⟨rfl, rfl⟩⟩
theorem exists_affinely_oriented_curve (j : E.Edge) {u v : E.Vertex}
    (h : (E.source j = u ∧ E.target j = v) ∨ (E.source j = v ∧ E.target j = u)) :
    ∃ f : Curve, Continuous f ∧ Function.Injective f ∧ f 0 = u.val ∧ f 1 = v.val ∧
      f '' Ioo 0 1 = E.openArc j ∧ f '' interval = E.closedArc j ∧
      ∃ s k : ℝ, ∀ t, f t = E.curve j (s + k * t) := by
  let a := E.left j
  let b := E.right j
  have hab : 0 < b - a := sub_pos.mpr (E.left_lt_right j)
  let g (t : ℝ) := a + (b - a) * t
  have hg : StrictMono g := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h hab) a
  have hgc : Continuous g := by unfold g; fun_prop
  have hga : g 0 = a := by simp [g]
  have hgb : g 1 = b := by dsimp [g]; ring
  have hs : Function.Surjective g := fun z => ⟨(z - a) / (b - a), by
    dsimp [g]; field_simp [hab.ne']; ring⟩
  let e := hg.orderIsoOfSurjective g hs
  have hIcc : g '' interval = Icc a b := by
    change e '' Icc 0 1 = Icc a b
    rw [e.image_Icc]
    exact congrArg₂ Icc hga hgb
  have hIoo : g '' Ioo 0 1 = Ioo a b := by
    change e '' Ioo 0 1 = Ioo a b
    rw [e.image_Ioo]
    exact congrArg₂ Ioo hga hgb
  let f := E.curve j ∘ g
  have hfc : Continuous f := (E.continuous_curve j).comp hgc
  have hfi : Function.Injective f := (E.injective_curve j).comp hg.injective
  have hf₀ : f 0 = (E.source j).val := congrArg (E.curve j) hga
  have hf₁ : f 1 = (E.target j).val := congrArg (E.curve j) hgb
  have hfo : f '' Ioo 0 1 = E.openArc j := by
    unfold f
    rw [image_comp, hIoo]
    rfl
  have hfk : f '' interval = E.closedArc j := by
    unfold f
    rw [image_comp, hIcc]
    rfl
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact ⟨f, hfc, hfi, h₀ ▸ hf₀, h₁ ▸ hf₁, hfo, hfk, a, b-a, fun _ => rfl⟩
  · let r (t : ℝ) := 1 - t
    have hc : Continuous r := continuous_const.sub continuous_id
    have hi : Function.Injective r := fun _ _ he => by dsimp [r] at he; linarith
    have hoop : r '' Ioo 0 1 = Ioo 0 1 := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by dsimp [r]; linarith [hs.2], by dsimp [r]; linarith [hs.1]⟩
      · intro ht
        exact ⟨r t, ⟨by dsimp [r]; linarith [ht.2], by dsimp [r]; linarith [ht.1]⟩, by simp [r]⟩
    have hcl : r '' interval = interval := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by dsimp [r]; linarith [hs.2], by dsimp [r]; linarith [hs.1]⟩
      · intro ht
        exact ⟨r t, ⟨by dsimp [r]; linarith [ht.2], by dsimp [r]; linarith [ht.1]⟩, by simp [r]⟩
    refine ⟨f ∘ r, hfc.comp hc, hfi.comp hi, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [r, h₁] using hf₁
    · simpa [r, h₀] using hf₀
    · rw [image_comp, hoop, hfo]
    · rw [image_comp, hcl, hfk]
    · refine ⟨b, a-b, fun t => ?_⟩
      change E.curve j (a+(b-a)*(1-t)) = _
      congr 1
      ring
theorem exists_oriented_curve (j : E.Edge) {u v : E.Vertex}
    (h : (E.source j = u ∧ E.target j = v) ∨ (E.source j = v ∧ E.target j = u)) :
    ∃ f : Curve, Continuous f ∧ Function.Injective f ∧ f 0 = u.val ∧ f 1 = v.val ∧
      f '' Ioo 0 1 = E.openArc j ∧ f '' interval = E.closedArc j := by
  obtain ⟨f,hc,hi,h₀,h₁,ho,hcl,_⟩ := E.exists_affinely_oriented_curve j h
  exact ⟨f,hc,hi,h₀,h₁,ho,hcl⟩
theorem exists_sphereHomeomorph_of_cyclic_edges {n : ℕ} (hn : 0 < n)
    (v : Fin (n + 1) → E.Vertex) (j : Fin n → E.Edge) (hloop : v 0 = v (Fin.last n))
    (hv : Function.Injective (v ∘ Fin.castSucc)) (hj : Function.Injective j)
    (horient : ∀ i, (E.source (j i) = v i.castSucc ∧ E.target (j i) = v i.succ) ∨
      (E.source (j i) = v i.succ ∧ E.target (j i) = v i.castSucc)) :
    ∃ C ⊆ K, Nonempty ((sphere (0 : Plane) 1) ≃ₜ C) := by
  choose f hc hfi h₀ h₁ hopen hclosed using fun i => E.exists_oriented_curve (j i) (horient i)
  let vv (i : Fin (n + 1)) := (v i).val
  have hvv : Function.Injective (vv ∘ Fin.castSucc) := fun _ _ h => hv (Subtype.ext h)
  have hdis (a b : Fin n) (hab : a ≠ b) : Disjoint (f a '' Ioo 0 1) (f b '' interval) := by
    rw [hopen, hclosed]
    exact E.openArc_disjoint_closedArc (fun h => hab (hj h))
  obtain ⟨γ, _, _, _, _, hγ, hinj, he, _, _, himg⟩ :=
    exists_cyclicArc_parametrization hn vv f h₀ h₁ hc hfi (congrArg Subtype.val hloop) hvv hdis
  refine ⟨γ '' interval, ?_, ⟨(planeUnitSphereHomeomorph.trans
    (AddCircle.homeomorphCircle one_ne_zero).symm).trans (simpleLoopHomeomorph hγ hinj he)⟩⟩
  rw [himg]
  exact iUnion_subset fun i => hclosed i ▸ E.closedArc_subset (j i)
theorem edge_eq_of_same_endpoints
    (hK : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C)) {i j : E.Edge}
    (h : (E.source i = E.source j ∧ E.target i = E.target j) ∨
      (E.source i = E.target j ∧ E.target i = E.source j)) : i = j := by
  by_contra hij
  let v : Fin 3 → E.Vertex := ![E.source i, E.target i, E.source i]
  let e : Fin 2 → E.Edge := ![i, j]
  have hv : Function.Injective (v ∘ Fin.castSucc) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [v, E.source_ne_target i, (E.source_ne_target i).symm]
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have hor (a : Fin 2) : (E.source (e a) = v a.castSucc ∧ E.target (e a) = v a.succ) ∨
      (E.source (e a) = v a.succ ∧ E.target (e a) = v a.castSucc) := by
    fin_cases a
    · exact Or.inl ⟨rfl, rfl⟩
    · exact h.elim (fun h' => Or.inr ⟨h'.1.symm, h'.2.symm⟩)
        (fun h' => Or.inl ⟨h'.2.symm, h'.1.symm⟩)
  obtain ⟨C, hC, ⟨f⟩⟩ := E.exists_sphereHomeomorph_of_cyclic_edges (by decide) v e rfl hv he hor
  exact (hK C hC).false f
theorem graph_isAcyclic (hK : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C)) :
    E.graph.IsAcyclic := by
  intro u p hp
  let v (i : Fin (p.length + 1)) := p.getVert i.val
  have hv : Function.Injective (v ∘ Fin.castSucc) := by
    intro i j he
    apply Fin.ext
    exact hp.getVert_injOn' (by simpa using Nat.le_sub_one_of_lt i.isLt)
      (by simpa using Nat.le_sub_one_of_lt j.isLt) he
  have hadj (i : Fin p.length) := p.adj_getVert_succ i.isLt
  change ∀ i : Fin p.length, ∃ j, (E.source j = v i.castSucc ∧ E.target j = v i.succ) ∨
    (E.source j = v i.succ ∧ E.target j = v i.castSucc) at hadj
  choose j hj using hadj
  have hpair (i : Fin p.length) : s(v i.castSucc, v i.succ) = s(E.source (j i), E.target (j i)) := by
    rcases hj i with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, Sym2.eq_swap]
  have hinj : Function.Injective j := by
    intro i l he
    apply Fin.ext
    have h := (hpair i).trans ((congrArg (fun j => s(E.source j, E.target j)) he).trans (hpair l).symm)
    have hi : i.val < p.edges.length := by simp
    have hl : l.val < p.edges.length := by simp
    have hedge : p.edges[i.val] = p.edges[l.val] := by
      rw [SimpleGraph.Walk.getElem_edges hi, SimpleGraph.Walk.getElem_edges hl]
      exact h
    have heq : (⟨i.val, hi⟩ : Fin p.edges.length) = ⟨l.val, hl⟩ :=
      (List.nodup_iff_injective_getElem.mp hp.isTrail.edges_nodup) hedge
    exact congrArg (fun t : Fin p.edges.length => t.val) heq
  have hloop : v 0 = v (Fin.last p.length) := by simp [v]
  obtain ⟨C, hC, ⟨f⟩⟩ := E.exists_sphereHomeomorph_of_cyclic_edges
    (Nat.zero_lt_of_lt hp.three_le_length) v j hloop hv hinj hj
  exact (hK C hC).false f
private def side (B : Set E.Vertex) : Set Plane :=
  Subtype.val '' B ∪ ⋃ j : {j : E.Edge // E.source j ∈ B}, E.closedArc j.val
private theorem isClosed_side (B : Set E.Vertex) : IsClosed (E.side B) := by
  have := E.finite_edge
  exact ((toFinite B).image Subtype.val).isClosed.union
    (isClosed_iUnion_of_finite fun j => (isCompact_Icc.image (E.continuous_curve j.val)).isClosed)
private theorem vertex_mem_side_iff (B : Set E.Vertex)
    (hB : ∀ j, E.source j ∈ B ↔ E.target j ∈ B) (v : E.Vertex) : v.val ∈ E.side B ↔ v ∈ B := by
  constructor
  · rintro (⟨w, hw, he⟩ | h)
    · exact Subtype.ext he ▸ hw
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    rcases (E.mem_closedArc_iff j.val v.val).mp hj with he | he | he
    · exact (Subtype.ext he : v = E.source j.val).symm ▸ j.property
    · exact (Subtype.ext he : v = E.target j.val).symm ▸ (hB j.val).mp j.property
    · exact (disjoint_left.mp (E.interior_disjoint_vertices j.val) he v.property).elim
  · exact fun h => Or.inl (mem_image_of_mem Subtype.val h)
private theorem disjoint_sides (B : Set E.Vertex)
    (hB : ∀ j, E.source j ∈ B ↔ E.target j ∈ B) : Disjoint (E.side B) (E.side Bᶜ) := by
  have hc (j : E.Edge) : E.source j ∈ Bᶜ ↔ E.target j ∈ Bᶜ := not_congr (hB j)
  apply disjoint_left.mpr
  intro x hx hx'
  by_cases hv : x ∈ E.vertices
  · let v : E.Vertex := ⟨x, hv⟩
    exact (E.vertex_mem_side_iff Bᶜ hc v).mp hx' ((E.vertex_mem_side_iff B hB v).mp hx)
  · have harc (B' : Set E.Vertex) (h : x ∈ E.side B') : ∃ j : {j : E.Edge // E.source j ∈ B'}, x ∈ E.openArc j.val := by
      rcases h with ⟨v, _, rfl⟩ | h
      · exact (hv v.property).elim
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      rcases (E.mem_closedArc_iff j.val x).mp hj with he | he | he
      · exact (hv (he.symm ▸ E.left_mem j.val)).elim
      · exact (hv (he.symm ▸ E.right_mem j.val)).elim
      · exact ⟨j, he⟩
    obtain ⟨i, hi⟩ := harc B hx
    obtain ⟨j, hj⟩ := harc Bᶜ hx'
    have hne : i.val ≠ j.val := fun he => j.property (he ▸ i.property)
    exact disjoint_left.mp (E.interior_pairwise_disjoint hne) hi hj
private theorem subset_union_sides (B : Set E.Vertex) : K ⊆ E.side B ∪ E.side Bᶜ := by
  intro x hx
  rw [E.cover] at hx
  rcases hx with hx | hx
  · let v : E.Vertex := ⟨x, hx⟩
    by_cases h : v ∈ B
    · exact Or.inl (Or.inl (mem_image_of_mem Subtype.val h))
    · exact Or.inr (Or.inl (mem_image_of_mem Subtype.val (show v ∈ Bᶜ from h)))
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases h : E.source j ∈ B
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩))
theorem graph_connected (hK : IsConnected K) : E.graph.Connected := by
  obtain ⟨x, hx⟩ := hK.nonempty
  have hv : Nonempty E.Vertex := by
    rw [E.cover] at hx
    rcases hx with hx | hx
    · exact ⟨⟨x, hx⟩⟩
    · obtain ⟨j, _⟩ := mem_iUnion.mp hx
      exact ⟨E.source j⟩
  let _ : Nonempty E.Vertex := hv
  refine SimpleGraph.Connected.mk ?_
  intro u v
  by_contra hn
  let B : Set E.Vertex := {w | E.graph.Reachable u w}
  have hB (j : E.Edge) : E.source j ∈ B ↔ E.target j ∈ B := by
    have h := (E.adj_endpoints j).reachable
    exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
  let L := E.side B
  let R := E.side Bᶜ
  have hdis := E.disjoint_sides B hB
  have hu : u.val ∈ K := E.vertices_subset u.property
  have hv' : v.val ∈ K := E.vertices_subset v.property
  have huL : u.val ∈ L := Or.inl (mem_image_of_mem _ (show u ∈ B from SimpleGraph.Reachable.refl u))
  have hvR : v.val ∈ R := Or.inl (mem_image_of_mem _ (show v ∈ Bᶜ from hn))
  have hcover : K ⊆ Lᶜ ∪ Rᶜ := by
    intro y _
    by_cases hy : y ∈ L
    · exact Or.inr (fun hr => disjoint_left.mp hdis hy hr)
    · exact Or.inl hy
  obtain ⟨y, hy, hyL, hyR⟩ := hK.isPreconnected Lᶜ Rᶜ
    (E.isClosed_side B).isOpen_compl (E.isClosed_side Bᶜ).isOpen_compl hcover
    ⟨v.val, hv', fun h => disjoint_left.mp hdis h hvR⟩
    ⟨u.val, hu, fun h => disjoint_left.mp hdis huL h⟩
  exact (E.subset_union_sides B hy).elim hyL hyR
theorem graph_isTree (hconn : IsConnected K)
    (hK : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C)) : E.graph.IsTree :=
  ⟨E.graph_connected hconn, E.graph_isAcyclic hK⟩
public def walkImage {u v : E.Vertex} (p : E.graph.Walk u v) : Set Plane :=
  Subtype.val '' {w | w ∈ p.support} ∪
    ⋃ j : {j : E.Edge // s(E.source j, E.target j) ∈ p.edges}, E.closedArc j.val
theorem isCompact_walkImage {u v : E.Vertex} (p : E.graph.Walk u v) : IsCompact (E.walkImage p) := by
  have := E.finite_edge
  exact ((toFinite _).image Subtype.val).isCompact.union
    (isCompact_iUnion fun j => isCompact_Icc.image (E.continuous_curve j.val))
theorem vertex_mem_walkImage {u v w : E.Vertex} {p : E.graph.Walk u v} (h : w ∈ p.support) :
    w.val ∈ E.walkImage p := Or.inl (mem_image_of_mem Subtype.val h)
private theorem closedArc_endpoints (j : E.Edge) {u v : E.Vertex}
    (h : s(E.source j, E.target j) = s(u, v)) : u.val ∈ E.closedArc j ∧ v.val ∈ E.closedArc j := by
  have hs := (E.mem_closedArc_iff j (E.source j).val).mpr (Or.inl rfl)
  have ht := (E.mem_closedArc_iff j (E.target j).val).mpr (Or.inr (Or.inl rfl))
  rcases Sym2.eq_iff.mp h with h | h
  · exact ⟨h.1 ▸ hs, h.2 ▸ ht⟩
  · exact ⟨h.2 ▸ ht, h.1 ▸ hs⟩
theorem isPathConnected_walkImage {u v : E.Vertex} (p : E.graph.Walk u v) :
    IsPathConnected (E.walkImage p) := by
  refine ⟨v.val, E.vertex_mem_walkImage p.end_mem_support, ?_⟩
  induction p with
  | nil =>
    rintro x (⟨w, hw, rfl⟩ | hx)
    · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst w
      exact JoinedIn.refl (E.vertex_mem_walkImage (by simp))
    · obtain ⟨j, _⟩ := mem_iUnion.mp hx
      exact (List.not_mem_nil j.property).elim
  | @cons a b _ hab p ih =>
    have hsub : E.walkImage p ⊆ E.walkImage (p.cons hab) := by
      rintro x (⟨w, hw, rfl⟩ | hx)
      · exact E.vertex_mem_walkImage (List.mem_cons_of_mem _ hw)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨⟨j.val, List.mem_cons_of_mem _ j.property⟩, hj⟩)
    have hb := (ih (E.vertex_mem_walkImage p.start_mem_support)).mono hsub
    have hjoin (j : E.Edge) (hj : s(E.source j, E.target j) = s(a, b)) {x : Plane}
        (hx : x ∈ E.closedArc j) : JoinedIn (E.walkImage (p.cons hab)) b.val x := by
      have harc : IsPathConnected (E.closedArc j) :=
        ((convex_Icc _ _).isPathConnected ⟨E.left j, le_rfl, (E.left_lt_right j).le⟩).image
          (E.continuous_curve j)
      apply (harc.joinedIn b.val (E.closedArc_endpoints j hj).2 x hx).mono
      intro y hy
      exact Or.inr (mem_iUnion.mpr ⟨⟨j, by simp [hj]⟩, hy⟩)
    rintro x (⟨w, hw, rfl⟩ | hx)
    · rcases List.mem_cons.mp hw with hw' | hw
      · subst w
        obtain ⟨j, hj⟩ := hab
        have he : s(E.source j, E.target j) = s(a, b) := Sym2.eq_iff.mpr hj
        exact hb.trans (hjoin j he (E.closedArc_endpoints j he).1)
      · exact (ih (E.vertex_mem_walkImage hw)).mono hsub
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      rcases List.mem_cons.mp j.property with he | he
      · exact hb.trans (hjoin j.val he hj)
      · exact (ih (Or.inr (mem_iUnion.mpr ⟨⟨j.val, he⟩, hj⟩))).mono hsub
end EmbeddedArcGraph
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisBoundary ===
section
namespace Mo510489
open Set Filter Metric
open scoped Topology InnerProductSpace
open OMA.S_mo_510489
noncomputable section
theorem eventually_medialContacts_incident {P : Set Plane} (ho : IsOpen P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ frontier P) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ medialContacts P y, ∃ i : Fin m,
      x ∈ segment ℝ (v i.castSucc) (v i.succ) ∧ z = closestOnEdge y (v i.castSucc) (v i.succ) := by
  let edge (i : Fin m) := segment ℝ (v i.castSucc) (v i.succ)
  let p (i : Fin m) (y : Plane) := closestOnEdge y (v i.castSucc) (v i.succ)
  have hx' : x ∈ Pᶜ := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hx h
  have hzero : clearance P x = 0 := infDist_zero_of_mem hx'
  have he (i : Fin m) : ∀ᶠ y in 𝓝 x, dist y (p i y) = clearance P y → x ∈ edge i := by
    by_cases h : x ∈ edge i
    · exact Eventually.of_forall fun _ _ => h
    · have hi : dist x (p i x) ≠ clearance P x := by
        rw [hzero, dist_ne_zero]
        exact fun he => h (he.symm ▸ closestOnEdge_mem x (v i.castSucc) (v i.succ))
      have hc : IsClosed {y | dist y (p i y) = clearance P y} :=
        isClosed_eq (continuous_id.dist (continuous_closestOnEdge _ _)) (continuous_infDist_pt Pᶜ)
      have hh : ∀ᶠ y in 𝓝 x, y ∈ {y | dist y (p i y) = clearance P y}ᶜ :=
        hc.isOpen_compl.mem_nhds hi
      exact hh.mono fun _ hy he => (hy he).elim
  filter_upwards [eventually_all.mpr he] with y hy z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hz.1)
  have hz' : z = p i y := medialContact_eq_closestOnEdge ho hz
    (fun _ hw => hF.symm ▸ mem_iUnion.mpr ⟨i, hw⟩) hi
  have hd : dist y (p i y) = clearance P y := by
    rw [← hz', dist_comm]
    exact mem_sphere.mp hz.2
  exact ⟨i, hy i hd, hz'⟩
theorem notMem_closure_medialAxis_of_openSide {P : Set Plane} (ho : IsOpen P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    (hdis : ∀ i j : Fin m, i ≠ j →
      Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ)))
    {i : Fin m} {x : Plane} (hx : x ∈ openSegment ℝ (v i.castSucc) (v i.succ)) :
    x ∉ closure (medialAxis P) := by
  have hxF : x ∈ frontier P := hF.symm ▸ mem_iUnion.mpr ⟨i, openSegment_subset_segment ℝ _ _ hx⟩
  have he := eventually_medialContacts_incident ho hF hxF
  rw [mem_closure_iff_frequently, Filter.Frequently, not_not]
  filter_upwards [he] with y hy hyaxis
  obtain ⟨_, a, ha, b, hb, hab⟩ := hyaxis
  obtain ⟨j, hj, haj⟩ := hy a ha
  obtain ⟨k, hk, hbk⟩ := hy b hb
  have hj' : i = j := by by_contra h; exact disjoint_left.mp (hdis i j h) hx hj
  have hk' : i = k := by by_contra h; exact disjoint_left.mp (hdis i k h) hx hk
  subst j
  subst k
  exact hab (haj.trans hbk.symm)
theorem JordanPolygon.exists_medialAxis_boundary_vertex_cover {P : Set Plane} (hp : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane),
      frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ) ∧
      closure (medialAxis P) \ P ⊆ range v := by
  obtain ⟨m, v, _, _, hF, _, hdis⟩ := hp.exists_indexed_frontier
  refine ⟨m, v, hF, ?_⟩
  intro x hx
  have hxF : x ∈ frontier P := by
    rw [frontier, hp.1.interior_eq]
    exact ⟨closure_mono (fun _ hy => hy.1) hx.1, hx.2⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hxF)
  rw [← insert_endpoints_openSegment] at hi
  rcases hi with hi | hi | hi
  · exact ⟨i.castSucc, hi.symm⟩
  · exact ⟨i.succ, hi.symm⟩
  · exact (notMem_closure_medialAxis_of_openSide hp.1 hF hdis hi hx.1).elim
private theorem continuous_edgeProjectionParam (a b : Plane) :
    Continuous (fun y => edgeProjectionParam y a b) := by
  unfold edgeProjectionParam
  fun_prop
private theorem edgeProjectionParam_pos_of_ne_start {y x a : Plane}
    (h : closestOnEdge y x a ≠ x) : 0 < edgeProjectionParam y x a := by
  by_contra! hp
  apply h
  simp [closestOnEdge, min_eq_right (hp.trans zero_le_one), max_eq_left hp]
theorem exists_positiveRay_of_medialAxis_two_incident_sides {P : Set Plane}
    (ho : IsOpen P) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x a b : Plane} (hxa : x ≠ a) (hxb : x ≠ b)
    (haF : segment ℝ x a ⊆ frontier P) (hbF : segment ℝ x b ⊆ frontier P)
    (hside : ∀ i : Fin m, x ∈ segment ℝ (v i.castSucc) (v i.succ) →
      segment ℝ (v i.castSucc) (v i.succ) ⊆ segment ℝ x a ∨
      segment ℝ (v i.castSucc) (v i.succ) ⊆ segment ℝ x b)
    (hdir : ‖a - x‖⁻¹ • (a - x) ≠ ‖b - x‖⁻¹ • (b - x))
    (hx : x ∈ closure (medialAxis P)) :
    ∃ d : Plane, d ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ medialAxis P →
      ∃ t : ℝ, 0 < t ∧ y = x + t • d := by
  let u : Plane := ‖a - x‖⁻¹ • (a - x)
  let w : Plane := ‖b - x‖⁻¹ • (b - x)
  have hu : 0 < ‖a - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa.symm)
  have hw : 0 < ‖b - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxb.symm)
  have hxF := haF (left_mem_segment ℝ x a)
  have hcontact : ∀ᶠ y in 𝓝 x, ∀ z ∈ medialContacts P y,
      z = closestOnEdge y x a ∨ z = closestOnEdge y x b := by
    filter_upwards [eventually_medialContacts_incident ho hF hxF] with y hy z hz
    obtain ⟨i, hi, rfl⟩ := hy z hz
    rcases hside i hi with hs | hs
    · exact Or.inl (medialContact_eq_closestOnEdge ho hz haF (hs (closestOnEdge_mem _ _ _)))
    · exact Or.inr (medialContact_eq_closestOnEdge ho hz hbF (hs (closestOnEdge_mem _ _ _)))
  have hsmall (c : Plane) : ∀ᶠ y in 𝓝 x, edgeProjectionParam y x c < 1 := by
    apply (continuous_edgeProjectionParam x c).continuousAt.eventually_lt continuousAt_const
    simp [edgeProjectionParam]
  have heq : ∀ᶠ y in 𝓝 x, y ∈ medialAxis P →
      ⟪y - x, u - w⟫_ℝ = 0 ∧ 0 < ⟪y - x, u⟫_ℝ := by
    filter_upwards [hcontact, hsmall a, hsmall b] with y hcon hsa hsb hy
    let p := closestOnEdge y x a
    let q := closestOnEdge y x b
    have htwo : p ∈ medialContacts P y ∧ q ∈ medialContacts P y ∧ p ≠ q := by
      obtain ⟨_, l, hl, r, hr, hlr⟩ := hy
      rcases hcon l hl with h | h <;> rcases hcon r hr with h' | h' <;>
        (rw [h, h'] at hlr; rw [h] at hl; rw [h'] at hr)
      · exact (hlr rfl).elim
      · exact ⟨hl, hr, hlr⟩
      · exact ⟨hr, hl, hlr.symm⟩
      · exact (hlr rfl).elim
    have hd : dist y p = dist y q := by
      rw [dist_comm y p, dist_comm y q, mem_sphere.mp htwo.1.2, mem_sphere.mp htwo.2.1.2]
    have hp : p ≠ x := by
      intro h
      have hlt := dist_closestOnEdge_lt (left_mem_segment ℝ x b)
        (show x ≠ q from fun he => htwo.2.2 (h.trans he))
      exact hlt.not_ge ((congrArg (dist y) h.symm).trans hd).le
    have hq : q ≠ x := by
      intro h
      have hlt := dist_closestOnEdge_lt (left_mem_segment ℝ x a)
        (show x ≠ p from fun he => htwo.2.2 (he.symm.trans h.symm))
      exact hlt.not_ge ((congrArg (dist y) h.symm).trans hd.symm).le
    have hpa := edgeProjectionParam_pos_of_ne_start hp
    have hpb := edgeProjectionParam_pos_of_ne_start hq
    have hda := dist_closestOnEdge_sq y x a
    have hdb := dist_closestOnEdge_sq y x b
    rw [if_neg (not_le.mpr hpa), if_neg (not_le.mpr hsa)] at hda
    rw [if_neg (not_le.mpr hpb), if_neg (not_le.mpr hsb)] at hdb
    have hsq : ⟪y - x, u⟫_ℝ ^ 2 = ⟪y - x, w⟫_ℝ ^ 2 := by
      change dist y p ^ 2 = _ at hda
      change dist y q ^ 2 = _ at hdb
      rw [hd, hdb] at hda
      dsimp [u, w]
      rw [real_inner_smul_right, real_inner_smul_right, mul_pow, mul_pow, inv_pow, inv_pow,
        ← div_eq_inv_mul, ← div_eq_inv_mul]
      linarith only [hda]
    have hpos (c : Plane) (hc : 0 < ‖c - x‖) (h : 0 < edgeProjectionParam y x c) :
        0 < ⟪y - x, ‖c - x‖⁻¹ • (c - x)⟫_ℝ := by
      rw [edgeProjectionParam, div_pos_iff_of_pos_right (sq_pos_of_pos hc)] at h
      rw [real_inner_smul_right]
      exact mul_pos (inv_pos.mpr hc) h
    have hpu := hpos a hu hpa
    have hpw := hpos b hw hpb
    exact ⟨by rw [inner_sub_right, (sq_eq_sq₀ hpu.le hpw.le).mp hsq, sub_self], hpu⟩
  obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually heq).exists
  obtain ⟨hyeq, hypos⟩ := hy' hy
  let d := y - x
  have hd : d ≠ 0 := by intro h; change 0 < ⟪d, u⟫_ℝ at hypos; simp [h] at hypos
  refine ⟨d, hd, heq.mono ?_⟩
  intro z hz hzM
  obtain ⟨hzeq, hzpos⟩ := hz hzM
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  have hspan : z - x ∈ Submodule.span ℝ ({d} : Set Plane) :=
    Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (sub_ne_zero.mpr hdir) hd (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hspan
  rw [← ht, real_inner_smul_left] at hzpos
  exact ⟨t, pos_of_mul_pos_left hzpos hypos.le, by rw [ht]; abel⟩
private theorem distinct_directions_of_disjoint_sides {x a b : Plane} (hxa : x ≠ a) (hxb : x ≠ b)
    (hd : Disjoint (openSegment ℝ x a) (segment ℝ x b)) :
    ‖a - x‖⁻¹ • (a - x) ≠ ‖b - x‖⁻¹ • (b - x) := by
  intro he
  have ha : 0 < ‖a - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa.symm)
  have hb : 0 < ‖b - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxb.symm)
  let r := min ‖a - x‖ ‖b - x‖ / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  have ha' : r < ‖a - x‖ := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
  have hb' : r < ‖b - x‖ := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
  have hm (c : Plane) (hc : 0 < ‖c - x‖) (hrc : r < ‖c - x‖) :
      r • (‖c - x‖⁻¹ • (c - x)) + x ∈ openSegment ℝ x c := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨r / ‖c - x‖, ⟨div_pos hr hc, (div_lt_one hc).mpr hrc⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', smul_smul, div_eq_mul_inv]
  exact disjoint_left.mp hd (hm a ha ha') (openSegment_subset_segment ℝ _ _ (he.symm ▸ hm b hb hb'))
theorem JordanPolygon.exists_positiveRay_of_medialAxis_boundary {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ closure (medialAxis P)) (hxP : x ∉ P) :
    ∃ d : Plane, d ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ medialAxis P →
      ∃ t : ℝ, 0 < t ∧ y = x + t • d := by
  obtain ⟨m, v, hm, hcycle, hF, hne, hdis, hstart⟩ := hp.exists_indexed_frontier_with_distinct_vertices
  have hxF : x ∈ frontier P := by
    rw [frontier, hp.1.interior_eq]
    exact ⟨closure_mono (fun _ hy => hy.1) hx, hxP⟩
  have hendpoints (i : Fin m) (hi : x ∈ segment ℝ (v i.castSucc) (v i.succ)) :
      x = v i.castSucc ∨ x = v i.succ := by
    rw [← insert_endpoints_openSegment] at hi
    rcases hi with hi | hi | hi
    · exact Or.inl hi
    · exact Or.inr hi
    · exact (notMem_closure_medialAxis_of_openSide hp.1 hF hdis hi hx).elim
  let zero : Fin m := ⟨0, by omega⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  have hz : zero.castSucc = 0 := Fin.ext rfl
  have hl : last.succ = Fin.last m := Fin.ext (by simp [last]; omega)
  have hend : Function.Injective (fun i : Fin m => v i.succ) := by
    intro i j he
    change v i.succ = v j.succ at he
    rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨i', hi⟩ | hi <;>
      rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨j', hj⟩ | hj
    · rw [hi, hj] at he
      exact Fin.succ_injective _ (hi.trans (congrArg Fin.castSucc (hstart he)) |>.trans hj.symm)
    · rw [hi, hj, ← hcycle, ← hz] at he
      exact (Fin.succ_ne_zero i (hi.trans (congrArg Fin.castSucc (hstart he)) |>.trans hz)).elim
    · rw [hi, hj, ← hcycle, ← hz] at he
      exact (Fin.succ_ne_zero j (hj.trans (congrArg Fin.castSucc (hstart he.symm)) |>.trans hz)).elim
    · exact Fin.succ_injective _ (hi.trans hj.symm)
  have hconvert (k : Fin (m + 1)) :
      (∃ i : Fin m, v k = v i.castSucc) ∧ (∃ j : Fin m, v k = v j.succ) := by
    constructor
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | hk
      · exact ⟨i, rfl⟩
      · exact ⟨zero, by rw [hk, ← hcycle, hz]⟩
    · by_cases hk : k = 0
      · exact ⟨last, by rw [hk, hl, hcycle]⟩
      · have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun he => hk (Fin.ext he))
        let j : Fin m := ⟨k.val - 1, by have := k.isLt; omega⟩
        exact ⟨j, congrArg v (Fin.ext (by simp [j]; omega))⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hF ▸ hxF)
  obtain ⟨⟨i, hxi⟩, ⟨j, hxj⟩⟩ : (∃ i : Fin m, x = v i.castSucc) ∧ (∃ j : Fin m, x = v j.succ) := by
    rcases hendpoints k hk with he | he
    · exact he.symm ▸ hconvert k.castSucc
    · exact he.symm ▸ hconvert k.succ
  let a := v i.succ
  let b := v j.castSucc
  have hij : i ≠ j := by
    rintro rfl
    exact hne i (hxi.symm.trans hxj)
  have hxa : x ≠ a := hxi.symm ▸ hne i
  have hxb : x ≠ b := hxj.symm ▸ (hne j).symm
  have haF : segment ℝ x a ⊆ frontier P := by
    intro z hz'
    exact hF.symm ▸ mem_iUnion.mpr ⟨i, hxi ▸ hz'⟩
  have hbF : segment ℝ x b ⊆ frontier P := by
    intro z hz'
    rw [segment_symm] at hz'
    exact hF.symm ▸ mem_iUnion.mpr ⟨j, hxj ▸ hz'⟩
  refine exists_positiveRay_of_medialAxis_two_incident_sides hp.1 hF hxa hxb haF hbF ?_ ?_ hx
  · intro l hxl
    rcases hendpoints l hxl with he | he
    · have hli : l = i := hstart (he.symm.trans hxi)
      subst l
      exact Or.inl (by rw [hxi])
    · have hlj : l = j := hend (he.symm.trans hxj)
      subst l
      exact Or.inr (by rw [hxj, segment_symm])
  · apply distinct_directions_of_disjoint_sides hxa hxb
    rw [show openSegment ℝ x a = openSegment ℝ (v i.castSucc) (v i.succ) from hxi ▸ rfl,
      show segment ℝ x b = segment ℝ (v j.castSucc) (v j.succ) from by rw [hxj, segment_symm]]
    exact hdis i j hij
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisComplement ===
section
namespace Mo510489
open Set Metric
open scoped Topology
open OMA.S_mo_510489
noncomputable section
theorem notMem_medialAxis_lineMap_of_medialContact {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x a : Plane} (hx : x ∈ P) (ha : a ∈ medialContacts P x)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : AffineMap.lineMap x a t ∉ medialAxis P := by
  let y : Plane := AffineMap.lineMap x a t
  have hax : a ≠ x := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha.1 (he ▸ hx)
  have ha' : a ∈ Pᶜ := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha.1 h
  have hd : dist x a = clearance P x := (dist_comm _ _).trans (mem_sphere.mp ha.2)
  have hdy : dist y x = t * clearance P x := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht.1, hd]
  have hady : dist y a = (1 - t) * clearance P x := by
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2), hd]
  have hsub : ball y (clearance P y) ⊆ ball x (clearance P x) := by
    apply ball_subset_ball'
    have h := infDist_le_dist_of_mem (x := y) ha'
    change clearance P y ≤ dist y a at h
    rw [hady] at h
    rw [hdy]
    linarith
  intro hy
  have he := (medialAxis_ball_maximal ho hproper hy hsub (ball_clearance_subset P x)).1
  exact ht.1.ne' ((AffineMap.lineMap_injective ℝ hax.symm) (he.symm.trans (AffineMap.lineMap_apply_zero x a).symm))
theorem interior_medialAxis_eq_empty {P : Set Plane} (ho : IsOpen P) (hproper : P ≠ univ) :
    interior (medialAxis P) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxM := interior_subset hx
  obtain ⟨hP, a, ha, _⟩ := hxM
  have hc : ContinuousAt (AffineMap.lineMap x a : ℝ → Plane) 0 :=
    (lipschitzWith_lineMap (𝕜 := ℝ) x a).continuous.continuousAt
  have he : (AffineMap.lineMap x a : ℝ → Plane) ⁻¹' interior (medialAxis P) ∈ 𝓝 (0 : ℝ) :=
    hc.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa using hx))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  let t := min ε 1 / 2
  have ht : 0 < t := half_pos (lt_min hε zero_lt_one)
  have ht' := half_lt_self (lt_min hε zero_lt_one)
  have ht_ball : t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact ht'.trans_le (min_le_left _ _)
  exact notMem_medialAxis_lineMap_of_medialContact ho hproper hP ha
    ⟨ht, ht'.trans_le (min_le_right _ _)⟩ (interior_subset (hball ht_ball))
theorem isPathConnected_compl_medialAxis {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) (hP : IsPathConnected Pᶜ) : IsPathConnected (medialAxis P)ᶜ := by
  obtain ⟨a₀, ha₀, hpaths⟩ := hP
  have hsub : Pᶜ ⊆ (medialAxis P)ᶜ := fun _ hz hM => hz hM.1
  refine ⟨a₀, hsub ha₀, ?_⟩
  intro x hx
  by_cases hxP : x ∈ P
  · obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hxP
    have ha' : a ∈ Pᶜ := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha.1 h
    have hxa : JoinedIn (medialAxis P)ᶜ x a := by
      let f : ℝ → Plane := AffineMap.lineMap x a
      refine ⟨⟨⟨fun t => f t, (lipschitzWith_lineMap (𝕜 := ℝ) x a).continuous.comp continuous_subtype_val⟩,
        by simp [f], by simp [f]⟩, ?_⟩
      intro t
      rcases eq_or_lt_of_le t.property.1 with ht | ht
      · change f t.val ∈ (medialAxis P)ᶜ
        simpa [← ht, f] using hx
      rcases lt_or_eq_of_le t.property.2 with ht' | ht'
      · exact notMem_medialAxis_lineMap_of_medialContact ho hproper hxP ha ⟨ht, ht'⟩
      · change f t.val ∈ (medialAxis P)ᶜ
        simpa [ht', f] using hsub ha'
    exact ((hpaths ha').mono hsub).trans hxa.symm
  · exact (hpaths hxP).mono hsub
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisConics ===
section
namespace Mo510489
open Set Metric
open scoped InnerProductSpace
open OMA.S_mo_510489
noncomputable section
private def rot (u : Plane) : Plane := WithLp.toLp 2 ![-u 1, u 0]
@[simp] private theorem rot_zero_coord (u : Plane) : rot u 0 = -u 1 := rfl
@[simp] private theorem rot_one_coord (u : Plane) : rot u 1 = u 0 := rfl
private theorem plane_inner (u w : Plane) :
    ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
private theorem plane_sq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner]
  ring
private theorem rot_inner (u : Plane) : ⟪u, rot u⟫_ℝ = 0 := by
  rw [plane_inner]; simp; ring
private theorem rot_norm (u : Plane) : ‖rot u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_sq, plane_sq]; simp; ring
private theorem frame_sq (u x : Plane) :
    ‖u‖ ^ 2 * ‖x‖ ^ 2 = ⟪u, x⟫_ℝ ^ 2 + ⟪rot u, x⟫_ℝ ^ 2 := by
  rw [plane_sq, plane_sq, plane_inner, plane_inner]
  simp
  ring
private theorem frame_expansion {u : Plane} (hu : u ≠ 0) (x : Plane) :
    x = (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u + (⟪rot u, x⟫_ℝ / ‖u‖ ^ 2) • rot u := by
  have hv := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  let z := (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u + (⟪rot u, x⟫_ℝ / ‖u‖ ^ 2) • rot u
  have h0 : x 0 = z 0 := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, plane_inner,
      rot_zero_coord, rot_one_coord]
    field_simp [hv]
    rw [plane_sq]
    ring
  have h1 : x 1 = z 1 := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, plane_inner,
      rot_zero_coord, rot_one_coord]
    field_simp [hv]
    rw [plane_sq]
    ring
  change x = z
  ext i
  fin_cases i
  · exact h0
  · exact h1
theorem eq_or_eq_of_common_circle_projection {u x a b z : Plane} {r : ℝ}
    (hu : u ≠ 0) (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hz : z ∈ sphere x r)
    (hab : a ≠ b) (hp : ⟪u, b-x⟫_ℝ = ⟪u, a-x⟫_ℝ)
    (hzp : ⟪u, z-x⟫_ℝ = ⟪u, a-x⟫_ℝ) : z = a ∨ z = b := by
  have hsq {c : Plane} (hc : c ∈ sphere x r) (h : ⟪u, c-x⟫_ℝ = ⟪u, a-x⟫_ℝ) :
      ⟪rot u, c-x⟫_ℝ ^ 2 = ⟪rot u, a-x⟫_ℝ ^ 2 := by
    have hc' := frame_sq u (c-x)
    have ha' := frame_sq u (a-x)
    rw [← dist_eq_norm, mem_sphere.mp hc, h] at hc'
    rw [← dist_eq_norm, mem_sphere.mp ha] at ha'
    linarith
  have eq_of {c d : Plane} (h : ⟪u,c-x⟫_ℝ = ⟪u,d-x⟫_ℝ)
      (h' : ⟪rot u,c-x⟫_ℝ = ⟪rot u,d-x⟫_ℝ) : c = d := by
    apply sub_left_injective (b := x)
    calc
      c-x = _ := frame_expansion hu _
      _ = d-x := by rw [h, h']; exact (frame_expansion hu _).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq hb hp) with h | h
  · exact False.elim (hab (eq_of hp h).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq hz hzp) with h' | h'
  · exact Or.inl (eq_of hzp h')
  · exact Or.inr (eq_of (hzp.trans hp.symm) (h'.trans h.symm))
private def lineParam (n : Plane) (k t : ℝ) : Plane :=
  (k / ‖n‖ ^ 2) • n + t • rot n
private theorem exists_lineParam {n x : Plane} (hn : n ≠ 0) {k : ℝ}
    (hx : ⟪n, x⟫_ℝ = k) : ∃ t, lineParam n k t = x := by
  exact ⟨⟪rot n, x⟫_ℝ / ‖n‖ ^ 2, by simpa only [lineParam, hx] using (frame_expansion hn x).symm⟩
private theorem lineParam_injective {n : Plane} (hn : n ≠ 0) (k : ℝ) :
    Function.Injective (lineParam n k) := by
  intro s t h
  have hrot : rot n ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [rot_norm]
    exact norm_ne_zero_iff.mpr hn
  exact (smul_left_injective ℝ hrot) (add_left_cancel h)
private def parabolaParam (p u : Plane) (h t : ℝ) : Plane :=
  p + (t / ‖u‖ ^ 2) • u + (((t ^ 2 - h ^ 2) / (2 * h)) / ‖u‖ ^ 2) • rot u
private theorem parabolaParam_injective {u : Plane} (hu : u ≠ 0) (p : Plane) (h : ℝ) :
    Function.Injective (parabolaParam p u h) := by
  intro s t he
  have hA := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hi := congrArg (inner ℝ u) he
  simp only [parabolaParam, inner_add_right, real_inner_smul_right, rot_inner,
    mul_zero, add_zero, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hA] at hi
  exact add_left_cancel hi
private def unitNormal (a b : Plane) : Plane := ‖b - a‖⁻¹ • rot (b - a)
private theorem inner_unitNormal (a b x : Plane) :
    ⟪unitNormal a b, x - a⟫_ℝ = ⟪rot (b - a), x - a⟫_ℝ / ‖b - a‖ := by
  rw [unitNormal, real_inner_smul_left, div_eq_mul_inv, mul_comm]
private theorem closest_eq_sub_normal_of_inner {a b x : Plane} (hab : a ≠ b)
    (h₀ : 0 ≤ edgeProjectionParam x a b) (h₁ : edgeProjectionParam x a b ≤ 1) :
    closestOnEdge x a b = x - ⟪unitNormal a b, x - a⟫_ℝ • unitNormal a b := by
  let u := b - a
  let q := (⟪rot u, x - a⟫_ℝ / ‖u‖ ^ 2) • rot u
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have hx : x - a = (edgeProjectionParam x a b) • u + q := by
    simpa only [edgeProjectionParam, real_inner_comm (x - a) u] using frame_expansion hu (x - a)
  have hq : ⟪unitNormal a b, x - a⟫_ℝ • unitNormal a b = q := by
    rw [inner_unitNormal, unitNormal, smul_smul]
    change (⟪rot u, x - a⟫_ℝ / ‖u‖ * ‖u‖⁻¹) • rot u =
      (⟪rot u, x - a⟫_ℝ / ‖u‖ ^ 2) • rot u
    rw [div_eq_mul_inv, pow_two, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [hq, closestOnEdge, min_eq_right h₁, max_eq_right h₀, AffineMap.lineMap_apply_module']
  have he : (edgeProjectionParam x a b) • u = x - a - q := by rw [hx]; abel
  change (edgeProjectionParam x a b) • u + a = x - q
  rw [he]; abel
private theorem dist_sq_inner_projection {a b x : Plane} (hab : a ≠ b)
    (h₀ : 0 ≤ edgeProjectionParam x a b) (h₁ : edgeProjectionParam x a b ≤ 1) :
    dist x (closestOnEdge x a b) ^ 2 = ⟪unitNormal a b, x - a⟫_ℝ ^ 2 := by
  have hn : ‖unitNormal a b‖ = 1 := by
    unfold unitNormal
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), rot_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))]
  rw [closest_eq_sub_normal_of_inner hab h₀ h₁, dist_eq_norm, sub_sub_cancel, norm_smul,
    Real.norm_eq_abs, hn, mul_one, sq_abs]
private def pointBisectorLevel (a b : Plane) : ℝ := (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2
private theorem point_bisector_eq {a b x : Plane} (h : dist x a = dist x b) :
    ⟪b - a, x⟫_ℝ = pointBisectorLevel a b := by
  have h' := congrArg (fun d : ℝ => d ^ 2) h
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real] at h'
  rw [inner_sub_left, real_inner_comm x b, real_inner_comm x a, pointBisectorLevel]
  linarith
private def combinedNormal (u w : Plane) (addNormals : Bool) : Plane :=
  if addNormals then u + w else u - w
private def combinedLevel (u w a c : Plane) (addNormals : Bool) : ℝ :=
  if addNormals then ⟪u, a⟫_ℝ + ⟪w, c⟫_ℝ else ⟪u, a⟫_ℝ - ⟪w, c⟫_ℝ
private theorem support_bisector_eq {a b c d x : Plane} (hab : a ≠ b) (hcd : c ≠ d)
    (hₐ₀ : 0 ≤ edgeProjectionParam x a b) (hₐ₁ : edgeProjectionParam x a b ≤ 1)
    (hc₀ : 0 ≤ edgeProjectionParam x c d) (hc₁ : edgeProjectionParam x c d ≤ 1)
    (hne : closestOnEdge x a b ≠ closestOnEdge x c d)
    (heq : dist x (closestOnEdge x a b) = dist x (closestOnEdge x c d)) :
    ∃ addNormals : Bool,
      combinedNormal (unitNormal a b) (unitNormal c d) addNormals ≠ 0 ∧
      ⟪combinedNormal (unitNormal a b) (unitNormal c d) addNormals, x⟫_ℝ =
        combinedLevel (unitNormal a b) (unitNormal c d) a c addNormals := by
  let u := unitNormal a b
  let w := unitNormal c d
  let s := ⟪u, x - a⟫_ℝ
  let t := ⟪w, x - c⟫_ℝ
  have hs : closestOnEdge x a b = x - s • u := closest_eq_sub_normal_of_inner hab hₐ₀ hₐ₁
  have ht : closestOnEdge x c d = x - t • w := closest_eq_sub_normal_of_inner hcd hc₀ hc₁
  have hsq : s ^ 2 = t ^ 2 :=
    (dist_sq_inner_projection hab hₐ₀ hₐ₁).symm.trans
      ((congrArg (· ^ 2 : ℝ → ℝ) heq).trans (dist_sq_inner_projection hcd hc₀ hc₁))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · refine ⟨false, ?_, ?_⟩
    · intro hn
      have huw : u = w := sub_eq_zero.mp hn
      exact hne (by rw [hs, ht, h, huw])
    · change ⟪u - w, x⟫_ℝ = ⟪u, a⟫_ℝ - ⟪w, c⟫_ℝ
      dsimp [s, t] at h
      rw [inner_sub_right, inner_sub_right] at h
      rw [inner_sub_left]
      linarith
  · refine ⟨true, ?_, ?_⟩
    · intro hn
      have huw : u = -w := eq_neg_of_add_eq_zero_left hn
      exact hne (by rw [hs, ht, h, huw, neg_smul_neg])
    · change ⟪u + w, x⟫_ℝ = ⟪u, a⟫_ℝ + ⟪w, c⟫_ℝ
      dsimp [s, t] at h
      rw [inner_sub_right, inner_sub_right] at h
      rw [inner_add_left]
      linarith
private def focusOffset (p a b : Plane) : ℝ := ⟪rot (b - a), p - a⟫_ℝ
private theorem point_support_bisector_eq {a b p x : Plane} (hab : a ≠ b)
    (h₀ : 0 ≤ edgeProjectionParam x a b) (h₁ : edgeProjectionParam x a b ≤ 1)
    (hne : p ≠ closestOnEdge x a b)
    (heq : dist x p = dist x (closestOnEdge x a b)) :
    focusOffset p a b ≠ 0 ∧ ∃ t, parabolaParam p (b - a) (focusOffset p a b) t = x := by
  let u := b - a
  let h := focusOffset p a b
  let s := ⟪u, x - p⟫_ℝ
  let t := ⟪rot u, x - p⟫_ℝ
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have hu' := norm_ne_zero_iff.mpr hu
  have hth : ⟪rot u, x - a⟫_ℝ = t + h := by
    rw [show x - a = (x - p) + (p - a) by abel, inner_add_right]
    rfl
  have hsq := (congrArg (· ^ 2 : ℝ → ℝ) heq).trans (dist_sq_inner_projection hab h₀ h₁)
  rw [dist_eq_norm, inner_unitNormal] at hsq
  change ‖x - p‖ ^ 2 = (⟪rot u, x - a⟫_ℝ / ‖u‖) ^ 2 at hsq
  rw [hth, div_pow] at hsq
  have hs₁ := frame_sq u (x - p)
  change ‖u‖ ^ 2 * ‖x - p‖ ^ 2 = s ^ 2 + t ^ 2 at hs₁
  rw [hsq, mul_div_cancel₀ _ (pow_ne_zero 2 hu')] at hs₁
  have hg : s ^ 2 - h ^ 2 = 2 * h * t := by nlinarith only [hs₁]
  have hh : h ≠ 0 := by
    intro hh'
    have hs0 : s = 0 := by rw [hh'] at hg; nlinarith only [hg]
    have he : edgeProjectionParam x a b = ⟪u, p - a⟫_ℝ / ‖u‖ ^ 2 := by
      change ⟪x - a, u⟫_ℝ / ‖u‖ ^ 2 = _
      rw [real_inner_comm u (x - a), show x - a = (x - p) + (p - a) by abel,
        inner_add_right, show ⟪u, x - p⟫_ℝ = 0 from hs0, zero_add]
    have hp := frame_expansion hu (p - a)
    change p - a = (⟪u, p - a⟫_ℝ / ‖u‖ ^ 2) • u + (h / ‖u‖ ^ 2) • rot u at hp
    rw [hh', zero_div, zero_smul, add_zero, ← he] at hp
    apply hne
    rw [closestOnEdge, min_eq_right h₁, max_eq_right h₀, AffineMap.lineMap_apply_module', ← hp]
    abel
  have htv : (s ^ 2 - h ^ 2) / (2 * h) = t := (div_eq_iff (mul_ne_zero (by norm_num) hh)).mpr
    (by simpa only [mul_comm t] using hg)
  refine ⟨hh, s, ?_⟩
  change p + (s / ‖u‖ ^ 2) • u + (((s ^ 2 - h ^ 2) / (2 * h)) / ‖u‖ ^ 2) • rot u = x
  rw [htv]
  have hx := frame_expansion hu (x - p)
  change x - p = (s / ‖u‖ ^ 2) • u + (t / ‖u‖ ^ 2) • rot u at hx
  rw [add_assoc, ← hx]
  abel
public abbrev BisectorCode (m : ℕ) :=
  (Fin (m + 1) × Fin (m + 1)) ⊕ ((Fin m × Fin m × Bool) ⊕ (Fin (m + 1) × Fin m))
public def bisectorParam {m : ℕ} (v : Fin (m + 1) → Plane) : BisectorCode m → ℝ → Plane
  | .inl (i, j) => lineParam (v j - v i) (pointBisectorLevel (v i) (v j))
  | .inr (.inl (i, j, addNormals)) =>
      let a := v i.castSucc
      let b := v i.succ
      let c := v j.castSucc
      let d := v j.succ
      lineParam (combinedNormal (unitNormal a b) (unitNormal c d) addNormals)
        (combinedLevel (unitNormal a b) (unitNormal c d) a c addNormals)
  | .inr (.inr (k, i)) =>
      parabolaParam (v k) (v i.succ - v i.castSucc) (focusOffset (v k) (v i.castSucc) (v i.succ))
public def HasQuadraticParam (f : ℝ → Plane) : Prop :=
  ∃ c u v : Plane, ∀ t, f t = c + t • u + t ^ 2 • v
private theorem lineParam_hasQuadraticParam (n : Plane) (k : ℝ) :
    HasQuadraticParam (lineParam n k) := by
  refine ⟨(k / ‖n‖ ^ 2) • n, rot n, 0, fun t => ?_⟩
  simp [lineParam]
theorem bisectorParam_hasQuadraticParam {m : ℕ} (v : Fin (m + 1) → Plane)
    (k : BisectorCode m) : HasQuadraticParam (bisectorParam v k) := by
  rcases k with ⟨i, j⟩ | ⟨i, j, s⟩ | ⟨i, j⟩
  · exact lineParam_hasQuadraticParam _ _
  · exact lineParam_hasQuadraticParam _ _
  · let p := v i
    let u := v j.succ - v j.castSucc
    let h := focusOffset p (v j.castSucc) (v j.succ)
    change HasQuadraticParam (parabolaParam p u h)
    refine ⟨p + ((-h ^ 2 / (2 * h)) / ‖u‖ ^ 2) • rot u,
      (‖u‖ ^ 2)⁻¹ • u, ((2 * h)⁻¹ / ‖u‖ ^ 2) • rot u, fun t => ?_⟩
    rw [parabolaParam, smul_smul, smul_smul]
    rw [sub_div, sub_div, sub_smul]
    simp only [div_eq_mul_inv, neg_mul, neg_smul]
    abel_nf
    rw [mul_assoc]
    abel
private theorem exists_endpoint_or_supported {m : ℕ} (v : Fin (m + 1) → Plane)
    (x : Plane) (i : Fin m) :
    (∃ k : Fin (m + 1), closestOnEdge x (v i.castSucc) (v i.succ) = v k) ∨
      (0 ≤ edgeProjectionParam x (v i.castSucc) (v i.succ) ∧
        edgeProjectionParam x (v i.castSucc) (v i.succ) ≤ 1) := by
  let t := edgeProjectionParam x (v i.castSucc) (v i.succ)
  by_cases h₀ : t ≤ 0
  · left
    refine ⟨i.castSucc, ?_⟩
    change AffineMap.lineMap (v i.castSucc) (v i.succ) (max 0 (min 1 t)) = _
    rw [min_eq_right (h₀.trans zero_le_one), max_eq_left h₀, AffineMap.lineMap_apply_zero]
  · by_cases h₁ : 1 ≤ t
    · left
      refine ⟨i.succ, ?_⟩
      change AffineMap.lineMap (v i.castSucc) (v i.succ) (max 0 (min 1 t)) = _
      rw [min_eq_left h₁, max_eq_right zero_le_one, AffineMap.lineMap_apply_one]
    · exact Or.inr ⟨(lt_of_not_ge h₀).le, (lt_of_not_ge h₁).le⟩
theorem exists_bisectorParam_of_two_projections {m : ℕ} (v : Fin (m + 1) → Plane)
    (hne : ∀ i : Fin m, v i.castSucc ≠ v i.succ)
    {x : Plane} (i j : Fin m)
    (hij : closestOnEdge x (v i.castSucc) (v i.succ) ≠ closestOnEdge x (v j.castSucc) (v j.succ))
    (hd : dist x (closestOnEdge x (v i.castSucc) (v i.succ)) =
      dist x (closestOnEdge x (v j.castSucc) (v j.succ))) :
    ∃ k : BisectorCode m, Function.Injective (bisectorParam v k) ∧ x ∈ range (bisectorParam v k) := by
  have mixed (k : Fin (m + 1)) (l : Fin m)
      (h₀ : 0 ≤ edgeProjectionParam x (v l.castSucc) (v l.succ))
      (h₁ : edgeProjectionParam x (v l.castSucc) (v l.succ) ≤ 1)
      (hneq : v k ≠ closestOnEdge x (v l.castSucc) (v l.succ))
      (he : dist x (v k) = dist x (closestOnEdge x (v l.castSucc) (v l.succ))) :
      ∃ c : BisectorCode m, Function.Injective (bisectorParam v c) ∧
        x ∈ range (bisectorParam v c) := by
    obtain ⟨_, t, ht⟩ := point_support_bisector_eq (hne l) h₀ h₁ hneq he
    exact ⟨.inr (.inr (k, l)), parabolaParam_injective (sub_ne_zero.mpr (hne l).symm) _ _, t, ht⟩
  rcases exists_endpoint_or_supported v x i with ⟨a, ha⟩ | ⟨hi₀, hi₁⟩ <;>
    rcases exists_endpoint_or_supported v x j with ⟨b, hb⟩ | ⟨hj₀, hj₁⟩
  · rw [ha, hb] at hij hd
    have hn : v b - v a ≠ 0 := sub_ne_zero.mpr hij.symm
    obtain ⟨t, ht⟩ := exists_lineParam hn (point_bisector_eq hd)
    exact ⟨.inl (a, b), lineParam_injective hn _, t, ht⟩
  · rw [ha] at hij hd
    exact mixed a j hj₀ hj₁ hij hd
  · rw [hb] at hij hd
    exact mixed b i hi₀ hi₁ hij.symm hd.symm
  · obtain ⟨s, hnormal, hs⟩ := support_bisector_eq (hne i) (hne j) hi₀ hi₁ hj₀ hj₁ hij hd
    obtain ⟨t, ht⟩ := exists_lineParam hnormal hs
    exact ⟨.inr (.inl (i, j, s)), lineParam_injective hnormal _, t, ht⟩
theorem JordanPolygon.exists_medialAxis_bisector_cover {P : Set Plane} (hp : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane),
      (frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) ∧
      ∀ x ∈ medialAxis P, ∃ k : BisectorCode m, Function.Injective (bisectorParam v k) ∧
        x ∈ range (bisectorParam v k) := by
  obtain ⟨m, v, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
  refine ⟨m, v, hF, ?_⟩
  intro x hx
  obtain ⟨i, j, _, hij, hd⟩ := medialAxis_exists_bisector_of_indexed_frontier hp.1 hF hx
  exact exists_bisectorParam_of_two_projections v hne i j hij hd
open Polynomial in
theorem bisectorParam_has_polynomial_coordinates {m : ℕ} (v : Fin (m + 1) → Plane)
    (k : BisectorCode m) :
    ∃ f : Fin 2 → Polynomial ℝ, ∀ t i, bisectorParam v k t i = (f i).eval t := by
  have line (n : Plane) (s : ℝ) : ∃ f : Fin 2 → Polynomial ℝ,
      ∀ t i, lineParam n s t i = (f i).eval t := by
    exact ⟨fun i => C ((s / ‖n‖ ^ 2) * n i) + X * C (rot n i), by
      intro t i
      simp only [lineParam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_add,
        eval_mul, eval_C, eval_X]⟩
  rcases k with ⟨i, j⟩ | ⟨i, j, s⟩ | ⟨k, i⟩
  · apply line
  · apply line
  · let a := v k
    let u := v i.succ - v i.castSucc
    let h := focusOffset a (v i.castSucc) (v i.succ)
    refine ⟨fun j => C (a j) + X * C ((‖u‖ ^ 2)⁻¹ * u j) +
      (X ^ 2 - C (h ^ 2)) * C ((2 * h)⁻¹ * (‖u‖ ^ 2)⁻¹ * rot u j), ?_⟩
    intro t j
    change parabolaParam a u h t j = _
    simp only [parabolaParam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_add,
      eval_mul, eval_C, eval_X, eval_sub, eval_pow, div_eq_mul_inv]
    ring
theorem bisectorParam_has_affine_inverse {m : ℕ} {v : Fin (m + 1) → Plane}
    {k : BisectorCode m} (hinj : Function.Injective (bisectorParam v k)) :
    ∃ (u : Plane) (c : ℝ), ∀ t, ⟪u, bisectorParam v k t⟫_ℝ + c = t := by
  have hrot0 : rot (0 : Plane) = 0 := norm_eq_zero.mp (by rw [rot_norm, norm_zero])
  have line (n : Plane) (s : ℝ) (hi : Function.Injective (lineParam n s)) :
      ∃ (u : Plane) (c : ℝ), ∀ t, ⟪u, lineParam n s t⟫_ℝ + c = t := by
    have hn : n ≠ 0 := by
      rintro rfl
      exact hi.ne (zero_ne_one : (0 : ℝ) ≠ 1) (by simp [lineParam, hrot0])
    have hnorm : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    refine ⟨(‖n‖ ^ 2)⁻¹ • rot n, 0, fun t => ?_⟩
    rw [add_zero, lineParam, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm n (rot n), rot_inner, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, rot_norm, mul_comm t, ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul]
  rcases k with ⟨i, j⟩ | ⟨i, j, s⟩ | ⟨k, i⟩
  · exact line _ _ hinj
  · exact line _ _ hinj
  · let p := v k
    let u := v i.succ - v i.castSucc
    let h := focusOffset p (v i.castSucc) (v i.succ)
    change Function.Injective (parabolaParam p u h) at hinj
    have hu : u ≠ 0 := by
      intro he
      apply hinj.ne (zero_ne_one : (0 : ℝ) ≠ 1)
      simp [parabolaParam, he, hrot0]
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    refine ⟨u, -⟪u, p⟫_ℝ, fun t => ?_⟩
    change ⟪u, parabolaParam p u h t⟫_ℝ + -⟪u, p⟫_ℝ = t
    rw [parabolaParam, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, rot_inner, mul_zero, add_zero, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm]
    ring
end
end Mo510489
end

-- === MOD: Mo510489.PolynomialSignIntervals ===
section
namespace Mo510489
open Set Polynomial
noncomputable section
public def polynomialCuts (tests : Finset (Polynomial ℝ)) : Finset ℝ := by
  classical
  exact tests.biUnion fun p => p.roots.toFinset
public def signInterval (cuts left : Finset ℝ) : Set ℝ := by
  classical
  exact ⋂ r : cuts, if r.val ∈ left then Ioi r.val else Iio r.val
theorem isOpen_signInterval (cuts left : Finset ℝ) : IsOpen (signInterval cuts left) := by
  classical
  unfold signInterval
  exact isOpen_iInter_of_finite (fun r => by split_ifs <;> first | exact isOpen_Ioi | exact isOpen_Iio)
theorem convex_signInterval (cuts left : Finset ℝ) : Convex ℝ (signInterval cuts left) := by
  classical
  unfold signInterval
  exact convex_iInter (fun r => by split_ifs <;> first | exact convex_Ioi _ | exact convex_Iio _)
theorem notMem_cuts_of_mem_signInterval {cuts left : Finset ℝ} {t : ℝ}
    (ht : t ∈ signInterval cuts left) : t ∉ cuts := by
  classical
  intro hmem
  have h := mem_iInter.mp ht ⟨t, hmem⟩
  change t ∈ (if t ∈ left then Ioi t else Iio t) at h
  split_ifs at h <;> exact (lt_irrefl t) h
theorem exists_signInterval_of_notMem_cuts {cuts : Finset ℝ} {t : ℝ} (ht : t ∉ cuts) :
    ∃ left ∈ cuts.powerset, t ∈ signInterval cuts left := by
  classical
  let left := cuts.filter (fun r => r < t)
  refine ⟨left, Finset.mem_powerset.mpr (Finset.filter_subset _ _), mem_iInter.mpr ?_⟩
  intro r
  by_cases hr : r.val < t
  · rw [if_pos (Finset.mem_filter.mpr ⟨r.property, hr⟩)]
    exact hr
  · have hn : r.val ∉ left := fun h => hr (Finset.mem_filter.mp h).2
    rw [if_neg hn]
    exact lt_of_le_of_ne (le_of_not_gt hr) (fun h => ht (h.symm ▸ r.property))
theorem polynomial_sign_eq_on_interval_of_subset {tests : Finset (Polynomial ℝ)} {cuts left : Finset ℝ}
    (hcuts : polynomialCuts tests ⊆ cuts)
    {p : Polynomial ℝ} (hp : p ∈ tests) {s t : ℝ}
    (hs : s ∈ signInterval cuts left) (ht : t ∈ signInterval cuts left) :
    (p.eval s = 0 ↔ p.eval t = 0) ∧ (p.eval s ≤ 0 ↔ p.eval t ≤ 0) := by
  classical
  by_cases hzero : p = 0
  · simp [hzero]
  let I := signInterval cuts left
  have hnonzero (z : ℝ) (hz : z ∈ I) : p.eval z ≠ 0 := by
    intro h
    apply notMem_cuts_of_mem_signInterval hz
    apply hcuts
    apply Finset.mem_biUnion.mpr
    exact ⟨p, hp, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hzero).mpr h)⟩
  have sign_le (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hle : p.eval a ≤ 0) : p.eval b ≤ 0 := by
    by_contra! hpos
    have hI : IsPreconnected I := (convex_signInterval _ _).isPreconnected
    obtain ⟨z, hz, hval⟩ := hI.intermediate_value ha hb p.continuousOn ⟨hle, hpos.le⟩
    exact hnonzero z hz hval
  exact ⟨iff_of_false (hnonzero s hs) (hnonzero t ht), ⟨sign_le s t hs ht, sign_le t s ht hs⟩⟩
theorem polynomial_sign_eq_on_interval {tests : Finset (Polynomial ℝ)} {left : Finset ℝ}
    {p : Polynomial ℝ} (hp : p ∈ tests) {s t : ℝ}
    (hs : s ∈ signInterval (polynomialCuts tests) left)
    (ht : t ∈ signInterval (polynomialCuts tests) left) :
    (p.eval s = 0 ↔ p.eval t = 0) ∧ (p.eval s ≤ 0 ↔ p.eval t ≤ 0) :=
  polynomial_sign_eq_on_interval_of_subset (fun _ h => h) hp hs ht
theorem disjoint_signInterval {cuts a b : Finset ℝ} (ha : a ⊆ cuts) (hb : b ⊆ cuts)
    (hne : a ≠ b) : Disjoint (signInterval cuts a) (signInterval cuts b) := by
  classical
  apply Set.disjoint_left.mpr
  intro t ht ht'
  apply hne
  ext r
  have side {left : Finset ℝ} (h : t ∈ signInterval cuts left) (hr : r ∈ cuts) :
      r ∈ left ↔ r < t := by
    have hh := mem_iInter.mp h ⟨r, hr⟩
    change t ∈ (if r ∈ left then Ioi r else Iio r) at hh
    by_cases hrl : r ∈ left
    · rw [if_pos hrl] at hh
      exact ⟨fun _ => hh, fun _ => hrl⟩
    · rw [if_neg hrl] at hh
      exact iff_of_false hrl (not_lt_of_gt hh)
  by_cases hr : r ∈ cuts
  · exact (side ht hr).trans (side ht' hr).symm
  · exact iff_of_false (fun h => hr (ha h)) (fun h => hr (hb h))
theorem exists_Ioo_eq_signInterval {cuts left : Finset ℝ} (hleft : left ⊆ cuts)
    (hne : (signInterval cuts left).Nonempty) (hb : Bornology.IsBounded (signInterval cuts left)) :
    ∃ a ∈ cuts, ∃ b ∈ cuts, a < b ∧ signInterval cuts left = Ioo a b := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hl : left.Nonempty := by
    by_contra h
    obtain ⟨L, hL⟩ := hb.bddBelow
    let y := min x (L - 1)
    have hy : y ∈ signInterval cuts left := by
      apply mem_iInter.mpr
      intro r
      have hr : r.val ∉ left := fun hm => h ⟨r.val, hm⟩
      have hxr := mem_iInter.mp hx r
      rw [if_neg hr] at hxr ⊢
      change x < r.val at hxr
      exact (min_le_left _ _).trans_lt hxr
    have := hL hy
    have h' : y ≤ L - 1 := min_le_right _ _
    linarith
  have hr : (cuts \ left).Nonempty := by
    by_contra h
    obtain ⟨R, hR⟩ := hb.bddAbove
    let y := max x (R + 1)
    have hy : y ∈ signInterval cuts left := by
      apply mem_iInter.mpr
      intro r
      have hr' : r.val ∈ left := by
        by_contra hm
        exact h ⟨r.val, Finset.mem_sdiff.mpr ⟨r.property, hm⟩⟩
      have hxr := mem_iInter.mp hx r
      rw [if_pos hr'] at hxr ⊢
      change r.val < x at hxr
      exact hxr.trans_le (le_max_left _ _)
    have := hR hy
    have h' : R + 1 ≤ y := le_max_right _ _
    linarith
  let a := left.max' hl
  let b := (cuts \ left).min' hr
  have ha' : a ∈ left := left.max'_mem hl
  have hb' : b ∈ cuts \ left := (cuts \ left).min'_mem hr
  have ha := hleft ha'
  have hbcut := (Finset.mem_sdiff.mp hb').1
  have heq : signInterval cuts left = Ioo a b := by
    ext t
    constructor
    · intro ht
      have hta := mem_iInter.mp ht ⟨a, ha⟩
      have htb := mem_iInter.mp ht ⟨b, hbcut⟩
      change t ∈ (if a ∈ left then Ioi a else Iio a) at hta
      change t ∈ (if b ∈ left then Ioi b else Iio b) at htb
      rw [if_pos ha'] at hta
      rw [if_neg (Finset.mem_sdiff.mp hb').2] at htb
      exact ⟨hta, htb⟩
    · intro ht
      apply mem_iInter.mpr
      intro r
      by_cases h : r.val ∈ left
      · rw [if_pos h]
        exact (left.le_max' _ h).trans_lt ht.1
      · rw [if_neg h]
        exact ht.2.trans_le ((cuts \ left).min'_le _ (Finset.mem_sdiff.mpr ⟨r.property, h⟩))
  have hx' : x ∈ Ioo a b := heq ▸ hx
  exact ⟨a, ha, b, hbcut, hx'.1.trans hx'.2, heq⟩
theorem exists_signInterval_partition {S : Set ℝ} (cuts : Finset ℝ)
    (hconst : ∀ left ∈ cuts.powerset, ∀ s ∈ signInterval cuts left,
      ∀ t ∈ signInterval cuts left, s ∈ S ↔ t ∈ S) :
    ∃ points : Finset ℝ, ∃ cells : Finset (Finset ℝ), points ⊆ cuts ∧ cells ⊆ cuts.powerset ∧
      S = (points : Set ℝ) ∪ ⋃ left ∈ cells, signInterval cuts left := by
  classical
  let points := cuts.filter (fun t => t ∈ S)
  let cells := cuts.powerset.filter (fun left => (signInterval cuts left ∩ S).Nonempty)
  refine ⟨points, cells, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_⟩
  ext t
  constructor
  · intro ht
    by_cases h : t ∈ cuts
    · exact Or.inl (Finset.mem_filter.mpr ⟨h, ht⟩)
    · obtain ⟨left, hleft, hcell⟩ := exists_signInterval_of_notMem_cuts h
      exact Or.inr (mem_iUnion.mpr ⟨left, mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨hleft, t, hcell, ht⟩, hcell⟩⟩)
  · rintro (h | h)
    · exact (Finset.mem_filter.mp h).2
    · obtain ⟨left, hleft⟩ := mem_iUnion.mp h
      obtain ⟨hcell, ht⟩ := mem_iUnion.mp hleft
      obtain ⟨hc, s, hs, hsS⟩ := Finset.mem_filter.mp hcell
      exact (hconst left hc s hs t ht).mp hsS
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisClipping ===
section
namespace Mo510489
open Set Metric Polynomial
open scoped InnerProductSpace
open OMA.S_mo_510489
noncomputable section
private abbrev Coordinates := Fin 2 → Polynomial ℝ
private def evalPlane (f : Coordinates) (t : ℝ) : Plane :=
  WithLp.toLp 2 (fun i => (f i).eval t)
@[simp] private theorem evalPlane_coord (f : Coordinates) (t : ℝ) (i : Fin 2) :
    evalPlane f t i = (f i).eval t := rfl
private theorem continuous_evalPlane (f : Coordinates) : Continuous (evalPlane f) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (f i).continuous)
private def projectionPoly (f : Coordinates) (a b : Plane) : Polynomial ℝ :=
  ((f 0 - C (a 0)) * C ((b - a) 0) + (f 1 - C (a 1)) * C ((b - a) 1)) *
    C ((‖b - a‖ ^ 2)⁻¹)
private theorem eval_projectionPoly (f : Coordinates) (a b : Plane) (t : ℝ) :
    (projectionPoly f a b).eval t = edgeProjectionParam (evalPlane f t) a b := by
  simp only [projectionPoly, edgeProjectionParam, PiLp.inner_apply, Fin.sum_univ_two,
    Real.inner_apply, PiLp.sub_apply, evalPlane_coord, eval_mul, eval_add, eval_sub, eval_C,
    div_eq_mul_inv]
private def projectionCase (q : ℝ) : Fin 3 :=
  if q ≤ 0 then 0 else if 1 ≤ q then 1 else 2
private def projectionCoordinates (f : Coordinates) (a b : Plane) (k : Fin 3) : Coordinates :=
  if k = 0 then fun i => C (a i)
  else if k = 1 then fun i => C (b i)
  else fun i => C (a i) + projectionPoly f a b * C ((b - a) i)
private theorem eval_projectionCoordinates (f : Coordinates) (a b : Plane) (t : ℝ) :
    evalPlane (projectionCoordinates f a b (projectionCase ((projectionPoly f a b).eval t))) t =
      closestOnEdge (evalPlane f t) a b := by
  rw [eval_projectionPoly]
  let q := edgeProjectionParam (evalPlane f t) a b
  change evalPlane (projectionCoordinates f a b (projectionCase q)) t =
    AffineMap.lineMap a b (max 0 (min 1 q))
  by_cases h₀ : q ≤ 0
  · rw [projectionCase, if_pos h₀, projectionCoordinates, if_pos rfl,
      min_eq_right (h₀.trans zero_le_one), max_eq_left h₀, AffineMap.lineMap_apply_zero]
    ext i
    simp
  · by_cases h₁ : 1 ≤ q
    · rw [projectionCase, if_neg h₀, if_pos h₁, projectionCoordinates, if_neg (by decide : (1 : Fin 3) ≠ 0),
        if_pos rfl, min_eq_left h₁, max_eq_right zero_le_one, AffineMap.lineMap_apply_one]
      ext i
      simp
    · rw [projectionCase, if_neg h₀, if_neg h₁, projectionCoordinates,
        if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1),
        min_eq_right (le_of_not_ge h₁), max_eq_right (le_of_not_ge h₀), AffineMap.lineMap_apply_module']
      ext i
      simp [PiLp.add_apply, PiLp.smul_apply, eval_projectionPoly, q, add_comm]
private def distSqPoly (f g : Coordinates) : Polynomial ℝ :=
  (f 0 - g 0) ^ 2 + (f 1 - g 1) ^ 2
private theorem eval_distSqPoly (f g : Coordinates) (t : ℝ) :
    (distSqPoly f g).eval t = dist (evalPlane f t) (evalPlane g t) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [distSqPoly, PiLp.sub_apply]
private abbrev ProjectionCode (m : ℕ) := Fin m × Fin 3
private abbrev TestCode (m : ℕ) :=
  (Fin m × Bool) ⊕ (ProjectionCode m ⊕
    ((ProjectionCode m × ProjectionCode m) ⊕ (ProjectionCode m × ProjectionCode m × Fin 2)))
private def edgeParameter {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates) (i : Fin m) :
    Polynomial ℝ :=
  projectionPoly f (v i.castSucc) (v i.succ)
private def featureCoords {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates)
    (k : ProjectionCode m) : Coordinates :=
  projectionCoordinates f (v k.1.castSucc) (v k.1.succ) k.2
private def featureDist {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates)
    (k : ProjectionCode m) : Polynomial ℝ := distSqPoly f (featureCoords v f k)
private def testPoly {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates) :
    TestCode m → Polynomial ℝ
  | .inl (i, b) => if b then 1 - edgeParameter v f i else edgeParameter v f i
  | .inr (.inl k) => featureDist v f k
  | .inr (.inr (.inl (k, l))) => featureDist v f k - featureDist v f l
  | .inr (.inr (.inr (k, l, j))) => featureCoords v f k j - featureCoords v f l j
private def edgeTests {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates) :
    Finset (Polynomial ℝ) := by
  classical
  exact Finset.univ.image (testPoly v f)
private theorem mem_edgeTests {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates)
    (k : TestCode m) : testPoly v f k ∈ edgeTests v f := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
private theorem activeProjection_stable {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates)
    {cuts left : Finset ℝ} {s t : ℝ} (hcuts : polynomialCuts (edgeTests v f) ⊆ cuts)
    (hs : s ∈ signInterval cuts left) (ht : t ∈ signInterval cuts left) (i : Fin m) :
    projectionCase ((edgeParameter v f i).eval s) = projectionCase ((edgeParameter v f i).eval t) := by
  have h₀ := (polynomial_sign_eq_on_interval_of_subset hcuts (mem_edgeTests v f (.inl (i, false))) hs ht).2
  have h₁ := (polynomial_sign_eq_on_interval_of_subset hcuts (mem_edgeTests v f (.inl (i, true))) hs ht).2
  simp only [testPoly, Bool.false_eq_true, ↓reduceIte] at h₀
  simp only [testPoly, ↓reduceIte, eval_sub, eval_one, sub_nonpos] at h₁
  simp only [projectionCase, h₀, h₁]
private theorem dist_zero_iff_mem_segment {x a b : Plane} :
    dist x (closestOnEdge x a b) = 0 ↔ x ∈ segment ℝ a b := by
  constructor
  · intro h
    rw [dist_eq_zero.mp h]
    exact closestOnEdge_mem _ _ _
  · intro hx
    have h := dist_closestOnEdge_le (x := x) hx
    rw [dist_self] at h
    exact h.antisymm dist_nonneg
private theorem projection_comparisons_on_cell {m : ℕ} (v : Fin (m+1) → Plane)
    (f : Coordinates) {cuts left : Finset ℝ} (hcuts : polynomialCuts (edgeTests v f) ⊆ cuts)
    {s t : ℝ} (hs : s ∈ signInterval cuts left) (ht : t ∈ signInterval cuts left) :
    let p (u : ℝ) (i : Fin m) := closestOnEdge (evalPlane f u) (v i.castSucc) (v i.succ)
    let d (u : ℝ) (i : Fin m) := dist (evalPlane f u) (p u i)
    (∀ i, d s i = 0 ↔ d t i = 0) ∧
      (∀ i j, d s i ≤ d s j ↔ d t i ≤ d t j) ∧
      (∀ i j, d s i = d s j ↔ d t i = d t j) ∧
      (∀ i j, p s i = p s j ↔ p t i = p t j) := by
  let I := signInterval cuts left
  let p (t : ℝ) (i : Fin m) :=
    closestOnEdge (evalPlane f t) (v i.castSucc) (v i.succ)
  let d (t : ℝ) (i : Fin m) := dist (evalPlane f t) (p t i)
  have tests {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (k : TestCode m) :=
    polynomial_sign_eq_on_interval_of_subset hcuts (mem_edgeTests v f k) hs ht
  let k (i : Fin m) : ProjectionCode m := (i, projectionCase ((edgeParameter v f i).eval s))
  have hql (i : Fin m) : evalPlane (featureCoords v f (k i)) s = p s i :=
    eval_projectionCoordinates f (v i.castSucc) (v i.succ) s
  have hqr (i : Fin m) : evalPlane (featureCoords v f (k i)) t = p t i := by
    have hh := activeProjection_stable v f hcuts hs ht i
    change evalPlane (projectionCoordinates f (v i.castSucc) (v i.succ)
      (projectionCase ((edgeParameter v f i).eval s))) t = p t i
    rw [hh]
    exact eval_projectionCoordinates f (v i.castSucc) (v i.succ) t
  have hdl (i : Fin m) : (featureDist v f (k i)).eval s = d s i ^ 2 := by
    rw [featureDist, eval_distSqPoly, hql]
  have hdr (i : Fin m) : (featureDist v f (k i)).eval t = d t i ^ 2 := by
    rw [featureDist, eval_distSqPoly, hqr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hh := (tests hs ht (.inr (.inl (k i)))).1
    change (featureDist v f (k i)).eval s = 0 ↔ (featureDist v f (k i)).eval t = 0 at hh
    rw [hdl, hdr] at hh
    change d s i = 0 ↔ d t i = 0
    simpa using hh
  · intro i j
    have hh := (tests hs ht (.inr (.inr (.inl (k i, k j))))).2
    change ((featureDist v f (k i) - featureDist v f (k j)).eval s ≤ 0) ↔
      ((featureDist v f (k i) - featureDist v f (k j)).eval t ≤ 0) at hh
    rw [eval_sub, eval_sub, hdl, hdl, hdr, hdr, sub_nonpos, sub_nonpos,
      sq_le_sq₀ dist_nonneg dist_nonneg, sq_le_sq₀ dist_nonneg dist_nonneg] at hh
    exact hh
  · intro i j
    have hh := (tests hs ht (.inr (.inr (.inl (k i, k j))))).1
    change ((featureDist v f (k i) - featureDist v f (k j)).eval s = 0) ↔
      ((featureDist v f (k i) - featureDist v f (k j)).eval t = 0) at hh
    rw [eval_sub, eval_sub, hdl, hdl, hdr, hdr, sub_eq_zero, sub_eq_zero,
      sq_eq_sq₀ dist_nonneg dist_nonneg, sq_eq_sq₀ dist_nonneg dist_nonneg] at hh
    exact hh
  · intro i j
    have hcoords (u : Fin 2) : (p s i) u = (p s j) u ↔ (p t i) u = (p t j) u := by
      have hh := (tests hs ht (.inr (.inr (.inr (k i, k j, u))))).1
      change ((featureCoords v f (k i) u - featureCoords v f (k j) u).eval s = 0) ↔
        ((featureCoords v f (k i) u - featureCoords v f (k j) u).eval t = 0) at hh
      rw [eval_sub, eval_sub, sub_eq_zero, sub_eq_zero] at hh
      simpa only [← evalPlane_coord, hql, hqr] using hh
    exact ⟨fun he => PiLp.ext fun u => (hcoords u).mp (congrArg (fun z : Plane => z u) he),
      fun he => PiLp.ext fun u => (hcoords u).mpr (congrArg (fun z : Plane => z u) he)⟩
private theorem medialAxis_const_on_signInterval {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    (f : Coordinates) (cuts left : Finset ℝ) (hcuts : polynomialCuts (edgeTests v f) ⊆ cuts) :
    ∀ s ∈ signInterval cuts left,
      ∀ t ∈ signInterval cuts left,
        evalPlane f s ∈ medialAxis P ↔ evalPlane f t ∈ medialAxis P := by
  let I := signInterval cuts left
  let p (t : ℝ) (i : Fin m) :=
    closestOnEdge (evalPlane f t) (v i.castSucc) (v i.succ)
  let d (t : ℝ) (i : Fin m) := dist (evalPlane f t) (p t i)
  have compare {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) := projection_comparisons_on_cell v f hcuts hs ht
  have boundary {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
      evalPlane f s ∈ frontier P ↔ evalPlane f t ∈ frontier P := by
    rw [hF]
    simp only [mem_iUnion, ← dist_zero_iff_mem_segment]
    exact exists_congr (compare hs ht).1
  have stays {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hsp : evalPlane f s ∈ P) :
      evalPlane f t ∈ P := by
    let S := evalPlane f '' I
    have hS : IsPreconnected S := (convex_signInterval _ _).isPreconnected.image _
      (continuous_evalPlane f).continuousOn
    have hsub : S ⊆ P := by
      apply hS.subset_of_closure_inter_subset ho ⟨evalPlane f s, mem_image_of_mem _ hs, hsp⟩
      rintro x ⟨hx, u, hu, rfl⟩
      by_contra hn
      have hb : evalPlane f u ∈ frontier P := ho.frontier_eq.symm ▸ ⟨hx, hn⟩
      exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ((boundary hs hu).mpr hb) hsp
    exact hsub (mem_image_of_mem _ ht)
  have transfer {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
      (hm : evalPlane f s ∈ medialAxis P) : evalPlane f t ∈ medialAxis P := by
    have hp := stays hs ht hm.1
    have hsP : evalPlane f s ∈ P := hm.1
    obtain ⟨i, j, hne, heq, hmin⟩ :=
      (medialAxis_iff_minimal_edge_projections ho hproper hF hsP).mp hm
    obtain ⟨_, hle, hdd, hpp⟩ := compare hs ht
    exact (medialAxis_iff_minimal_edge_projections ho hproper hF hp).mpr
      ⟨i, j, fun he => hne ((hpp i j).mpr he), (hdd i j).mp heq,
        fun k => (hle i k).mp (hmin k)⟩
  exact fun s hs t ht => ⟨transfer hs ht, transfer ht hs⟩
private theorem contact_iff_minimal_projection {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m+1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) (i : Fin m) :
    let p (j : Fin m) := closestOnEdge x (v j.castSucc) (v j.succ)
    p i ∈ medialContacts P x ↔ ∀ j, dist x (p i) ≤ dist x (p j) := by
  intro p
  have hfront (j : Fin m) : p j ∈ frontier P := hF.symm ▸
    mem_iUnion.mpr ⟨j, closestOnEdge_mem _ _ _⟩
  have hr := clearance_eq_infDist_frontier ho hproper hx
  have hb (j : Fin m) : clearance P x ≤ dist x (p j) := hr.trans_le (infDist_le_dist_of_mem (hfront j))
  constructor
  · intro h j
    exact ((dist_comm _ _).trans (mem_sphere.mp h.2)).trans_le (hb j)
  · intro h
    have hmin : dist x (p i) ≤ clearance P x := by
      rw [hr, le_infDist ⟨p i, hfront i⟩]
      intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hF ▸ hy)
      exact (h j).trans (dist_closestOnEdge_le hj)
    exact ⟨hfront i, mem_sphere.mpr ((dist_comm _ _).trans (hmin.antisymm (hb i)))⟩
theorem HasQuadraticParam.exists_contact_partition {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m+1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {g : ℝ → Plane} (hg : HasQuadraticParam g) :
    let p (u : ℝ) (i : Fin m) := closestOnEdge (g u) (v i.castSucc) (v i.succ)
    ∃ cuts : Finset ℝ, ∀ left : Finset ℝ, ∀ s ∈ signInterval cuts left,
      ∀ t ∈ signInterval cuts left, g s ∈ P → g t ∈ P →
        (∀ i, p s i ∈ medialContacts P (g s) ↔ p t i ∈ medialContacts P (g t)) ∧
        (∀ i j, p s i = p s j ↔ p t i = p t j) := by
  obtain ⟨c, u, w, hw⟩ := hg
  let f : Coordinates := fun i => C (c i) + X * C (u i) + X^2 * C (w i)
  have he : g = evalPlane f := by
    funext t
    ext i
    rw [hw, evalPlane_coord]
    simp [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  subst g
  intro p
  refine ⟨polynomialCuts (edgeTests v f), fun left s hs t ht hsp htp => ?_⟩
  obtain ⟨_, hd, _, hp⟩ := projection_comparisons_on_cell v f (Subset.rfl) hs ht
  refine ⟨fun i => ?_, hp⟩
  apply (contact_iff_minimal_projection ho hproper hF hsp i).trans
  apply Iff.trans _ (contact_iff_minimal_projection ho hproper hF htp i).symm
  exact forall_congr' (hd i)
theorem exists_medialAxis_bisector_partition_refining {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) (k : BisectorCode m)
    (extra : Finset ℝ) :
    ∃ (cuts points : Finset ℝ) (cells : Finset (Finset ℝ)),
      extra ⊆ cuts ∧ points ⊆ cuts ∧ cells ⊆ cuts.powerset ∧
      (bisectorParam v k) ⁻¹' medialAxis P =
        (points : Set ℝ) ∪ ⋃ left ∈ cells, signInterval cuts left := by
  classical
  obtain ⟨f, hf⟩ := bisectorParam_has_polynomial_coordinates v k
  have heq : bisectorParam v k = evalPlane f := by
    funext t
    ext i
    exact hf t i
  rw [heq]
  let cuts := polynomialCuts (edgeTests v f) ∪ extra
  obtain ⟨points, cells, hp, hc, he⟩ := exists_signInterval_partition cuts
    (S := evalPlane f ⁻¹' medialAxis P) (fun left _ =>
      medialAxis_const_on_signInterval ho hproper hF f cuts left Finset.subset_union_left)
  exact ⟨cuts, points, cells, Finset.subset_union_right, hp, hc, he⟩
theorem exists_medialAxis_bisector_partition {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) (k : BisectorCode m) :
    ∃ (cuts points : Finset ℝ) (cells : Finset (Finset ℝ)),
      points ⊆ cuts ∧ cells ⊆ cuts.powerset ∧
      (bisectorParam v k) ⁻¹' medialAxis P =
        (points : Set ℝ) ∪ ⋃ left ∈ cells, signInterval cuts left := by
  obtain ⟨cuts, points, cells, _, hpoints, hcells, heq⟩ :=
    exists_medialAxis_bisector_partition_refining ho hproper hF k ∅
  exact ⟨cuts, points, cells, hpoints, hcells, heq⟩
theorem JordanPolygon.exists_medialAxis_interval_pieces {P : Set Plane} (hp : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane),
      let K := {k : BisectorCode m // Function.Injective (bisectorParam v k)}
      ∃ (cuts points : K → Finset ℝ) (cells : K → Finset (Finset ℝ)),
        (∀ i, points i ⊆ cuts i ∧ cells i ⊆ (cuts i).powerset) ∧
        medialAxis P = ⋃ i : K, (bisectorParam v i.val) ''
          ((points i : Set ℝ) ∪ ⋃ left ∈ cells i, signInterval (cuts i) left) := by
  classical
  obtain ⟨m, v, hF, hcover⟩ := hp.exists_medialAxis_bisector_cover
  have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  let K := {k : BisectorCode m // Function.Injective (bisectorParam v k)}
  have H (i : K) := exists_medialAxis_bisector_partition hp.1 hproper hF i.val
  choose cuts points cells hpoints hcells heq using H
  refine ⟨m, v, cuts, points, cells, fun i => ⟨hpoints i, hcells i⟩, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, t, ht⟩ := hcover x hx
    let i : K := ⟨k, hk⟩
    have ht' : t ∈ (bisectorParam v i.val) ⁻¹' medialAxis P := by
      change bisectorParam v k t ∈ medialAxis P
      rwa [ht]
    exact mem_iUnion.mpr ⟨i, t, heq i ▸ ht', ht⟩
  · intro hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    change t ∈ (bisectorParam v i.val) ⁻¹' medialAxis P
    rwa [heq i]
theorem isBounded_preimage_bisectorParam {P : Set Plane} (hb : Bornology.IsBounded P)
    {m : ℕ} {v : Fin (m + 1) → Plane} {k : BisectorCode m}
    (hinj : Function.Injective (bisectorParam v k)) :
    Bornology.IsBounded (bisectorParam v k ⁻¹' P) := by
  obtain ⟨u, c, h⟩ := bisectorParam_has_affine_inverse hinj
  let f := fun z : Plane => ⟪u, z⟫_ℝ + c
  have hc : Continuous f := by unfold f; fun_prop
  have hB : Bornology.IsBounded (f '' closure P) := (hb.isCompact_closure.image hc).isBounded
  apply hB.subset
  intro t ht
  exact ⟨bisectorParam v k t, subset_closure ht, h t⟩
theorem isBounded_medialAxis_signInterval {P : Set Plane} (hb : Bornology.IsBounded P)
    {m : ℕ} {v : Fin (m + 1) → Plane} {k : BisectorCode m}
    (hinj : Function.Injective (bisectorParam v k)) {cuts left : Finset ℝ}
    (hsub : signInterval cuts left ⊆ bisectorParam v k ⁻¹' medialAxis P) :
    Bornology.IsBounded (signInterval cuts left) :=
  (isBounded_preimage_bisectorParam hb hinj).subset (fun _ ht => (hsub ht).1)
private def affineReadbackPoly (f : Coordinates) (u : Plane) (c : ℝ) : Polynomial ℝ :=
  C (u 0) * f 0 + C (u 1) * f 1 + C c
private theorem eval_affineReadbackPoly (f : Coordinates) (u : Plane) (c t : ℝ) :
    (affineReadbackPoly f u c).eval t = ⟪u, evalPlane f t⟫_ℝ + c := by
  simp only [affineReadbackPoly, eval_add, eval_mul, eval_C, PiLp.inner_apply, Fin.sum_univ_two,
    Real.inner_apply, evalPlane_coord]
private theorem polynomial_surjective_of_leftInverse {p q : Polynomial ℝ}
    (h : ∀ t, q.eval (p.eval t) = t) : Function.Surjective p.eval := by
  have hc : q.comp p = X := by
    apply Polynomial.eq_of_infinite_eval_eq
    have he : {t : ℝ | (q.comp p).eval t = X.eval t} = univ := by
      ext t
      simp [h]
    rw [he]
    exact Set.infinite_univ
  have hdeg : p.natDegree ≤ 1 := by
    have hd : q.natDegree * p.natDegree = 1 := by
      rw [← Polynomial.natDegree_comp, hc, Polynomial.natDegree_X]
    exact Nat.le_of_dvd Nat.zero_lt_one ⟨q.natDegree, by simpa [mul_comm] using hd.symm⟩
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  have hne : a ≠ 0 := by
    intro ha
    have h₀ := h 0
    have h₁ := h 1
    simp [ha] at h₀ h₁
    linarith
  intro y
  refine ⟨(y - b) / a, ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_X]
  field_simp [hne]
  ring
theorem bisectorParam_range_eq_or_finite_inter {m : ℕ} {v : Fin (m + 1) → Plane}
    {k l : BisectorCode m} (hk : Function.Injective (bisectorParam v k))
    (hl : Function.Injective (bisectorParam v l)) :
    range (bisectorParam v k) = range (bisectorParam v l) ∨
      (range (bisectorParam v k) ∩ range (bisectorParam v l)).Finite := by
  let g := bisectorParam v k
  let h := bisectorParam v l
  obtain ⟨f, hf⟩ := bisectorParam_has_polynomial_coordinates v k
  obtain ⟨e, he⟩ := bisectorParam_has_polynomial_coordinates v l
  obtain ⟨ug, cg, hginv⟩ := bisectorParam_has_affine_inverse hk
  obtain ⟨uh, ch, hhinv⟩ := bisectorParam_has_affine_inverse hl
  have hg : g = evalPlane f := by funext t; ext i; exact hf t i
  have hh : h = evalPlane e := by funext t; ext i; exact he t i
  let p := affineReadbackPoly f uh ch
  let q := affineReadbackPoly e ug cg
  have hp (t : ℝ) : p.eval t = ⟪uh, g t⟫_ℝ + ch := by
    change (affineReadbackPoly f uh ch).eval t = _
    rw [eval_affineReadbackPoly, hg]
  have hq (t : ℝ) : q.eval t = ⟪ug, h t⟫_ℝ + cg := by
    change (affineReadbackPoly e ug cg).eval t = _
    rw [eval_affineReadbackPoly, hh]
  let r (i : Fin 2) := (e i).comp p - f i
  have hr (i : Fin 2) (t : ℝ) : (r i).eval t = h (p.eval t) i - g t i := by
    change ((e i).comp p - f i).eval t = _
    rw [eval_sub, eval_comp, hg, hh, evalPlane_coord, evalPlane_coord]
  by_cases hz : ∀ i, r i = 0
  · left
    have hmatch (t : ℝ) : h (p.eval t) = g t := by
      ext i
      apply sub_eq_zero.mp
      rw [← hr i t, hz i, eval_zero]
    have hsur : Function.Surjective p.eval := polynomial_surjective_of_leftInverse
      (q := q) (fun t => by rw [hq, hmatch]; exact hginv t)
    change range g = range h
    apply subset_antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨p.eval t, hmatch t⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨t, rfl⟩ := hsur s
      exact ⟨t, (hmatch t).symm⟩
  · right
    classical
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    apply (((r i).roots.toFinset.finite_toSet).image g).subset
    rintro z ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
    change g t = z at ht
    change h s = z at hs
    have hps : p.eval t = s := by rw [hp, ht, ← hs]; exact hhinv s
    refine ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hi).mpr ?_), ht⟩
    change (r i).eval t = 0
    rw [hr, hps, ht, hs, sub_self]
theorem JordanPolygon.exists_medialAxis_disjoint_interval_pieces_refining_with_quadratic {P : Set Plane}
    (hp : JordanPolygon P) (selected : Finset Plane) :
    ∃ (I : Type) (f : I → ℝ → Plane) (cuts points : I → Finset ℝ)
      (cells : I → Finset (Finset ℝ)), Finite I ∧
      (∀ i, Function.Injective (f i) ∧ Continuous (f i) ∧
        points i ⊆ cuts i ∧ cells i ⊆ (cuts i).powerset) ∧
      (∀ i, ∀ c ∈ cells i, Bornology.IsBounded (signInterval (cuts i) c)) ∧
      (∀ i j, i ≠ j → ∀ c ∈ cells i, Disjoint (f i '' signInterval (cuts i) c) (range (f j))) ∧
      (medialAxis P = ⋃ i : I, f i '' ((points i : Set ℝ) ∪ ⋃ c ∈ cells i, signInterval (cuts i) c)) ∧
      (∀ i t, f i t ∈ selected → t ∈ cuts i) ∧
      ∀ i, HasQuadraticParam (f i) := by
  classical
  obtain ⟨m, v, hF, hcover⟩ := hp.exists_medialAxis_bisector_cover
  have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  let K := {k : BisectorCode m // Function.Injective (bisectorParam v k)}
  let trace (k : K) := range (bisectorParam v k.val)
  let traces := range trace
  let I := traces
  have hfinite : traces.Finite := finite_range trace
  have : Finite I := hfinite.to_subtype
  let index (i : I) : K := i.property.choose
  let f (i : I) := bisectorParam v (index i).val
  have htrace (i : I) : range (f i) = i.val := i.property.choose_spec
  have hinj (i : I) : Function.Injective (f i) := (index i).property
  have hcont (i : I) : Continuous (f i) := by
    obtain ⟨c, hc⟩ := bisectorParam_has_polynomial_coordinates v (index i).val
    have he : f i = evalPlane c := by
      funext t
      ext j
      exact hc t j
    exact he.symm ▸ continuous_evalPlane c
  let crossing (i : I) : Set ℝ := ⋃ j : {j : I // j ≠ i}, (f i) ⁻¹' (range (f i) ∩ range (f j.val))
  have hcross (i : I) : (crossing i).Finite := by
    apply finite_iUnion
    intro j
    have hf := bisectorParam_range_eq_or_finite_inter (hinj i) (hinj j.val)
    have hd : range (f i) ≠ range (f j.val) := by
      rw [htrace, htrace]
      exact fun h => j.property (Subtype.ext h.symm)
    exact (hf.resolve_left hd).preimage (hinj i).injOn
  have hselected (i : I) : ((f i) ⁻¹' (selected : Set Plane)).Finite :=
    selected.finite_toSet.preimage (hinj i).injOn
  let extra (i : I) := (hcross i).toFinset ∪ (hselected i).toFinset
  have part (i : I) := exists_medialAxis_bisector_partition_refining hp.1 hproper hF (index i).val (extra i)
  choose cuts points cells hextra hpoints hcells heq using part
  refine ⟨I, f, cuts, points, cells, inferInstance,
    fun i => ⟨hinj i, hcont i, hpoints i, hcells i⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c hc
    apply isBounded_medialAxis_signInterval hp.2.1 (hinj i)
    rw [heq i]
    exact fun t ht => Or.inr (mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, ht⟩⟩)
  · intro i j hij c _
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ hj
    have he : t ∈ extra i := Finset.mem_union.mpr (Or.inl ((hcross i).mem_toFinset.mpr
      (mem_iUnion.mpr ⟨⟨j, hij.symm⟩, ⟨mem_range_self t, hj⟩⟩)))
    exact notMem_cuts_of_mem_signInterval ht (hextra i he)
  · ext x
    constructor
    · intro hx
      obtain ⟨k, hk, hx'⟩ := hcover x hx
      let i : I := ⟨range (bisectorParam v k), ⟨⟨k, hk⟩, rfl⟩⟩
      have hrange : x ∈ range (f i) := (htrace i).symm ▸ hx'
      obtain ⟨t, ht⟩ := hrange
      have hpre : t ∈ (f i) ⁻¹' medialAxis P := by
        change f i t ∈ medialAxis P
        rwa [ht]
      exact mem_iUnion.mpr ⟨i, t, heq i ▸ hpre, ht⟩
    · intro hx
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
      change t ∈ (f i) ⁻¹' medialAxis P
      rwa [heq i]
  · intro i t ht
    exact hextra i (Finset.mem_union.mpr (Or.inr ((hselected i).mem_toFinset.mpr ht)))
  · intro i
    exact bisectorParam_hasQuadraticParam v (index i).val
theorem JordanPolygon.exists_medialAxis_disjoint_interval_pieces_refining {P : Set Plane}
    (hp : JordanPolygon P) (selected : Finset Plane) :
    ∃ (I : Type) (f : I → ℝ → Plane) (cuts points : I → Finset ℝ)
      (cells : I → Finset (Finset ℝ)), Finite I ∧
      (∀ i, Function.Injective (f i) ∧ Continuous (f i) ∧
        points i ⊆ cuts i ∧ cells i ⊆ (cuts i).powerset) ∧
      (∀ i, ∀ c ∈ cells i, Bornology.IsBounded (signInterval (cuts i) c)) ∧
      (∀ i j, i ≠ j → ∀ c ∈ cells i, Disjoint (f i '' signInterval (cuts i) c) (range (f j))) ∧
      (medialAxis P = ⋃ i : I, f i '' ((points i : Set ℝ) ∪ ⋃ c ∈ cells i, signInterval (cuts i) c)) ∧
      ∀ i t, f i t ∈ selected → t ∈ cuts i := by
  obtain ⟨I, f, cuts, points, cells, hfin, hf, hb, hd, he, hs, _⟩ :=
    hp.exists_medialAxis_disjoint_interval_pieces_refining_with_quadratic selected
  exact ⟨I, f, cuts, points, cells, hfin, hf, hb, hd, he, hs⟩
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisGraph ===
section
namespace Mo510489
open Set Metric Filter
open scoped Topology
open OMA.S_mo_510489
noncomputable section
private theorem closure_image_Ioo_eq_image_Icc {f : ℝ → Plane} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) : closure (f '' Ioo a b) = f '' Icc a b := by
  apply subset_antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hf).isClosed
  · rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image hf
theorem JordanPolygon.exists_medialAxis_embedded_graph_with_quadratic {P : Set Plane} (hp : JordanPolygon P)
    (selected : Finset Plane := ∅) :
    ∃ (J : Type) (f : J → ℝ → Plane) (a b : J → ℝ) (vertices : Finset Plane),
      Finite J ∧
      (∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧ a j < b j ∧
        f j (a j) ∈ vertices ∧ f j (b j) ∈ vertices) ∧
      (∀ j, Disjoint (f j '' Ioo (a j) (b j)) (vertices : Set Plane)) ∧
      Pairwise (fun i j => Disjoint (f i '' Ioo (a i) (b i)) (f j '' Ioo (a j) (b j))) ∧
      medialAxis P = ((vertices : Set Plane) ∩ P) ∪ ⋃ j : J, f j '' Ioo (a j) (b j) ∧
      (closure (medialAxis P) = (vertices : Set Plane) ∪ ⋃ j : J, f j '' Icc (a j) (b j)) ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ vertices) ∧
      ∀ j, HasQuadraticParam (f j) := by
  classical
  obtain ⟨I, f, cuts, points, cells, hfin, hf, hbounded, hdis, hrep, hcut, hquad⟩ :=
    hp.exists_medialAxis_disjoint_interval_pieces_refining_with_quadratic selected
  let J := {j : I × Finset ℝ // j.2 ∈ cells j.1 ∧ (signInterval (cuts j.1) j.2).Nonempty}
  have hJ : Finite J := by
    apply Finite.of_injective (fun j : J => (⟨j.val.1, ⟨j.val.2, j.property.1⟩⟩ : Σ i, cells i))
    intro i j h
    apply Subtype.ext
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun x : Σ i, cells i => x.2.val) h
    exact Prod.ext h₁ h₂
  let g (j : J) := f j.val.1
  have hInterval (j : J) :=
    exists_Ioo_eq_signInterval (Finset.mem_powerset.mp ((hf j.val.1).2.2.2 j.property.1))
      j.property.2 (hbounded j.val.1 j.val.2 j.property.1)
  choose a ha b hb hab hI using hInterval
  let W : Set Plane := ⋃ i : I, f i '' (points i : Set ℝ)
  let V : Set Plane := W ∪ range (fun j => g j (a j)) ∪ range (fun j => g j (b j))
  have hWfin : W.Finite := finite_iUnion (fun i => (points i).finite_toSet.image _)
  have hVfin : V.Finite := (hWfin.union (finite_range _)).union (finite_range _)
  let vertices := hVfin.toFinset
  have hvertices : (vertices : Set Plane) = V := hVfin.coe_toFinset
  have hfixed : W ⊆ medialAxis P := by
    rw [hrep]
    rintro x hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, t, Or.inl ht, rfl⟩
  have hmed : medialAxis P = W ∪ ⋃ j : J, g j '' Ioo (a j) (b j) := by
    rw [hrep]
    ext x
    constructor
    · intro hx
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
      rcases ht with ht | ht
      · exact Or.inl (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)
      · obtain ⟨c, hci⟩ := mem_iUnion.mp ht
        obtain ⟨hc, hct⟩ := mem_iUnion.mp hci
        let j : J := ⟨(i, c), hc, ⟨t, hct⟩⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, t, hI j ▸ hct, rfl⟩)
    · rintro (hx | hx)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i, t, Or.inl ht, rfl⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j.val.1, t,
          Or.inr (mem_iUnion.mpr ⟨j.val.2, mem_iUnion.mpr ⟨j.property.1, (hI j).symm ▸ ht⟩⟩), rfl⟩
  have hopen (j : J) : g j '' Ioo (a j) (b j) ⊆ medialAxis P := by
    rw [hmed]
    exact fun _ hx => Or.inr (mem_iUnion.mpr ⟨j, hx⟩)
  have hclosed (j : J) : closure (g j '' Ioo (a j) (b j)) = g j '' Icc (a j) (b j) :=
    closure_image_Ioo_eq_image_Icc (hf j.val.1).2.1 (hab j)
  have hVclosure : V ⊆ closure (medialAxis P) := by
    rintro x ((hx | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact subset_closure (hfixed hx)
    · apply closure_mono (hopen j)
      rw [hclosed]
      exact mem_image_of_mem _ ⟨le_rfl, (hab j).le⟩
    · apply closure_mono (hopen j)
      rw [hclosed]
      exact mem_image_of_mem _ ⟨(hab j).le, le_rfl⟩
  have hpoint (j : J) (i : I) {t : ℝ} (ht : t ∈ cuts i) :
      f i t ∉ g j '' Ioo (a j) (b j) := by
    by_cases heq : j.val.1 = i
    · rintro ⟨s, hs, hst⟩
      have hst' : f i s = f i t := by simpa only [g, heq] using hst
      have he := (hf i).1 hst'
      subst s
      have hs' : t ∈ signInterval (cuts j.val.1) j.val.2 := (hI j).symm ▸ hs
      exact notMem_cuts_of_mem_signInterval hs' (heq.symm ▸ ht)
    · exact fun hmem => disjoint_left.mp (hdis j.val.1 i heq j.val.2 j.property.1)
        ((hI j).symm ▸ hmem) (mem_range_self t)
  refine ⟨J, g, a, b, vertices, hJ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change Continuous (g j) ∧ Function.Injective (g j) ∧ a j < b j ∧
      g j (a j) ∈ (vertices : Set Plane) ∧ g j (b j) ∈ (vertices : Set Plane)
    rw [hvertices]
    exact ⟨(hf j.val.1).2.1, (hf j.val.1).1, hab j, Or.inl (Or.inr (mem_range_self j)),
      Or.inr (mem_range_self j)⟩
  · intro j
    rw [hvertices]
    apply disjoint_left.mpr
    rintro x hx ((hx' | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx'
      exact hpoint j i ((hf i).2.2.1 ht) hx
    · exact hpoint j i.val.1 (ha i) hx
    · exact hpoint j i.val.1 (hb i) hx
  · intro i j hij
    rw [← hI i, ← hI j]
    by_cases hidx : i.val.1 = j.val.1
    · have hcell : i.val.2 ≠ j.val.2 :=
        fun he => hij (Subtype.ext (Prod.ext hidx he))
      have hci := Finset.mem_powerset.mp ((hf i.val.1).2.2.2 i.property.1)
      have hcj := Finset.mem_powerset.mp ((hf j.val.1).2.2.2 j.property.1)
      apply disjoint_left.mpr
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
      have hts' : f i.val.1 t = f i.val.1 s := by simpa only [g, ← hidx] using hts
      have he := (hf i.val.1).1 hts'
      subst t
      exact disjoint_left.mp (disjoint_signInterval hci (hidx.symm ▸ hcj) hcell) hs (hidx.symm ▸ ht)
    · exact (hdis i.val.1 j.val.1 hidx _ i.property.1).mono_right (image_subset_range _ _)
  · rw [hvertices]
    apply subset_antisymm
    · intro x hx
      rw [hmed] at hx
      rcases hx with hx | hx
      · exact Or.inl ⟨Or.inl (Or.inl hx), (hfixed hx).1⟩
      · exact Or.inr hx
    · rintro x (⟨hx, hxP⟩ | hx)
      · obtain ⟨m, v, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
        have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
        exact medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hxP (hVclosure hx)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact hopen j hj
  · rw [hvertices]
    apply subset_antisymm
    · apply closure_minimal
      · rw [hmed]
        rintro x (hx | hx)
        · exact Or.inl (Or.inl (Or.inl hx))
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
          exact Or.inr (mem_iUnion.mpr ⟨j, image_mono Ioo_subset_Icc_self hj⟩)
      · exact hVfin.isClosed.union (isClosed_iUnion_of_finite fun j =>
          (isCompact_Icc.image (hf j.val.1).2.1).isClosed)
    · rintro x (hx | hx)
      · exact hVclosure hx
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact closure_mono (hopen j) ((hclosed j).symm ▸ hj)
  · intro x hx hm
    rw [hmed] at hm
    rcases hm with hxW | hxArc
    · change x ∈ (vertices : Set Plane)
      rw [hvertices]
      exact Or.inl (Or.inl hxW)
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hxArc
      exact (hpoint j j.val.1 (hcut j.val.1 t hx) (mem_image_of_mem _ ht)).elim
  · intro j
    exact hquad j.val.1
private theorem ray_initial_subset_of_left_endpoint {A : Set Plane} {x d : Plane}
    (hd : d ≠ 0) (hray : ∀ᶠ y in 𝓝 x, y ∈ A → ∃ t : ℝ, 0 < t ∧ y = x + t • d)
    {f : ℝ → Plane} {a b : ℝ} (hf : Continuous f) (hab : a < b) (hfa : f a = x)
    (hmed : f '' Ioo a b ⊆ A) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Ioo 0 R, x + (r / ‖d‖) • d ∈ f '' Ioo a b := by
  have hfc : Tendsto f (𝓝 a) (𝓝 x) := hfa ▸ hf.continuousAt.tendsto
  have hloc : ∀ᶠ s in 𝓝 a, f s ∈ A → ∃ t : ℝ, 0 < t ∧ f s = x + t • d :=
    hfc.eventually hray
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hloc
  let c := a + min (ε / 2) ((b - a) / 2)
  have hac : a < c := by dsimp [c]; linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))]
  have hcb : c < b := by dsimp [c]; linarith [min_le_right (ε / 2) ((b - a) / 2)]
  have hstep : c - a < ε := by dsimp [c]; linarith [min_le_left (ε / 2) ((b - a) / 2)]
  have hlocal (s : ℝ) (hs : s ∈ Ioc a c) : ∃ t : ℝ, 0 < t ∧ f s = x + t • d :=
    hball (show s ∈ ball a ε by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2])
      (hmed (mem_image_of_mem f ⟨hs.1, hs.2.trans_lt hcb⟩))
  let g := fun s => dist (f s) x
  have hg : Continuous g := hf.dist continuous_const
  have hga : g a = 0 := by simp [g, hfa]
  obtain ⟨t, ht, hc⟩ := hlocal c ⟨hac, le_rfl⟩
  have hdistance {s : ℝ} {u : ℝ} (hu : 0 < u) (he : f s = x + u • d) : g s = u * ‖d‖ := by
    simp [g, he, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hu]
  refine ⟨g c, hdistance ht hc ▸ mul_pos ht (norm_pos_iff.mpr hd), ?_⟩
  intro r hr
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hac.le hg.continuousOn
    (show r ∈ Icc (g a) (g c) by rw [hga]; exact ⟨hr.1.le, hr.2.le⟩)
  have hsa : a < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro h
    exact hr.1.ne (by rwa [← h, hga] at he)
  obtain ⟨u, hu, hu'⟩ := hlocal s ⟨hsa, hs.2⟩
  have hcoef : r / ‖d‖ = u := (div_eq_iff (norm_ne_zero_iff.mpr hd)).mpr
    (he.symm.trans (hdistance hu hu'))
  exact ⟨s, ⟨hsa, hs.2.trans_lt hcb⟩, by rw [hu', hcoef]⟩
theorem JordanPolygon.exists_medialAxis_embedded_graph {P : Set Plane} (hp : JordanPolygon P)
    (selected : Finset Plane := ∅) :
    ∃ (J : Type) (f : J → ℝ → Plane) (a b : J → ℝ) (vertices : Finset Plane),
      Finite J ∧
      (∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧ a j < b j ∧
        f j (a j) ∈ vertices ∧ f j (b j) ∈ vertices) ∧
      (∀ j, Disjoint (f j '' Ioo (a j) (b j)) (vertices : Set Plane)) ∧
      Pairwise (fun i j => Disjoint (f i '' Ioo (a i) (b i)) (f j '' Ioo (a j) (b j))) ∧
      medialAxis P = ((vertices : Set Plane) ∩ P) ∪ ⋃ j : J, f j '' Ioo (a j) (b j) ∧
      (closure (medialAxis P) = (vertices : Set Plane) ∪ ⋃ j : J, f j '' Icc (a j) (b j)) ∧
      ∀ x ∈ selected, x ∈ medialAxis P → x ∈ vertices := by
  obtain ⟨J, f, a, b, vertices, hfin, hf, hv, hd, hmed, hclosure, hs, _⟩ :=
    hp.exists_medialAxis_embedded_graph_with_quadratic selected
  exact ⟨J, f, a, b, vertices, hfin, hf, hv, hd, hmed, hclosure, hs⟩
theorem ray_initial_subset_of_endpoint {A : Set Plane} {x d : Plane}
    (hd : d ≠ 0) (hray : ∀ᶠ y in 𝓝 x, y ∈ A → ∃ t : ℝ, 0 < t ∧ y = x + t • d)
    {f : ℝ → Plane} {a b : ℝ} (hf : Continuous f) (hab : a < b)
    (hx : f a = x ∨ f b = x) (hmed : f '' Ioo a b ⊆ A) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Ioo 0 R, x + (r / ‖d‖) • d ∈ f '' Ioo a b := by
  rcases hx with h | h
  · exact ray_initial_subset_of_left_endpoint hd hray hf hab h hmed
  · have he : (fun t : ℝ => f (-t)) '' Ioo (-b) (-a) = f '' Ioo a b := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨-s, ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩, by simp⟩
    rw [← he] at hmed ⊢
    exact ray_initial_subset_of_left_endpoint hd hray (hf.comp continuous_neg) (neg_lt_neg hab)
      (by simpa using h) hmed
theorem JordanPolygon.exists_medialAxis_embedded_graph_with_boundary_leaves_with_quadratic {P : Set Plane}
    (hp : JordanPolygon P) (selected : Finset Plane := ∅) :
    ∃ (J : Type) (f : J → ℝ → Plane) (a b : J → ℝ) (vertices : Finset Plane),
      Finite J ∧
      (∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧ a j < b j ∧
        f j (a j) ∈ vertices ∧ f j (b j) ∈ vertices) ∧
      (∀ j, Disjoint (f j '' Ioo (a j) (b j)) (vertices : Set Plane)) ∧
      Pairwise (fun i j => Disjoint (f i '' Ioo (a i) (b i)) (f j '' Ioo (a j) (b j))) ∧
      medialAxis P = ((vertices : Set Plane) ∩ P) ∪ ⋃ j : J, f j '' Ioo (a j) (b j) ∧
      closure (medialAxis P) = (vertices : Set Plane) ∪ ⋃ j : J, f j '' Icc (a j) (b j) ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ vertices) ∧
      (∀ x ∈ vertices, x ∉ P → ∃! j, f j (a j) = x ∨ f j (b j) = x) ∧
      ∀ j, HasQuadraticParam (f j) := by
  obtain ⟨J, f, a, b, vertices, hfin, hf, hdisV, hdis, hmed, hclosure, hsel, hquad⟩ :=
    hp.exists_medialAxis_embedded_graph_with_quadratic selected
  refine ⟨J, f, a, b, vertices, hfin, hf, hdisV, hdis, hmed, hclosure, hsel, ?_, hquad⟩
  intro x hx hxP
  have hclosed (j : J) : IsClosed (f j '' Icc (a j) (b j)) :=
    (isCompact_Icc.image (hf j).1).isClosed
  have hVclosed : IsClosed ((vertices : Set Plane) ∩ P) :=
    ((vertices.finite_toSet.inter_of_left P).isClosed)
  have hcover : closure (medialAxis P) ⊆ ((vertices : Set Plane) ∩ P) ∪ ⋃ j, f j '' Icc (a j) (b j) := by
    apply closure_minimal ?_ (hVclosed.union (isClosed_iUnion_of_finite hclosed))
    rw [hmed]
    exact union_subset_union_right _ (iUnion_mono fun _ => image_mono Ioo_subset_Icc_self)
  have hxC : x ∈ closure (medialAxis P) := hclosure.symm ▸ Or.inl hx
  have hxe := hcover hxC
  rcases hxe with hxe | hxe
  · exact (hxP hxe.2).elim
  obtain ⟨j, s, hs, hsj⟩ := mem_iUnion.mp hxe
  have hends : f j (a j) = x ∨ f j (b j) = x := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact Or.inl (h ▸ hsj)
    rcases lt_or_eq_of_le hs.2 with h' | h'
    · exact (disjoint_left.mp (hdisV j) ⟨s, ⟨h, h'⟩, hsj⟩ hx).elim
    · exact Or.inr (h' ▸ hsj)
  refine ⟨j, hends, ?_⟩
  intro i hi
  by_contra hij
  obtain ⟨d, hd, hray⟩ := hp.exists_positiveRay_of_medialAxis_boundary hxC hxP
  have hin (k : J) : f k '' Ioo (a k) (b k) ⊆ medialAxis P := by
    rw [hmed]
    exact fun _ hz => Or.inr (mem_iUnion.mpr ⟨k, hz⟩)
  obtain ⟨Ri, hRi, hi'⟩ := ray_initial_subset_of_endpoint hd hray (hf i).1 (hf i).2.2.1 hi (hin i)
  obtain ⟨Rj, hRj, hj'⟩ := ray_initial_subset_of_endpoint hd hray (hf j).1 (hf j).2.2.1 hends (hin j)
  let r := min Ri Rj / 2
  have hr : 0 < r := half_pos (lt_min hRi hRj)
  have hr' := half_lt_self (lt_min hRi hRj)
  exact disjoint_left.mp (hdis hij) (hi' r ⟨hr, hr'.trans_le (min_le_left _ _)⟩)
    (hj' r ⟨hr, hr'.trans_le (min_le_right _ _)⟩)
theorem JordanPolygon.exists_medialAxis_embedded_graph_with_boundary_leaves {P : Set Plane}
    (hp : JordanPolygon P) (selected : Finset Plane := ∅) :
    ∃ (J : Type) (f : J → ℝ → Plane) (a b : J → ℝ) (vertices : Finset Plane),
      Finite J ∧
      (∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧ a j < b j ∧
        f j (a j) ∈ vertices ∧ f j (b j) ∈ vertices) ∧
      (∀ j, Disjoint (f j '' Ioo (a j) (b j)) (vertices : Set Plane)) ∧
      Pairwise (fun i j => Disjoint (f i '' Ioo (a i) (b i)) (f j '' Ioo (a j) (b j))) ∧
      medialAxis P = ((vertices : Set Plane) ∩ P) ∪ ⋃ j : J, f j '' Ioo (a j) (b j) ∧
      closure (medialAxis P) = (vertices : Set Plane) ∪ ⋃ j : J, f j '' Icc (a j) (b j) ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ vertices) ∧
      ∀ x ∈ vertices, x ∉ P → ∃! j, f j (a j) = x ∨ f j (b j) = x := by
  obtain ⟨J, f, a, b, vertices, hfin, hf, hv, hd, hmed, hclosure, hs, hleaf, _⟩ :=
    hp.exists_medialAxis_embedded_graph_with_boundary_leaves_with_quadratic selected
  exact ⟨J, f, a, b, vertices, hfin, hf, hv, hd, hmed, hclosure, hs, hleaf⟩
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisNoLoops ===
section
namespace Mo510489
open Set Metric
open scoped Topology
open OMA.S_mo_510489
noncomputable section
private theorem isPathConnected_compl_unitBall : IsPathConnected (ball (0 : Plane) 1)ᶜ := by
  have hsphere : IsPathConnected (sphere (0 : Plane) 1) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [Plane]) _ zero_le_one
  have hs : sphere (0 : Plane) 1 ⊆ (ball (0 : Plane) 1)ᶜ := fun x hx hx' =>
    (mem_ball_zero_iff.mp hx').ne (mem_sphere_zero_iff_norm.mp hx)
  obtain ⟨z, hz, hjoin⟩ := hsphere
  refine ⟨z, hs hz, ?_⟩
  intro x hx
  have hnorm : 1 ≤ ‖x‖ := le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h))
  have hpos : 0 < ‖x‖ := zero_lt_one.trans_le hnorm
  let u := ‖x‖⁻¹
  have hu : 0 < u := inv_pos.mpr hpos
  have hu' : u ≤ 1 := inv_le_one_of_one_le₀ hnorm
  have hus : u • x ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hu]
    exact inv_mul_cancel₀ hpos.ne'
  have hj : JoinedIn (Icc u 1) u 1 := ((convex_Icc u 1).isPathConnected ⟨u, le_rfl, hu'⟩).joinedIn
    u ⟨le_rfl, hu'⟩ 1 ⟨hu', le_rfl⟩
  have hj' := hj.map (f := fun t : ℝ => t • x) (continuous_id.smul continuous_const)
  have hrad : (fun t : ℝ => t • x) '' Icc u 1 ⊆ (ball (0 : Plane) 1)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ h
    have hn := mem_ball_zero_iff.mp h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu.le.trans ht.1)] at hn
    have hm := mul_le_mul_of_nonneg_right ht.1 hpos.le
    rw [show u * ‖x‖ = 1 from inv_mul_cancel₀ hpos.ne'] at hm
    exact hn.not_ge hm
  exact ((hjoin hus).mono hs).trans (by simpa using hj'.mono hrad)
theorem JordanPolygon.isPathConnected_compl_medialAxis {P : Set Plane} (hp : JordanPolygon P) :
    IsPathConnected (medialAxis P)ᶜ := by
  obtain ⟨e, he⟩ := hp.exists_planeHomeomorph_image_ball
  have hproper : P ≠ univ := hp.2.1.isCompact_closure.ne_univ ∘ (fun h => by rw [h, closure_univ])
  have hcomp : Pᶜ = e '' (ball (0 : Plane) 1)ᶜ := by
    rw [← he, e.image_compl]
  exact Mo510489.isPathConnected_compl_medialAxis hp.1 hproper
    (hcomp.symm ▸ isPathConnected_compl_unitBall.image e.continuous)
theorem JordanPolygon.no_sphereHomeomorph_subset_medialAxis {P C : Set Plane} (hp : JordanPolygon P)
    (hC : C ⊆ medialAxis P) : IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨F, hF⟩ := polygonSphereExtension_of_schoenflies e
  let W := F.symm '' (medialAxis P)ᶜ
  have hw : IsPathConnected W := hp.isPathConnected_compl_medialAxis.image F.symm.continuous
  have hproper : P ≠ univ := hp.2.1.isCompact_closure.ne_univ ∘ (fun h => by rw [h, closure_univ])
  have hinside : ∃ x ∈ W, ‖x‖ < 1 := by
    by_contra! h
    have hsub : F '' ball (0 : Plane) 1 ⊆ medialAxis P := by
      rintro _ ⟨x, hx, rfl⟩
      by_contra hxm
      have hxw : x ∈ W := ⟨F x, hxm, F.symm_apply_apply x⟩
      exact (mem_ball_zero_iff.mp hx).not_ge (h x hxw)
    have h0 : F 0 ∈ F '' ball (0 : Plane) 1 := mem_image_of_mem F (mem_ball_self zero_lt_one)
    have hi := interior_mono hsub
    rw [(F.isOpenMap _ isOpen_ball).interior_eq, interior_medialAxis_eq_empty hp.1 hproper] at hi
    exact hi h0
  have houtside : ∃ y ∈ W, 1 < ‖y‖ := by
    let K := F.symm '' closure P ∪ closedBall (0 : Plane) 1
    have hK : IsCompact K := (hp.2.1.isCompact_closure.image F.symm.continuous).union (isCompact_closedBall _ _)
    obtain ⟨y, hy⟩ := nonempty_compl.mpr hK.ne_univ
    have hy' : F y ∉ medialAxis P := fun hm => hy (Or.inl ⟨F y, subset_closure hm.1, F.symm_apply_apply y⟩)
    exact ⟨y, ⟨F y, hy', F.symm_apply_apply y⟩,
      lt_of_not_ge (fun h => hy (Or.inr (mem_closedBall_zero_iff.mpr h)))⟩
  obtain ⟨x, hx, hx'⟩ := hinside
  obtain ⟨y, hy, hy'⟩ := houtside
  have horder : OrdConnected ((fun z : Plane => ‖z‖) '' W) :=
    (hw.isConnected.isPreconnected.image _ continuous_norm.continuousOn).ordConnected
  obtain ⟨z, hz, hz'⟩ := horder.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ⟨hx'.le, hy'.le⟩
  obtain ⟨w, hw', rfl⟩ := hz
  have hs : F.symm w ∈ sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.mpr hz'
  exact hw' (hC (hF ▸ ⟨F.symm w, hs, F.apply_symm_apply w⟩))
private theorem eventually_mem_medialAxis_of_mem_closure_diff {P : Set Plane}
    (hp : JordanPolygon P) (x : Plane) :
    ∀ᶠ y in 𝓝 x, y ∈ closure (medialAxis P) \ {x} → y ∈ medialAxis P := by
  obtain ⟨m, v, _, hcover⟩ := hp.exists_medialAxis_boundary_vertex_cover
  obtain ⟨n, w, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
  have hclosed : IsClosed (range v \ {x}) := ((finite_range v).sdiff).isClosed
  have hstay : ∀ᶠ y in 𝓝 x, y ∉ range v \ {x} :=
    hclosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  filter_upwards [hstay] with y hy hz
  have hyP : y ∈ P := by
    by_contra h
    exact hy ⟨hcover ⟨hz.1, h⟩, hz.2⟩
  have hproper : P ≠ univ := hp.2.1.isCompact_closure.ne_univ ∘ (fun h => by rw [h, closure_univ])
  exact medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hyP hz.1
theorem JordanPolygon.no_sphereHomeomorph_subset_closure_medialAxis {P C : Set Plane}
    (hp : JordanPolygon P) (hC : C ⊆ closure (medialAxis P)) :
    IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C) := by
  refine ⟨fun e => ?_⟩
  by_cases hsub : C ⊆ medialAxis P
  · exact (hp.no_sphereHomeomorph_subset_medialAxis hsub).false e
  obtain ⟨x, hxC, hxM⟩ := Set.not_subset.mp hsub
  have hx := hC hxC
  have hxP : x ∉ P := by
    obtain ⟨n, w, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
    have hproper : P ≠ univ := hp.2.1.isCompact_closure.ne_univ ∘ (fun h => by rw [h, closure_univ])
    exact fun h => hxM (medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne h hx)
  obtain ⟨d, hd, hlocal⟩ := hp.exists_positiveRay_of_medialAxis_boundary hx hxP
  let A := closure (medialAxis P) \ {x}
  have hray : ∀ᶠ y in 𝓝 x, y ∈ A → ∃ t : ℝ, 0 < t ∧ y = x + t • d := by
    filter_upwards [eventually_mem_medialAxis_of_mem_closure_diff hp x, hlocal] with y hy hy' hz
    exact hy' (hy hz)
  let h := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
    (planeUnitSphereHomeomorph.symm.trans e)
  let q := h.symm ⟨x, hxC⟩
  let f (t : ℝ) : Plane := (h (q + (t : AddCircle (1 : ℝ)))).val
  have hf : Continuous f := continuous_subtype_val.comp
    (h.continuous.comp (continuous_const.add (AddCircle.continuous_mk' (1 : ℝ))))
  have hf₀ : f 0 = x := by simp [f, q]
  have hf₁ : f 1 = x := by simpa [f, AddCircle.coe_period] using hf₀
  have hinj : InjOn f (Ico (0 : ℝ) 1) := by
    intro s hs t ht he
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1)
      (by simpa using hs) (by simpa using ht)).mp (add_left_cancel (h.injective (Subtype.ext he)))
  have hmem : f '' Ioo (0 : ℝ) 1 ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hC (h _).property, ?_⟩
    intro he
    have ht0 := hinj ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ (he.trans hf₀.symm)
    exact ht.1.ne' ht0
  obtain ⟨R, hR, hR'⟩ := ray_initial_subset_of_endpoint hd hray hf (show (0 : ℝ) < 1 / 2 by norm_num)
    (Or.inl hf₀) ((image_mono (Ioo_subset_Ioo_right (by norm_num))).trans hmem)
  obtain ⟨S, hS, hS'⟩ := ray_initial_subset_of_endpoint hd hray hf (show (1 / 2 : ℝ) < 1 by norm_num)
    (Or.inr hf₁) ((image_mono (Ioo_subset_Ioo_left (by norm_num))).trans hmem)
  let r := min R S / 2
  have hr : 0 < r := half_pos (lt_min hR hS)
  have hstep := half_lt_self (lt_min hR hS)
  obtain ⟨s, hs, hs'⟩ := hR' r ⟨hr, hstep.trans_le (min_le_left _ _)⟩
  obtain ⟨t, ht, ht'⟩ := hS' r ⟨hr, hstep.trans_le (min_le_right _ _)⟩
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans (by norm_num)⟩
  have htI : t ∈ Ico (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1.le, ht.2⟩
  exact (hs.2.trans ht.1).ne (hinj hsI htI (hs'.trans ht'.symm))
theorem JordanPolygon.isPathConnected_closure_medialAxis {P : Set Plane} (hp : JordanPolygon P) :
    IsPathConnected (closure (medialAxis P)) := by
  obtain ⟨J, f, a, b, vertices, _, hf, _, _, hmed, hclosure, _, hleaf⟩ :=
    hp.exists_medialAxis_embedded_graph_with_boundary_leaves
  obtain ⟨z, hz, hpath⟩ := hp.isSimplyConnected_medialAxis.isPathConnected
  refine ⟨z, subset_closure hz, ?_⟩
  intro x hx
  have hreach (j : J) (hxj : x ∈ f j '' Icc (a j) (b j)) :
      JoinedIn (closure (medialAxis P)) z x := by
    have hab := (hf j).2.2.1
    let s := (a j + b j) / 2
    have hs : s ∈ Ioo (a j) (b j) := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hsm : f j s ∈ medialAxis P := hmed.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, s, hs, rfl⟩)
    have hxsub : f j '' Icc (a j) (b j) ⊆ closure (medialAxis P) :=
      fun _ hy => hclosure.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
    have hpc : IsPathConnected (f j '' Icc (a j) (b j)) :=
      ((convex_Icc _ _).isPathConnected ⟨s, hs.1.le, hs.2.le⟩).image (hf j).1
    exact ((hpath hsm).mono subset_closure).trans
      ((hpc.joinedIn (f j s) (mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩) x hxj).mono hxsub)
  rw [hclosure] at hx
  rcases hx with hx | hx
  · by_cases hxP : x ∈ P
    · exact (hpath (hmed.symm ▸ Or.inl ⟨hx, hxP⟩)).mono subset_closure
    · obtain ⟨j, hends, _⟩ := hleaf x hx hxP
      have hab := (hf j).2.2.1
      exact hreach j (hends.elim (fun he => ⟨a j, ⟨le_rfl, hab.le⟩, he⟩)
        (fun he => ⟨b j, ⟨hab.le, le_rfl⟩, he⟩))
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact hreach j hj
end
end Mo510489
end

-- === MOD: Mo510489.MedialAxisTree ===
section
namespace Mo510489
open Set Metric SimpleGraph
open OMA.S_mo_510489
noncomputable section
theorem JordanPolygon.exists_medialAxis_tree_with_quadratic {P : Set Plane} (hp : JordanPolygon P)
    (selected : Finset Plane := ∅) :
    ∃ E : EmbeddedArcGraph (closure (medialAxis P)),
      E.graph.IsTree ∧
      medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ E.vertices) ∧
      (∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w) ∧
      ∀ j, HasQuadraticParam (E.curve j) := by
  obtain ⟨J, f, a, b, vs, hfin, hf, hdisV, hdis, hmed, hcover, hsel, hleaf, hquad⟩ :=
    hp.exists_medialAxis_embedded_graph_with_boundary_leaves_with_quadratic selected
  let E : EmbeddedArcGraph (closure (medialAxis P)) := {
    vertices := vs
    Edge := J
    finite_edge := hfin
    curve := f
    left := a
    right := b
    continuous_curve := fun j => (hf j).1
    injective_curve := fun j => (hf j).2.1
    left_lt_right := fun j => (hf j).2.2.1
    left_mem := fun j => (hf j).2.2.2.1
    right_mem := fun j => (hf j).2.2.2.2
    interior_disjoint_vertices := hdisV
    interior_pairwise_disjoint := hdis
    cover := hcover }
  refine ⟨E, E.graph_isTree hp.isPathConnected_closure_medialAxis.isConnected
    (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h), hmed, hsel, ?_, hquad⟩
  intro v hvP
  obtain ⟨j, hj, hu⟩ := hleaf v.val v.property hvP
  have hor : E.source j = v ∨ E.target j = v := hj.imp Subtype.ext Subtype.ext
  have hedge {w : E.Vertex} (hw : E.graph.Adj v w) :
      (E.source j = v ∧ E.target j = w) ∨ (E.source j = w ∧ E.target j = v) := by
    obtain ⟨i, hi⟩ := hw
    have hie : f i (a i) = v.val ∨ f i (b i) = v.val := hi.elim
      (fun h => Or.inl (congrArg Subtype.val h.1)) (fun h => Or.inr (congrArg Subtype.val h.2))
    exact hu i hie ▸ hi
  rcases hor with he | he
  · refine ⟨E.target j, ⟨j, Or.inl ⟨he, rfl⟩⟩, ?_⟩
    intro w hw
    exact (hedge hw).elim (fun h => h.2.symm)
      (fun h => (E.source_ne_target j (he.trans h.2.symm)).elim)
  · refine ⟨E.source j, ⟨j, Or.inr ⟨rfl, he⟩⟩, ?_⟩
    intro w hw
    exact (hedge hw).elim (fun h => (E.source_ne_target j (h.1.trans he.symm)).elim)
      (fun h => h.1.symm)
theorem JordanPolygon.exists_medialAxis_tree {P : Set Plane} (hp : JordanPolygon P)
    (selected : Finset Plane := ∅) :
    ∃ E : EmbeddedArcGraph (closure (medialAxis P)),
      E.graph.IsTree ∧
      medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ E.vertices) ∧
      ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w := by
  obtain ⟨E, htree, hmed, hs, hleaf, _⟩ := hp.exists_medialAxis_tree_with_quadratic selected
  exact ⟨E, htree, hmed, hs, hleaf⟩
theorem tree_edge_root_side {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} (h : G.Adj u v) (r : V) :
    (G.deleteEdges {s(u, v)}).Reachable r u ↔ ¬ (G.deleteEdges {s(u, v)}).Reachable r v := by
  let H := G.deleteEdges {s(u, v)}
  have huv : ¬ H.Reachable u v :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic) h)
  have hside {x y : V} (p : G.Walk x y) :
      H.Reachable y u ∨ H.Reachable y v → H.Reachable x u ∨ H.Reachable x v := by
    induction p with
    | nil => exact id
    | @cons x y _ hadj _ ih =>
      intro hnext
      by_cases he : s(x, y) = s(u, v)
      · rcases Sym2.eq_iff.mp he with hu | hv
        · exact Or.inl (hu.1.symm ▸ Reachable.refl u)
        · exact Or.inr (hv.1.symm ▸ Reachable.refl v)
      · have hy : H.Reachable x y := (deleteEdges_adj.mpr ⟨hadj, he⟩).reachable
        exact (ih hnext).imp (hy.trans ·) (hy.trans ·)
  constructor
  · exact fun hu hv => huv (hu.symm.trans hv)
  · intro hv
    obtain ⟨p⟩ := hG.connected r u
    exact (hside p (Or.inl (Reachable.refl u))).resolve_right hv
theorem tree_existsUnique_neighbor_toward_root {V : Type} {G : SimpleGraph V}
    (hG : G.IsTree) {u r : V} (hur : u ≠ r) :
    ∃! v, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).Reachable r v := by
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath u r
  have hn := Walk.not_nil_of_ne hur (p := p)
  have hadj := p.adj_snd hn
  have htail : s(u, p.snd) ∉ p.tail.edges := by
    have ht := hp.isTrail
    rw [← Walk.cons_tail_eq p hn, Walk.isTrail_cons] at ht
    exact ht.2
  have hreach : (G.deleteEdges {s(u, p.snd)}).Reachable p.snd r :=
    reachable_deleteEdges_iff_exists_walk.mpr ⟨p.tail, htail⟩
  refine ⟨p.snd, ⟨hadj, hreach.symm⟩, ?_⟩
  intro v hv
  have hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u r :=
    fun h => ((tree_edge_root_side hG hv.1 r).mp h.symm) hv.2
  exact hp.eq_snd_of_mem_edges (p.mem_edges_of_not_reachable_deleteEdges hnot)
theorem medialAxisTree_path_vertices_mem {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {u v : E.Vertex} (hu : u.val ∈ P) (hv : v.val ∈ P)
    {p : E.graph.Walk u v} (hp : p.IsPath) {w : E.Vertex} (hw : w ∈ p.support) : w.val ∈ P := by
  by_contra hn
  have hwu : w ≠ u := fun he => hn (he.symm ▸ hu)
  have hwv : w ≠ v := fun he => hn (he.symm ▸ hv)
  have hs : (E.graph.neighborSet w).Subsingleton :=
    fun _ ha _ hb => (hleaf w hn).unique ha hb
  exact hp.isTrail.not_mem_support_of_subsingleton_neighborSet hwu hwv hs hw
theorem medialAxisTree_path_image_subset {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {u v : E.Vertex} (hu : u.val ∈ P) (hv : v.val ∈ P)
    {p : E.graph.Walk u v} (hp : p.IsPath) : E.walkImage p ⊆ medialAxis P := by
  have hvertex {w : E.Vertex} (hw : w ∈ p.support) : w.val ∈ medialAxis P :=
    Eq.mpr (congrArg (fun s : Set Plane => w.val ∈ s) hmed)
      (Or.inl ⟨w.property, medialAxisTree_path_vertices_mem hleaf hu hv hp hw⟩)
  rintro x (⟨w, hw, rfl⟩ | hx)
  · exact hvertex hw
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  rcases (E.mem_closedArc_iff j.val x).mp hj with h | h | h
  · exact h.symm ▸ hvertex (p.fst_mem_support_of_mem_edges j.property)
  · exact h.symm ▸ hvertex (p.snd_mem_support_of_mem_edges j.property)
  · exact hmed.symm ▸ Or.inr (mem_iUnion.mpr ⟨j.val, h⟩)
end
end Mo510489
end

-- === MOD: Mo510489.BishopTreeArrival ===
section
namespace Mo510489
open Set Metric Filter SimpleGraph
open scoped Topology InnerProductSpace NNReal
open OMA.S_mo_510489 (Plane)
noncomputable section
private theorem HasQuadraticParam.diff_from {f : ℝ → Plane}
    (hf : HasQuadraticParam f) (s : ℝ) :
    ∃ u v : Plane, ∀ t, f t - f s = (t - s) • u + (t - s) ^ 2 • v := by
  obtain ⟨z, a, b, he⟩ := hf
  refine ⟨a + (2 * s) • b, b, fun t => ?_⟩
  rw [he t, he s, smul_add, smul_smul]
  have h : (t - s) * (2 * s) + (t - s) ^ 2 = t ^ 2 - s ^ 2 := by ring
  conv_rhs => rw [add_assoc, ← add_smul, h, sub_smul, sub_smul]
  abel
theorem HasQuadraticParam.exists_directed_approach {f : ℝ → Plane}
    (hf : HasQuadraticParam f) (hi : Function.Injective f)
    {s : ℝ} {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 s))
    (hside : (∀ᶠ i in atTop, s < t i) ∨ (∀ᶠ i in atTop, t i < s)) :
    ∃ v : Plane, ‖v‖ = 1 ∧ ∃ d : ℕ → Plane, ∃ k : ℕ → ℝ,
      Tendsto d atTop (𝓝 v) ∧
      ∀ᶠ i in atTop, 0 < k i ∧ f (t i) - f s = k i • d i := by
  obtain ⟨u, w, hdiff⟩ := hf.diff_from s
  have hparam : Tendsto (fun i => t i - s) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using ht.sub_const s
  by_cases hu : u = 0
  · have hw : w ≠ 0 := by
      intro h
      have hzero := hdiff (s + 1)
      rw [hu, h, smul_zero, smul_zero, zero_add] at hzero
      have hs := hi (sub_eq_zero.mp hzero)
      linarith
    have hwr := norm_pos_iff.mpr hw
    let v := ‖w‖⁻¹ • w
    refine ⟨v, ?_, fun _ => v, fun i => (t i - s) ^ 2 * ‖w‖, tendsto_const_nhds, ?_⟩
    · rw [show v = ‖w‖⁻¹ • w by rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hwr), inv_mul_cancel₀ hwr.ne']
    have hne : ∀ᶠ i in atTop, t i - s ≠ 0 := hside.elim
      (fun h => h.mono fun _ hi => (sub_pos.mpr hi).ne')
      (fun h => h.mono fun _ hi => (sub_neg.mpr hi).ne)
    filter_upwards [hne] with i hi'
    refine ⟨mul_pos (sq_pos_of_ne_zero hi') hwr, ?_⟩
    rw [hdiff, hu, smul_zero, zero_add, show v = ‖w‖⁻¹ • w by rfl, smul_smul,
      mul_assoc, mul_inv_cancel₀ hwr.ne', mul_one]
  · have hur := norm_pos_iff.mpr hu
    have hside' : ∃ σ : ℝ, |σ| = 1 ∧ σ * σ = 1 ∧
        ∀ᶠ i in atTop, 0 < σ * (t i - s) := by
      rcases hside with h | h
      · exact ⟨1, abs_one, one_mul _, h.mono fun i hi => by rw [one_mul]; exact sub_pos.mpr hi⟩
      · exact ⟨-1, by norm_num, by norm_num, h.mono fun i hi => by linarith⟩
    obtain ⟨σ, habs, hsq, hs⟩ := hside'
    let v := (σ * ‖u‖⁻¹) • u
    let d (i : ℕ) := (σ * ‖u‖⁻¹) • (u + (t i - s) • w)
    have hd : Tendsto d atTop (𝓝 v) := by
      have h := (show Tendsto (fun _ : ℕ => u) atTop (𝓝 u) from tendsto_const_nhds).add (hparam.smul
        (show Tendsto (fun _ : ℕ => w) atTop (𝓝 w) from tendsto_const_nhds))
      have h' := (show Tendsto (fun _ : ℕ => σ * ‖u‖⁻¹) atTop (𝓝 (σ * ‖u‖⁻¹))
        from tendsto_const_nhds).smul h
      simpa only [zero_smul, add_zero, d, v] using h'
    refine ⟨v, ?_, d, fun i => (σ * (t i - s)) * ‖u‖, hd, ?_⟩
    · rw [show v = (σ * ‖u‖⁻¹) • u by rfl, norm_smul, Real.norm_eq_abs,
        abs_mul, habs, one_mul, abs_of_pos (inv_pos.mpr hur), inv_mul_cancel₀ hur.ne']
    filter_upwards [hs] with i hi'
    refine ⟨mul_pos hi' hur, ?_⟩
    have hcancel : (σ * (t i - s) * ‖u‖) * (σ * ‖u‖⁻¹) = t i - s := by
      calc
        _ = (σ * σ) * (‖u‖ * ‖u‖⁻¹) * (t i - s) := by ring
        _ = _ := by rw [hsq, mul_inv_cancel₀ hur.ne', one_mul, one_mul]
    rw [hdiff, show d i = (σ * ‖u‖⁻¹) • (u + (t i - s) • w) from rfl,
      smul_smul, hcancel, smul_add, smul_smul, pow_two]
theorem HasQuadraticParam.exists_two_contact_edge_cells {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m+1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {g : ℝ → Plane} (hg : HasQuadraticParam g) (hinj : Function.Injective g)
    (hc : Continuous g) :
    let p (t : ℝ) (i : Fin m) := closestOnEdge (g t) (v i.castSucc) (v i.succ)
    ∃ cuts : Finset ℝ, ∀ left : Finset ℝ, ∀ s ∈ signInterval cuts left,
      g s ∈ medialAxis P → ∃ i j : Fin m, ∀ t ∈ signInterval cuts left, g t ∈ P →
        medialContacts P (g t) = {p t i, p t j} ∧ p t i ≠ p t j := by
  intro p
  obtain ⟨cuts, hh⟩ := hg.exists_contact_partition ho hproper hF
  refine ⟨cuts, fun left s hs hM => ?_⟩
  have hlabel {t : ℝ} {z : Plane} (hz : z ∈ medialContacts P (g t)) : ∃ i, z = p t i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hz.1)
    refine ⟨i, medialContact_eq_closestOnEdge ho hz ?_ hi⟩
    rw [hF]
    exact fun w hw => mem_iUnion.mpr ⟨i, hw⟩
  obtain ⟨u, _, hu, hul⟩ := exists_seq_strictAnti_tendsto s
  obtain ⟨d, hd, D, K, hD, hdir⟩ := hg.exists_directed_approach hinj hul
    (Or.inl (Filter.Eventually.of_forall hu))
  have hmem := hul ((isOpen_signInterval cuts left).mem_nhds hs)
  have hP := ((hc.tendsto s).comp hul) (ho.mem_nhds hM.1)
  have hmax {i} (hi : p s i ∈ medialContacts P (g s)) :
      ∀ w ∈ medialContacts P (g s), ⟪d,w-g s⟫_ℝ ≤ ⟪d,p s i-g s⟫_ℝ := by
    apply (medialContact_limit_maximizes_direction ho ((hc.tendsto s).comp hul)
      (((continuous_closestOnEdge _ _).tendsto (g s)).comp ((hc.tendsto s).comp hul)) hD
      (a := fun n => p (u n) i) _ hdir).2
    filter_upwards [hmem,hP] with n hn hpn
    exact ((hh left s hs _ hn hM.1 hpn).1 i).mp hi
  obtain ⟨a, ha, b, hb, hab⟩ := hM.2
  obtain ⟨i, rfl⟩ := hlabel ha
  obtain ⟨j, rfl⟩ := hlabel hb
  have hpair {k} (hk : p s k ∈ medialContacts P (g s)) : p s k = p s i ∨ p s k = p s j :=
    eq_or_eq_of_common_circle_projection (norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero))
      ha.2 hb.2 hk.2 hab (le_antisymm (hmax ha _ hb) (hmax hb _ ha))
      (le_antisymm (hmax ha _ hk) (hmax hk _ ha))
  refine ⟨i, j, fun t ht htp => ?_⟩
  obtain ⟨hactive, heq⟩ := hh left s hs t ht hM.1 htp
  refine ⟨?_, fun he => hab ((heq i j).mpr he)⟩
  ext w
  constructor
  · intro hw
    obtain ⟨k, rfl⟩ := hlabel hw
    exact (hpair ((hactive k).mpr hw)).imp ((heq k i).mp) ((heq k j).mp)
  · rintro (rfl | he)
    · exact (hactive i).mp ha
    · exact he ▸ (hactive j).mp hb
theorem local_scale_variation_on_quadratic_cells {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {f : ℝ → Plane} (hquad : HasQuadraticParam f)
    (hinj : Function.Injective f) (hcont : Continuous f) (lo hi : ℝ) :
    ∃ cuts : Finset ℝ, ∀ left : Finset ℝ,
      let I := signInterval cuts left ∩ Ioo lo hi
      let T : Set ↥(medialAxis P \ {root}) := {x | x.val ∈ f '' I}
      ∀ t₀ : T, ∃ U ∈ 𝓝 t₀, ∀ s ∈ U, ∀ t ∈ U, ∀ q : Plane,
        |rootFarArcScale hp hr hproper q s.val - rootFarArcScale hp hr hproper q t.val| ≤
          (3 + 2 * Real.pi) * dist s t := by
  obtain ⟨m, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  obtain ⟨cuts, H⟩ := hquad.exists_two_contact_edge_cells hp.1 hproper hF
    hinj hcont
  refine ⟨cuts, ?_⟩
  intro left I T t₀
  obtain ⟨u, hu, he⟩ := t₀.property
  obtain ⟨i, k, hpair⟩ := H left u hu.1 (he ▸ t₀.val.property.1)
  let c (t : T) := t.val.val
  let p (l : Fin m) (t : T) := closestOnEdge (c t) (v l.castSucc) (v l.succ)
  have hc : LipschitzWith 1 c := lipschitzWith_iff_dist_le_mul.mpr (fun s t => by change dist s t ≤ (1:ℝ) * dist s t; simp)
  have hL (l : Fin m) : LipschitzWith 1 (p l) := by
    simpa only [one_mul, p, Function.comp_def] using (lipschitzWith_closestOnEdge (v l.castSucc) (v l.succ)).comp hc
  have H' (t : T) : medialContacts P (c t) = {p i t, p k t} ∧ p i t ≠ p k t := by
    obtain ⟨z, hz, he⟩ := t.property
    simpa only [p, c, he] using hpair z hz.1 (he ▸ t.val.property.1.1)
  obtain ⟨U, hU, hgap⟩ := local_farArc_infDist_variation hp hr hproper T t₀
    (hL i) (hL k) (fun t => (H' t).1) (fun t => (H' t).2.symm)
  refine ⟨U, hU, fun s hs t ht q => ?_⟩
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hg := hgap s hs t ht (e q)
  change |infDist (e q) (e '' rootMedialFarArc hp hr hproper s.val) - infDist (e q) (e '' rootMedialFarArc hp hr hproper t.val)| ≤ _ at hg
  rw [infDist_image e.isometry, infDist_image e.isometry] at hg
  let D := (3 + 2 * Real.pi) * dist s t
  have hd : dist s t ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg Real.pi_pos.le (dist_nonneg (x := s) (y := t)), dist_nonneg (x := s) (y := t)]
  have hrad (a b : T) : clearance P (c a) ≤ clearance P (c b) + dist a b := infDist_le_infDist_add_dist
  have h₁ := hrad s t
  have h₂ := hrad t s
  rw [dist_comm t s] at h₂
  have h₃ := abs_le.mp hg
  change |min (clearance P (c s)) _ - min (clearance P (c t)) _| ≤ D
  rw [abs_le]
  constructor <;> rcases le_total (clearance P (c s)) (infDist q (rootMedialFarArc hp hr hproper s.val)) with h | h <;>
    rcases le_total (clearance P (c t)) (infDist q (rootMedialFarArc hp hr hproper t.val)) with h' | h' <;>
    simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h₃.1, h₃.2]
theorem local_scale_variation_on_medial_edge_cells {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) :
    ∃ cuts : Finset ℝ, ∀ left : Finset ℝ,
      let I := signInterval cuts left ∩ Ioo (E.left j) (E.right j)
      let T : Set ↥(medialAxis P \ {root}) := {x | x.val ∈ E.curve j '' I}
      ∀ t₀ : T, ∃ U ∈ 𝓝 t₀, ∀ s ∈ U, ∀ t ∈ U, ∀ q : Plane,
        |rootFarArcScale hp hr hproper q s.val - rootFarArcScale hp hr hproper q t.val| ≤
          (3 + 2 * Real.pi) * dist s t :=
  local_scale_variation_on_quadratic_cells hp hproper hr hquad
    (E.injective_curve j) (E.continuous_curve j) (E.left j) (E.right j)
theorem vertex_notMem_walkImage_of_notMem_support {K : Set Plane}
    {E : EmbeddedArcGraph K} {u v w : E.Vertex} {p : E.graph.Walk u v}
    (h : w ∉ p.support) : w.val ∉ E.walkImage p := by
  rintro (⟨z, hz, he⟩ | hArc)
  · exact h ((Subtype.ext he) ▸ hz)
  obtain ⟨j, hj⟩ := mem_iUnion.mp hArc
  rcases (E.mem_closedArc_iff j.val w.val).mp hj with he | he | hi
  · exact h ((Subtype.ext he).symm ▸ p.fst_mem_support_of_mem_edges j.property)
  · exact h ((Subtype.ext he).symm ▸ p.snd_mem_support_of_mem_edges j.property)
  · exact disjoint_left.mp (E.interior_disjoint_vertices j.val) hi w.property
theorem root_facing_openArc_subset_medialComponent {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge)
    (hor : (E.source j = x ∧ E.target j = z) ∨ (E.source j = z ∧ E.target j = x))
    (hrootSide : (E.graph.deleteEdges {s(x, z)}).Reachable root z) :
    E.openArc j ⊆ connectedComponentIn (medialAxis P \ {x.val}) root.val := by
  obtain ⟨p, hp⟩ := hTree.connected.exists_isPath x root
  have hpn := Walk.not_nil_of_ne hxr (p := p)
  have hnot : ¬ (E.graph.deleteEdges {s(x, z)}).Reachable x root := by
    intro h
    exact ((tree_edge_root_side hTree (show E.graph.Adj x z from ⟨j, hor⟩) root).mp
      h.symm) hrootSide
  have hz : z = p.snd := hp.eq_snd_of_mem_edges (p.mem_edges_of_not_reachable_deleteEdges hnot)
  have hzP : z.val ∈ P := hz.symm ▸ medialAxisTree_path_vertices_mem hleaf hx hr hp
    (by rw [← p.cons_support_tail hpn]; exact List.mem_cons_of_mem _ p.tail.start_mem_support)
  have hxout : x ∉ p.tail.support := by
    have hnd := hp.support_nodup
    rw [← p.cons_support_tail hpn, List.nodup_cons] at hnd
    exact hnd.1
  let K := E.walkImage p.tail
  let S := medialAxis P \ {x.val}
  have hKS : K ⊆ S := fun w hw =>
    ⟨medialAxisTree_path_image_subset hmed hleaf (hz ▸ hzP) hr hp.tail hw,
      fun he => vertex_notMem_walkImage_of_notMem_support hxout (he ▸ hw)⟩
  have hk : IsPreconnected K := (E.isPathConnected_walkImage p.tail).isConnected.isPreconnected
  have hrootK : root.val ∈ K := E.vertex_mem_walkImage p.tail.end_mem_support
  have hzK : z.val ∈ K := hz.symm ▸ E.vertex_mem_walkImage p.tail.start_mem_support
  obtain ⟨f, hf, hfi, h₀, h₁, hArc, _⟩ := E.exists_oriented_curve j hor
  let B := f '' Ioc (0 : ℝ) 1
  have hB : IsPreconnected B := isPreconnected_Ioc.image f hf.continuousOn
  have hzB : z.val ∈ B := ⟨1, ⟨zero_lt_one, le_rfl⟩, h₁⟩
  have hBS : B ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, fun he => ht.1.ne (hfi (h₀.trans he.symm))⟩
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · rw [hmed]
      exact Or.inr (mem_iUnion.mpr ⟨j, hArc ▸ mem_image_of_mem f ⟨ht.1, h⟩⟩)
    · rw [h₁]
      exact (hKS hzK).1
  intro w hw
  apply (hk.union z.val hzK hzB hB).subset_connectedComponentIn (Or.inl hrootK)
    (union_subset hKS hBS)
  exact Or.inr (image_mono Ioo_subset_Ioc_self (hArc.symm ▸ hw))
private theorem openArc_in_endpoint_component_away_from_vertex {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hxr : x ≠ root) (j : E.Edge)
    (hor : (E.source j = x ∧ E.target j = z) ∨ (E.source j = z ∧ E.target j = x)) :
    E.openArc j ⊆ connectedComponentIn (medialAxis P \ {root.val}) x.val := by
  obtain ⟨f, hf, _, h₀, _, he, _⟩ := E.exists_oriented_curve j hor
  let B := f '' Ico (0 : ℝ) 1
  have hB : IsPreconnected B := isPreconnected_Ico.image f hf.continuousOn
  have hxB : x.val ∈ B := ⟨0, ⟨le_rfl, zero_lt_one⟩, h₀⟩
  have hBS : B ⊆ medialAxis P \ {root.val} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, h₀]
      refine ⟨?_, fun he => hxr (Subtype.ext he)⟩
      exact Eq.mpr (congrArg (fun S : Set Plane => x.val ∈ S) hmed)
        (Or.inl ⟨x.property, hx⟩)
    · have hw : f t ∈ E.openArc j := he ▸ mem_image_of_mem f ⟨h, ht.2⟩
      refine ⟨?_, fun hh => ?_⟩
      · rw [hmed]
        exact Or.inr (mem_iUnion.mpr ⟨j, hw⟩)
      · exact disjoint_left.mp (E.interior_disjoint_vertices j) hw (hh.symm ▸ root.property)
  intro w hw
  exact hB.subset_connectedComponentIn hxB hBS (image_mono Ioo_subset_Ico_self (he.symm ▸ hw))
set_option maxHeartbeats 500000 in
theorem tendsto_angle_and_scale_on_root_facing_tree_edge {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) {s : ℝ}
    (hor : (E.source j = x ∧ E.target j = z ∧ s = E.left j) ∨
      (E.source j = z ∧ E.target j = x ∧ s = E.right j))
    (hrootSide : (E.graph.deleteEdges {Sym2.mk x z}).Reachable root z)
    {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Ioo (E.left j) (E.right j))
    (htend : Tendsto t atTop (𝓝 s)) :
    ∃ (hroot : root.val ∈ medialAxis P) (xx : ↥(medialAxis P \ {root.val}))
      (_ : xx.val = x.val) (xs : ℕ → ↥(medialAxis P \ {root.val})),
      (∀ i, (xs i).val = E.curve j (t i)) ∧
      (∀ q : Plane, Tendsto (fun i => rootFarArcScale hp hroot hproper q (xs i)) atTop
        (𝓝 (rootFarArcScale hp hroot hproper q xx))) ∧
      ∀ (q : Plane), q ∈ sphere root.val (clearance P root.val) → q ∈ P →
        q ∉ medialNearArc hp hroot xx.property hproper →
        Tendsto (fun i => rootFarArcSineMax hp hroot hproper
          (Complex.orthonormalBasisOneI.repr.symm q) (xs i)) atTop
          (𝓝 (rootFarArcSineMax hp hroot hproper (Complex.orthonormalBasisOneI.repr.symm q) xx)) := by
  have hxM : x.val ∈ medialAxis P := Eq.mpr (congrArg (fun S : Set Plane => x.val ∈ S) hmed)
    (Or.inl ⟨x.property, hx⟩)
  have hrM : root.val ∈ medialAxis P := Eq.mpr (congrArg (fun S : Set Plane => root.val ∈ S) hmed)
    (Or.inl ⟨root.property, hr⟩)
  have hs : E.curve j s = x.val := by
    rcases hor with ⟨h, _, rfl⟩ | ⟨_, h, rfl⟩
    · exact congrArg Subtype.val h
    · exact congrArg Subtype.val h
  have hor' : (E.source j = x ∧ E.target j = z) ∨
      (E.source j = z ∧ E.target j = x) := hor.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  have hside : (∀ᶠ i in atTop, s < t i) ∨ (∀ᶠ i in atTop, t i < s) := by
    rcases hor with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl (Filter.Eventually.of_forall fun i => (ht i).1)
    · exact Or.inr (Filter.Eventually.of_forall fun i => (ht i).2)
  obtain ⟨v, hv, d, k, hd, hdir⟩ :=
    hquad.exists_directed_approach (E.injective_curve j) htend hside
  have hin := root_facing_openArc_subset_medialComponent hTree hmed hleaf hx hr hxr j hor' hrootSide
  have hbase := openArc_in_endpoint_component_away_from_vertex hmed hx hxr j hor'
  let X := ↥(medialAxis P \ {root.val})
  let T : Set X := {w | w.val ∈ connectedComponentIn (medialAxis P \ {root.val}) x.val}
  let xx : X := ⟨x.val, hxM, fun he => hxr (Subtype.ext he)⟩
  let xxT : T := ⟨xx, mem_connectedComponentIn xx.property⟩
  let xs (i : ℕ) : X := ⟨E.curve j (t i),
    connectedComponentIn_subset _ _ (hbase (mem_image_of_mem _ (ht i)))⟩
  let xsT (i : ℕ) : T := ⟨xs i, hbase (mem_image_of_mem _ (ht i))⟩
  have htlim : Tendsto xsT atTop (𝓝 xxT) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    change Tendsto (E.curve j ∘ t) atTop (𝓝 x.val)
    rw [← hs]
    exact ((E.continuous_curve j).tendsto s).comp htend
  have hdir' : ∀ᶠ i in atTop, 0 < k i ∧ (xsT i).val.val - xxT.val.val = k i • d i := by
    change ∀ᶠ i in atTop, 0 < k i ∧ E.curve j (t i) - x.val = k i • d i
    rwa [← hs]
  have hbranch := Filter.Eventually.of_forall (f := atTop) (fun i => hin (mem_image_of_mem _ (ht i)))
  refine ⟨hrM, xx, rfl, xs, fun _ => rfl, fun q =>
    tendsto_rootFarArcScale_of_directed_sequence hp hrM hproper T hv htlim hd hdir' hbranch q,
    fun q hqS hqP hqN => ?_⟩
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hqne : e q ≠ e root.val := by
    intro he
    have h := mem_sphere.mp hqS
    rw [e.injective he, _root_.dist_self] at h
    exact (clearance_pos hp.1 hproper hr).ne' h.symm
  have hqavoid (p : T) : e q ∉ e '' rootMedialFarArc hp hrM hproper p.val := by
    rintro ⟨w, hw, he⟩
    have hdisk := hp.pole_avoids_closedDisks_in_medialComponent hrM xx.property hproper
      hqS hqP hqN p.property
    exact hdisk (e.injective he ▸ sphere_subset_closedBall hw.1)
  exact tendsto_rootFarArcSineMax_of_directed_sequence hp hrM hproper T hv htlim hd hdir'
    hbranch hqne hqavoid
theorem tendsto_rootFarArcSineMax_on_root_facing_tree_edge {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) {s : ℝ}
    (hor : (E.source j = x ∧ E.target j = z ∧ s = E.left j) ∨
      (E.source j = z ∧ E.target j = x ∧ s = E.right j))
    (hrootSide : (E.graph.deleteEdges {Sym2.mk x z}).Reachable root z)
    {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Ioo (E.left j) (E.right j))
    (htend : Tendsto t atTop (𝓝 s)) :
    ∃ (hroot : root.val ∈ medialAxis P) (xx : ↥(medialAxis P \ {root.val}))
      (_ : xx.val = x.val) (xs : ℕ → ↥(medialAxis P \ {root.val})),
      (∀ i, (xs i).val = E.curve j (t i)) ∧
      ∀ (q : Plane), q ∈ sphere root.val (clearance P root.val) → q ∈ P →
        q ∉ medialNearArc hp hroot xx.property hproper →
        Tendsto (fun i => rootFarArcSineMax hp hroot hproper
          (Complex.orthonormalBasisOneI.repr.symm q) (xs i)) atTop
          (𝓝 (rootFarArcSineMax hp hroot hproper (Complex.orthonormalBasisOneI.repr.symm q) xx)) := by
  obtain ⟨hrM, xx, hxx, xs, hxs, _, hang⟩ := tendsto_angle_and_scale_on_root_facing_tree_edge
    hp hproper hTree hmed hleaf hx hr hxr j hquad hor hrootSide ht htend
  exact ⟨hrM, xx, hxx, xs, hxs, hang⟩
public def parametrizedRootFarArcSineMax {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hroot : root ∈ medialAxis P) (hproper : P ≠ univ)
    (q : ℂ) (f : ℝ → Plane) (t : ℝ) : ℝ := by
  classical
  exact if h : f t ∈ medialAxis P \ {root} then rootFarArcSineMax hp hroot hproper q ⟨f t, h⟩
    else 0
theorem tendsto_parametrizedRootFarArcSineMax_on_root_facing_tree_edge {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) {s : ℝ}
    (hor : (E.source j = x ∧ E.target j = z ∧ s = E.left j) ∨
      (E.source j = z ∧ E.target j = x ∧ s = E.right j))
    (hrootSide : (E.graph.deleteEdges {Sym2.mk x z}).Reachable root z)
    {q : Plane} (hqS : q ∈ sphere root.val (clearance P root.val)) (hqP : q ∈ P)
    (hroot : root.val ∈ medialAxis P) (hxM : x.val ∈ medialAxis P \ {root.val})
    (hqN : q ∉ medialNearArc hp hroot hxM hproper) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let A := parametrizedRootFarArcSineMax hp hroot hproper (e q) (E.curve j)
    Tendsto A (𝓝[Ioo (E.left j) (E.right j)] s) (𝓝 (A s)) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let A := parametrizedRootFarArcSineMax hp hroot hproper (e q) (E.curve j)
  let I := Ioo (E.left j) (E.right j)
  change Tendsto A (𝓝[I] s) (𝓝 (A s))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  have hbad : ∃ᶠ t in 𝓝[I] s, t ∈ I ∧ ε ≤ dist (A t) (A s) := by
    have hbad' : ∃ᶠ t in 𝓝[I] s, ε ≤ dist (A t) (A s) :=
      (not_eventually.mp hn).mono fun _ h => not_lt.mp h
    exact (hbad'.and_eventually self_mem_nhdsWithin).mono fun _ h => ⟨h.2, h.1⟩
  obtain ⟨t, ht, hbad⟩ := exists_seq_forall_of_frequently hbad
  have htl : Tendsto t atTop (𝓝 s) := ht.mono_right nhdsWithin_le_nhds
  obtain ⟨hroot', xx, hxx, xs, hxs, hlim⟩ := tendsto_rootFarArcSineMax_on_root_facing_tree_edge
    hp hproper hTree hmed hleaf hx hr hxr j hquad hor hrootSide (t := t) (fun i => (hbad i).1) htl
  have hqN' : q ∉ medialNearArc hp hroot' xx.property hproper := by
    have hxx' : xx = (⟨x.val, hxM⟩ : ↥(medialAxis P \ {root.val})) := Subtype.ext hxx
    rw [hxx']
    exact hqN
  have hs : E.curve j s = x.val := by
    rcases hor with ⟨h, _, rfl⟩ | ⟨_, h, rfl⟩
    · exact congrArg Subtype.val h
    · exact congrArg Subtype.val h
  have hA₀ : A s = rootFarArcSineMax hp hroot' hproper (e q) xx := by
    have h : E.curve j s ∈ medialAxis P \ {root.val} := hs.symm ▸ hxM
    have hv : (⟨E.curve j s, h⟩ : ↥(medialAxis P \ {root.val})) = xx :=
      Subtype.ext (hs.trans hxx.symm)
    unfold A parametrizedRootFarArcSineMax
    rw [dif_pos h, hv]
  have hA (i : ℕ) : A (t i) = rootFarArcSineMax hp hroot' hproper (e q) (xs i) := by
    have h : E.curve j (t i) ∈ medialAxis P \ {root.val} := hxs i ▸ (xs i).property
    have hv : (⟨E.curve j (t i), h⟩ : ↥(medialAxis P \ {root.val})) = xs i :=
      Subtype.ext (hxs i).symm
    unfold A parametrizedRootFarArcSineMax
    rw [dif_pos h, hv]
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp (hlim q hqS hqP hqN') ε hε).exists
  rw [← hA i, ← hA₀] at hi
  exact (hbad i).2.not_gt hi
theorem tendsto_parametrizedRootFarArcSineMax_of_eventually_on_root_facing_tree_edge
    {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) {s : ℝ}
    (hor : (E.source j = x ∧ E.target j = z ∧ s = E.left j) ∨
      (E.source j = z ∧ E.target j = x ∧ s = E.right j))
    (hrootSide : (E.graph.deleteEdges {Sym2.mk x z}).Reachable root z)
    {q : Plane} (hqS : q ∈ sphere root.val (clearance P root.val)) (hqP : q ∈ P)
    (hroot : root.val ∈ medialAxis P) (hxM : x.val ∈ medialAxis P \ {root.val})
    (hqN : q ∉ medialNearArc hp hroot hxM hproper)
    {ι : Type*} {L : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u L (𝓝 s))
    (huI : ∀ᶠ i in L, u i ∈ Ioo (E.left j) (E.right j))
    {p : ι → ↥(medialAxis P \ {root.val})}
    (hpEdge : ∀ᶠ i in L, (p i).val = E.curve j (u i)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    Tendsto (fun i => rootFarArcSineMax hp hroot hproper (e q) (p i)) L
      (𝓝 (rootFarArcSineMax hp hroot hproper (e q) ⟨x.val, hxM⟩)) := by
  intro e
  let A := parametrizedRootFarArcSineMax hp hroot hproper (e q) (E.curve j)
  have hs : E.curve j s = x.val := by
    rcases hor with ⟨h, _, rfl⟩ | ⟨_, h, rfl⟩
    · exact congrArg Subtype.val h
    · exact congrArg Subtype.val h
  have hA : Tendsto A (𝓝[Ioo (E.left j) (E.right j)] s) (𝓝 (A s)) :=
    tendsto_parametrizedRootFarArcSineMax_on_root_facing_tree_edge hp hproper hTree
      hmed hleaf hx hr hxr j hquad hor hrootSide hqS hqP hroot hxM hqN
  have hsA : A s = rootFarArcSineMax hp hroot hproper (e q) ⟨x.val, hxM⟩ := by
    unfold A parametrizedRootFarArcSineMax
    split
    · congr 1
      exact Subtype.ext hs
    · exact False.elim (by rename_i h; exact h (hs.symm ▸ hxM))
  rw [← hsA]
  refine (hA.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, huI⟩)).congr' ?_
  filter_upwards [hpEdge] with i hi
  change A (u i) = _
  unfold A parametrizedRootFarArcSineMax
  split
  · congr 1
    exact Subtype.ext hi.symm
  · exact False.elim (by rename_i h; exact h (hi ▸ (p i).property))
theorem exists_first_angle_threshold_of_left_tendsto {g : ℝ → ℝ} {a b κ : ℝ}
    (hab : a ≤ b) (ha : g a < κ) (hb : κ ≤ g b)
    (hclosed : IsClosed (Icc a b ∩ {t | κ ≤ g t}))
    (hleft : ∀ t ∈ Ioc a b, Tendsto g (𝓝[Ioo a t] t) (𝓝 (g t))) :
    ∃ t ∈ Ioc a b, g t = κ ∧ (∀ s ∈ Ico a t, g s < κ) ∧
      IsGreatest (g '' Icc a t) κ := by
  let F := Icc a b ∩ {t | κ ≤ g t}
  have hF : IsCompact F := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hF.exists_isMinOn ⟨b, ⟨hab, le_rfl⟩, hb⟩ continuous_id.continuousOn
  have hat : a < t := lt_of_le_of_ne ht.1.1 (fun h => ha.not_ge (h.symm ▸ ht.2))
  have hbefore (s : ℝ) (hs : s ∈ Ico a t) : g s < κ := by
    by_contra! h
    exact hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, h⟩)
  have : (𝓝[Ioo a t] t).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo hat.ne]
    exact ⟨hat.le, le_rfl⟩
  have hmem : ∀ᶠ s in 𝓝[Ioo a t] t, s ∈ Ioo a t := self_mem_nhdsWithin
  have hle : g t ≤ κ := isClosed_Iic.mem_of_tendsto (hleft t ⟨hat, ht.1.2⟩)
    (hmem.mono fun s hs => (hbefore s ⟨hs.1.le, hs.2⟩).le)
  have he : g t = κ := le_antisymm hle ht.2
  refine ⟨t, ⟨hat, ht.1.2⟩, he, hbefore, ⟨⟨t, ⟨hat.le, le_rfl⟩, he⟩, ?_⟩⟩
  rintro _ ⟨s, hs, rfl⟩
  rcases lt_or_eq_of_le hs.2 with hst | rfl
  · exact (hbefore s ⟨hs.1, hst⟩).le
  · exact hle
theorem JordanPolygon.exists_first_bishopAngle_threshold_on_medialComponent
    {P : Set Plane} (hp : JordanPolygon P) {root x q : Plane}
    (hroot : root ∈ medialAxis P) (hx : x ∈ medialAxis P \ {root}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere root (clearance P root)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hroot hx hproper)
    {p : ℝ → {v : ↥(medialAxis P \ {root}) |
      v.val ∈ connectedComponentIn (medialAxis P \ {root}) x}}
    {a b κ : ℝ} (hab : a ≤ b) (hpcont : ContinuousOn p (Icc a b)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let g (t : ℝ) := rootFarArcSineMax hp hroot hproper (e q) (p t).val
    g a < κ → κ ≤ g b →
    (∀ t ∈ Ioc a b, Tendsto g (𝓝[Ioo a t] t) (𝓝 (g t))) →
    ∃ t ∈ Ioc a b, (∀ s ∈ Ico a t, g s < κ) ∧ IsGreatest (g '' Icc a t) κ ∧
      ∃ w ∈ rootMedialFarArc hp hroot hproper (p t).val,
        bishopTangentSine (e root) (e q) (e w) (Complex.I * (e w - e (p t).val.val)) = κ := by
  intro e g ha hb hleft
  have hclosed := hpcont.preimage_isClosed_of_isClosed isClosed_Icc
    (hp.isClosed_superlevel_bishopAngle_on_medialComponent hroot hx hproper hqS hqP hqN κ)
  obtain ⟨t, ht, htκ, hbefore, hmax⟩ :=
    exists_first_angle_threshold_of_left_tendsto hab ha hb hclosed hleft
  let c := (p t).val
  have hqne : e q ≠ e root := by
    intro he
    have h := mem_sphere.mp hqS
    rw [e.injective he, _root_.dist_self] at h
    exact (clearance_pos hp.1 hproper hroot.1).ne' h.symm
  have hroot' : root ∈ medialAxis P \ {c.val} :=
    ⟨hroot, fun he => c.property.2 he.symm⟩
  have havoid : e q ∉ e '' rootMedialFarArc hp hroot hproper c := by
    rintro ⟨w, hw, he⟩
    exact hp.pole_avoids_closedDisks_in_medialComponent hroot hx hproper hqS hqP hqN
      (p t).property (e.injective he ▸ sphere_subset_closedBall hw.1)
  let angle (w : Plane) := bishopTangentSine (e root) (e q) (e w)
    (Complex.I * (e w - e c.val))
  obtain ⟨w, hw, hwmax⟩ :=
    exists_isMaxOn_bishopFarArcSine hp c.property.1 hroot' hproper hqne havoid
  have hgreat : IsGreatest (angle '' rootMedialFarArc hp hroot hproper c) (angle w) := by
    refine ⟨mem_image_of_mem _ hw, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hwmax hz
  exact ⟨t, ht, hbefore, hmax, w, hw, hgreat.csSup_eq.symm.trans htκ⟩
theorem exists_first_angle_threshold_on_finite_traversal {g : ℝ → ℝ}
    (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v) {κ L : ℝ}
    (ha : g (v 0) < κ) (hb : κ ≤ g (v n))
    (hclosed : ∀ i < n, IsClosed (Icc (v i) (v (i+1)) ∩ {t | κ ≤ g t}))
    (hleft : ∀ i < n, ∀ t ∈ Ioc (v i) (v (i+1)), Tendsto g (𝓝[Ioo (v i) t] t) (𝓝 (g t)))
    (hstep : ∀ i < n, ∀ u ∈ Icc (v i) (v (i+1)), g u - g (v i) ≤ L * (u - v i)) :
    ∃ t ∈ Ioc (v 0) (v n), g t = κ ∧ (∀ s ∈ Ico (v 0) t, g s < κ) ∧
      IsGreatest (g '' Icc (v 0) t) κ ∧ κ - g (v 0) ≤ L * (t - v 0) := by
  have hglue (k : ℕ) (hk : k ≤ n) :
      IsClosed (Icc (v 0) (v k) ∩ {t | κ ≤ g t}) ∧
      ∀ t ∈ Ioc (v 0) (v k), Tendsto g (𝓝[Ioo (v 0) t] t) (𝓝 (g t)) := by
    induction k with
    | zero =>
      have hempty : Icc (v 0) (v 0) ∩ {t | κ ≤ g t} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t h
        have he := le_antisymm h.1.2 h.1.1
        exact ha.not_ge (he ▸ h.2)
      rw [hempty]
      simp
    | succ k ih =>
      obtain ⟨hc, hl⟩ := ih (Nat.le_of_succ_le hk)
      have hkn := Nat.lt_of_succ_le hk
      constructor
      · rw [← Icc_union_Icc_eq_Icc (hv (Nat.zero_le k)) (hv (Nat.le_succ k)), union_inter_distrib_right]
        exact hc.union (hclosed k hkn)
      · intro t ht
        by_cases h : t ≤ v k
        · exact hl t ⟨ht.1, h⟩
        · have hkt := lt_of_not_ge h
          apply (hleft k hkn t ⟨hkt, ht.2⟩).mono_left
          rw [nhdsWithin_restrict' (Ioo (v 0) t) (Ioi_mem_nhds hkt)]
          exact nhdsWithin_mono _ fun u hu => ⟨hu.2, hu.1.2⟩
  obtain ⟨hc, hl⟩ := hglue n le_rfl
  obtain ⟨t, ht, he, hbefore, hmax⟩ := exists_first_angle_threshold_of_left_tendsto
    (hv (Nat.zero_le n)) ha hb hc hl
  have H (k : ℕ) (hk : k ≤ n) :
      g (min t (v k)) - g (v 0) ≤ L * (min t (v k) - v 0) := by
    induction k with
    | zero => simp [min_eq_right ht.1.le]
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      by_cases h : t ≤ v k
      · simpa [min_eq_left h, min_eq_left (h.trans (hv (Nat.le_succ k)))] using hprev
      · have hkt := le_of_not_ge h
        rw [min_eq_right hkt] at hprev
        have hnext := hstep k (Nat.lt_of_succ_le hk) (min t (v (k+1)))
          ⟨le_min hkt (hv (Nat.le_succ k)), min_le_right _ _⟩
        linarith only [hprev, hnext]
  have hdist := H n le_rfl
  rw [min_eq_left ht.2] at hdist
  exact ⟨t, ht, he, hbefore, hmax, he ▸ hdist⟩
theorem drop_le_on_edge_of_arrival {g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hdepart : LowerSemicontinuousWithinAt g (Ioo a b) a)
    (harrive : Tendsto g (𝓝[Ioo a b] b) (𝓝 (g b)))
    (hstep : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo s b, g s - g t ≤ L * (t-s)) :
    g a - g b ≤ L * (b-a) := by
  have hn (x : ℝ) (hx : x ∈ Icc a b) : (𝓝[Ioo a b] x).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rwa [closure_Ioo hab.ne]
  have := hn b (right_mem_Icc.mpr hab.le)
  have hb (s : ℝ) (hs : s ∈ Ioo a b) : g s - g b ≤ L * (b-s) := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub harrive)
      (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.sub tendsto_const_nhds))
    have ht : ∀ᶠ t in 𝓝[Ioo a b] b, s < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.2)
    filter_upwards [ht, self_mem_nhdsWithin] with t hst ht'
    exact hstep s hs t ⟨hst, ht'.2⟩
  have := hn a (left_mem_Icc.mpr hab.le)
  by_contra! hfail
  obtain ⟨k, hbelow, hk⟩ := exists_between hfail
  apply hbelow.not_ge
  have hka : k + g b < g a := by linarith
  have hlim : Tendsto (fun s : ℝ => L * (b-s)) (𝓝[Ioo a b] a) (𝓝 (L*(b-a))) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [hdepart (k + g b) hka, self_mem_nhdsWithin] with s hs hs'
  linarith only [hs, hb s hs']
theorem drop_le_on_finite_edges_of_arrival {g : ℝ → ℝ} (v : ℕ → ℝ) (n : ℕ) {L : ℝ}
    (hv : ∀ i < n, v i < v (i+1))
    (hdepart : ∀ i < n, LowerSemicontinuousWithinAt g (Ioo (v i) (v (i+1))) (v i))
    (harrive : ∀ i < n, Tendsto g (𝓝[Ioo (v i) (v (i+1))] (v (i+1))) (𝓝 (g (v (i+1)))))
    (hstep : ∀ i < n, ∀ s ∈ Ioo (v i) (v (i+1)), ∀ t ∈ Ioo s (v (i+1)),
      g s - g t ≤ L * (t-s)) :
    g (v 0) - g (v n) ≤ L * (v n - v 0) := by
  have h (k : ℕ) (hk : k ≤ n) : g (v 0) - g (v k) ≤ L * (v k - v 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkn := Nat.lt_of_succ_le hk
      have hlast := drop_le_on_edge_of_arrival (hv k hkn) (hdepart k hkn) (harrive k hkn) (hstep k hkn)
      linarith only [ih hkn.le, hlast]
  exact h n le_rfl
private theorem drop_le_across_finite_cuts (cuts : Finset ℝ) {g : ℝ → ℝ} {L : ℝ}
    {a b : ℝ} (hab : a < b)
    (hcell : ∀ u v, a ≤ u → v ≤ b → u < v → (v = b ∨ v ∈ cuts) →
      (∀ x ∈ Ioo u v, x ∉ cuts) → g u - g v ≤ L * (v-u)) :
    g a - g b ≤ L * (b-a) := by
  classical
  induction cuts using Finset.induction_on generalizing a b with
  | empty => exact hcell a b le_rfl le_rfl hab (Or.inl rfl) (by simp)
  | @insert k S hk ih =>
    by_cases hin : k ∈ Ioo a b
    · have hleft := ih (a := a) (b := k) hin.1 (fun u v hu hv huv he hfree =>
        hcell u v hu (hv.trans hin.2.le) huv
          (he.elim (fun h => Or.inr (h.symm ▸ Finset.mem_insert_self _ _))
            (fun h => Or.inr (Finset.mem_insert_of_mem h)))
          (fun x hx (hm : x ∈ insert k S) => (Finset.mem_insert.mp hm).elim (hx.2.trans_le hv).ne (hfree x hx)))
      have hright := ih (a := k) (b := b) hin.2 (fun u v hu hv huv he hfree =>
        hcell u v (hin.1.le.trans hu) hv huv (he.imp_right Finset.mem_insert_of_mem)
          (fun x hx (hm : x ∈ insert k S) => (Finset.mem_insert.mp hm).elim (hu.trans_lt hx.1).ne' (hfree x hx)))
      linarith only [hleft, hright]
    · apply ih hab
      intro u v hu hv huv he hfree
      apply hcell u v hu hv huv (he.imp_right Finset.mem_insert_of_mem)
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hs
      · exact hin ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩
      · exact hfree x hx hs
theorem tendsto_scale_from_left_on_quadratic_edge {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (p : ℝ → ↥(medialAxis P \ {root})) {f : ℝ → Plane} (hf : HasQuadraticParam f)
    (hi : Function.Injective f) {a t : ℝ} (hc : ContinuousWithinAt p (Ioo a t) t)
    (he : (p t).val = f t) (hparam : ∀ s ∈ Ioo a t, (p s).val = f s)
    (hroot : ∀ᶠ s in 𝓝[Ioo a t] t,
      (p s).val ∈ connectedComponentIn (medialAxis P \ {(p t).val}) root)
    (q : Plane) :
    Tendsto (fun s => rootFarArcScale hp hr hproper q (p s)) (𝓝[Ioo a t] t)
      (𝓝 (rootFarArcScale hp hr hproper q (p t))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h
  have hb := (not_eventually.mp h).and_eventually (show ∀ᶠ s in 𝓝[Ioo a t] t, s ∈ Ioo a t from self_mem_nhdsWithin)
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently hb
  have hsl := hs.mono_right nhdsWithin_le_nhds
  obtain ⟨v, hv, D, k, hD, hdir⟩ := hf.exists_directed_approach hi hsl
    (Or.inr (Eventually.of_forall fun i => (hbad i).2.2))
  let T : Set ↥(medialAxis P \ {root}) := univ
  let z (u : ℝ) : T := ⟨p u, trivial⟩
  have hz : Tendsto (z ∘ s) atTop (𝓝 (z t)) := tendsto_subtype_rng.mpr (hc.tendsto.comp hs)
  have hd : ∀ᶠ i in atTop, 0 < k i ∧ (z (s i)).val.val - (z t).val.val = k i • D i := by
    filter_upwards [hdir] with i hi'
    change 0 < k i ∧ (p (s i)).val - (p t).val = _
    rwa [he, hparam _ (hbad i).2]
  have hlim := tendsto_rootFarArcScale_of_directed_sequence hp hr hproper T hv hz hD hd (hs hroot) q
  obtain ⟨i, hclose⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (hbad i).1 hclose
theorem scale_drop_along_quadratic {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {f : ℝ → Plane} (hquad : HasQuadraticParam f)
    (hinj : Function.Injective f) (hcont : Continuous f) (lo hi : ℝ) :
    ∃ cuts : Finset ℝ, ∀ a b : ℝ, a < b → ∀ (p : ℝ → ↥(medialAxis P \ {root}))
      (K : ℝ≥0), LipschitzOnWith K p (Icc a b) →
      (∀ t ∈ Ioo a b, (p t).val = f t ∧ t ∈ Ioo lo hi) →
      ∀ q : Plane, let G (t : ℝ) := rootFarArcScale hp hr hproper q (p t)
      (∀ t ∈ Ioc a b, t = b ∨ t ∈ cuts → (p t).val = f t ∧
        ∀ᶠ s in 𝓝[Ioo a t] t, (p s).val ∈ connectedComponentIn (medialAxis P \ {(p t).val}) root) →
      G a - G b ≤ (3 + 2 * Real.pi) * K * (b-a) := by
  obtain ⟨cuts, H⟩ := local_scale_variation_on_quadratic_cells hp hproper hr hquad hinj hcont lo hi
  refine ⟨cuts, ?_⟩
  intro a b hab p K hK hpedge q G harr
  apply drop_le_across_finite_cuts cuts hab
  intro u v hu hv huv he hfree
  apply drop_le_on_edge_of_arrival huv
  · intro c hc
    have hlim := hK.continuousOn u (show u ∈ Icc a b from ⟨hu, huv.le.trans hv⟩)
    exact (hlim.mono_left
      (nhdsWithin_mono u (show Ioo u v ⊆ Icc a b from fun x hx => ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩))) ((lowerSemicontinuous_rootFarArcScale hp hr hproper q) (p u) c hc)
  · obtain ⟨hend, hside⟩ := harr v ⟨hu.trans_lt huv, hv⟩ he
    have hsub : Ioo u v ⊆ Icc a b := fun x hx => ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
    exact tendsto_scale_from_left_on_quadratic_edge hp hr hproper p hquad hinj
      ((hK.continuousOn v ⟨hu.trans huv.le, hv⟩).mono hsub) hend
      (fun r h => (hpedge r ⟨hu.trans_lt h.1, h.2.trans_le hv⟩).1)
      (nhdsWithin_mono v (Ioo_subset_Ioo hu le_rfl) hside) q
  · intro s hs t ht
    let left := cuts.filter (fun r => r ≤ u)
    have hI {z : ℝ} (hz : z ∈ Ioo u v) : z ∈ signInterval cuts left := by
      classical
      apply mem_iInter.mpr
      intro r
      by_cases h : r.val ≤ u
      · simp only [left, Finset.mem_filter, r.property, h, and_self, if_true, mem_Ioi]
        exact h.trans_lt hz.1
      · have hvr : v ≤ r.val := le_of_not_gt (fun hr' => hfree r.val ⟨lt_of_not_ge h, hr'⟩ r.property)
        simp only [left, Finset.mem_filter, r.property, h, and_false, if_false, mem_Iio]
        exact hz.2.trans_le hvr
    let T : Set ↥(medialAxis P \ {root}) := {x | x.val ∈ f '' (signInterval cuts left ∩ Ioo lo hi)}
    have hin (z : Icc s t) : z.val ∈ Ioo u v := ⟨hs.1.trans_le z.property.1, z.property.2.trans_lt ht.2⟩
    let γ (z : Icc s t) : T := ⟨p z.val, by
      obtain ⟨hz, hzI⟩ := hpedge z.val ⟨hu.trans_lt (hin z).1, (hin z).2.trans_le hv⟩
      exact ⟨z.val, ⟨hI (hin z), hzI⟩, hz.symm⟩⟩
    have hγ : LipschitzWith K γ := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      exact hK.dist_le_mul _ ⟨hu.trans (hin x).1.le, (hin x).2.le.trans hv⟩
        _ ⟨hu.trans (hin y).1.le, (hin y).2.le.trans hv⟩
    apply (le_abs_self _).trans
    apply abs_sub_le_on_traversal ht.1.le (fun z => G z.val) _ (⟨t, ht.1.le, le_rfl⟩ : Icc s t)
    intro z
    obtain ⟨U, hU, hbound⟩ := H left (γ z)
    refine ⟨γ ⁻¹' U, hγ.continuous.continuousAt hU, fun x hx y hy => ?_⟩
    apply (hbound _ hx _ hy q).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hγ.dist_le_mul x y) (by positivity)
theorem scale_drop_along_medial_edge {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) :
    ∃ cuts : Finset ℝ, ∀ a b : ℝ, a < b → ∀ (p : ℝ → ↥(medialAxis P \ {root}))
      (K : ℝ≥0), LipschitzOnWith K p (Icc a b) →
      (∀ t ∈ Ioo a b, (p t).val = E.curve j t ∧ t ∈ Ioo (E.left j) (E.right j)) →
      ∀ q : Plane, let G (t : ℝ) := rootFarArcScale hp hr hproper q (p t)
      (∀ t ∈ Ioc a b, t = b ∨ t ∈ cuts → (p t).val = E.curve j t ∧
        ∀ᶠ s in 𝓝[Ioo a t] t, (p s).val ∈ connectedComponentIn (medialAxis P \ {(p t).val}) root) →
      G a - G b ≤ (3 + 2 * Real.pi) * K * (b-a) :=
  scale_drop_along_quadratic hp hproper hr hquad (E.injective_curve j)
    (E.continuous_curve j) (E.left j) (E.right j)
theorem scale_drop_on_edge_after_connected_prefix {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j))
    {B : Set Plane} (hB : IsPreconnected B) (hBM : B ⊆ medialAxis P)
    (hroot : root ∈ B) (hsrc : (E.source j).val ∈ B)
    {a b : ℝ} (hab : a < b) (ha : E.left j ≤ a) (hb : b ≤ E.right j)
    (havoid : ∀ t ∈ Ioc a b, E.curve j t ∉ B)
    (p : ℝ → ↥(medialAxis P \ {root})) {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val = E.curve j t) (q : Plane) :
    rootFarArcScale hp hr hproper q (p a) - rootFarArcScale hp hr hproper q (p b) ≤
      (3 + 2 * Real.pi) * K * (b-a) := by
  obtain ⟨cuts, H⟩ := scale_drop_along_medial_edge hp hproper hr hmed j hquad
  apply H a b hab p K hK (fun t ht => ⟨hparam t ⟨ht.1.le, ht.2.le⟩,
    ha.trans_lt ht.1, ht.2.trans_le hb⟩) q
  intro t ht _
  have he := hparam t ⟨ht.1.le, ht.2⟩
  refine ⟨he, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  let A := E.curve j '' Ico (E.left j) t
  have hsrcA : (E.source j).val ∈ A := ⟨_, ⟨le_rfl, ha.trans_lt ht.1⟩, rfl⟩
  have hconn : IsPreconnected A := isPreconnected_Ico.image _ (E.continuous_curve j).continuousOn
  have hsub : B ∪ A ⊆ medialAxis P \ {(p t).val} := by
    apply union_subset
    · intro w hw
      exact ⟨hBM hw, fun heq => havoid t ht (he ▸ (heq ▸ hw))⟩
    · rintro _ ⟨r, hrt, rfl⟩
      refine ⟨?_, fun h => hrt.2.ne (E.injective_curve j (h.trans he))⟩
      rcases eq_or_lt_of_le hrt.1 with hh | hh
      · rw [← hh]
        exact hBM hsrc
      · have hmem : E.curve j r ∈ E.openArc j := mem_image_of_mem _ ⟨hh, hrt.2.trans_le (ht.2.trans hb)⟩
        exact Eq.mpr (congrArg (fun S : Set Plane => E.curve j r ∈ S) hmed) (Or.inr (mem_iUnion.mpr ⟨j,hmem⟩))
  apply (hB.union _ hsrc hsrcA hconn).subset_connectedComponentIn (Or.inl hroot) hsub
  exact Or.inr ⟨s, ⟨ha.trans hs.1.le, hs.2⟩, (hparam s ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm⟩
theorem scale_drop_on_rooted_walk_edge {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j))
    {root : E.Vertex} (hr : root.val ∈ medialAxis P) (hs : (E.source j).val ∈ P)
    (prefixWalk : E.graph.Walk root (E.source j)) (hpw : prefixWalk.IsPath)
    (hnew : E.target j ∉ prefixWalk.support) {a b : ℝ} (hab : a < b)
    (ha : E.left j ≤ a) (hb : b ≤ E.right j)
    (p : ℝ → ↥(medialAxis P \ {root.val})) {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val = E.curve j t) (q : Plane) :
    rootFarArcScale hp hr hproper q (p a) - rootFarArcScale hp hr hproper q (p b) ≤
      (3 + 2 * Real.pi) * K * (b-a) := by
  apply scale_drop_on_edge_after_connected_prefix hp hproper hr hmed j hquad
    (E.isPathConnected_walkImage prefixWalk).isConnected.isPreconnected
    (medialAxisTree_path_image_subset hmed hleaf hr.1 hs hpw)
    (E.vertex_mem_walkImage prefixWalk.start_mem_support)
    (E.vertex_mem_walkImage prefixWalk.end_mem_support) hab ha hb _ p hK hparam q
  intro t ht
  rcases lt_or_eq_of_le (ht.2.trans hb) with h | rfl
  · have hi : E.curve j t ∈ E.openArc j := mem_image_of_mem _ ⟨ha.trans_lt ht.1, h⟩
    rintro (⟨z, _, hz⟩ | hArc)
    · exact disjoint_left.mp (E.interior_disjoint_vertices j) hi (hz ▸ z.property)
    obtain ⟨k, hk⟩ := mem_iUnion.mp hArc
    have hne : j ≠ k.val := by
      intro he
      have hmem := k.property
      rw [← he] at hmem
      exact hnew (prefixWalk.snd_mem_support_of_mem_edges hmem)
    exact disjoint_left.mp (E.openArc_disjoint_closedArc hne) hi hk
  · exact vertex_notMem_walkImage_of_notMem_support hnew
private theorem reverse_open_image (f : ℝ → Plane) (a b : ℝ) :
    (fun t => f (-t)) '' Ioo (-b) (-a) = f '' Ioo a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩, by simp⟩
private theorem reverse_closed_image (f : ℝ → Plane) (a b : ℝ) :
    (fun t => f (-t)) '' Icc (-b) (-a) = f '' Icc a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩, by simp⟩
private def reversedParameters {S : Set Plane} (E : EmbeddedArcGraph S) : EmbeddedArcGraph S where
  vertices := E.vertices
  Edge := E.Edge
  finite_edge := E.finite_edge
  curve := fun j t => E.curve j (-t)
  left := fun j => -E.right j
  right := fun j => -E.left j
  continuous_curve := fun j => (E.continuous_curve j).comp continuous_neg
  injective_curve := fun j => (E.injective_curve j).comp neg_injective
  left_lt_right := fun j => neg_lt_neg (E.left_lt_right j)
  left_mem := fun j => by simpa using E.right_mem j
  right_mem := fun j => by simpa using E.left_mem j
  interior_disjoint_vertices := fun j => by rw [reverse_open_image]; exact E.interior_disjoint_vertices j
  interior_pairwise_disjoint := fun i j hij => by
    dsimp only
    rw [reverse_open_image, reverse_open_image]
    exact E.interior_pairwise_disjoint hij
  cover := by simpa only [reverse_closed_image] using E.cover
theorem scale_drop_on_reversed_rooted_walk_edge {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j))
    {root : E.Vertex} (hr : root.val ∈ medialAxis P) (hs : (E.target j).val ∈ P)
    (prefixWalk : E.graph.Walk root (E.target j)) (hpw : prefixWalk.IsPath)
    (hnew : E.source j ∉ prefixWalk.support) {a b : ℝ} (hab : a < b)
    (ha : E.left j ≤ a) (hb : b ≤ E.right j)
    (p : ℝ → ↥(medialAxis P \ {root.val})) {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val = E.curve j t) (q : Plane) :
    rootFarArcScale hp hr hproper q (p b) - rootFarArcScale hp hr hproper q (p a) ≤
      (3 + 2 * Real.pi) * K * (b-a) := by
  let F := reversedParameters E
  have hm : medialAxis P = ((F.vertices : Set Plane) ∩ P) ∪ ⋃ i, F.openArc i := by
    simpa only [F, EmbeddedArcGraph.openArc, reversedParameters, reverse_open_image] using hmed
  have hquad' : HasQuadraticParam (F.curve j) := by
    obtain ⟨c, u, v, h⟩ := hquad
    exact ⟨c, -u, v, fun t => by simpa [F, reversedParameters, neg_smul, smul_neg] using h (-t)⟩
  have hmap : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
    fun t ht => ⟨by change a ≤ -t; linarith [ht.2], by change -t ≤ b; linarith [ht.1]⟩
  have hK' : LipschitzOnWith K (fun t => p (-t)) (Icc (-b) (-a)) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [dist_neg_neg] using hK.dist_le_mul _ (hmap hx) _ (hmap hy)
  have hbound := scale_drop_on_edge_after_connected_prefix hp hproper hr hm j hquad'
    (E.isPathConnected_walkImage prefixWalk).isConnected.isPreconnected
    (medialAxisTree_path_image_subset hmed hleaf hr.1 hs hpw)
    (E.vertex_mem_walkImage prefixWalk.start_mem_support)
  have hsrc : (F.source j).val ∈ E.walkImage prefixWalk := by
    simpa [F, reversedParameters, EmbeddedArcGraph.source, EmbeddedArcGraph.target] using
      E.vertex_mem_walkImage prefixWalk.end_mem_support
  have h := hbound hsrc (neg_lt_neg hab) (neg_le_neg hb) (neg_le_neg ha)
  have havoid : ∀ t ∈ Ioc (-b) (-a), F.curve j t ∉ E.walkImage prefixWalk := by
    intro t ht
    have hlo : E.left j ≤ -t := by linarith [ht.2]
    have hhi : -t < E.right j := by linarith [ht.1]
    change E.curve j (-t) ∉ _
    rcases eq_or_lt_of_le hlo with he | he
    · rw [← he]
      exact vertex_notMem_walkImage_of_notMem_support hnew
    · have ho : E.curve j (-t) ∈ E.openArc j := mem_image_of_mem _ ⟨he,hhi⟩
      rintro (⟨z, _, hz⟩ | hArc)
      · exact disjoint_left.mp (E.interior_disjoint_vertices j) ho (hz ▸ z.property)
      obtain ⟨k, hk⟩ := mem_iUnion.mp hArc
      have hne : j ≠ k.val := by
        intro heq
        have hmem := k.property
        rw [← heq] at hmem
        exact hnew (prefixWalk.fst_mem_support_of_mem_edges hmem)
      exact disjoint_left.mp (E.openArc_disjoint_closedArc hne) ho hk
  simpa only [neg_neg, neg_sub_neg] using h havoid _ hK' (fun t ht => hparam _ (hmap ht)) q
theorem HasQuadraticParam.exists_lipschitzOnWith_Icc {f : ℝ → Plane}
    (hf : HasQuadraticParam f) (a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) := by
  obtain ⟨c, u, v, h⟩ := hf
  let M := max |a| |b|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  let K : ℝ≥0 := ⟨‖u‖ + 2*M*‖v‖, by positivity⟩
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  have habs {t : ℝ} (ht : t ∈ Icc a b) : |t| ≤ M := abs_le.mpr
    ⟨by linarith [ht.1, neg_le_abs a, (le_max_left |a| |b| : |a| ≤ M)],
      ht.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  have hsum : |x+y| ≤ 2*M := (abs_add_le ..).trans (by linarith [habs hx, habs hy])
  have hfac : f x - f y = (x-y) • (u + (x+y) • v) := by
    rw [h x, h y, smul_add, smul_smul, show (x-y)*(x+y) = x^2-y^2 by ring, sub_smul, sub_smul]
    abel
  rw [dist_eq_norm, hfac, norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm (K:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_add_le ..).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum (norm_nonneg v))
theorem exists_scale_bound_on_oriented_walk_edge {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j))
    {root u v : E.Vertex} (hr : root.val ∈ medialAxis P) (hu : u.val ∈ P)
    (pfx : E.graph.Walk root u) (hw : pfx.IsPath) (hnew : v ∉ pfx.support)
    {a b : ℝ} (hab : a < b) (ha : E.left j ≤ a) (hb : b ≤ E.right j)
    {start stop : ℝ}
    (hor : (E.source j = u ∧ E.target j = v ∧ start = a ∧ stop = b) ∨
      (E.target j = u ∧ E.source j = v ∧ start = b ∧ stop = a))
    (haxis : ∀ t ∈ Icc a b, E.curve j t ∈ medialAxis P \ {root.val}) :
    ∃ (K : ℝ≥0) (p : ℝ → ↥(medialAxis P \ {root.val})),
      LipschitzOnWith K p (Icc a b) ∧ (∀ t ∈ Icc a b, (p t).val = E.curve j t) ∧
      ∀ q : Plane, rootFarArcScale hp hr hproper q (p start) -
        rootFarArcScale hp hr hproper q (p stop) ≤ (3 + 2 * Real.pi) * K * (b-a) := by
  classical
  let p (t : ℝ) : ↥(medialAxis P \ {root.val}) :=
    if h : t ∈ Icc a b then ⟨_, haxis t h⟩ else ⟨_, haxis a ⟨le_rfl, hab.le⟩⟩
  have he (t : ℝ) (ht : t ∈ Icc a b) : (p t).val = E.curve j t := by simp only [p, dif_pos ht]
  obtain ⟨K, hK⟩ := hquad.exists_lipschitzOnWith_Icc a b
  have hK' : LipschitzOnWith K p (Icc a b) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    change dist (p x).val (p y).val ≤ _
    rw [he x hx, he y hy]
    exact hK.dist_le_mul _ hx _ hy
  refine ⟨K, p, hK', he, fun q => ?_⟩
  rcases hor with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact scale_drop_on_rooted_walk_edge hp hproper hmed hleaf j hquad hr hu pfx hw hnew hab ha hb p hK' he q
  · exact scale_drop_on_reversed_rooted_walk_edge hp hproper hmed hleaf j hquad hr hu pfx hw hnew hab ha hb p hK' he q
theorem scale_drop_on_mixed_edge_traversal {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {root : E.Vertex} (hr : root.val ∈ medialAxis P) (n : ℕ)
    (x : ℕ → ↥(medialAxis P \ {root.val})) (a b : ℕ → ℝ) (K : ℕ → ℝ≥0)
    (hpieces : ∀ i < n, ∃ (j : E.Edge) (u v : E.Vertex) (w : E.graph.Walk root u)
      (p : ℝ → ↥(medialAxis P \ {root.val})), HasQuadraticParam (E.curve j) ∧
      u.val ∈ P ∧ w.IsPath ∧ v ∉ w.support ∧ a i < b i ∧ E.left j ≤ a i ∧ b i ≤ E.right j ∧
      LipschitzOnWith (K i) p (Icc (a i) (b i)) ∧
      (∀ t ∈ Icc (a i) (b i), (p t).val = E.curve j t) ∧
      ((E.source j = u ∧ E.target j = v ∧ x i = p (a i) ∧ x (i+1) = p (b i)) ∨
       (E.target j = u ∧ E.source j = v ∧ x i = p (b i) ∧ x (i+1) = p (a i)))) (q : Plane) :
    rootFarArcScale hp hr hproper q (x 0) - rootFarArcScale hp hr hproper q (x n) ≤
      (3 + 2 * Real.pi) * ∑ i ∈ Finset.range n, (K i : ℝ) * (b i - a i) := by
  let R i := rootFarArcScale hp hr hproper q (x i)
  have step (i : ℕ) (hi : i < n) : R i - R (i+1) ≤ (3+2*Real.pi) * K i * (b i - a i) := by
    obtain ⟨j,u,v,w,p,hquad,hu,hw,hnew,hab,ha,hb,hK,hparam,hor⟩ := hpieces i hi
    unfold R
    rcases hor with ⟨rfl,rfl,hstart,hend⟩ | ⟨rfl,rfl,hstart,hend⟩
    · rw [hstart,hend]
      exact scale_drop_on_rooted_walk_edge hp hproper hmed hleaf j hquad hr hu w hw hnew hab ha hb p hK hparam q
    · rw [hstart,hend]
      exact scale_drop_on_reversed_rooted_walk_edge hp hproper hmed hleaf j hquad hr hu w hw hnew hab ha hb p hK hparam q
  have H (k : ℕ) (hk : k ≤ n) : R 0 - R k ≤
      (3 + 2 * Real.pi) * ∑ i ∈ Finset.range k, (K i : ℝ) * (b i - a i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← mul_assoc]
      linarith only [ih (Nat.le_of_succ_le hk), step k (Nat.lt_of_succ_le hk)]
  exact H n le_rfl
theorem lowerSemicontinuous_neg_farArcAngle {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) {q : ℂ}
    (hq : q ≠ Complex.orthonormalBasisOneI.repr.symm root)
    (hsafe : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm '' rootMedialFarArc hp hr hproper t.val) :
    LowerSemicontinuous (fun t : T => -rootFarArcSineMax hp hr hproper q t.val) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  convert isClosed_superlevel_rootFarArcSineMax hp hr hproper hq T hsafe (-c) using 1
  ext t
  change -rootFarArcSineMax hp hr hproper q t.val ≤ c ↔ -c ≤ rootFarArcSineMax hp hr hproper q t.val
  constructor <;> intro h <;> linarith
theorem tendsto_angle_from_left_on_quadratic_edge {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) {f : ℝ → Plane} (hf : HasQuadraticParam f)
    (hi : Function.Injective f) {a t : ℝ} (hc : ContinuousWithinAt p (Ioo a t) t)
    (he : (p t).val.val = f t) (hparam : ∀ s ∈ Ioo a t, (p s).val.val = f s)
    (hroot : ∀ᶠ s in 𝓝[Ioo a t] t,
      (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    {q : ℂ} (hq : q ≠ Complex.orthonormalBasisOneI.repr.symm root)
    (hsafe : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm '' rootMedialFarArc hp hr hproper t.val) :
    Tendsto (fun s => rootFarArcSineMax hp hr hproper q (p s).val) (𝓝[Ioo a t] t)
      (𝓝 (rootFarArcSineMax hp hr hproper q (p t).val)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h
  have hb := (not_eventually.mp h).and_eventually (show ∀ᶠ s in 𝓝[Ioo a t] t, s ∈ Ioo a t from self_mem_nhdsWithin)
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently hb
  obtain ⟨v, hv, D, k, hD, hdir⟩ := hf.exists_directed_approach hi (hs.mono_right nhdsWithin_le_nhds)
    (Or.inr (Eventually.of_forall fun i => (hbad i).2.2))
  have hd : ∀ᶠ i in atTop, 0 < k i ∧ (p (s i)).val.val - (p t).val.val = k i • D i := by
    filter_upwards [hdir] with i hi'
    rwa [he, hparam _ (hbad i).2]
  have hlim := tendsto_rootFarArcSineMax_of_directed_sequence hp hr hproper T hv
    (hc.tendsto.comp hs) hD hd (hs hroot) hq hsafe
  obtain ⟨i, hclose⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (hbad i).1 hclose
theorem angle_rise_across_quadratic_edge {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    {f : ℝ → Plane} (hf : HasQuadraticParam f) (hi : Function.Injective f) (hc : Continuous f)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) {a b : ℝ} (hab : a < b)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val.val = f t)
    (hroot : ∀ t ∈ Ioc a b, ∀ᶠ s in 𝓝[Ioo a t] t,
      (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root)
    (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val)
    {δ : ℝ} (hδ : 0 < δ) (hscale : ∀ t ∈ Ioo a b, δ ≤ rootFarArcScale hp hr hproper q (p t).val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M t := rootFarArcSineMax hp hr hproper (e q) (p t).val
    M b - M a ≤ (64 * (3 + 2 * Real.pi) * K / δ) * (b-a) := by
  intro e M
  have heq := e.injective.ne hq
  have hsaf (x : T) : e q ∉ e '' rootMedialFarArc hp hr hproper x.val := by
    rintro ⟨w, hw, he⟩
    exact hsafe x (e.injective he ▸ hw)
  obtain ⟨m, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  obtain ⟨cuts, H⟩ := hf.exists_two_contact_edge_cells hp.1 hproper hF hi hc
  have drop : (-M a) - (-M b) ≤ (64 * (3 + 2 * Real.pi) * K / δ) * (b-a) := by
    apply drop_le_across_finite_cuts (g := fun t => -M t) cuts hab
    intro u v' hu hv huv _ hfree
    have hsub : Ioo u v' ⊆ Icc a b := fun x hx => ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
    apply drop_le_on_edge_of_arrival huv
    · intro c h
      exact ((hK.continuousOn u ⟨hu, huv.le.trans hv⟩).mono hsub).tendsto
        ((lowerSemicontinuous_neg_farArcAngle hp hr hproper T heq hsaf) (p u) c h)
    · apply Filter.Tendsto.neg
      exact tendsto_angle_from_left_on_quadratic_edge hp hr hproper T p hf hi
        ((hK.continuousOn v' ⟨hu.trans huv.le,hv⟩).mono hsub)
        (hparam _ ⟨hu.trans huv.le,hv⟩) (fun t ht => hparam t (hsub ht))
        (nhdsWithin_mono _ (Ioo_subset_Ioo hu le_rfl) (hroot v' ⟨hu.trans_lt huv,hv⟩)) heq hsaf
    · intro s hs t ht
      classical
      let left := cuts.filter (fun r => r ≤ u)
      have hI {z : ℝ} (hz : z ∈ Ioo u v') : z ∈ signInterval cuts left := by
        apply mem_iInter.mpr
        intro r
        by_cases h : r.val ≤ u
        · simp only [left, Finset.mem_filter, r.property, h, and_self, if_true, mem_Ioi]
          exact h.trans_lt hz.1
        · have hvr : v' ≤ r.val := le_of_not_gt (fun h' => hfree r.val ⟨lt_of_not_ge h,h'⟩ r.property)
          simp only [left, Finset.mem_filter, r.property, h, and_false, if_false, mem_Iio]
          exact hz.2.trans_le hvr
      have hm {z : ℝ} (hz : z ∈ Ioo u v') : f z ∈ medialAxis P :=
        hparam z (hsub hz) ▸ (p z).val.property.1
      obtain ⟨i,j,hpair⟩ := H left s (hI hs) (hm hs)
      let S : Set ↥(medialAxis P \ {root}) := {x | ∃ z ∈ Ioo u v', (p z).val = x}
      let c (x : S) := x.val.val
      let label (l : Fin m) (x : S) := closestOnEdge (c x) (v l.castSucc) (v l.succ)
      have hC : LipschitzWith 1 c := lipschitzWith_iff_dist_le_mul.mpr
        (fun x y => by change dist x y ≤ (1:ℝ)*dist x y; simp)
      have hL (l : Fin m) : LipschitzWith 1 (label l) := by
        simpa only [label,one_mul,Function.comp_def] using (lipschitzWith_closestOnEdge (v l.castSucc) (v l.succ)).comp hC
      have hlabels (x : S) : medialContacts P (c x) = {label i x, label j x} ∧ label i x ≠ label j x := by
        obtain ⟨z,hz,hz'⟩ := x.property
        have h := (hparam z (hsub hz)).symm.trans (congrArg Subtype.val hz')
        simpa only [label,c,h] using hpair z (hI hz) (hm hz).1
      have hinside (z : Icc s t) : z.val ∈ Ioo u v' := ⟨hs.1.trans_le z.property.1,z.property.2.trans_lt ht.2⟩
      let γ (z : Icc s t) : S := ⟨(p z.val).val,z.val,hinside z,rfl⟩
      have hγ : LipschitzWith K γ := lipschitzWith_iff_dist_le_mul.mpr
        (fun x y => hK.dist_le_mul _ (hsub (hinside x)) _ (hsub (hinside y)))
      have h := traversal_angle_gap_at_start_scale hp hr hproper S (hL i) (hL j)
        (fun x => (hlabels x).1) (fun x => (hlabels x).2.symm) ht.1.le hγ (e q) heq (hsaf (p s))
      change |M s - M t| * min (clearance P (p s).val.val)
        (infDist (e q) (e '' rootMedialFarArc hp hr hproper (p s).val)) ≤ _ at h
      rw [infDist_image e.isometry] at h
      have h' := mul_le_mul_of_nonneg_left (hscale s ⟨hu.trans_lt hs.1,hs.2.trans_le hv⟩) (abs_nonneg (M s-M t))
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
      exact (mul_le_mul_of_nonneg_right (by linarith only [neg_le_abs (M s-M t)]) hδ.le).trans (h'.trans h)
  linarith only [drop]
theorem exists_first_angle_crossing_on_quadratic_edge {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    {f : ℝ → Plane} (hf : HasQuadraticParam f) (hi : Function.Injective f) (hc : Continuous f)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) {a b : ℝ} (hab : a ≤ b)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val.val = f t)
    (hroot : ∀ t ∈ Ioc a b, ∀ᶠ s in 𝓝[Ioo a t] t,
      (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root)
    (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M t := rootFarArcSineMax hp hr hproper (e q) (p t).val
    ∃ δ > 0, (∀ s ∈ Icc a b, δ ≤ rootFarArcScale hp hr hproper q (p s).val) ∧
      ∀ κ : ℝ, M a < κ → κ ≤ M b → ∃ t ∈ Ioc a b, M t = κ ∧
        (∀ s ∈ Ico a t, M s < κ) ∧ IsGreatest (M '' Icc a t) κ ∧
        (κ - M a) * δ ≤ 64 * (3 + 2 * Real.pi) * K * (t-a) := by
  intro e M
  let c (t : ℝ) := (p t).val
  have hcomp : IsCompact (c '' Icc a b) := isCompact_Icc.image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn hK.continuousOn)
  obtain ⟨δ, hδ, hfloor⟩ := exists_uniform_rootFarArcScale_on_compact hp hr hproper q hcomp
    (by rintro _ ⟨r,_,rfl⟩; exact hsafe (p r))
  have hF (t : ℝ) (ht : t ∈ Icc a b) := hfloor (c t) (mem_image_of_mem c ht)
  refine ⟨δ,hδ,hF,fun κ ha hb => ?_⟩
  have hsaf (x : T) : e q ∉ e '' rootMedialFarArc hp hr hproper x.val := by
    rintro ⟨w,hw,he⟩
    exact hsafe x (e.injective he ▸ hw)
  have hcl : IsClosed (Icc a b ∩ {t | κ ≤ M t}) := hK.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_superlevel_rootFarArcSineMax hp hr hproper (e.injective.ne hq) T hsaf κ)
  have hleft (t : ℝ) (ht : t ∈ Ioc a b) : Tendsto M (𝓝[Ioo a t] t) (𝓝 (M t)) := by
    have hsub : Ioo a t ⊆ Icc a b := fun s hs => ⟨hs.1.le,hs.2.le.trans ht.2⟩
    exact tendsto_angle_from_left_on_quadratic_edge hp hr hproper T p hf hi
      ((hK.continuousOn t ⟨ht.1.le,ht.2⟩).mono hsub) (hparam t ⟨ht.1.le,ht.2⟩)
      (fun s hs => hparam s (hsub hs)) (hroot t ht) (e.injective.ne hq) hsaf
  obtain ⟨t, ht, he, hbefore, hmax⟩ := exists_first_angle_threshold_of_left_tendsto hab ha hb hcl hleft
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have h := angle_rise_across_quadratic_edge hp hr hproper hf hi hc T p ht.1 (hK.mono hsub)
    (fun s hs => hparam s (hsub hs)) (fun s hs => hroot s ⟨hs.1,hs.2.trans ht.2⟩)
    q hq hsafe hδ (fun s hs => hF s (hsub ⟨hs.1.le,hs.2.le⟩))
  change M t - M a ≤ _ at h
  rw [he,div_mul_eq_mul_div,le_div_iff₀ hδ] at h
  exact ⟨t,ht,he,hbefore,hmax,h⟩
theorem first_angle_crossing_on_piecewise_quadratic_traversal {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc (v 0) (v n)))
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root) (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M t := rootFarArcSineMax hp hr hproper (e q) (p t).val
    ∃ δ > 0, (∀ s ∈ Icc (v 0) (v n), δ ≤ rootFarArcScale hp hr hproper q (p s).val) ∧
      ∀ κ, M (v 0) < κ → κ ≤ M (v n) →
      ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
        IsGreatest (M '' Icc (v 0) t) κ ∧
        (κ - M (v 0)) * δ ≤ 64 * (3 + 2 * Real.pi) * K * (t - v 0) := by
  intro e M
  let c (t : ℝ) := (p t).val
  have hcomp : IsCompact (c '' Icc (v 0) (v n)) := isCompact_Icc.image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn hK.continuousOn)
  obtain ⟨δ, hδ, hfloor⟩ := exists_uniform_rootFarArcScale_on_compact hp hr hproper q hcomp
    (by rintro _ ⟨r,_,rfl⟩; exact hsafe (p r))
  have hF (t : ℝ) (ht : t ∈ Icc (v 0) (v n)) := hfloor (c t) (mem_image_of_mem c ht)
  refine ⟨δ,hδ,hF,fun κ ha hb => ?_⟩
  have hsaf (x : T) : e q ∉ e '' rootMedialFarArc hp hr hproper x.val := by
    rintro ⟨w,hw,he⟩
    exact hsafe x (e.injective he ▸ hw)
  have hsub (i : ℕ) (hi : i < n) : Icc (v i) (v (i+1)) ⊆ Icc (v 0) (v n) :=
    Icc_subset_Icc (hv (Nat.zero_le i)) (hv (Nat.succ_le_of_lt hi))
  let L := 64 * (3 + 2 * Real.pi) * (K:ℝ) / δ
  have hcl (i : ℕ) (hi : i < n) : IsClosed (Icc (v i) (v (i+1)) ∩ {t | κ ≤ M t}) :=
    (hK.mono (hsub i hi)).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_superlevel_rootFarArcSineMax hp hr hproper (e.injective.ne hq) T hsaf κ)
  have hleft (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ∈ Ioc (v i) (v (i+1))) :
      Tendsto M (𝓝[Ioo (v i) t] t) (𝓝 (M t)) := by
    obtain ⟨f,hf,hinj,_,he,hdir⟩ := hpieces i hi
    have hst : Ioo (v i) t ⊆ Icc (v i) (v (i+1)) := fun x hx => ⟨hx.1.le,hx.2.le.trans ht.2⟩
    exact tendsto_angle_from_left_on_quadratic_edge hp hr hproper T p hf hinj
      (((hK.mono (hsub i hi)).continuousOn t ⟨ht.1.le,ht.2⟩).mono hst)
      (he _ ⟨ht.1.le,ht.2⟩) (fun x hx => he x (hst hx)) (hdir t ht) (e.injective.ne hq) hsaf
  have hstep (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ∈ Icc (v i) (v (i+1))) :
      M t - M (v i) ≤ L * (t-v i) := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [h]
    obtain ⟨f,hf,hinj,hc,he,hdir⟩ := hpieces i hi
    have hst : Icc (v i) t ⊆ Icc (v i) (v (i+1)) := Icc_subset_Icc le_rfl ht.2
    exact angle_rise_across_quadratic_edge hp hr hproper hf hinj hc T p h (hK.mono (hst.trans (hsub i hi)))
      (fun x hx => he x (hst hx)) (fun x hx => hdir x ⟨hx.1,hx.2.trans ht.2⟩)
      q hq hsafe hδ (fun x hx => hF x (hsub i hi (hst ⟨hx.1.le,hx.2.le⟩)))
  obtain ⟨t,ht,he,hbefore,hm,hcost⟩ :=
    exists_first_angle_threshold_on_finite_traversal v n hv ha hb hcl hleft hstep
  change _ ≤ (_ / δ) * _ at hcost
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ] at hcost
  exact ⟨t,ht,he,hbefore,hm,hcost⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopStartScale ===
section
namespace Mo510489
open Set Metric Filter
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane)
noncomputable section
private theorem sum_prefix_bound {g : ℝ → ℝ}
    (w : ℕ → ℝ) (n : ℕ) (hw : Monotone w) {t L : ℝ} (ht : t ∈ Icc (w 0) (w n))
    (hstep : ∀ i < n, ∀ u ∈ Icc (w i) (w (i+1)), u ≤ t →
      g u - g (w i) ≤ L * (u-w i)) :
    g t - g (w 0) ≤ L * (t-w 0) := by
  have H (k : ℕ) (hk : k ≤ n) :
      g (min t (w k)) - g (w 0) ≤ L * (min t (w k) - w 0) := by
    induction k with
    | zero => simp [min_eq_right ht.1]
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      by_cases h : t ≤ w k
      · simpa [min_eq_left h, min_eq_left (h.trans (hw (Nat.le_succ k)))] using hprev
      · have hkt := le_of_not_ge h
        rw [min_eq_right hkt] at hprev
        have hnext := hstep k (Nat.lt_of_succ_le hk) (min t (w (k+1)))
          ⟨le_min hkt (hw (Nat.le_succ k)), min_le_right _ _⟩ (min_le_left _ _)
        linarith only [hprev, hnext]
  simpa only [min_eq_left ht.2] using H n le_rfl
theorem scale_drop_on_quadratic_traversal {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc (v 0) (v n)))
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) {t : ℝ} (ht : t ∈ Icc (v 0) (v n)) :
    let R u := rootFarArcScale hp hr hproper q (p u).val
    R (v 0) - R t ≤ (3 + 2 * Real.pi) * K * (t-v 0) := by
  intro R
  have h := sum_prefix_bound (g := fun u => -R u) v n hv ht (L := (3 + 2 * Real.pi) * K) (by
    intro i hi u hu _
    rcases eq_or_lt_of_le hu.1 with h | h
    · simp [h]
    obtain ⟨f,hf,hinj,hcont,he,hdir⟩ := hpieces i hi
    have hsub : Icc (v i) u ⊆ Icc (v 0) (v n) :=
      Icc_subset_Icc (hv (Nat.zero_le _)) (hu.2.trans (hv (Nat.succ_le_of_lt hi)))
    obtain ⟨cuts,H⟩ := scale_drop_along_quadratic hp hproper hr hf hinj hcont (v i) u
    have hval : LipschitzOnWith K (fun z => (p z).val) (Icc (v i) u) :=
      LipschitzOnWith.of_dist_le_mul (fun _ hx _ hy => hK.dist_le_mul _ (hsub hx) _ (hsub hy))
    have hdrop := H (v i) u h _ K hval
      (fun z hz => ⟨he z ⟨hz.1.le,hz.2.le.trans hu.2⟩,hz⟩) q
      (fun z hz _ => ⟨he z ⟨hz.1.le,hz.2.trans hu.2⟩,hdir z ⟨hz.1,hz.2.trans hu.2⟩⟩)
    change R (v i) - R u ≤ _ at hdrop
    linarith only [hdrop])
  linarith only [h]
theorem first_angle_crossing_at_initial_scale {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc (v 0) (v n)))
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root) (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val)
    {κ : ℝ} :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M u := rootFarArcSineMax hp hr hproper (e q) (p u).val
    let R := rootFarArcScale hp hr hproper q (p (v 0)).val
    M (v 0) < κ → κ ≤ M (v n) →
      ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
        IsGreatest (M '' Icc (v 0) t) κ ∧
        (κ - M (v 0)) * R ≤ 128 * (3 + 2 * Real.pi) * K * (t-v 0) := by
  intro e M R ha hb
  obtain ⟨δ,hδ,hfloor,H⟩ := first_angle_crossing_on_piecewise_quadratic_traversal
    hp hr hproper T p v n hv hK hpieces q hq hsafe
  obtain ⟨t,ht,he,hbefore,hmax,_⟩ := H κ ha hb
  refine ⟨t,ht,he,hbefore,hmax,?_⟩
  let A := (3 + 2 * Real.pi) * (K : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : 0 < R := hδ.trans_le (hfloor _ ⟨le_rfl,hv (Nat.zero_le n)⟩)
  have htime : 0 ≤ A * (t-v 0) := mul_nonneg hA (sub_nonneg.mpr ht.1.le)
  by_cases hlong : R / 2 ≤ A * (t-v 0)
  · have hgap : κ - M (v 0) ≤ 1 := by
      have hstart := (rootFarArcSineMax_mem_unit hp hr hproper (e q) (p (v 0)).val).1
      have hend := (rootFarArcSineMax_mem_unit hp hr hproper (e q) (p (v n)).val).2
      change 0 ≤ M (v 0) at hstart
      change M (v n) ≤ 1 at hend
      linarith only [hb,hstart,hend]
    calc
      _ ≤ R := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hgap hR.le
      _ ≤ 128 * (A * (t-v 0)) := by linarith only [hlong,htime]
      _ = _ := by dsimp [A]; ring
  · have hsmall (z : ℝ) (hz : z ∈ Icc (v 0) t) :
        R / 2 ≤ rootFarArcScale hp hr hproper q (p z).val := by
      have hdrop := scale_drop_on_quadratic_traversal hp hr hproper T p v n hv hK hpieces q
        (show z ∈ Icc (v 0) (v n) from ⟨hz.1,hz.2.trans ht.2⟩)
      change R - _ ≤ A * (z-v 0) at hdrop
      have hlen := mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 (v 0)) hA
      linarith only [hdrop,hlen,lt_of_not_ge hlong]
    have hhalf : 0 < R / 2 := half_pos hR
    have hangle := sum_prefix_bound (g := M) v n hv (show t ∈ Icc (v 0) (v n) from ⟨ht.1.le,ht.2⟩)
      (L := 64 * (3 + 2 * Real.pi) * K / (R/2)) (by
        intro i hi u hu hut
        rcases eq_or_lt_of_le hu.1 with hue | hue
        · simp [hue]
        obtain ⟨f,hf,hinj,hcont,hparam,hdir⟩ := hpieces i hi
        have hsub : Icc (v i) u ⊆ Icc (v 0) (v n) :=
          Icc_subset_Icc (hv (Nat.zero_le _)) (hu.2.trans (hv (Nat.succ_le_of_lt hi)))
        exact angle_rise_across_quadratic_edge hp hr hproper hf hinj hcont T p hue (hK.mono hsub)
          (fun z hz => hparam z ⟨hz.1,hz.2.trans hu.2⟩)
          (fun z hz => hdir z ⟨hz.1,hz.2.trans hu.2⟩) q hq hsafe hhalf
          (fun z hz => hsmall z ⟨(hv (Nat.zero_le i)).trans hz.1.le,hz.2.le.trans hut⟩))
    change M t = κ at he
    rw [he,div_mul_eq_mul_div,le_div_iff₀ hhalf] at hangle
    linarith only [hangle]
end
end Mo510489
end

-- === MOD: Mo510489.BishopStopCuts ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped Topology NNReal
open OMA.S_mo_510489
noncomputable section
public def diskPoleCoordinate (x q z : Plane) : ℝ :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  (bishopMobius (e x) (e q) (e z)).re
theorem diskPoleCoordinate_injOn_contacts {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x q : Plane} (hx : x ∈ P) (hq : q ∈ sphere x (clearance P x))
    (hnq : q ∉ medialContacts P x) :
    InjOn (diskPoleCoordinate x q) (medialContacts P x) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hnorm {z : Plane} (hz : z ∈ sphere x (clearance P x)) :
      ‖e z - e x‖ = clearance P x := by
    rw [← dist_eq_norm, e.isometry.dist_eq]
    exact mem_sphere.mp hz
  have hqx : e q ≠ e x := by
    intro h
    have hh := hnorm hq
    rw [h, sub_self, norm_zero] at hh
    exact (clearance_pos ho hproper hx).ne' hh.symm
  have hne {z : Plane} (hz : z ∈ medialContacts P x) : e z ≠ e q :=
    fun he => hnq (e.injective he ▸ hz)
  have hreal {z : Plane} (hz : z ∈ medialContacts P x) :
      bishopMobius (e x) (e q) (e z) = (diskPoleCoordinate x q z : ℂ) := by
    have him := (bishopMobius_im_eq_zero_iff (hne hz)).mpr ((hnorm hz.2).trans (hnorm hq).symm)
    exact Complex.ext rfl (by simpa using him)
  intro a ha b hb hab
  have he := (hreal ha).trans ((congrArg Complex.ofReal hab).trans (hreal hb).symm)
  have h := congrArg (bishopMobiusInverse (e x) (e q)) he
  rw [bishopMobiusInverse_bishopMobius hqx (hne ha), bishopMobiusInverse_bishopMobius hqx (hne hb)] at h
  exact e.injective h
public def boundedContactGaps (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ ∀ r ∈ S, r ∉ Ioo p.1 p.2}
theorem finite_boundedContactGaps {S : Set ℝ} (hS : S.Finite) :
    (boundedContactGaps S).Finite :=
  (hS.prod hS).subset fun _ hp => ⟨hp.1, hp.2.1⟩
theorem exists_boundedContactGap_from {S : Set ℝ} (hS : S.Finite) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ∃ u, (a, u) ∈ boundedContactGaps S := by
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image (S ∩ Ioi a) id (hS.inter_of_left _)
    ⟨b, hb, hab⟩
  exact ⟨u, ha, hu.1, hu.2, fun r hr h => (not_lt_of_ge (hmin r ⟨hr, h.1⟩)) h.2⟩
theorem disjoint_boundedContactGaps {S : Set ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ boundedContactGaps S) (hq : q ∈ boundedContactGaps S) (hne : p ≠ q) :
    Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2) := by
  apply Set.disjoint_left.mpr
  intro r hr hs
  have hl : p.1 = q.1 := le_antisymm
    (le_of_not_gt fun h => hq.2.2.2 p.1 hp.1 ⟨h, hr.1.trans hs.2⟩)
    (le_of_not_gt fun h => hp.2.2.2 q.1 hq.1 ⟨h, hs.1.trans hr.2⟩)
  have hu : p.2 = q.2 := le_antisymm
    (le_of_not_gt fun h => hp.2.2.2 q.2 hq.2.1 ⟨hr.1.trans hs.2, h⟩)
    (le_of_not_gt fun h => hq.2.2.2 p.2 hp.2.1 ⟨hs.1.trans hr.2, h⟩)
  exact hne (Prod.ext hl hu)
private theorem re_halfPlaneBentArc_mem {a b α t : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi / 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (halfPlaneBentArc a b α t).re ∈ Ioo a b := by
  have hmem (s : ℝ) (hs : s ∈ interval) :
      α * (2 * s - 1) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hmono : StrictMonoOn (fun s => (halfPlaneBentArc a b α s).re) interval := by
    intro s hs u hu hsu
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (Real.strictMonoOn_sin (hmem s hs) (hmem u hu)
        (mul_lt_mul_of_pos_left (by linarith) hα)) (arcRadius_pos hab hα hαπ)) _
  obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  have hL := hmono (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩) (mem_Icc_of_Ioo ht) ht.1
  have hU := hmono (mem_Icc_of_Ioo ht) (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩) ht.2
  exact ⟨by simpa [h₀] using hL, by simpa [h₁] using hU⟩
theorem halfPlaneBentArc_inside_diameter_disk {a b α t : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi / 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    halfPlaneBentArc a b α t ∈ ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := by
  let r := arcRadius a b α
  let u := α * (2 * t - 1)
  have hr : 0 < r := arcRadius_pos hab hα hαπ
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hscale : (b - a) / 2 = r * Real.sin α := by
    dsimp [r, arcRadius]
    field_simp
  have hcos := Real.cos_pos_of_mem_Ioo
    (show α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], hαπ⟩)
  have him : 0 < r * (Real.cos u - Real.cos α) := halfPlaneBentArc_im_pos hab hα hαπ ht
  have hgap : 0 < 2 * (r * Real.cos α) * (r * (Real.cos u - Real.cos α)) := by positivity
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by linarith), Complex.sq_norm,
    Complex.normSq_apply]
  change ((a + b) / 2 + r * Real.sin u - (a + b) / 2) *
      ((a + b) / 2 + r * Real.sin u - (a + b) / 2) +
      (r * (Real.cos u - Real.cos α) - 0) * (r * (Real.cos u - Real.cos α) - 0) <
      ((b - a) / 2) ^ 2
  rw [hscale]
  nlinarith only [hgap, congrArg (fun z : ℝ => r ^ 2 * z) (Real.sin_sq_add_cos_sq u),
    congrArg (fun z : ℝ => r ^ 2 * z) (Real.sin_sq_add_cos_sq α)]
public def stopGapCap (x q : Plane) (p : ℝ × ℝ) : Set Plane :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  {w | bishopMobius (e x) (e q) (e w) ∈ ball (((p.1+p.2)/2 : ℝ) : ℂ) ((p.2-p.1)/2) ∧
    0 < (bishopMobius (e x) (e q) (e w)).im}
private theorem crosscut_endpoints_from_interior {P : Set Plane} (ho : IsOpen P) {γ : Curve}
    (hγ : IsCrosscut P γ) :
    closure (cutInterior γ) ∩ frontier P = {γ 0, γ 1} := by
  have hc : closure (Ioo (0 : ℝ) 1) = interval := closure_Ioo (by norm_num)
  have himg : γ '' interval = closure (cutInterior γ) := by
    simpa only [hc, cutInterior] using image_closure_of_isCompact (f := γ)
      (s := Ioo (0 : ℝ) 1) (hc ▸ isCompact_Icc) (hc ▸ hγ.1)
  rw [← himg]
  ext z
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hf⟩
    obtain h | h := eq_or_lt_of_le ht.1
    · simp [← h]
    obtain h' | h' := lt_or_eq_of_le ht.2
    · exact False.elim (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hf
        (hγ.2.2.2.2 ⟨h, h'⟩))
    · simp [h']
  · rintro (rfl | h)
    · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hγ.2.2.1⟩
    · obtain rfl : z = γ 1 := h
      exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hγ.2.2.2.1⟩
theorem exists_normalized_stopGap_cut_with_image {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x q : Plane} (hx : x ∈ P) (hq : q ∈ sphere x (clearance P x))
    (hnq : q ∉ medialContacts P x) {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2)
    {p : ℝ × ℝ} (hp : p ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)) :
    ∃ σ : Curve, IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
      (∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, diskPoleCoordinate x q a = p.1 ∧
        diskPoleCoordinate x q b = p.2 ∧ ({σ 0, σ 1} : Set Plane) = {a, b}) ∧
      cutInterior σ ⊆ ball x (clearance P x) ∧
      cutInterior σ ⊆ stopGapCap x q p ∧
      MapsTo (diskPoleCoordinate x q) (cutInterior σ) (Ioo p.1 p.2) ∧
      cutInterior σ = cutInterior (planeBentCrosscut
        (Complex.orthonormalBasisOneI.repr.symm x) (Complex.orthonormalBasisOneI.repr.symm q)
        p.1 p.2 α) := by
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨a, ha, haR⟩ := hp.1
  obtain ⟨b, hb, hbR⟩ := hp.2.1
  have hnorm {z : Plane} (hz : z ∈ sphere x (clearance P x)) :
      ‖e.symm z - e.symm x‖ = clearance P x := by
    rw [← dist_eq_norm, e.symm.isometry.dist_eq]
    exact mem_sphere.mp hz
  have hqx : e.symm q ≠ e.symm x := by
    intro h
    have hh := hnorm hq
    rw [h, sub_self, norm_zero] at hh
    exact (clearance_pos ho hproper hx).ne' hh.symm
  have hne {z : Plane} (hz : z ∈ medialContacts P x) : e.symm z ≠ e.symm q :=
    fun he => hnq (e.symm.injective he ▸ hz)
  have hreal {z : Plane} (hz : z ∈ medialContacts P x) :
      bishopMobius (e.symm x) (e.symm q) (e.symm z) = (diskPoleCoordinate x q z : ℂ) := by
    have him := (bishopMobius_im_eq_zero_iff (hne hz)).mpr ((hnorm hz.2).trans (hnorm hq).symm)
    exact Complex.ext rfl (by simpa using him)
  have hD : ball (e (e.symm x)) ‖e.symm q - e.symm x‖ ⊆ P := by
    rw [e.apply_symm_apply, hnorm hq]
    exact ball_clearance_subset P x
  have haF : e (e.symm a) ∈ frontier P := by simpa using ha.1
  have hbF : e (e.symm b) ∈ frontier P := by simpa using hb.1
  have ha' := (hreal ha).trans (congrArg Complex.ofReal haR)
  have hb' := (hreal hb).trans (congrArg Complex.ofReal hbR)
  have hab := hp.2.2.1
  obtain ⟨σ, hσ, hcert, he⟩ := exists_normalized_planeBentCrosscut hqx (hne ha) (hne hb) hab hα hαπ
    ha' hb' haF hbF hD
  obtain ⟨hγ, hball, h₀, h₁⟩ := isCrosscut_planeBentCrosscut hqx (hne ha) (hne hb) hab hα hαπ
    ha' hb' haF hbF hD
  have hmap {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      bishopMobius (e.symm x) (e.symm q)
        (e.symm (planeBentCrosscut (e.symm x) (e.symm q) p.1 p.2 α t)) = halfPlaneBentArc p.1 p.2 α t := by
    have hreg : halfPlaneBentArc p.1 p.2 α t ≠ -Complex.I := by
      intro hh
      have him := halfPlaneBentArc_im_pos hab hα hαπ ht
      rw [hh] at him
      norm_num at him
    change bishopMobius _ _ (e.symm (e (bishopMobiusInverse _ _ _))) = _
    rw [e.symm_apply_apply, bishopMobius_bishopMobiusInverse hqx hreg]
  refine ⟨σ, hσ, hcert, ⟨a, ha, b, hb, haR, hbR, ?_⟩, ?_, ?_, ?_, he⟩
  · rw [← crosscut_endpoints_from_interior ho hσ, he, crosscut_endpoints_from_interior ho hγ, h₀, h₁]
    change ({e (e.symm a), e (e.symm b)} : Set Plane) = {a, b}
    rw [e.apply_symm_apply, e.apply_symm_apply]
  · rw [he]
    rintro _ ⟨t, ht, rfl⟩
    have hh := hball ht
    change _ ∈ ball (e (e.symm x)) ‖e.symm q - e.symm x‖ at hh
    rwa [e.apply_symm_apply, hnorm hq] at hh
  · rw [he]
    rintro _ ⟨t, ht, rfl⟩
    change bishopMobius (e.symm x) (e.symm q) _ ∈ _ ∧ 0 < (bishopMobius (e.symm x) (e.symm q) _).im
    rw [hmap ht]
    exact ⟨halfPlaneBentArc_inside_diameter_disk hab hα hαπ ht, halfPlaneBentArc_im_pos hab hα hαπ ht⟩
  · rw [he]
    rintro _ ⟨t, ht, rfl⟩
    change (bishopMobius (e.symm x) (e.symm q) _).re ∈ _
    rw [hmap ht]
    exact re_halfPlaneBentArc_mem hab hα hαπ ht
theorem exists_normalized_stopGap_cut {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x q : Plane} (hx : x ∈ P) (hq : q ∈ sphere x (clearance P x))
    (hnq : q ∉ medialContacts P x) {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2)
    {p : ℝ × ℝ} (hp : p ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)) :
    ∃ σ : Curve, IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
      (∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, diskPoleCoordinate x q a = p.1 ∧
        diskPoleCoordinate x q b = p.2 ∧ ({σ 0, σ 1} : Set Plane) = {a, b}) ∧
      cutInterior σ ⊆ ball x (clearance P x) ∧
      cutInterior σ ⊆ stopGapCap x q p ∧
      MapsTo (diskPoleCoordinate x q) (cutInterior σ) (Ioo p.1 p.2) := by
  obtain ⟨σ,hσ,hcert,hends,hball,hcap,hstrip,_⟩ :=
    exists_normalized_stopGap_cut_with_image ho hproper hx hq hnq hα hαπ hp
  exact ⟨σ,hσ,hcert,hends,hball,hcap,hstrip⟩
public def HasNonrootStopCuts {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (α : ℝ) : Prop :=
    ∃ q ∈ medialNearArc hp hx hy hproper,
      let G := boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)
      G.Finite ∧ G.Nonempty ∧ ∃ σ : G → Curve,
        (∀ i, IsCrosscut P (σ i) ∧ Nonempty (NormalizedCut P (σ i) (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
          (∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, diskPoleCoordinate x q a = i.val.1 ∧
            diskPoleCoordinate x q b = i.val.2 ∧ ({σ i 0, σ i 1} : Set Plane) = {a, b}) ∧
          cutInterior (σ i) ⊆ ball x (clearance P x) ∧ cutInterior (σ i) ⊆ stopGapCap x q i.val) ∧
        Pairwise (fun i j => Disjoint (cutInterior (σ i)) (cutInterior (σ j)))
theorem exists_nonroot_stopGap_cuts {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    HasNonrootStopCuts hp hx hy hproper α := by
  classical
  obtain ⟨w, _, hw⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨q, hq, hqcomp⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx w
  refine ⟨q, ?_, ?_⟩
  · rw [← hw, hqcomp]
    exact mem_connectedComponentIn hq
  let G := boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)
  obtain ⟨_, _, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hfin := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1
  have hf := hfin.image (diskPoleCoordinate x q)
  refine ⟨finite_boundedContactGaps hf, ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hx.2
    have hD := diskPoleCoordinate_injOn_contacts hp.1 hproper hx.1 hq.1 hq.2
    have hne : diskPoleCoordinate x q a ≠ diskPoleCoordinate x q b := fun he => hab (hD ha hb he)
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨u, hu⟩ := exists_boundedContactGap_from hf (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h
      exact ⟨(_,u), hu⟩
    · obtain ⟨u, hu⟩ := exists_boundedContactGap_from hf (mem_image_of_mem _ hb) (mem_image_of_mem _ ha) h
      exact ⟨(_,u), hu⟩
  choose σ hcut hcert hend hball hcap hstrip using fun i : G =>
    exists_normalized_stopGap_cut hp.1 hproper hx.1 hq.1 hq.2 hα hαπ i.property
  refine ⟨σ, fun i => ⟨hcut i, hcert i, hend i, hball i, hcap i⟩, ?_⟩
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (disjoint_boundedContactGaps i.property j.property
      (fun he => hij (Subtype.ext he))) (hstrip i hi) (hstrip j hj)
theorem first_angle_crossing_with_stopCuts {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc (v 0) (v n)))
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root) (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val)
    {κ α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M u := rootFarArcSineMax hp hr hproper (e q) (p u).val
    let R := rootFarArcScale hp hr hproper q (p (v 0)).val
    M (v 0) < κ → κ ≤ M (v n) →
      ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
        IsGreatest (M '' Icc (v 0) t) κ ∧
        (κ - M (v 0)) * R ≤ 128 * (3 + 2 * Real.pi) * K * (t-v 0) ∧
        HasNonrootStopCuts hp (p t).val.property.1
          (show root ∈ medialAxis P \ {(p t).val.val} from ⟨hr, Ne.symm (p t).val.property.2⟩) hproper α := by
  intro e M R ha hb
  obtain ⟨t, ht, he, hbefore, hmax, hscale⟩ := first_angle_crossing_at_initial_scale
    hp hr hproper T p v n hv hK hpieces q hq hsafe ha hb
  exact ⟨t, ht, he, hbefore, hmax, hscale,
    exists_nonroot_stopGap_cuts hp _ _ hproper hα hαπ⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopBranchStopRule ===
section
namespace Mo510489
open Set Metric Filter
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane)
noncomputable section
theorem JordanPolygon.exists_first_stop_rule_on_branch {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let B := connectedComponentIn (medialAxis P \ {x}) y.val
    ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b ∧
      ∃ q ∈ sphere x (clearance P x) ∩ P,
      (∀ z : ↥(medialAxis P \ {x}), z.val ∈ B →
        q ∉ closedBall z.val (clearance P z.val) ∧
        rootFarArcSineMax hp hx hproper (e q) z * dist a b ≤ 96 * dist x z.val) ∧
      ∀ (T : Set ↥(medialAxis P \ {x})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ),
        (∀ z : T, z.val.val ∈ B) → Monotone v →
        ∀ K : ℝ≥0, LipschitzOnWith K p (Icc (v 0) (v n)) →
        (∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
          Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
          ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
            (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) x) →
        ∀ κ α : ℝ, 0 < α → α < Real.pi / 2 →
        let M u := rootFarArcSineMax hp hx hproper (e q) (p u).val
        96 * dist x (p (v 0)).val.val < κ * dist a b → κ ≤ M (v n) →
        ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
          IsGreatest (M '' Icc (v 0) t) κ ∧ κ * dist a b ≤ 96 * dist x (p t).val.val ∧
          (κ - M (v 0)) * rootFarArcScale hp hx hproper q (p (v 0)).val ≤
            128 * (3 + 2 * Real.pi) * K * (t-v 0) ∧
          HasNonrootStopCuts hp (p t).val.property.1
            (show x ∈ medialAxis P \ {(p t).val.val} from ⟨hx,Ne.symm (p t).val.property.2⟩) hproper α := by
  intro e B
  obtain ⟨m,_,δ,_,_,⟨a,ha,hea⟩,⟨b,hb,heb⟩,hne,q,hq,_,_,_,hbound⟩ :=
    hp.exists_branch_pole_with_contact_chord_bound hx hproper y
  have hab : a ≠ b := fun h => hne (hea.symm.trans ((congrArg e h).trans heb))
  have hdist := e.isometry.dist_eq a b
  rw [hea,heb] at hdist
  rw [hdist] at hbound
  refine ⟨a,ha,b,hb,hab,q,hq,hbound,?_⟩
  intro T p v n hB hv K hK hpieces κ α hα hαπ M hsmall hlarge
  have hqne : q ≠ x := dist_pos.mp ((clearance_pos hp.1 hproper hx.1).trans_eq (mem_sphere.mp hq.1).symm)
  have hsafe (z : T) : q ∉ rootMedialFarArc hp hx hproper z.val :=
    fun h => (hbound z.val (hB z)).1 (sphere_subset_closedBall h.1)
  have hstart : M (v 0) < κ := lt_of_mul_lt_mul_right
    (((hbound _ (hB (p (v 0)))).2).trans_lt hsmall) dist_nonneg
  obtain ⟨t,ht,he,hbefore,hm,hcost,hcut⟩ := first_angle_crossing_with_stopCuts
    hp hx hproper T p v n hv hK hpieces q hqne hsafe hα hαπ hstart hlarge
  exact ⟨t,ht,he,hbefore,hm,he ▸ (hbound _ (hB (p t))).2,hcost,hcut⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopBranchFirstHit ===
section
namespace Mo510489
open Set Metric Filter
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane)
noncomputable section
theorem exists_oriented_quadratic_prefix {P : Set Plane} {x : Plane}
    {T : Set ↥(medialAxis P \ {x})} (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) x)
    {u : ℝ} (hu : u ∈ Icc (v 0) (v n)) :
    ∃ k ≤ n, ∃ w : ℕ → ℝ, Monotone w ∧ w 0 = v 0 ∧ w k = u ∧
      ∀ i < k, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
        Continuous f ∧ (∀ t ∈ Icc (w i) (w (i+1)), (p t).val.val = f t) ∧
        ∀ t ∈ Ioc (w i) (w (i+1)), ∀ᶠ s in 𝓝[Ioo (w i) t] t,
          (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) x := by
  classical
  have hcross : ∃ k, u ≤ v k := ⟨n, hu.2⟩
  let k := Nat.find hcross
  let w i := min (v i) u
  have hk : k ≤ n := Nat.find_min' hcross hu.2
  refine ⟨k, hk, w, fun i j hij => min_le_min_right u (hv hij), min_eq_left hu.1,
    min_eq_right (Nat.find_spec hcross), ?_⟩
  intro i hi
  have hleft : w i = v i := min_eq_left (le_of_not_ge (Nat.find_min hcross hi))
  obtain ⟨f, hf, hinj, hc, he, hd⟩ := hpieces i (hi.trans_le hk)
  refine ⟨f, hf, hinj, hc, ?_, ?_⟩
  · intro t ht
    exact he t ⟨hleft ▸ ht.1, ht.2.trans (min_le_left _ _)⟩
  · intro t ht
    rw [hleft] at ht ⊢
    exact hd t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
theorem JordanPolygon.exists_first_hit_or_below_on_branch {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let B := connectedComponentIn (medialAxis P \ {x}) y.val
    ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b ∧
      ∃ q ∈ sphere x (clearance P x) ∩ P,
      (∀ z : ↥(medialAxis P \ {x}), z.val ∈ B →
        q ∉ closedBall z.val (clearance P z.val) ∧
        rootFarArcSineMax hp hx hproper (e q) z * dist a b ≤ 96 * dist x z.val) ∧
      ∀ (T : Set ↥(medialAxis P \ {x})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ),
        (∀ z : T, z.val.val ∈ B) → Monotone v →
        ∀ K : ℝ≥0, LipschitzOnWith K p (Icc (v 0) (v n)) →
        (∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
          Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
          ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
            (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) x) →
        ∀ κ α : ℝ, 0 < α → α < Real.pi / 2 →
        let M u := rootFarArcSineMax hp hx hproper (e q) (p u).val
        96 * dist x (p (v 0)).val.val < κ * dist a b →
          (∀ s ∈ Icc (v 0) (v n), M s < κ) ∨
          ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
            (∀ s ∈ Icc (v 0) (v n), κ ≤ M s → t ≤ s) ∧
            IsGreatest (M '' Icc (v 0) t) κ ∧ κ * dist a b ≤ 96 * dist x (p t).val.val ∧
            (κ - M (v 0)) * rootFarArcScale hp hx hproper q (p (v 0)).val ≤
              128 * (3 + 2 * Real.pi) * K * (t-v 0) ∧
            HasNonrootStopCuts hp (p t).val.property.1
              (show x ∈ medialAxis P \ {(p t).val.val} from ⟨hx,Ne.symm (p t).val.property.2⟩) hproper α := by
  classical
  intro e B
  obtain ⟨a, ha, b, hb, hab, q, hq, hbound, hstop⟩ := hp.exists_first_stop_rule_on_branch hx hproper y
  refine ⟨a, ha, b, hb, hab, q, hq, hbound, ?_⟩
  intro T p v n hB hv K hK hpieces κ α hα hαπ M hsmall
  by_cases h : ∀ s ∈ Icc (v 0) (v n), M s < κ
  · exact Or.inl h
  push Not at h
  obtain ⟨u, hu, hlarge⟩ := h
  obtain ⟨k, _, w, hw, hw₀, hwk, hprefix⟩ := exists_oriented_quadratic_prefix p v n hv hpieces hu
  have hK' : LipschitzOnWith K p (Icc (w 0) (w k)) := by
    rw [hw₀, hwk]
    exact hK.mono (Icc_subset_Icc_right hu.2)
  have hh := hstop T p w k hB hw K hK' hprefix κ α hα hαπ
  dsimp only at hh
  rw [hw₀, hwk] at hh
  obtain ⟨t, ht, he, hbefore, hmax, hdist, hcost, hcut⟩ := hh hsmall hlarge
  refine Or.inr ⟨t, ⟨ht.1, ht.2.trans hu.2⟩, he, hbefore, ?_, hmax, hdist, hcost, hcut⟩
  intro s hs hsκ
  exact le_of_not_gt fun hst => (hbefore s ⟨hs.1, hst⟩).not_ge hsκ
end
end Mo510489
end

-- === MOD: Mo510489.BishopCoherentStops ===
section
namespace Mo510489
open Set Metric Filter SimpleGraph
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane Curve IsCrosscut)
noncomputable section
public def FirstAngleOnMedialTrace {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (H : Set Plane) (z : ↥(medialAxis P \ {x})) : Prop :=
  z.val ∈ H ∧ rootFarArcSineMax hp hx hproper q z = κ ∧
    ∀ w : ↥(medialAxis P \ {x}), w.val ∈ H → w ≠ z → rootFarArcSineMax hp hx hproper q w < κ
public def medialFirstAngleCenters {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ) (start : Plane) :
    Set ↥(medialAxis P \ {x}) :=
  {z | rootFarArcSineMax hp hx hproper q z = κ ∧
    ∀ w : ↥(medialAxis P \ {x}), w ≠ z →
      z.val ∉ connectedComponentIn (medialAxis P \ {w.val}) start →
      rootFarArcSineMax hp hx hproper q w < κ}
theorem distinct_firstAngleCenters_on_base_side {P : Set Plane} {hp : JordanPolygon P} {x : Plane}
    {hx : x ∈ medialAxis P} {hproper : P ≠ univ} {q : ℂ} {κ : ℝ} {start : Plane}
    {z w : ↥(medialAxis P \ {x})} (hz : z ∈ medialFirstAngleCenters hp hx hproper q κ start)
    (hw : w ∈ medialFirstAngleCenters hp hx hproper q κ start) (hne : z ≠ w) :
    z.val ∈ connectedComponentIn (medialAxis P \ {w.val}) start ∧
      w.val ∈ connectedComponentIn (medialAxis P \ {z.val}) start := by
  constructor
  · by_contra hs
    exact (hz.2 w hne.symm hs).ne hw.1
  · by_contra hs
    exact (hw.2 z hne hs).ne hz.1
theorem FirstAngleOnMedialTrace.mem_centers {P : Set Plane} {hp : JordanPolygon P} {x : Plane}
    {hx : x ∈ medialAxis P} {hproper : P ≠ univ} {q : ℂ} {κ : ℝ} {H : Set Plane}
    {z : ↥(medialAxis P \ {x})} (h : FirstAngleOnMedialTrace hp hx hproper q κ H z)
    {start : Plane} (hs : start ∈ H) (hconn : IsPreconnected H) (hmed : H ⊆ medialAxis P) :
    z ∈ medialFirstAngleCenters hp hx hproper q κ start := by
  refine ⟨h.2.1, fun w hw hsep => h.2.2 w ?_ hw⟩
  by_contra hwH
  apply hsep
  have hsub : H ⊆ medialAxis P \ {w.val} := fun a ha =>
    ⟨hmed ha, fun (he : a = w.val) => hwH (he ▸ ha)⟩
  exact hconn.subset_connectedComponentIn hs hsub h.1
theorem firstAngleOnTrace_image_iff {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (f : ℝ → ↥(medialAxis P \ {x})) {a t : ℝ} (hat : a ≤ t) (hf : InjOn f (Icc a t)) :
    FirstAngleOnMedialTrace hp hx hproper q κ ((fun s => (f s).val) '' Icc a t) (f t) ↔
      rootFarArcSineMax hp hx hproper q (f t) = κ ∧
        ∀ s ∈ Ico a t, rootFarArcSineMax hp hx hproper q (f s) < κ := by
  constructor
  · intro h
    refine ⟨h.2.1, fun s hs => h.2.2 (f s) ⟨s, ⟨hs.1,hs.2.le⟩, rfl⟩ ?_⟩
    exact fun he => hs.2.ne (hf ⟨hs.1,hs.2.le⟩ ⟨hat,le_rfl⟩ he)
  · rintro ⟨he,hbefore⟩
    refine ⟨⟨t, ⟨hat,le_rfl⟩, rfl⟩, he, ?_⟩
    rintro w ⟨s,hs,hsw⟩ hne
    have hfw : f s = w := Subtype.ext hsw
    rw [← hfw]
    exact hbefore s ⟨hs.1,lt_of_le_of_ne hs.2 (fun hst => hne (hst ▸ hfw.symm))⟩
theorem first_hit_iff_of_equal_medial_prefix_images {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (f g : ℝ → ↥(medialAxis P \ {x})) {a t b u : ℝ} (hat : a ≤ t) (hbu : b ≤ u)
    (hf : InjOn f (Icc a t)) (hg : InjOn g (Icc b u)) (hend : f t = g u)
    (himage : (fun s => (f s).val) '' Icc a t = (fun s => (g s).val) '' Icc b u) :
    (rootFarArcSineMax hp hx hproper q (f t) = κ ∧
      ∀ s ∈ Ico a t, rootFarArcSineMax hp hx hproper q (f s) < κ) ↔
    (rootFarArcSineMax hp hx hproper q (g u) = κ ∧
      ∀ s ∈ Ico b u, rootFarArcSineMax hp hx hproper q (g s) < κ) := by
  rw [← firstAngleOnTrace_image_iff hp hx hproper q κ f hat hf,
    ← firstAngleOnTrace_image_iff hp hx hproper q κ g hbu hg, himage, hend]
theorem EmbeddedArcGraph.common_prefix_image {K : Set Plane} (E : EmbeddedArcGraph K)
    (htree : E.graph.IsTree) {r u v z : E.Vertex} {p : E.graph.Walk r u} {s : E.graph.Walk r v}
    (hp : p.IsPath) (hs : s.IsPath) (hzp : z ∈ p.support) (hzs : z ∈ s.support) :
    E.walkImage (p.takeUntil z hzp) = E.walkImage (s.takeUntil z hzs) := by
  let p₀ : E.graph.Path r z := ⟨p.takeUntil z hzp, hp.takeUntil hzp⟩
  let s₀ : E.graph.Path r z := ⟨s.takeUntil z hzs, hs.takeUntil hzs⟩
  exact congrArg (fun k : E.graph.Path r z => E.walkImage k.val)
    ((htree.isAcyclic.subsingleton_path r z).elim p₀ s₀)
theorem firstAngleOnTrace_iff_on_common_tree_prefix {P K : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (E : EmbeddedArcGraph K) (htree : E.graph.IsTree) {r u v z : E.Vertex}
    {p : E.graph.Walk r u} {s : E.graph.Walk r v} (hpp : p.IsPath) (hss : s.IsPath)
    (hzp : z ∈ p.support) (hzs : z ∈ s.support) (hz : z.val ∈ medialAxis P \ {x}) :
    FirstAngleOnMedialTrace hp hx hproper q κ (E.walkImage (p.takeUntil z hzp)) ⟨z.val,hz⟩ ↔
    FirstAngleOnMedialTrace hp hx hproper q κ (E.walkImage (s.takeUntil z hzs)) ⟨z.val,hz⟩ := by
  rw [E.common_prefix_image htree hpp hss hzp hzs]
theorem mem_medialFirstAngleCenters_on_rooted_path {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    {f : ℝ → Plane} {a t : ℝ} (hat : a ≤ t) (hc : ContinuousOn f (Icc a t))
    (hstart : f a = x) (hmed : MapsTo f (Icc a t) (medialAxis P))
    (hz : f t ∈ medialAxis P \ {x})
    (he : parametrizedRootFarArcSineMax hp hx hproper q f t = κ)
    (hbefore : ∀ s ∈ Ico a t, parametrizedRootFarArcSineMax hp hx hproper q f s < κ) :
    (⟨f t,hz⟩ : ↥(medialAxis P \ {x})) ∈ medialFirstAngleCenters hp hx hproper q κ x := by
  have H : FirstAngleOnMedialTrace hp hx hproper q κ (f '' Icc a t) ⟨f t,hz⟩ := by
    refine ⟨⟨t,⟨hat,le_rfl⟩,rfl⟩, by simpa [parametrizedRootFarArcSineMax,hz] using he, ?_⟩
    rintro w ⟨s,hs,hsw⟩ hne
    have hst : s ≠ t := fun h => hne (Subtype.ext (h ▸ hsw.symm))
    have hsM : f s ∈ medialAxis P \ {x} := hsw ▸ w.property
    simpa only [parametrizedRootFarArcSineMax, dif_pos hsM, hsw] using
      hbefore s ⟨hs.1,lt_of_le_of_ne hs.2 hst⟩
  exact H.mem_centers ⟨a,⟨le_rfl,hat⟩,hstart⟩ (isPreconnected_Icc.image f hc) hmed.image_subset
theorem mem_medialFirstAngleCenters_of_first_hit {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (f : ℝ → ↥(medialAxis P \ {x})) {a t : ℝ} (hat : a ≤ t)
    (hc : ContinuousOn f (Icc a t)) (he : rootFarArcSineMax hp hx hproper q (f t) = κ)
    (hbefore : ∀ s ∈ Ico a t, rootFarArcSineMax hp hx hproper q (f s) < κ)
    {D : Set Plane} (hD : IsPreconnected D) (hmed : D ⊆ medialAxis P)
    {start : Plane} (hstart : start ∈ D) (hseed : (f a).val ∈ D)
    (hbelow : ∀ w : ↥(medialAxis P \ {x}), w.val ∈ D → w ≠ f t →
      rootFarArcSineMax hp hx hproper q w < κ) :
    f t ∈ medialFirstAngleCenters hp hx hproper q κ start := by
  let H := (fun s => (f s).val) '' Icc a t
  have hH : IsPreconnected H := isPreconnected_Icc.image _ (continuous_subtype_val.comp_continuousOn hc)
  have hseedH : (f a).val ∈ H := ⟨a, ⟨le_rfl,hat⟩, rfl⟩
  have Hhit : FirstAngleOnMedialTrace hp hx hproper q κ (D ∪ H) (f t) := by
    refine ⟨Or.inr ⟨t, ⟨hat,le_rfl⟩, rfl⟩, he, ?_⟩
    rintro w (hw | ⟨s,hs,hsw⟩) hne
    · exact hbelow w hw hne
    · have hfw : f s = w := Subtype.ext hsw
      rw [← hfw]
      exact hbefore s ⟨hs.1,lt_of_le_of_ne hs.2 (fun hst => hne (hst ▸ hfw.symm))⟩
  apply Hhit.mem_centers (Or.inl hstart) (hD.union _ hseed hseedH hH)
  exact union_subset hmed (by rintro _ ⟨s,_,rfl⟩; exact (f s).property.1)
public def IsMedialStopFamily (P : Set Plane) (c : Plane) (α : ℝ) (F : Set Curve) : Prop :=
  F.Finite ∧ F.Nonempty ∧
    (∀ γ ∈ F, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
      γ 0 ∈ medialContacts P c ∧ γ 1 ∈ medialContacts P c ∧
      cutInterior γ ⊆ ball c (clearance P c)) ∧
    F.Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η))
theorem exists_cuts_at_medialFirstAngleCenters {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ) (start : Plane)
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    let C := medialFirstAngleCenters hp hx hproper q κ start
    ∃ F : C → Set Curve, ∀ c, IsMedialStopFamily P c.val.val α (F c) := by
  classical
  intro C
  apply Classical.axiomOfChoice (r := fun (c : C) F => IsMedialStopFamily P c.val.val α F)
  intro c
  obtain ⟨pole, _, hfin, hne, γ, hc, hdis⟩ :=
    exists_nonroot_stopGap_cuts hp c.val.property.1
      (show x ∈ medialAxis P \ {c.val.val} from ⟨hx, Ne.symm c.val.property.2⟩) hproper hα hαπ
  let G := boundedContactGaps (diskPoleCoordinate c.val.val pole '' medialContacts P c.val.val)
  let : Finite G := hfin.to_subtype
  obtain ⟨j,hj⟩ := hne
  refine ⟨range γ, finite_range _, ⟨γ ⟨j,hj⟩, mem_range_self _⟩, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,b,hb,_,_,he⟩ := (hc i).2.2.1
    have hends : ({γ i 0, γ i 1} : Set Plane) ⊆ medialContacts P c.val.val := by
      rw [he]
      exact insert_subset ha (singleton_subset_iff.mpr hb)
    exact ⟨(hc i).1,(hc i).2.1,hends (mem_insert _ _),hends (mem_insert_of_mem _ rfl),(hc i).2.2.2.1⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact hdis (fun h => hij (congrArg γ h))
theorem JordanPolygon.exists_coherent_first_hit_on_branch {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let B := connectedComponentIn (medialAxis P \ {x}) y.val
    ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b ∧
      ∃ q ∈ sphere x (clearance P x) ∩ P,
      (∀ z : ↥(medialAxis P \ {x}), z.val ∈ B →
        q ∉ closedBall z.val (clearance P z.val) ∧
        rootFarArcSineMax hp hx hproper (e q) z * dist a b ≤ 96 * dist x z.val) ∧
      ∀ (T : Set ↥(medialAxis P \ {x})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ),
        (∀ z : T, z.val.val ∈ B) → Monotone v →
        ∀ K : ℝ≥0, LipschitzOnWith K p (Icc (v 0) (v n)) →
        (∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
          Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
          ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
            (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) x) →
        ∀ κ α : ℝ, 0 < α → α < Real.pi / 2 →
        let M u := rootFarArcSineMax hp hx hproper (e q) (p u).val
        96 * dist x (p (v 0)).val.val < κ * dist a b →
          (∀ s ∈ Icc (v 0) (v n), M s < κ) ∨
          ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
            (∀ s ∈ Icc (v 0) (v n), κ ≤ M s → t ≤ s) ∧
            IsGreatest (M '' Icc (v 0) t) κ ∧ κ * dist a b ≤ 96 * dist x (p t).val.val ∧
            (κ - M (v 0)) * rootFarArcScale hp hx hproper q (p (v 0)).val ≤
              128 * (3 + 2 * Real.pi) * K * (t-v 0) ∧
            (p t).val ∈ medialFirstAngleCenters hp hx hproper (e q) κ (p (v 0)).val.val ∧
            ((p (v 0)).val.val ∈ connectedComponentIn
              (insert x B ∩ ball x (κ * dist a b / 96)) x →
              (p t).val ∈ medialFirstAngleCenters hp hx hproper (e q) κ x) ∧
            HasNonrootStopCuts hp (p t).val.property.1
              (show x ∈ medialAxis P \ {(p t).val.val} from ⟨hx,Ne.symm (p t).val.property.2⟩) hproper α := by
  classical
  intro e B
  obtain ⟨a, ha, b, hb, hab, q, hq, hbound, htest⟩ := hp.exists_first_hit_or_below_on_branch hx hproper y
  refine ⟨a, ha, b, hb, hab, q, hq, hbound, ?_⟩
  intro T p v n hB hv K hK hpieces κ α hα hαπ M hsmall
  rcases htest T p v n hB hv K hK hpieces κ α hα hαπ hsmall with hlow |
    ⟨t, ht, he, hbefore, hfirst, hmax, hdist, hcost, hcuts⟩
  · exact Or.inl hlow
  let f (s : ℝ) := (p s).val
  have hc : ContinuousOn f (Icc (v 0) t) :=
    continuous_subtype_val.comp_continuousOn (hK.continuousOn.mono (Icc_subset_Icc_right ht.2))
  refine Or.inr ⟨t, ht, he, hbefore, hfirst, hmax, hdist, hcost, ?_, ?_, hcuts⟩
  · apply mem_medialFirstAngleCenters_of_first_hit hp hx hproper (e q) κ f ht.1.le hc he hbefore
      (D := { (f (v 0)).val }) isPreconnected_singleton
      (singleton_subset_iff.mpr (f (v 0)).property.1) rfl rfl
    intro w hw _
    have heq : w = f (v 0) := Subtype.ext hw
    exact heq ▸ hbefore (v 0) ⟨le_rfl,ht.1⟩
  · intro hseed
    let V := insert x B ∩ ball x (κ * dist a b / 96)
    have hr : 0 < κ * dist a b / 96 := by
      have hd := dist_nonneg (x := x) (y := (p (v 0)).val.val)
      linarith
    have hxV : x ∈ V := ⟨mem_insert _ _, mem_ball_self hr⟩
    have hVB : connectedComponentIn V x ⊆ V := connectedComponentIn_subset _ _
    apply mem_medialFirstAngleCenters_of_first_hit hp hx hproper (e q) κ f ht.1.le hc he hbefore
      (D := connectedComponentIn V x) isPreconnected_connectedComponentIn
      (fun w hw => ?_) (mem_connectedComponentIn hxV) hseed
    · intro w hw _
      obtain ⟨hwI,hwball⟩ := hVB hw
      have hwB : w.val ∈ B := (mem_insert_iff.mp hwI).resolve_left w.property.2
      have hd : dist x w.val < κ * dist a b / 96 := (dist_comm _ _).trans_lt (mem_ball.mp hwball)
      have hprod := (hbound w hwB).2
      exact lt_of_mul_lt_mul_right (hprod.trans_lt (by linarith only [hd])) dist_nonneg
    · obtain h | h := (hVB hw).1
      · exact h ▸ hx
      · exact (connectedComponentIn_subset _ _ h).1
end
end Mo510489
end

-- === MOD: Mo510489.BishopBranchDiskSeparation ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
private theorem outside_mem_slit {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {x z : Plane} (hz : z ∈ P) (ho : clearance P x ≤ dist z x) :
    z ∈ P \ medialSpokes P x := by
  refine ⟨hz,fun he => ?_⟩
  have h := ball_clearance_subset_of_mem_medialSpokes hp.1 he
  exact ho.not_gt (mem_ball.mp (h (mem_ball_self (clearance_pos hp.1 hproper hz))))
theorem JordanPolygon.outer_medialDisk_subset_spokeComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    ball y (clearance P y) \ ball x (clearance P x) ⊆
      connectedComponentIn (P \ medialSpokes P x) y := by
  let D := ball y (clearance P y)
  let R := clearance P x
  let W := P \ medialSpokes P x
  have hDP : D ⊆ P := ball_clearance_subset P y
  intro w hw
  have hwout : R ≤ dist w x := le_of_not_gt hw.2
  by_cases hdis : Disjoint D (ball x R)
  · have hDW : D ⊆ W := fun z hz => outside_mem_slit hp hproper (hDP hz)
      (le_of_not_gt (fun h => disjoint_left.mp hdis hz (mem_ball.mpr h)))
    exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn
      (mem_ball_self (clearance_pos hp.1 hproper hy.1.1)) hDW hw.1
  obtain ⟨v,hvD,hv⟩ := not_disjoint_iff_nonempty_inter.mp hdis
  let f := AffineMap.lineMap (k := ℝ) w v
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfD : MapsTo f (Icc (0 : ℝ) 1) D := fun t ht =>
    (convex_ball _ _).segment_subset hw.1 hvD (lineMap_mem_segment ℝ w v ht)
  let T := Icc (0 : ℝ) 1 ∩ (fun t => dist (f t) x) ⁻¹' {R}
  have hT : IsCompact T := isCompact_Icc.inter_right
    (isClosed_singleton.preimage (hf.dist continuous_const))
  have hne : T.Nonempty := by
    have hi : R ∈ Icc (dist (f 1) x) (dist (f 0) x) := by
      simpa [f] using And.intro (mem_ball.mp hv).le hwout
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one (hf.dist continuous_const).continuousOn hi
    exact ⟨t,ht,he⟩
  obtain ⟨t,ht,htmin⟩ := hT.exists_isLeast hne
  have hfront : f t ∈ sphere x R := mem_sphere.mpr ht.2
  have hN : f t ∈ medialNearArc hp hx hy hproper :=
    mem_medialNearArc_of_mem_closedBall hp hx hy hproper (hDP (hfD ht.1)) hfront
      (ball_subset_closedBall (hfD ht.1))
  have hC : f t ∈ connectedComponentIn W y :=
    (hp.mem_medialNearArc_iff_spokeComponent hx hy hproper ⟨hfront,fun h =>
      disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) h.1 (hDP (hfD ht.1))⟩).mp hN
  have hpre : f '' Icc 0 t ⊆ W := by
    rintro _ ⟨s,hs,rfl⟩
    apply outside_mem_slit hp hproper (hDP (hfD ⟨hs.1,hs.2.trans ht.1.2⟩))
    by_contra! hslt
    obtain ⟨u,hu,heu⟩ := intermediate_value_Icc' hs.1 (hf.dist continuous_const).continuousOn
      (show R ∈ Icc (dist (f s) x) (dist (f 0) x) from ⟨hslt.le,by simpa [f] using hwout⟩)
    have htu := htmin (show u ∈ T from ⟨⟨hu.1,hu.2.trans (hs.2.trans ht.1.2)⟩,heu⟩)
    have he : u = s := le_antisymm hu.2 (hs.2.trans htu)
    exact hslt.ne (he ▸ heu)
  have hcm := (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f (right_mem_Icc.mpr ht.1.1)) hpre
    (mem_image_of_mem f (left_mem_Icc.mpr ht.1.1))
  rw [← connectedComponentIn_eq hC] at hcm
  simpa [f] using hcm
private theorem nearArc_subset_freeCircle {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    medialNearArc hp hx hy hproper ⊆ sphere x (clearance P x) \ medialContacts P x := by
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,_,hN⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  rw [← hv,hN]
  exact connectedComponentIn_subset _ _
theorem JordanPolygon.inter_medialDisks_subset_of_different_branches {P : Set Plane}
    (hp : JordanPolygon P) {x y z : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y) :
    ball y (clearance P y) ∩ ball z (clearance P z) ⊆ ball x (clearance P x) := by
  intro w hw
  by_contra hout
  have hyw := hp.outer_medialDisk_subset_spokeComponent hx hy hproper ⟨hw.1,hout⟩
  have hzw := hp.outer_medialDisk_subset_spokeComponent hx hz hproper ⟨hw.2,hout⟩
  have heq := (connectedComponentIn_eq hyw).trans (connectedComponentIn_eq hzw).symm
  apply hdiff
  apply (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy hz hproper).mp
  ext v
  by_cases hv : v ∈ sphere x (clearance P x) \ medialContacts P x
  · rw [hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hv,
      hp.mem_medialNearArc_iff_spokeComponent hx hz hproper hv,heq]
  · exact iff_of_false (fun h => hv (nearArc_subset_freeCircle hp hx hy hproper h))
      (fun h => hv (nearArc_subset_freeCircle hp hx hz hproper h))
theorem JordanPolygon.inter_branchCuts_subset_ancestorDisk {P : Set Plane}
    (hp : JordanPolygon P) {x y z : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    {σ τ : Curve} (hσ : cutInterior σ ⊆ ball y (clearance P y))
    (hτ : cutInterior τ ⊆ ball z (clearance P z)) :
    cutInterior σ ∩ cutInterior τ ⊆ ball x (clearance P x) :=
  (inter_subset_inter hσ hτ).trans
    (hp.inter_medialDisks_subset_of_different_branches hx hy hz hproper hdiff)
theorem JordanPolygon.disjoint_branchCuts_of_ancestor_disk_disjoint {P : Set Plane}
    (hp : JordanPolygon P) {x y z : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    {σ τ : Curve} (hσ : cutInterior σ ⊆ ball y (clearance P y))
    (hτ : cutInterior τ ⊆ ball z (clearance P z))
    (hdis : Disjoint (ball y (clearance P y)) (ball x (clearance P x))) :
    Disjoint (cutInterior σ) (cutInterior τ) := by
  apply disjoint_left.mpr
  intro w hw hv
  exact disjoint_left.mp hdis (hσ hw)
    (hp.inter_branchCuts_subset_ancestorDisk hx hy hz hproper hdiff hσ hτ ⟨hw,hv⟩)
end
end Mo510489
end

-- === MOD: Mo510489.BishopGapDiskOrder ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
private theorem quadratic_nonneg_on_halfDisk {a b u v A B C : ℝ} (hab : a < b)
    (hdisk : (u-(a+b)/2)^2 + v^2 ≤ ((b-a)/2)^2)
    (hreal : ∀ t ∈ Icc a b, 0 ≤ A*t^2+B*t+C) : 0 ≤ A*(u^2+v^2)+B*u+C := by
  have huv : v^2 ≤ (u-a)*(b-u) := by nlinarith
  have hn : 0 ≤ (u-a)*(b-u) := (sq_nonneg v).trans huv
  have hu : u ∈ Icc a b := by
    rcases mul_nonneg_iff.mp hn with h|h
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · linarith [h.1,h.2]
  by_cases hA : 0 ≤ A
  · nlinarith only [hreal u hu,mul_nonneg hA (sq_nonneg v)]
  have hl := mul_nonneg (sub_nonneg.mpr hu.2) (hreal a (left_mem_Icc.mpr hab.le))
  have hr := mul_nonneg (sub_nonneg.mpr hu.1) (hreal b (right_mem_Icc.mpr hab.le))
  have hsec := mul_le_mul_of_nonpos_left huv (le_of_not_ge hA)
  have hbase : 0 ≤ A*((a+b)*u-a*b)+B*u+C := by
    apply nonneg_of_mul_nonneg_right (a := b-a) _ (sub_pos.mpr hab)
    nlinarith only [hl,hr]
  nlinarith only [hsec,hbase]
private def chartExterior (x q y w : ℂ) (S : ℝ) : ℝ :=
  ‖(q-y)*(w+I) - 2*I*(q-x)‖^2 - S^2 * ‖w+I‖^2
private theorem chartExterior_eq (x q y w : ℂ) (S : ℝ) (hw : w ≠ -I) :
    chartExterior x q y w S = (‖bishopMobiusInverse x q w-y‖^2-S^2)*‖w+I‖^2 := by
  have hne : w+I ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  have hmul : (bishopMobiusInverse x q w-y)*(w+I) = (q-y)*(w+I) - 2*I*(q-x) := by
    unfold bishopMobiusInverse
    field_simp
    ring
  rw [chartExterior,← hmul,norm_mul,mul_pow]
  ring
private theorem chartExterior_polynomial (x q y w : ℂ) (S : ℝ) :
    let A := ‖q-y‖^2-S^2
    let C := chartExterior x q y 0 S
    let B := chartExterior x q y 1 S - A - C
    chartExterior x q y w S + 2*(‖q-x‖^2+S^2-‖x-y‖^2)*w.im =
      A*(w.re^2+w.im^2)+B*w.re+C := by
  dsimp only
  simp only [chartExterior,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im,Complex.re_ofNat,Complex.im_ofNat]
  ring
private theorem chart_source_depth (x q w : ℂ) (hw : w ≠ -I) :
    (‖q-x‖^2-‖bishopMobiusInverse x q w-x‖^2)*‖w+I‖^2 = 4*‖q-x‖^2*w.im := by
  have h := chartExterior_eq x q x w ‖q-x‖ hw
  have h' : chartExterior x q x w ‖q-x‖ = -(4*‖q-x‖^2*w.im) := by
    simp only [chartExterior,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
      Complex.re_ofNat,Complex.im_ofNat]
    ring
  linarith
theorem normalized_disk_depth_lt_on_halfPlane_gap {x q y w : ℂ} {R S a b : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hq : ‖q-x‖ = R) (hab : a < b)
    (hproper : (R-S)^2 < ‖x-y‖^2)
    (hinterval : ∀ t ∈ Icc a b, S ≤ ‖bishopMobiusInverse x q (t : ℂ)-y‖)
    (hcap : w ∈ ball (((a+b)/2 : ℝ) : ℂ) ((b-a)/2)) (him : 0 < w.im) :
    (S^2-‖bishopMobiusInverse x q w-y‖^2)/S <
      (R^2-‖bishopMobiusInverse x q w-x‖^2)/R := by
  let A := ‖q-y‖^2-S^2
  let C := chartExterior x q y 0 S
  let B := chartExterior x q y 1 S - A - C
  have hquad (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ A*t^2+B*t+C := by
    have hn : (t : ℂ) ≠ -I := by intro he; simpa using congrArg Complex.im he
    have h := chartExterior_polynomial x q y (t : ℂ) S
    change chartExterior x q y _ S + _ = A*(_+_)+B*_+C at h
    simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at h
    rw [← h,chartExterior_eq _ _ _ _ _ hn]
    exact mul_nonneg (sub_nonneg.mpr (sq_le_sq₀ hS.le (norm_nonneg _)|>.mpr (hinterval t ht)))
      (sq_nonneg _)
  have hw : w ≠ -I := by intro he; simp [he] at him; linarith
  have hden : 0 < ‖w+I‖^2 := sq_pos_of_pos (norm_pos_iff.mpr
    (fun he => hw (eq_neg_of_add_eq_zero_left he)))
  have hinside := (sq_lt_sq₀ (norm_nonneg _) (show 0 ≤ (b-a)/2 by linarith)).mpr
    (show ‖w-(((a+b)/2 : ℝ) : ℂ)‖ < (b-a)/2 by simpa only [dist_eq_norm] using mem_ball.mp hcap)
  rw [Complex.sq_norm,Complex.normSq_apply] at hinside
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hinside
  have hh := quadratic_nonneg_on_halfDisk hab (v := w.im) (u := w.re) (by nlinarith only [hinside]) hquad
  have hpoly := chartExterior_polynomial x q y w S
  change chartExterior _ _ _ _ _ + _ = A*(_+_)+B*_+C at hpoly
  rw [← hpoly,chartExterior_eq _ _ _ _ _ hw,hq] at hh
  have hcoef : 2*(R^2+S^2-‖x-y‖^2) < 4*R*S := by nlinarith only [hproper]
  have hstrict := mul_lt_mul_of_pos_right hcoef him
  have hgoal : (S^2-‖bishopMobiusInverse x q w-y‖^2)*‖w+I‖^2 < 4*R*S*w.im := by
    nlinarith only [hh,hstrict]
  have hroot := chart_source_depth x q w hw
  rw [hq] at hroot
  apply (div_lt_div_iff₀ hS hR).mpr
  apply (mul_lt_mul_iff_right₀ hden).mp
  nlinarith only [mul_lt_mul_of_pos_right hgoal hR,congrArg (fun t : ℝ => t*S) hroot]
private def diameterPower (x q z : ℂ) (a b : ℝ) : ℝ :=
  ‖-I*((z-x)+(q-x))-(((a+b)/2 : ℝ) : ℂ)*(z-q)‖^2 - ((b-a)/2)^2*‖z-q‖^2
private theorem diameterPower_eq {x q z : ℂ} {a b : ℝ} (hz : z ≠ q)
    (hreal : (bishopMobius x q z).im = 0) :
    diameterPower x q z a b =
      ((bishopMobius x q z).re-a)*((bishopMobius x q z).re-b)*‖z-q‖^2 := by
  let s := (bishopMobius x q z).re
  have he : (s : ℂ) = bishopMobius x q z := Complex.ext rfl (by simpa using hreal.symm)
  have hfac : -I*((z-x)+(q-x))-(((a+b)/2 : ℝ) : ℂ)*(z-q) =
      ((s - (a+b)/2 : ℝ) : ℂ) * (z-q) := by
    rw [Complex.ofReal_sub,he,bishopMobius]
    field_simp [sub_ne_zero.mpr hz]
  rw [diameterPower,hfac,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  dsimp only [s]
  ring
theorem other_disk_excludes_real_gap {P : Set Plane} (hp : JordanPolygon P)
    {x y q : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hqN : q ∈ medialNearArc hp hx hy hproper)
    {g : ℝ × ℝ} (hg : g ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ t ∈ Icc g.1 g.2, clearance P y ≤ ‖bishopMobiusInverse (e x) (e q) (t : ℂ)-e y‖ := by
  intro e
  let N := medialNearArc hp hx hy hproper
  let S := sphere x (clearance P x) \ medialContacts P x
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,ha,hcomp⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  have hNS : N = connectedComponentIn S a := hv.symm.trans hcomp
  have hNsub : N ⊆ S := hNS ▸ connectedComponentIn_subset _ _
  have hnc : IsPreconnected N := hNS ▸ isPreconnected_connectedComponentIn
  let F := fun u : Plane => diameterPower (e x) (e q) (e u) g.1 g.2
  have hF : Continuous F := by dsimp [F,diameterPower]; fun_prop
  have hqx : q ≠ x := by
    intro h
    have he := mem_sphere.mp (hNsub hqN).1
    rw [h,dist_self] at he
    exact (clearance_pos hp.1 hproper hx.1).ne' he.symm
  have hqx' := e.injective.ne hqx
  have hFq : 0 < F q := by
    have hnn : ‖-I*((e q-e x)+(e q-e x))‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      rw [← two_mul]
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hqx'))
    simpa [F,diameterPower] using sq_pos_of_ne_zero hnn
  have hR (u : Plane) (hu : u ∈ sphere x (clearance P x)) :
      ‖e u-e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hu
  have hreal (u : Plane) (hu : u ∈ sphere x (clearance P x)) (hne : u ≠ q) :
      ((diskPoleCoordinate x q u : ℝ) : ℂ) = bishopMobius (e x) (e q) (e u) :=
    Complex.ext rfl (by simpa using ((bishopMobius_im_eq_zero_iff (e.injective.ne hne)).mpr
      ((hR u hu).trans (hR q (hNsub hqN).1).symm)).symm)
  have hnot (u : Plane) (hu : u ∈ N) (hneq : u ≠ q) {c : ℝ}
      (hc : c ∈ diskPoleCoordinate x q '' medialContacts P x) : diskPoleCoordinate x q u ≠ c := by
    obtain ⟨b,hb,rfl⟩ := hc
    have hbq : b ≠ q := fun he => (hNsub hqN).2 (he ▸ hb)
    intro he
    have he' := (hreal u (hNsub hu).1 hneq).symm.trans ((congrArg Complex.ofReal he).trans
      (hreal b hb.2 hbq))
    have he'' := congrArg (bishopMobiusInverse (e x) (e q)) he'
    rw [bishopMobiusInverse_bishopMobius hqx' (e.injective.ne hneq),
      bishopMobiusInverse_bishopMobius hqx' (e.injective.ne hbq)] at he''
    exact (hNsub hu).2 (e.injective he'' ▸ hb)
  have hFn (u : Plane) (hu : u ∈ N) : F u ≠ 0 := by
    by_cases he : u = q
    · exact he ▸ hFq.ne'
    have hr := congrArg Complex.im (hreal u (hNsub hu).1 he).symm
    have hpow := diameterPower_eq (a := g.1) (b := g.2) (e.injective.ne he)
      (by simpa using hr)
    change diameterPower _ _ _ _ _ ≠ 0
    rw [hpow]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hnot u hu he hg.1))
      (sub_ne_zero.mpr (hnot u hu he hg.2.1)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (e.injective.ne he))))
  have hFpos (u : Plane) (hu : u ∈ N) : 0 < F u := by
    by_contra! hn
    obtain ⟨v,hv,hz⟩ := hnc.intermediate_value hu hqN hF.continuousOn
      (show (0 : ℝ) ∈ Icc (F u) (F q) from ⟨hn,hFq.le⟩)
    exact hFn v hv hz
  intro t ht
  let k := bishopMobiusInverse (e x) (e q) (t : ℂ)
  let u := e.symm k
  have htreg : (t : ℂ) ≠ -I := by intro h; simpa using congrArg Complex.im h
  have hreg : e u ≠ e q := by
    rw [show e u = k from e.apply_symm_apply k]
    exact bishopMobiusInverse_ne_pole hqx' htreg
  have he : bishopMobius (e x) (e q) (e u) = (t : ℂ) := by
    rw [show e u = k from e.apply_symm_apply k]
    exact bishopMobius_bishopMobiusInverse hqx' htreg
  have hS : u ∈ sphere x (clearance P x) := by
    rw [mem_sphere,← e.isometry.dist_eq,dist_eq_norm,← hR q (hNsub hqN).1]
    exact (bishopMobius_im_eq_zero_iff hreg).mp (by rw [he]; rfl)
  by_contra! hlt
  have hD : u ∈ ball y (clearance P y) := by
    rw [mem_ball,← e.isometry.dist_eq,dist_eq_norm,show e u = k from e.apply_symm_apply k]
    exact hlt
  have hu := mem_medialNearArc_of_mem_closedBall hp hx hy hproper
    (ball_clearance_subset P y hD) hS (ball_subset_closedBall hD)
  have hf := hFpos u hu
  change 0 < diameterPower _ _ _ _ _ at hf
  rw [diameterPower_eq hreg (by rw [he]; rfl),he,Complex.ofReal_re] at hf
  exact hf.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr ht.2)) (sq_nonneg _))
theorem stopGapCap_disk_depth_order {P : Set Plane} (hp : JordanPolygon P)
    {x y q : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hqN : q ∈ medialNearArc hp hx hy hproper) {g : ℝ × ℝ}
    (hg : g ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x))
    {w : Plane} (hw : w ∈ stopGapCap x q g) :
    (clearance P y ^ 2 - dist w y ^ 2) / clearance P y <
      (clearance P x ^ 2 - dist w x ^ 2) / clearance P x := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let u := bishopMobius (e x) (e q) (e w)
  have hr := clearance_pos hp.1 hproper hx.1
  have hs := clearance_pos hp.1 hproper hy.1.1
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,_,hA⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  rw [← hv,hA] at hqN
  have hqS := (connectedComponentIn_subset _ _ hqN).1
  have hqR : ‖e q-e x‖ = clearance P x := by
    rw [← dist_eq_norm,e.isometry.dist_eq]
    exact mem_sphere.mp hqS
  have hqx : e q ≠ e x := sub_ne_zero.mp (norm_pos_iff.mp (hqR ▸ hr))
  have hwq : e w ≠ e q := by
    intro he
    have hv' : 0 < (bishopMobius (e x) (e q) (e w)).im := hw.2
    rw [he] at hv'
    simp [bishopMobius] at hv'
  have hne : x ≠ y := fun he => hy.2 he.symm
  obtain ⟨hys,hxs⟩ := medialDisk_strict_radius_bounds hp.1 hproper hx hy.1 hne
  have hD : (clearance P x-clearance P y)^2 < ‖e x-e y‖^2 := by
    rw [← dist_eq_norm,e.isometry.dist_eq,← sq_abs (clearance P x-clearance P y)]
    exact (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rw [← hA,hv] at hqN
  have h := normalized_disk_depth_lt_on_halfPlane_gap hr hs hqR hg.2.2.1 hD
    (other_disk_excludes_real_gap hp hx hy hproper hqN hg) hw.1 hw.2
  change (_ - ‖bishopMobiusInverse (e x) (e q) u-e y‖^2)/_ <
    (_ - ‖bishopMobiusInverse (e x) (e q) u-e x‖^2)/_ at h
  dsimp only [u] at h
  rwa [bishopMobiusInverse_bishopMobius hqx hwq,← dist_eq_norm,← dist_eq_norm,
    e.isometry.dist_eq,e.isometry.dist_eq] at h
theorem disjoint_stopGapCaps_of_mutual_nearArcs {P : Set Plane} (hp : JordanPolygon P)
    {x y q s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P)
    (hne : x ≠ y) (hproper : P ≠ univ)
    (hq : q ∈ medialNearArc hp hx ⟨hy,hne.symm⟩ hproper)
    (hs : s ∈ medialNearArc hp hy ⟨hx,hne⟩ hproper) {g k : ℝ × ℝ}
    (hg : g ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x))
    (hk : k ∈ boundedContactGaps (diskPoleCoordinate y s '' medialContacts P y)) :
    Disjoint (stopGapCap x q g) (stopGapCap y s k) := by
  apply disjoint_left.mpr
  intro w hw hx'
  exact (stopGapCap_disk_depth_order hp hx ⟨hy,hne.symm⟩ hproper hq hg hw).asymm
    (stopGapCap_disk_depth_order hp hy ⟨hx,hne⟩ hproper hs hk hx')
theorem JordanPolygon.opposite_branch_in_ancestor_component {P : Set Plane}
    (hp : JordanPolygon P) {x y z : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x})
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y) :
    z ∈ connectedComponentIn (medialAxis P \ {y}) x := by
  let M := medialAxis P
  let := hp.isSimplyConnected_medialAxis.simplyConnectedSpace
  let γ : Path (⟨x,hx⟩ : M) (⟨z,hz.1⟩ : M) := PathConnectedSpace.somePath _ _
  let f (t : ℝ) : Plane := (γ (projIcc 0 1 zero_le_one t)).val
  have hc : Continuous f := continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  have h₀ : f 0 = x := by simp [f,projIcc_left,γ.source]
  have h₁ : f 1 = z := by simp [f,projIcc_right,γ.target]
  let T := Icc (0 : ℝ) 1 ∩ f ⁻¹' {x}
  obtain ⟨s,hs,hmax⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hc)).exists_isGreatest
    (show T.Nonempty from ⟨0,⟨le_rfl,zero_le_one⟩,h₀⟩)
  have hsx : f s = x := hs.2
  have hs1 : s < 1 := lt_of_le_of_ne hs.1.2 (fun he => hz.2 (h₁ ▸ (he ▸ hsx)))
  have hpun : f '' Ioc s 1 ⊆ M \ {x} := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(γ _).property,fun he => ht.1.not_ge
      (hmax (show t ∈ T from ⟨⟨hs.1.1.trans ht.1.le,ht.2⟩,he⟩))⟩
  have hzimg : z ∈ f '' Ioc s 1 := ⟨1,⟨hs1,le_rfl⟩,h₁⟩
  have hpiece : f '' Icc s 1 ⊆ M \ {y} := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨(γ _).property,?_⟩
    intro he
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · exact hy.2 (he.symm.trans (heq ▸ hsx))
    · exact hdiff ((isPreconnected_Ioc.image f hc.continuousOn).subset_connectedComponentIn
        (show y ∈ f '' Ioc s 1 from ⟨t,⟨hlt,ht.2⟩,he⟩) hpun hzimg)
  exact (isPreconnected_Icc.image f hc.continuousOn).subset_connectedComponentIn
    (show x ∈ f '' Icc s 1 from ⟨s,left_mem_Icc.mpr hs1.le,hsx⟩) hpiece
    ⟨1,right_mem_Icc.mpr hs1.le,h₁⟩
theorem JordanPolygon.disjoint_sibling_stopGapCaps {P : Set Plane} (hp : JordanPolygon P)
    {x y z q s : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    (hq : q ∈ medialNearArc hp hy.1 ⟨hx,fun he => hy.2 he.symm⟩ hproper)
    (hs : s ∈ medialNearArc hp hz.1 ⟨hx,fun he => hz.2 he.symm⟩ hproper) {g k : ℝ × ℝ}
    (hg : g ∈ boundedContactGaps (diskPoleCoordinate y q '' medialContacts P y))
    (hk : k ∈ boundedContactGaps (diskPoleCoordinate z s '' medialContacts P z)) :
    Disjoint (stopGapCap y q g) (stopGapCap z s k) := by
  have hdiff' : y ∉ connectedComponentIn (medialAxis P \ {x}) z := by
    intro h
    apply hdiff
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hz
  have hne : y ≠ z := fun he => hdiff (he ▸ mem_connectedComponentIn hy)
  have h₁ := (medialNearArc_eq_iff_puncturedMedialComponent hp hy.1 ⟨hx,fun he => hy.2 he.symm⟩
    ⟨hz.1,hne.symm⟩ hproper).mpr (hp.opposite_branch_in_ancestor_component hx hy hz hdiff)
  have h₂ := (medialNearArc_eq_iff_puncturedMedialComponent hp hz.1 ⟨hx,fun he => hz.2 he.symm⟩
    ⟨hy.1,hne⟩ hproper).mpr (hp.opposite_branch_in_ancestor_component hx hz hy hdiff')
  exact disjoint_stopGapCaps_of_mutual_nearArcs hp hy.1 hz.1 hne hproper (h₁ ▸ hq) (h₂ ▸ hs) hg hk
theorem JordanPolygon.disjoint_sibling_stopCuts {P : Set Plane} (hp : JordanPolygon P)
    {x y z q s : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    (hq : q ∈ medialNearArc hp hy.1 ⟨hx,fun he => hy.2 he.symm⟩ hproper)
    (hs : s ∈ medialNearArc hp hz.1 ⟨hx,fun he => hz.2 he.symm⟩ hproper) {g k : ℝ × ℝ}
    (hg : g ∈ boundedContactGaps (diskPoleCoordinate y q '' medialContacts P y))
    (hk : k ∈ boundedContactGaps (diskPoleCoordinate z s '' medialContacts P z))
    {σ τ : Curve} (hσ : cutInterior σ ⊆ stopGapCap y q g) (hτ : cutInterior τ ⊆ stopGapCap z s k) :
    Disjoint (cutInterior σ) (cutInterior τ) :=
  (hp.disjoint_sibling_stopGapCaps hx hy hz hproper hdiff hq hs hg hk).mono hσ hτ
end
end Mo510489
end

-- === MOD: Mo510489.BishopAntichainCuts ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
public def RootFacingMedialAntichain (P : Set Plane) (root : Plane) (S : Set Plane) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∈ connectedComponentIn (medialAxis P \ {i}) root
public def IsDirectedMedialStopFamily {P : Set Plane} (hp : JordanPolygon P)
    {root c : Plane} (hc : c ∈ medialAxis P) (hr : root ∈ medialAxis P \ {c})
    (hproper : P ≠ univ) (α : ℝ) (F : Set Curve) : Prop :=
  IsMedialStopFamily P c α F ∧
    ∃ q ∈ medialNearArc hp hc hr hproper,
      let G := boundedContactGaps (diskPoleCoordinate c q '' medialContacts P c)
      ∃ σ : G → Curve, F = range σ ∧
        ∀ i, cutInterior (σ i) ⊆ stopGapCap c q i.val ∧
          (∃ a ∈ medialContacts P c, ∃ b ∈ medialContacts P c,
            diskPoleCoordinate c q a = i.val.1 ∧ diskPoleCoordinate c q b = i.val.2 ∧
              ({σ i 0, σ i 1} : Set Plane) = {a,b}) ∧
          cutInterior (σ i) = cutInterior (planeBentCrosscut
            (Complex.orthonormalBasisOneI.repr.symm c) (Complex.orthonormalBasisOneI.repr.symm q)
            i.val.1 i.val.2 α)
theorem exists_directed_medialStopFamily {P : Set Plane} (hp : JordanPolygon P)
    {root c : Plane} (hc : c ∈ medialAxis P) (hr : root ∈ medialAxis P \ {c})
    (hproper : P ≠ univ) {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ F, IsDirectedMedialStopFamily hp hc hr hproper α F := by
  classical
  obtain ⟨q,hq,hfin,hne,_⟩ :=
    exists_nonroot_stopGap_cuts hp hc hr hproper hα hαπ
  let G := boundedContactGaps (diskPoleCoordinate c q '' medialContacts P c)
  let : Finite G := hfin.to_subtype
  obtain ⟨j,hj⟩ := hne
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hc hr hproper
  obtain ⟨⟨a,_,he⟩,_⟩ := overlapNearArc_spec hp.1 hproper hc v
  have hq' := hq
  rw [← hv,he] at hq'
  have hqc := connectedComponentIn_subset _ _ hq'
  choose σ hcut hcert hend hball hcap hstrip himg using fun i : G =>
    exists_normalized_stopGap_cut_with_image hp.1 hproper hc.1 hqc.1 hqc.2 hα hαπ i.property
  refine ⟨range σ,⟨finite_range _,⟨σ ⟨j,hj⟩,mem_range_self _⟩,?_,?_⟩,
    q,hq,σ,rfl,fun i => ⟨hcap i,hend i,himg i⟩⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,b,hb,_,_,he⟩ := hend i
    have hends : ({σ i 0, σ i 1} : Set Plane) ⊆ medialContacts P c := by
      rw [he]
      exact insert_subset ha (singleton_subset_iff.mpr hb)
    exact ⟨hcut i,hcert i,hends (mem_insert _ _),hends (mem_insert_of_mem _ rfl),hball i⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (disjoint_boundedContactGaps i.property j.property
        (fun h => hne (congrArg σ (Subtype.ext h)))) (hstrip i hi) (hstrip j hj)
theorem disjoint_cuts_of_directed_medialStopFamilies {P : Set Plane} (hp : JordanPolygon P)
    {root x y : Plane} (hr : root ∈ medialAxis P) (hx : x ∈ medialAxis P \ {root})
    (hy : y ∈ medialAxis P \ {root}) (hproper : P ≠ univ) (hne : x ≠ y)
    (hxy : y ∈ connectedComponentIn (medialAxis P \ {x}) root)
    (hyx : x ∈ connectedComponentIn (medialAxis P \ {y}) root)
    {α β : ℝ} {F G : Set Curve}
    (hF : IsDirectedMedialStopFamily hp hx.1 ⟨hr,fun he => hx.2 he.symm⟩ hproper α F)
    (hG : IsDirectedMedialStopFamily hp hy.1 ⟨hr,fun he => hy.2 he.symm⟩ hproper β G) :
    ∀ σ ∈ F, ∀ τ ∈ G, Disjoint (cutInterior σ) (cutInterior τ) := by
  obtain ⟨_,q,hq,σ,rfl,hσ⟩ := hF
  obtain ⟨_,s,hs,τ,rfl,hτ⟩ := hG
  have h₁ := (medialNearArc_eq_iff_puncturedMedialComponent hp hx.1
    ⟨hr,fun he => hx.2 he.symm⟩ ⟨hy.1,hne.symm⟩ hproper).mpr hxy
  have h₂ := (medialNearArc_eq_iff_puncturedMedialComponent hp hy.1
    ⟨hr,fun he => hy.2 he.symm⟩ ⟨hx.1,hne⟩ hproper).mpr hyx
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (disjoint_stopGapCaps_of_mutual_nearArcs hp hx.1 hy.1 hne hproper
    (h₁ ▸ hq) (h₂ ▸ hs) i.property j.property).mono (hσ i).1 (hτ j).1
theorem exists_pairwise_disjoint_medialAntichain_cuts {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ) {S : Set Plane}
    (hS : S ⊆ medialAxis P \ {root}) (hanti : RootFacingMedialAntichain P root S)
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ F : S → Set Curve,
      (∀ i, IsDirectedMedialStopFamily hp (hS i.property).1
        ⟨hr,fun he => (hS i.property).2 he.symm⟩ hproper α (F i)) ∧
      (∀ i j, i ≠ j → ∀ σ ∈ F i, ∀ τ ∈ F j, Disjoint (cutInterior σ) (cutInterior τ)) ∧
      (⋃ i, F i).Pairwise (fun σ τ => Disjoint (cutInterior σ) (cutInterior τ)) := by
  classical
  have hex (i : S) := exists_directed_medialStopFamily hp (hS i.property).1
    ⟨hr,fun he => (hS i.property).2 he.symm⟩ hproper hα hαπ
  choose F hF using hex
  have hcross (i j : S) (hne : i ≠ j) :=
    disjoint_cuts_of_directed_medialStopFamilies hp hr (hS i.property) (hS j.property) hproper
      (fun he => hne (Subtype.ext he))
      (hanti i i.property j j.property (fun he => hne (Subtype.ext he)))
      (hanti j j.property i i.property (fun he => hne (Subtype.ext he.symm))) (hF i) (hF j)
  refine ⟨F,hF,hcross,?_⟩
  intro σ hσ τ hτ hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp hσ
  obtain ⟨j,hj⟩ := mem_iUnion.mp hτ
  by_cases he : i = j
  · subst j
    exact (hF i).1.2.2.2 hi hj hne
  · exact hcross i j he σ hi τ hj
end
end Mo510489
end

namespace Mo510489.SM
open scoped Classical NNReal
public def m10 : Prop := ∀ {P : Set OMA.S_mo_510489.Plane} (hp : Mo510489.JordanPolygon P) {x y z q s : OMA.S_mo_510489.Plane} (hx : x ∈ Mo510489.medialAxis P) (hy : y ∈ Mo510489.medialAxis P \ {x}) (hz : z ∈ Mo510489.medialAxis P \ {x}) (hproper : P ≠ Set.univ), z ∉ connectedComponentIn (Mo510489.medialAxis P \ {x}) y → q ∈ Mo510489.medialNearArc hp hy.1 ⟨hx, fun he => hy.2 he.symm⟩ hproper → s ∈ Mo510489.medialNearArc hp hz.1 ⟨hx, fun he => hz.2 he.symm⟩ hproper → ∀ {g k : ℝ × ℝ}, g ∈ Mo510489.boundedContactGaps (Mo510489.diskPoleCoordinate y q '' Mo510489.medialContacts P y) → k ∈ Mo510489.boundedContactGaps (Mo510489.diskPoleCoordinate z s '' Mo510489.medialContacts P z) → ∀ {σ τ : OMA.S_mo_510489.Curve}, Mo510489.cutInterior σ ⊆ Mo510489.stopGapCap y q g → Mo510489.cutInterior τ ⊆ Mo510489.stopGapCap z s k → Disjoint (Mo510489.cutInterior σ) (Mo510489.cutInterior τ)
end Mo510489.SM

namespace OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := Mo510489.SM.m10
def H2 : Prop := Mo510489.SM.m1 → Mo510489.SM.m2 → Mo510489.SM.m3 → Mo510489.SM.m4 → Mo510489.SM.m5 → Mo510489.SM.m6 → Mo510489.SM.m7 → Mo510489.SM.m8 → Mo510489.SM.m9 → Mo510489.SM.m10 → ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set OMA.S_mo_510489.Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U → ∃ cuts : Set OMA.S_mo_510489.Curve, cuts.Countable ∧ (∀ γ ∈ cuts, OMA.S_mo_510489.IsCrosscut U γ) ∧ (∀ γ ∈ cuts, ∀ η ∈ cuts, γ ≠ η → Disjoint (γ '' Set.Ioo 0 1) (η '' Set.Ioo 0 1)) ∧ IsOpen (OMA.S_mo_510489.remainder U cuts) ∧ OMA.S_mo_510489.ComponentsQuasiconvex (OMA.S_mo_510489.remainder U cuts) C
theorem main : H1 → H2 → OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 hk
end OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
