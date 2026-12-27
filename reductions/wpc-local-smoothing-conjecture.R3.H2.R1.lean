import OMAReductions.R_wpc_local_smoothing_conjecture_R3
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.Fourier.SquareFunction.CubeKernels ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set Metric
open scoped ENNReal
theorem low_convolution_on_cube {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Q : BoxIntegral.Box (Fin n)) {s a q C : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    (ha : 0 < a) (hq : 0 < q) (hC : 0 ≤ C)
    (has : a * (2 * (n : ℝ) * s) ≤ 1)
    {K : Space n → H} (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (a * ‖u‖ + 1) ^ (-q))
    (hB : BddAbove (range fun x => ‖K x‖))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    ‖convolveKernel K f x - convolveKernel K f (cubeCorner Q)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * a * ((n : ℝ) * s)) *
        (polynomialKernelMass n q * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  have hxz : a * dist x z ≤ 1 :=
    (mul_le_mul_of_nonneg_left (dist_le_cube_diameter Q hs.le hside hx hz) ha.le).trans has
  have hcz : a * dist (cubeCorner Q) z ≤ 1 := by
    rw [dist_comm]
    apply (mul_le_mul_of_nonneg_left (dist_cubeCorner_le Q hs.le hside hz) ha.le).trans
    have hns : 0 ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg n) hs.le
    nlinarith
  have h := convolution_variation_le_maximal ha hq hC hKd hK hfm hxz hcz
    (integrable_convolveKernel_integrand hfi hKd.continuous hB x)
    (integrable_convolveKernel_integrand hfi hKd.continuous hB (cubeCorner Q))
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_left (dist_cubeCorner_le Q hs.le hside hx) (by positivity)
theorem tail_convolution_on_cube {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Q : BoxIntegral.Box (Fin n)) {s a q r C : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    (ha : 0 < a) (hr : 0 < r) (hqr : r ≤ q) (hC : 0 ≤ C)
    {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q))
    {f : Space n → ℂ} (hf : Measurable f)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    ‖convolveKernel K ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)))ᶜ.indicator f) x‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (a * (4 * (((n : ℝ) + 1) * s))) ^ (r - q)) *
        (polynomialKernelMass n r * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  let P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s))
  have hP : MeasurableSet P := isOpen_ball.measurableSet
  have hxz : dist x z ≤ (4 * (((n : ℝ) + 1) * s)) / 2 :=
    (dist_le_cube_diameter Q hs.le hside hx hz).trans (by nlinarith)
  have h := tail_convolution_le_maximal ha (by positivity : 0 < 4 * (((n : ℝ) + 1) * s))
    hr hqr hC hK (hf.indicator hP.compl) hxz
    (fun y hy => complement_enlarged_ball_vanishes Q hs hside hz f hy)
  apply h.trans
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply ballMaximal_mono
  intro y
  by_cases hy : y ∈ Pᶜ
  · simp only [indicator_of_mem hy]
    exact le_rfl
  · simp only [indicator_of_notMem hy, enorm_zero]
    exact bot_le
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.MiddleAverage ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set Metric
open scoped ENNReal
theorem average_le_ballMaximal_of_volume_ratio {n : ℕ}
    (f : Space n → ℝ≥0∞) {Q : Set (Space n)}
    (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    {c z : Space n} {R : ℝ} (hQball : Q ⊆ ball c R) (hz : z ∈ ball c R)
    {D : ℝ≥0∞} (hvol : volume (ball c R) ≤ D * volume Q) :
    (∫⁻ x in Q, f x) / volume Q ≤ D * ballMaximal volume f z := by
  have hb := euclidean_ball_finite_pos c (nonempty_ball.mp ⟨z, hz⟩)
  have havg : (∫⁻ x in ball c R, f x) ≤ ballMaximal volume f z * volume (ball c R) := by
    apply (ENNReal.div_le_iff_le_mul (.inl hb.1) (.inl hb.2)).mp
    exact le_iSup_of_le (c, R) (le_iSup_of_le hz le_rfl)
  apply (ENNReal.div_le_iff_le_mul (.inl hQ0) (.inl hQtop)).mpr
  calc
    _ ≤ ∫⁻ x in ball c R, f x := lintegral_mono' (Measure.restrict_mono_set _ hQball) le_rfl
    _ ≤ ballMaximal volume f z * volume (ball c R) := havg
    _ ≤ ballMaximal volume f z * (D * volume Q) := mul_le_mul_right hvol _
    _ = _ := by ac_rfl
theorem middle_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (u : I → Space n → H) (hu : ∀ i, Measurable (u i))
    {Q : Set (Space n)} (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    {c z : Space n} {R : ℝ} (hQball : Q ⊆ ball c R) (hz : z ∈ ball c R)
    {D : ℝ≥0∞} (hvol : volume (ball c R) ≤ D * volume Q)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) / volume Q ≤
      (D ^ (1 / 2 : ℝ) * (Fintype.card I : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p) := by
  have hm : (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) /
      volume Q ≤ D * ∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z := by
    simp_rw [enorm_vectorNorm_sq]
    rw [lintegral_finsetSum Finset.univ (fun i _ => (hu i).enorm.pow_const 2),
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [div_eq_mul_inv] using average_le_ballMaximal_of_volume_ratio
      (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) hQ0 hQtop hQball hz hvol
  calc
    _ ≤ ((∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) /
        volume Q) ^ (1 / 2 : ℝ) :=
      set_average_le_square_root volume _ (measurable_vectorNorm u hu).ennreal_ofReal Q hQ0 hQtop
    _ ≤ (D * ∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hm (by positivity)
    _ = D ^ (1 / 2 : ℝ) * (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^
        (1 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ D ^ (1 / 2 : ℝ) * ((Fintype.card I : ℝ≥0∞) ^ (1 / 2 - 1 / p) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) := by
      apply mul_le_mul_right
      simpa only [Finset.card_univ] using finite_middle_holder Finset.univ
        (fun i => ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) hp
    _ = _ := (mul_assoc _ _ _).symm
theorem enorm_vectorNorm_mask_sq {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] (v : I → H) (P : I → Prop) [DecidablePred P] :
    ENNReal.ofReal (vectorNorm (fun i => if P i then v i else 0)) ^ (2 : ℝ) =
      ∑ i ∈ Finset.univ.filter P, ‖v i‖ₑ ^ (2 : ℝ) := by
  rw [enorm_vectorNorm_sq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : P i <;> simp [h]
theorem masked_middle_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (u : I → Space n → H) (hu : ∀ i, Measurable (u i))
    (P : I → Prop) [DecidablePred P]
    {Q : Set (Space n)} (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    {c z : Space n} {R : ℝ} (hQball : Q ⊆ ball c R) (hz : z ∈ ball c R)
    {D : ℝ≥0∞} (hvol : volume (ball c R) ≤ D * volume Q)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => if P i then u i x else 0))) / volume Q ≤
      (D ^ (1 / 2 : ℝ) * ((Finset.univ.filter P).card : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p) := by
  let s := Finset.univ.filter P
  have hum (i : I) : Measurable (fun x => if P i then u i x else 0) := by
    by_cases h : P i <;> simp only [h, ite_true, ite_false]
    · exact hu i
    · exact measurable_const
  have hm : (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => if P i then u i x else 0)) ^ (2 : ℝ)) /
      volume Q ≤ D * ∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z := by
    simp_rw [enorm_vectorNorm_mask_sq]
    rw [lintegral_finsetSum s (fun i _ => (hu i).enorm.pow_const 2),
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [div_eq_mul_inv] using average_le_ballMaximal_of_volume_ratio
      (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) hQ0 hQtop hQball hz hvol
  have hsum : (∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ≤
      ∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => bot_le)
  calc
    _ ≤ ((∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => if P i then u i x else 0)) ^ (2 : ℝ)) /
        volume Q) ^ (1 / 2 : ℝ) :=
      set_average_le_square_root volume _ (measurable_vectorNorm _ hum).ennreal_ofReal Q hQ0 hQtop
    _ ≤ (D * ∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hm (by positivity)
    _ = D ^ (1 / 2 : ℝ) * (∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^
        (1 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ D ^ (1 / 2 : ℝ) * ((s.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) *
        (∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) :=
      mul_le_mul_right (finite_middle_holder s _ hp) _
    _ ≤ D ^ (1 / 2 : ℝ) * ((s.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) :=
      mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow hsum (by positivity)) _) _
    _ = _ := (mul_assoc _ _ _).symm
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.ScaleDecomposition ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
theorem vector_oscillation_le_four {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (u w a b c d : I → H) (he : ∀ i, u i - w i = a i + b i + c i + d i) :
    |vectorNorm u - vectorNorm w| ≤
      vectorNorm a + vectorNorm b + vectorNorm c + vectorNorm d := by
  apply (abs_vectorNorm_sub_le u w).trans
  simpa only [funext he] using vectorNorm_four_add_le a b c d
theorem set_average_le_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) {f : X → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ x ∈ Q, f x ≤ C) : (∫⁻ x in Q, f x ∂μ) / μ Q ≤ C := by
  calc
    _ ≤ (∫⁻ _x in Q, C ∂μ) / μ Q := ENNReal.div_le_div_right
      (lintegral_mono_ae (by filter_upwards [ae_restrict_mem hQ] with x hx using hf x hx)) _
    _ = _ := by rw [setLIntegral_const, ENNReal.mul_div_cancel_right hQ0 hQtop]
theorem centered_vector_average_le_four {X I H : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (u a b c d : I → X → H) (w : I → H)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hc : ∀ i, Measurable (c i)) (_ : ∀ i, Measurable (d i))
    (he : ∀ x ∈ Q, ∀ i, u i x - w i = a i x + b i x + c i x + d i x) :
    (∫⁻ x in Q, ‖vectorNorm (fun i => u i x) - vectorNorm w‖ₑ ∂μ) / μ Q ≤
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => a i x)) ∂μ) / μ Q +
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => b i x)) ∂μ) / μ Q +
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => c i x)) ∂μ) / μ Q +
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => d i x)) ∂μ) / μ Q := by
  have hp (x : X) (hx : x ∈ Q) : ‖vectorNorm (fun i => u i x) - vectorNorm w‖ₑ ≤
      ENNReal.ofReal (vectorNorm (fun i => a i x)) +
      ENNReal.ofReal (vectorNorm (fun i => b i x)) +
      ENNReal.ofReal (vectorNorm (fun i => c i x)) +
      ENNReal.ofReal (vectorNorm (fun i => d i x)) := by
    have h := ENNReal.ofReal_le_ofReal (vector_oscillation_le_four
      (fun i => u i x) w (fun i => a i x) (fun i => b i x)
      (fun i => c i x) (fun i => d i x) (he x hx))
    simpa only [← Real.norm_eq_abs, ofReal_norm,
      ENNReal.ofReal_add (add_nonneg (add_nonneg (vectorNorm_nonneg _)
        (vectorNorm_nonneg _)) (vectorNorm_nonneg _)) (vectorNorm_nonneg _),
      ENNReal.ofReal_add (add_nonneg (vectorNorm_nonneg _) (vectorNorm_nonneg _)) (vectorNorm_nonneg _),
      ENNReal.ofReal_add (vectorNorm_nonneg _) (vectorNorm_nonneg _)] using h
  have h := ENNReal.div_le_div_right
    (lintegral_mono_ae (μ := μ.restrict Q)
      (by filter_upwards [ae_restrict_mem hQ] with x hx using hp x hx)) (μ Q)
  have hma := (measurable_vectorNorm a ha).ennreal_ofReal
  have hmb := (measurable_vectorNorm b hb).ennreal_ofReal
  have hmc := (measurable_vectorNorm c hc).ennreal_ofReal
  have hmab : Measurable (fun x => ENNReal.ofReal (vectorNorm (fun i => a i x)) +
      ENNReal.ofReal (vectorNorm (fun i => b i x))) := hma.add hmb
  have hmabc : Measurable (fun x => ENNReal.ofReal (vectorNorm (fun i => a i x)) +
      ENNReal.ofReal (vectorNorm (fun i => b i x)) +
      ENNReal.ofReal (vectorNorm (fun i => c i x))) := hmab.add hmc
  rw [lintegral_add_left hmabc,
    lintegral_add_left hmab, lintegral_add_left hma,
    ENNReal.add_div, ENNReal.add_div, ENNReal.add_div] at h
  exact h
public noncomputable def lowScaleCenter {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if k i ≤ j - L then u i else 0
public noncomputable def lowScaleDifference {I H : Type*} [Sub H] [Zero H]
    (k : I → ℤ) (j L : ℤ) (u v : I → H) : I → H :=
  fun i => if k i ≤ j - L then u i - v i else 0
public noncomputable def middleScaleTerm {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if j - L < k i ∧ k i < j + L then u i else 0
public noncomputable def highScaleTerm {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if j + L ≤ k i then u i else 0
theorem scale_decomposition {I H : Type*} [AddCommGroup H]
    (k : I → ℤ) {j L : ℤ} (hL : 0 < L) (u v a b : I → H)
    (he : ∀ i, j + L ≤ k i → u i = a i + b i) (i : I) :
    u i - lowScaleCenter k j L v i =
      lowScaleDifference k j L u v i + middleScaleTerm k j L u i +
      highScaleTerm k j L a i + highScaleTerm k j L b i := by
  dsimp only [lowScaleCenter, lowScaleDifference, middleScaleTerm, highScaleTerm]
  by_cases hlo : k i ≤ j - L
  · have hmid : ¬ (j - L < k i ∧ k i < j + L) := by omega
    have hhi : ¬ j + L ≤ k i := by omega
    simp [hlo, hmid, hhi]
  · by_cases hhi : j + L ≤ k i
    · have hmid : ¬ (j - L < k i ∧ k i < j + L) := by omega
      simp [hlo, hmid, hhi, he i hhi]
    · have hmid : j - L < k i ∧ k i < j + L := by omega
      simp [hlo, hmid, hhi]
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.ScaleSums ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open scoped BigOperators
theorem finite_geometric_lower {s : Finset ℤ} {b : ℤ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hb : ∀ k ∈ s, k ≤ b) :
    ∑ k ∈ s, t ^ (b - k) ≤ (1 - t)⁻¹ := by
  classical
  have hinj : Set.InjOn (fun k : ℤ => (b - k).toNat) (s : Set ℤ) := by
    intro k hk l hl he
    have hek := Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))
    have hel := Int.toNat_of_nonneg (sub_nonneg.mpr (hb l hl))
    have he' := congrArg (fun m : ℕ => (m : ℤ)) he
    rw [hek, hel] at he'
    omega
  have hs : ∑ k ∈ s, t ^ (b - k) = ∑ m ∈ s.image (fun k => (b - k).toNat), t ^ m := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))]
  rw [hs]
  exact ((summable_geometric_of_lt_one ht0 ht1).sum_le_tsum _
    (fun m _ => pow_nonneg ht0 m)).trans_eq (tsum_geometric_of_lt_one ht0 ht1)
theorem finite_geometric_upper {s : Finset ℤ} {b : ℤ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hb : ∀ k ∈ s, b ≤ k) :
    ∑ k ∈ s, t ^ (k - b) ≤ (1 - t)⁻¹ := by
  classical
  have hinj : Set.InjOn (fun k : ℤ => (k - b).toNat) (s : Set ℤ) := by
    intro k hk l hl he
    have hek := Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))
    have hel := Int.toNat_of_nonneg (sub_nonneg.mpr (hb l hl))
    have he' := congrArg (fun m : ℕ => (m : ℤ)) he
    rw [hek, hel] at he'
    omega
  have hs : ∑ k ∈ s, t ^ (k - b) = ∑ m ∈ s.image (fun k => (k - b).toNat), t ^ m := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))]
  rw [hs]
  exact ((summable_geometric_of_lt_one ht0 ht1).sum_le_tsum _
    (fun m _ => pow_nonneg ht0 m)).trans_eq (tsum_geometric_of_lt_one ht0 ht1)
theorem low_scale_square_sum {s : Finset ℤ} {j L : ℤ}
    (hs : ∀ k ∈ s, k ≤ j - L) :
    ∑ k ∈ s, ((2 : ℝ) ^ (k - j)) ^ 2 ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
  have he (k : ℤ) : ((2 : ℝ) ^ (k - j)) ^ 2 =
      ((2 : ℝ) ^ (-L)) ^ 2 * (1 / 4 : ℝ) ^ ((j - L) - k) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (finite_geometric_lower (t := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hs)
    (sq_nonneg ((2 : ℝ) ^ (-L)))
  simpa only [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num, mul_comm] using h
theorem high_scale_square_sum {s : Finset ℤ} {j L : ℤ}
    (hs : ∀ k ∈ s, j + L ≤ k) :
    ∑ k ∈ s, ((2 : ℝ) ^ (-(k - j))) ^ 2 ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
  have he (k : ℤ) : ((2 : ℝ) ^ (-(k - j))) ^ 2 =
      ((2 : ℝ) ^ (-L)) ^ 2 * (1 / 4 : ℝ) ^ (k - (j + L)) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (finite_geometric_upper (t := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hs)
    (sq_nonneg ((2 : ℝ) ^ (-L)))
  simpa only [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num, mul_comm] using h
theorem middle_window_card {s : Finset ℤ} {j L : ℤ} :
    (s.filter (fun k => j - L < k ∧ k < j + L)).card ≤ (2 * L).toNat := by
  classical
  have hsub : s.filter (fun k => j - L < k ∧ k < j + L) ⊆ Finset.Ioo (j - L) (j + L) := by
    intro k hk
    exact Finset.mem_Ioo.mpr (Finset.mem_filter.mp hk).2
  have h := Finset.card_le_card hsub
  rw [Int.card_Ioo] at h
  exact h.trans (Int.toNat_le_toNat (by omega))
theorem exists_dyadic_reference {r : ℝ} (hr : 0 < r) :
    ∃ j : ℤ, 1 / 2 < (2 : ℝ) ^ j * r ∧ (2 : ℝ) ^ j * r ≤ 1 := by
  obtain ⟨k, hklo, hkhi⟩ := exists_mem_Ico_zpow (inv_pos.mpr hr) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_, ?_⟩
  · have h := (mul_lt_mul_iff_of_pos_right hr).mpr hkhi
    rw [inv_mul_cancel₀ hr.ne', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at h
    nlinarith
  · have h := (mul_le_mul_iff_of_pos_right hr).mpr hklo
    rwa [inv_mul_cancel₀ hr.ne'] at h
theorem dyadic_scale_identity (k j : ℤ) (r : ℝ) :
    (2 : ℝ) ^ k * r = (2 : ℝ) ^ (k - j) * ((2 : ℝ) ^ j * r) := by
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  omega
theorem reference_scale_upper {j : ℤ} {r : ℝ}
    (hj : (2 : ℝ) ^ j * r ≤ 1) (k : ℤ) :
    (2 : ℝ) ^ k * r ≤ (2 : ℝ) ^ (k - j) := by
  rw [dyadic_scale_identity k j r]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hj
    (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k - j))
theorem reference_scale_unit {k j : ℤ} {r : ℝ}
    (hj : (2 : ℝ) ^ j * r ≤ 1) (hk : k ≤ j) :
    (2 : ℝ) ^ k * r ≤ 1 := by
  apply (reference_scale_upper hj k).trans
  simpa only [zpow_zero] using zpow_le_zpow_right₀
    (by norm_num : (1 : ℝ) ≤ 2) (show k - j ≤ 0 by omega)
theorem reference_tail_inverse {j : ℤ} {r : ℝ}
    (hj : 1 / 2 < (2 : ℝ) ^ j * r) (k : ℤ) :
    ((2 : ℝ) ^ k * (2 * r))⁻¹ ≤ (2 : ℝ) ^ (-(k - j)) := by
  have hpos : 0 < (2 : ℝ) ^ (k - j) := zpow_pos (by norm_num) _
  have h : (2 : ℝ) ^ (k - j) ≤ (2 : ℝ) ^ k * (2 * r) := by
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * ((2 : ℝ) ^ j * r) by linarith) hpos.le
    calc
      _ ≤ (2 : ℝ) ^ (k - j) * (2 * ((2 : ℝ) ^ j * r)) := by simpa only [mul_one] using hh
      _ = _ := by rw [dyadic_scale_identity k j (2 * r)]; ring
  rw [zpow_neg]
  exact inv_anti₀ hpos h
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.ScaleVectors ===
section
namespace OAI.Analysis.Fourier.SquareFunction
theorem sum_mask_over_subtype {s : Finset ℤ} (P : ℤ → Prop) [DecidablePred P]
    (F : ℤ → ℝ) : (∑ i : s, if P i.val then F i.val else 0) = ∑ k ∈ s.filter P, F k := by
  classical
  rw [Finset.sum_filter]
  exact Finset.sum_attach s (fun k => if P k then F k else 0)
theorem low_scale_vector_le {H : Type*} [SeminormedAddCommGroup H]
    (s : Finset ℤ) (v : s → H) {j L : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, ‖v i‖ ≤ (if i.val ≤ j - L then (2 : ℝ) ^ (i.val - j) else 0) * C) :
    vectorNorm v ≤ Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * C := by
  classical
  let a : s → ℝ := fun i => if i.val ≤ j - L then (2 : ℝ) ^ (i.val - j) else 0
  have ha : ∀ i, 0 ≤ a i := by intro i; dsimp [a]; split_ifs <;> positivity
  have hsum : (∑ i : s, a i ^ 2) ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
    have he : (∑ i : s, a i ^ 2) = ∑ k ∈ s.filter (fun k => k ≤ j - L), ((2 : ℝ) ^ (k - j)) ^ 2 := by
      calc
        _ = ∑ i : s, if i.val ≤ j - L then ((2 : ℝ) ^ (i.val - j)) ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [a]
          split_ifs <;> simp
        _ = _ := sum_mask_over_subtype (s := s) (fun k => k ≤ j - L)
          (fun k => ((2 : ℝ) ^ (k - j)) ^ 2)
    rw [he]
    exact low_scale_square_sum (fun k hk => (Finset.mem_filter.mp hk).2)
  have h := (vectorNorm_le_weighted v a hC ha hv).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum) hC)
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
    Real.sqrt_sq (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-L)))] using h
theorem high_scale_vector_le {H : Type*} [SeminormedAddCommGroup H]
    (s : Finset ℤ) (v : s → H) {j L : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, ‖v i‖ ≤ (if j + L ≤ i.val then (2 : ℝ) ^ (-(i.val - j)) else 0) * C) :
    vectorNorm v ≤ Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * C := by
  classical
  let a : s → ℝ := fun i => if j + L ≤ i.val then (2 : ℝ) ^ (-(i.val - j)) else 0
  have ha : ∀ i, 0 ≤ a i := by intro i; dsimp [a]; split_ifs <;> positivity
  have hsum : (∑ i : s, a i ^ 2) ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
    have he : (∑ i : s, a i ^ 2) = ∑ k ∈ s.filter (fun k => j + L ≤ k), ((2 : ℝ) ^ (-(k - j))) ^ 2 := by
      calc
        _ = ∑ i : s, if j + L ≤ i.val then ((2 : ℝ) ^ (-(i.val - j))) ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [a]
          split_ifs <;> simp
        _ = _ := sum_mask_over_subtype (s := s) (fun k => j + L ≤ k)
          (fun k => ((2 : ℝ) ^ (-(k - j))) ^ 2)
    rw [he]
    exact high_scale_square_sum (fun k hk => (Finset.mem_filter.mp hk).2)
  have h := (vectorNorm_le_weighted v a hC ha hv).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum) hC)
  simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
    Real.sqrt_sq (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-L)))] using h
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.SharpEnvelope ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set BoxIntegral Metric
open scoped ENNReal
theorem eLpNorm_toReal_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {G : X → ℝ≥0∞} (hG : Measurable G) (hGtop : ∀ x, G x ≠ ∞) (p : ℝ≥0∞) :
    eLpNorm (fun x => (G x).toReal) p μ = eLpNorm G p μ := by
  apply eLpNorm_congr_enorm_ae
  filter_upwards [] with x
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hGtop x), enorm_eq_self]
theorem eLpNorm_le_of_centered_envelope {n : ℕ} [NeZero n]
    (f : Space n → ℝ) (G : Space n → ℝ≥0∞) (hfn : ∀ x, 0 ≤ f x)
    (hfc : Continuous f) (hf : Integrable f) (hG : Measurable G) (hGtop : ∀ x, G x ≠ ∞)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ n + 1) ^ p < 1)
    (hosc : ∀ Q : Box (Fin n), IsCubeBox Q → ∃ c : ℝ, ∀ x ∈ euclideanBox Q,
      (∫⁻ y in euclideanBox Q, ‖f y - c‖ₑ) / volume (euclideanBox Q) ≤ G x) :
    eLpNorm f (ENNReal.ofReal p) volume ≤
      2 * ((ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ n + 1) / γ)) *
          eLpNorm G (ENNReal.ofReal p) volume := by
  have h := eLpNorm_le_of_euclidean_centered_oscillation f (fun x => (G x).toReal)
    hfn (fun _ => ENNReal.toReal_nonneg) hfc hf hG.ennreal_toReal.aestronglyMeasurable
    hp hγ hsmall ?_
  · rwa [eLpNorm_toReal_eq volume hG hGtop] at h
  · intro Q hQ
    obtain ⟨c, hc⟩ := hosc Q hQ
    refine ⟨c, fun x hx => ?_⟩
    simpa only [ENNReal.ofReal_toReal (hGtop x)] using hc x hx
theorem ballMaximal_ne_top_of_bounded {n : ℕ} {f : Space n → ℝ≥0∞}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hf : ∀ x, f x ≤ C) (x : Space n) :
    ballMaximal volume f x ≠ ∞ := by
  exact ne_top_of_le_ne_top hC ((ballMaximal_mono volume hf x).trans
    (ballMaximal_const_le volume C (fun x r hr => euclidean_ball_finite_pos x hr) x))
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.CubeVectors ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set Metric
open scoped ENNReal
theorem norm_le_of_enorm_product {H : Type*} [NormedAddCommGroup H]
    {u : H} {A : ℝ} {B D : ℝ≥0∞} (hA : 0 ≤ A) (hB : B ≠ ∞) (hD : D ≠ ∞)
    (h : ‖u‖ₑ ≤ ENNReal.ofReal A * (B * D)) :
    ‖u‖ ≤ A * (B.toReal * D.toReal) := by
  have ht : ENNReal.ofReal A * (B * D) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hB hD)
  have hh := ENNReal.toReal_mono ht h
  simpa only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] using hh
theorem component_maximal_le_vector_maximal {n : ℕ} {I : Type*} [Fintype I]
    (f : I → Space n → ℂ) (i : I) (z : Space n) :
    ballMaximal volume (fun y => ‖f i y‖ₑ) z ≤
      ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z := by
  apply ballMaximal_mono
  intro y
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (component_norm_le_vectorNorm (fun i => f i y) i)
theorem low_cube_vector {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (hq : (n : ℝ) < q) (hC : 0 ≤ C)
    (K : s → Space n → H) (f : s → Space n → ℂ)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hB : ∀ i, BddAbove (range fun x => ‖K i x‖))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    {j L : ℤ} (hL : 0 ≤ L) (hj : (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d)) ≤ 1)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q)
    (hM : ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞) :
    vectorNorm (lowScaleDifference Subtype.val j L
      (fun i => convolveKernel (K i) (f i) x)
      (fun i => convolveKernel (K i) (f i) (cubeCorner Q))) ≤
      Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) *
        (C * 2 ^ q * (polynomialKernelMass n q).toReal *
          (ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z).toReal) := by
  classical
  let M := ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z
  let m := (polynomialKernelMass n q).toReal
  apply low_scale_vector_le s (j := j) (L := L) _ (by positivity)
  intro i
  by_cases hi : i.val ≤ j - L
  · have hij : i.val ≤ j := by omega
    have ha : 0 < (2 : ℝ) ^ i.val := zpow_pos (by norm_num) _
    have has : (2 : ℝ) ^ i.val * (2 * (n : ℝ) * d) ≤ 1 := by
      apply le_trans _ (reference_scale_unit hj hij)
      apply mul_le_mul_of_nonneg_left _ ha.le
      nlinarith
    have hfactor : (2 : ℝ) ^ i.val * ((n : ℝ) * d) ≤ (2 : ℝ) ^ (i.val - j) := by
      apply le_trans _ (reference_scale_upper hj i.val)
      apply mul_le_mul_of_nonneg_left _ ha.le
      nlinarith [mul_nonneg (Nat.cast_nonneg n) hd.le]
    have hh := low_convolution_on_cube Q hd hside ha (lt_of_le_of_lt (Nat.cast_nonneg n) hq)
      hC has (hKd i) (hK i) (hB i) (hfm i) (hfi i) hx hz
    have hh' : ‖convolveKernel (K i) (f i) x - convolveKernel (K i) (f i) (cubeCorner Q)‖ₑ ≤
        ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (i.val - j)) * (polynomialKernelMass n q * M) := by
      apply hh.trans
      apply mul_le_mul
      · apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_left hfactor (show 0 ≤ C * 2 ^ q by positivity)]
      · exact mul_le_mul_right (component_maximal_le_vector_maximal f i z) _
      · exact bot_le
      · exact bot_le
    have hn := norm_le_of_enorm_product (by positivity : 0 ≤ C * 2 ^ q * (2 : ℝ) ^ (i.val - j))
      (polynomialKernelMass_lt_top hq).ne hM hh'
    simp only [lowScaleDifference, hi, ite_true]
    convert hn using 1 ; ring
  · simp only [lowScaleDifference, hi, ite_false, norm_zero, zero_mul, le_refl]
theorem high_cube_vector {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (K : s → Space n → H) (f : s → Space n → ℂ)
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i))
    {j L : ℤ} (hj : 1 / 2 < (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d)))
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q)
    (hM : ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞) :
    vectorNorm (highScaleTerm Subtype.val j L (fun i => convolveKernel (K i)
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator (f i)) x)) ≤
      Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) *
        (C * 2 ^ q * (polynomialKernelMass n (q - 1)).toReal *
          (ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z).toReal) := by
  classical
  let M := ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z
  apply high_scale_vector_le s (j := j) (L := L) _ (by positivity)
  intro i
  by_cases hi : j + L ≤ i.val
  · have ha : 0 < (2 : ℝ) ^ i.val := zpow_pos (by norm_num) _
    have hr : 0 < q - 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hfactor : ((2 : ℝ) ^ i.val * (4 * (((n : ℝ) + 1) * d)))⁻¹ ≤
        (2 : ℝ) ^ (-(i.val - j)) := by
      convert reference_tail_inverse hj i.val using 1 ; congr 2 ; ring
    have hh := tail_convolution_on_cube Q hd hside ha hr (by linarith : q - 1 ≤ q)
      hC (hK i) (hfm i) hx hz
    rw [show q - 1 - q = (-1 : ℝ) by ring, Real.rpow_neg_one] at hh
    have hh' : ‖convolveKernel (K i)
        ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator (f i)) x‖ₑ ≤
        ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (-(i.val - j))) *
          (polynomialKernelMass n (q - 1) * M) := by
      apply hh.trans
      apply mul_le_mul
      · apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left hfactor (by positivity)
      · exact mul_le_mul_right (component_maximal_le_vector_maximal f i z) _
      · exact bot_le
      · exact bot_le
    have hn := norm_le_of_enorm_product (by positivity : 0 ≤ C * 2 ^ q * (2 : ℝ) ^ (-(i.val - j)))
      (polynomialKernelMass_lt_top (show (n : ℝ) < q - 1 by linarith)).ne hM hh'
    simp only [highScaleTerm, hi, ite_true]
    convert hn using 1 ; ring
  · simp only [highScaleTerm, hi, ite_false, norm_zero, zero_mul, le_refl]
theorem middle_subtype_card (s : Finset ℤ) (j L : ℤ) :
    ((Finset.univ : Finset s).filter (fun i => j - L < i.val ∧ i.val < j + L)).card ≤
      (2 * L).toNat := by
  classical
  have he : ((Finset.univ : Finset s).filter (fun i => j - L < i.val ∧ i.val < j + L)).card =
      (s.filter (fun k => j - L < k ∧ k < j + L)).card := by
    have hh := sum_mask_over_subtype (s := s) (fun k => j - L < k ∧ k < j + L) (fun _ => (1 : ℝ))
    rw [← Finset.sum_filter] at hh
    simpa using hh
  rw [he]
  exact middle_window_card
theorem middle_cube_vector_average {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (u : s → Space n → H) (hu : ∀ i, Measurable (u i))
    (j L : ℤ) {p : ℝ} (hp : 2 ≤ p)
    {z : Space n} (hz : z ∈ euclideanBox Q) :
    (∫⁻ x in euclideanBox Q, ENNReal.ofReal (vectorNorm
      (middleScaleTerm Subtype.val j L (fun i => u i x)))) / volume (euclideanBox Q) ≤
      (cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p) := by
  classical
  have hQball : euclideanBox Q ⊆ ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)) := by
    intro y hy
    have hy0 := euclideanBox_subset_ball Q hd hside hy
    have hr : 0 < ((n : ℝ) + 1) * d := by positivity
    exact mem_ball.mpr ((mem_ball.mp hy0).trans_le (by linarith))
  have h := masked_middle_vector_average u hu (D := cubeBallRatio n)
    (fun i => j - L < i.val ∧ i.val < j + L)
    (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
    (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    hQball (hQball hz)
    (by simpa only [cubeBallRatio, mul_assoc] using
      (volume_enlarged_cube_ball Q hd (show 0 < 8 * ((n : ℝ) + 1) by positivity) hside).le) hp
  apply h.trans
  apply mul_le_mul_left
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow
  · exact_mod_cast middle_subtype_card s j L
  · have hpp : 0 < p := by linarith
    have hdiv : 1 / p ≤ (1 : ℝ) / 2 := one_div_le_one_div_of_le (by norm_num) hp
    linarith
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.CubeOscillation ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set Metric
open scoped ENNReal
public noncomputable def scaleKernelConstant (n : ℕ) (q r C : ℝ) (L : ℤ) : ℝ :=
  Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * (C * 2 ^ q * (polynomialKernelMass n r).toReal)
theorem scaleKernelConstant_nonneg {n : ℕ} {q r C : ℝ} {L : ℤ} (hC : 0 ≤ C) :
    0 ≤ scaleKernelConstant n q r C L := by unfold scaleKernelConstant; positivity
public noncomputable def convolutionEnvelope {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (p q C : ℝ) (B : ℝ≥0∞) (L : ℤ) (z : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C L) *
      ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z +
    (cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
      (∑ i, ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) z ^
        (p / 2)) ^ (1 / p) +
    B * (cubeBallRatio n * ballMaximal volume (fun y => ∑ i, ‖f i y‖ₑ ^ (2 : ℝ)) z) ^
      (1 / 2 : ℝ) +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C L) *
      ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z
theorem convolution_cube_oscillation {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    {p q C : ℝ} (hp : 2 ≤ p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    (hf2 : ∀ i, MemLp (f i) 2 volume) {B : ℝ≥0∞}
    (h2 : ∀ i (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (convolveKernel (K i) g) 2 volume ≤ B * eLpNorm g 2 volume)
    {L : ℤ} (hL : 0 < L)
    (hM : ∀ z, ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞)
    (Q : BoxIntegral.Box (Fin n)) (hQ : IsCubeBox Q) :
    ∃ c : ℝ, ∀ z ∈ euclideanBox Q,
      (∫⁻ x in euclideanBox Q, ‖vectorNorm (fun i => convolveKernel (K i) (f i) x) - c‖ₑ) /
        volume (euclideanBox Q) ≤ convolutionEnvelope s K f p q C B L z := by
  classical
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  let d := Q.upper i₀ - Q.lower i₀
  have hd : 0 < d := sub_pos.mpr (Q.lower_lt_upper i₀)
  have hside : ∀ i, Q.upper i - Q.lower i = d := fun i => hQ i i₀
  obtain ⟨j, hjlo, hjhi⟩ := exists_dyadic_reference
    (show 0 < 2 * (((n : ℝ) + 1) * d) by positivity)
  let P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d))
  have hP : MeasurableSet P := isOpen_ball.measurableSet
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB (i : s) : BddAbove (range fun x => ‖K i x‖) := by
    refine ⟨C * ((2 : ℝ) ^ i.val) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) hq0 hC (hK i) x
  let u := fun i x => convolveKernel (K i) (f i) x
  let a := fun i x => lowScaleDifference Subtype.val j L (fun i => u i x)
    (fun i => u i (cubeCorner Q)) i
  let b := fun i x => middleScaleTerm Subtype.val j L (fun i => u i x) i
  let c := fun i x => highScaleTerm Subtype.val j L
    (fun i => convolveKernel (K i) (P.indicator (f i)) x) i
  let t := fun i x => highScaleTerm Subtype.val j L
    (fun i => convolveKernel (K i) (Pᶜ.indicator (f i)) x) i
  let w := lowScaleCenter Subtype.val j L (fun i => u i (cubeCorner Q))
  have hu (i : s) : Measurable (u i) :=
    (continuous_convolveKernel (hfi i) (hKd i).continuous (hB i)).measurable
  have ha (i : s) : Measurable (a i) := by
    dsimp only [a, lowScaleDifference]
    split_ifs
    · exact (hu i).sub measurable_const
    · exact measurable_const
  have hb (i : s) : Measurable (b i) := by
    dsimp only [b, middleScaleTerm]
    split_ifs
    · exact hu i
    · exact measurable_const
  have hc (i : s) : Measurable (c i) := by
    dsimp only [c, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel ((hfi i).indicator hP) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have ht (i : s) : Measurable (t i) := by
    dsimp only [t, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel ((hfi i).indicator hP.compl) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have hdecomp (x : Space n) (i : s) : u i x - w i = a i x + b i x + c i x + t i x := by
    exact scale_decomposition Subtype.val (j := j) hL (fun i => u i x)
      (fun i => u i (cubeCorner Q))
      (fun i => convolveKernel (K i) (P.indicator (f i)) x)
      (fun i => convolveKernel (K i) (Pᶜ.indicator (f i)) x)
      (fun i _ => convolveKernel_indicator_add_compl (hfi i) (hKd i).continuous (hB i) hP x) i
  refine ⟨vectorNorm w, ?_⟩
  intro z hz
  have havg := centered_vector_average_le_four volume (measurable_euclideanBox Q)
    u a b c t w ha hb hc ht (fun x hx => hdecomp x)
  apply havg.trans
  unfold convolutionEnvelope
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · apply set_average_le_const volume (measurable_euclideanBox Q)
          (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
          (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
        intro x hx
        have hh := ENNReal.ofReal_le_ofReal (low_cube_vector s Q hd hside
          (by linarith : (n : ℝ) < q) hC K f hKd hK' hB hfm hfi hL.le hjhi hx hz (hM z))
        convert hh using 1
        rw [← ENNReal.ofReal_toReal (hM z), ← ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC)]
        congr 1
        unfold scaleKernelConstant
        simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring
      · exact middle_cube_vector_average s Q hd hside u hu j L hp hz
    · apply localized_cube_vector_average Q hd hside c f hc hfm (z := z) (hz := hz)
      intro i
      dsimp only [c, highScaleTerm]
      split_ifs
      · exact h2 i _ ((hfi i).indicator hP) ((hf2 i).indicator hP)
      · change eLpNorm (0 : Space n → H) 2 volume ≤ _
        rw [eLpNorm_zero]
        exact bot_le
  · apply set_average_le_const volume (measurable_euclideanBox Q)
      (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
      (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    intro x hx
    have hh := ENNReal.ofReal_le_ofReal (high_cube_vector s Q hd hside hq hC K f hK hfm
      hjlo (L := L) hx hz (hM z))
    convert hh using 1
    rw [← ENNReal.ofReal_toReal (hM z), ← ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC)]
    congr 1
    unfold scaleKernelConstant
    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.EnvelopeLp ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory
open scoped ENNReal
theorem eLpNorm_ofReal_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) (p : ℝ≥0∞) :
    eLpNorm (fun x => ENNReal.ofReal (f x)) p μ = eLpNorm f p μ := by
  apply eLpNorm_congr_enorm_ae
  filter_upwards [] with x
  rw [enorm_eq_self, Real.enorm_eq_ofReal (hfn x)]
theorem eLpNorm_square_maximal_le {n : ℕ} {W : Space n → ℝ}
    (hW : Measurable W) (hWn : ∀ x, 0 ≤ W x) {p : ℝ} (hp : 2 < p) :
    eLpNorm (fun x => ballMaximal volume (fun y => ENNReal.ofReal ((W y) ^ 2)) x ^ (1 / 2 : ℝ))
      (ENNReal.ofReal p) volume ≤
      (((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)) *
        eLpNorm W (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have h := eLpNorm_maximal_squares_envelope_le ({()} : Finset Unit) (fun _ => W)
    (fun _ _ => hW) (fun _ _ => hWn) hp
  have he1 : p / 2 * (1 / p) = (1 / 2 : ℝ) := by field_simp
  have he2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  simp only [Finset.sum_singleton, ← ENNReal.rpow_mul, he1, he2, ENNReal.rpow_one] at h
  rwa [eLpNorm_ofReal_eq volume hW hWn] at h
theorem ofReal_vectorNorm {I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (v : I → H) : ENNReal.ofReal (vectorNorm v) =
      (∑ i, ‖v i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [← enorm_vectorNorm_sq, ← ENNReal.rpow_mul]
  norm_num
theorem bounded_vectorNorm {X I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (f : I → X → H) (hf : ∀ i, BddAbove (Set.range fun x => ‖f i x‖)) :
    BddAbove (Set.range fun x => vectorNorm (fun i => f i x)) := by
  choose b hb using hf
  refine ⟨∑ i, b i, ?_⟩
  rintro _ ⟨x, rfl⟩
  apply (vectorNorm_le_sum_norm (fun i => f i x)).trans
  exact Finset.sum_le_sum (fun i _ => hb i ⟨x, rfl⟩)
theorem ballMaximal_ofReal_ne_top_of_bounded {n : ℕ} {f : Space n → ℝ}
    (hf : BddAbove (Set.range f)) (z : Space n) :
    ballMaximal volume (fun x => ENNReal.ofReal (f x)) z ≠ ∞ := by
  obtain ⟨b, hb⟩ := hf
  exact ballMaximal_ne_top_of_bounded ENNReal.ofReal_ne_top
    (fun x => ENNReal.ofReal_le_ofReal (hb ⟨x, rfl⟩)) z
theorem ballMaximal_enorm_sq_ne_top {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {f : Space n → H} (hf : BddAbove (Set.range fun x => ‖f x‖)) (z : Space n) :
    ballMaximal volume (fun x => ‖f x‖ₑ ^ (2 : ℝ)) z ≠ ∞ := by
  obtain ⟨b, hb⟩ := hf
  apply ballMaximal_ne_top_of_bounded (C := ENNReal.ofReal (max b 0) ^ (2 : ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) _ z
  intro x
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hb ⟨x, rfl⟩).trans (le_max_left _ _))
theorem eLpNorm_ennreal_const_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) (C : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => C * f x) (ENNReal.ofReal p) μ = C * eLpNorm f (ENNReal.ofReal p) μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp.le, enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hf.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
theorem eLpNorm_ennreal_four_add_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b c d : X → ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) (hd : AEStronglyMeasurable d μ) :
    eLpNorm (fun x => a x + b x + c x + d x) p μ ≤
      eLpNorm a p μ + eLpNorm b p μ + eLpNorm c p μ + eLpNorm d p μ := by
  have h₁ := eLpNorm_add_le (f := a) (g := b) (μ := μ) ha hb hp
  have h₂ := eLpNorm_add_le (f := fun x => a x + b x) (g := c) (μ := μ) (ha.add hb) hc hp
  have h₃ := eLpNorm_add_le (f := fun x => a x + b x + c x) (g := d) (μ := μ) ((ha.add hb).add hc) hd hp
  exact h₃.trans (add_le_add (h₂.trans (add_le_add h₁ le_rfl)) le_rfl)
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.CombiningEnvelopes ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
public noncomputable def maximalLpConstant (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal ((5 : ℝ) ^ n * p / (p - 1)) ^ (1 / p)
public noncomputable def squareMaximalLpConstant (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)
public noncomputable def convolutionEnvelopeConstant (n : ℕ) (p q C : ℝ)
    (B₂ Bₚ : ℝ≥0∞) (L : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C L) * maximalLpConstant n p +
    (cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
      (squareMaximalLpConstant n p * Bₚ) +
    (B₂ * cubeBallRatio n ^ (1 / 2 : ℝ)) * squareMaximalLpConstant n p +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C L) * maximalLpConstant n p
theorem ofReal_norm_sq {H : Type*} [NormedAddCommGroup H] (v : H) :
    ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
theorem eLpNorm_vector_middle_envelope {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (u : I → Space n → H) (f : I → Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, Measurable (f i)) {p : ℝ} (hp : 2 < p)
    {B : ℝ≥0∞} (hB : ∀ i, eLpNorm (u i) (ENNReal.ofReal p) volume ≤
      B * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => (∑ i, ballMaximal volume (fun y => ‖u i y‖ₑ ^ (2 : ℝ)) x ^
      (p / 2)) ^ (1 / p)) (ENNReal.ofReal p) volume ≤
      (squareMaximalLpConstant n p * B) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have h := eLpNorm_middle_envelope_le Finset.univ (fun i x => ‖u i x‖) (fun i x => ‖f i x‖)
    (fun i _ => (hu i).norm) (fun i _ x => norm_nonneg _) (fun i _ => (hf i).norm)
    (fun i _ x => norm_nonneg _) hp (B := B) (fun i _ => ?_)
  · simp only [ofReal_norm_sq, ofReal_norm, ← ofReal_vectorNorm] at h
    rwa [eLpNorm_ofReal_eq volume (measurable_vectorNorm f hf) (fun x => vectorNorm_nonneg _)] at h
  · rw [eLpNorm_norm, eLpNorm_norm]
    exact hB i
theorem measurable_convolutionEnvelope {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (p q C : ℝ) (B : ℝ≥0∞) (L : ℤ) :
    Measurable (convolutionEnvelope s K f p q C B L) := by
  have hm := measurable_ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y)))
  have hmid : Measurable (fun z => (∑ i,
      ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) :=
    (Finset.measurable_sum _ (fun i _ => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hhi : Measurable (fun z => B * (cubeBallRatio n *
      ballMaximal volume (fun y => ∑ i, ‖f i y‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ)) :=
    (((measurable_ballMaximal volume _).const_mul _).pow_const _).const_mul _
  exact (((hm.const_mul _).add (hmid.const_mul _)).add hhi).add (hm.const_mul _)
theorem eLpNorm_convolutionEnvelope_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (hu : ∀ i, Measurable (convolveKernel (K i) (f i))) (hf : ∀ i, Measurable (f i))
    {p : ℝ} (hp : 2 < p) (q C : ℝ) (B₂ Bₚ : ℝ≥0∞) (L : ℤ)
    (hBₚ : ∀ i, eLpNorm (convolveKernel (K i) (f i)) (ENNReal.ofReal p) volume ≤
      Bₚ * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (convolutionEnvelope s K f p q C B₂ L) (ENNReal.ofReal p) volume ≤
      convolutionEnvelopeConstant n p q C B₂ Bₚ L *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  let W := fun x => vectorNorm (fun i => f i x)
  let M := ballMaximal volume (fun y => ENNReal.ofReal (W y))
  let F := fun x => (∑ i, ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) x ^
    (p / 2)) ^ (1 / p)
  let V := fun x => ballMaximal volume (fun y => ENNReal.ofReal ((W y) ^ 2)) x ^ (1 / 2 : ℝ)
  let A := ENNReal.ofReal (scaleKernelConstant n q q C L)
  let D := cubeBallRatio n ^ (1 / 2 : ℝ) * ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p)
  let E := B₂ * cubeBallRatio n ^ (1 / 2 : ℝ)
  let T := ENNReal.ofReal (scaleKernelConstant n q (q - 1) C L)
  have hW : Measurable W := measurable_vectorNorm f hf
  have hM : Measurable M := measurable_ballMaximal volume _
  have hF : Measurable F :=
    (Finset.measurable_sum _ (fun i _ => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hV : Measurable V := (measurable_ballMaximal volume _).pow_const _
  have hMl := eLpNorm_euclidean_ballMaximal_le hW (fun x => vectorNorm_nonneg _) (by linarith : 1 < p)
  have hFl := eLpNorm_vector_middle_envelope (fun i => convolveKernel (K i) (f i)) f hu hf hp hBₚ
  have hVl := eLpNorm_square_maximal_le hW (fun x => vectorNorm_nonneg _) hp
  have hw₂ (y : Space n) : ENNReal.ofReal ((vectorNorm (fun i => f i y)) ^ 2) =
      ∑ i, ‖f i y‖ₑ ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_pow (vectorNorm_nonneg _), ← ENNReal.rpow_two, enorm_vectorNorm_sq]
  have he : convolutionEnvelope s K f p q C B₂ L = fun x => A * M x + D * F x + E * V x + T * M x := by
    funext x
    dsimp only [convolutionEnvelope, A, M, D, F, E, V, T, W]
    simp_rw [hw₂]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    ac_rfl
  rw [he]
  apply (eLpNorm_ennreal_four_add_le volume _ _ _ _ hp1 (hM.const_mul A).aestronglyMeasurable (hF.const_mul D).aestronglyMeasurable (hV.const_mul E).aestronglyMeasurable (hM.const_mul T).aestronglyMeasurable).trans
  rw [eLpNorm_ennreal_const_mul volume hM A hp0, eLpNorm_ennreal_const_mul volume hF D hp0,
    eLpNorm_ennreal_const_mul volume hV E hp0, eLpNorm_ennreal_const_mul volume hM T hp0]
  calc
    _ ≤ A * (maximalLpConstant n p * eLpNorm W (ENNReal.ofReal p) volume) +
        D * ((squareMaximalLpConstant n p * Bₚ) * eLpNorm W (ENNReal.ofReal p) volume) +
        E * (squareMaximalLpConstant n p * eLpNorm W (ENNReal.ofReal p) volume) +
        T * (maximalLpConstant n p * eLpNorm W (ENNReal.ofReal p) volume) := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_right hMl _) (mul_le_mul_right hFl _))
        (mul_le_mul_right hVl _)) (mul_le_mul_right hMl _)
    _ = _ := by dsimp only [convolutionEnvelopeConstant, A, D, E, T, W]; ring
theorem convolutionEnvelope_ne_top {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hub : ∀ i, BddAbove (range fun x => ‖convolveKernel (K i) (f i) x‖))
    {p : ℝ} (hp : 2 < p) (q C : ℝ) {B : ℝ≥0∞} (hB : B ≠ ∞) (L : ℤ) (z : Space n) :
    convolutionEnvelope s K f p q C B L z ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hm : ballMaximal volume (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞ :=
    ballMaximal_ofReal_ne_top_of_bounded (bounded_vectorNorm f hfb) z
  have hmid : (∑ i, ballMaximal volume (fun y => ‖convolveKernel (K i) (f i) y‖ₑ ^ (2 : ℝ)) z ^
      (p / 2)) ^ (1 / p) ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    apply ENNReal.sum_ne_top.mpr
    intro i hi
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ballMaximal_enorm_sq_ne_top (hub i) z)
  have hWb : BddAbove (range fun y => ‖vectorNorm (fun i => f i y)‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _)] using bounded_vectorNorm f hfb
  have hm₂ : ballMaximal volume (fun y => ∑ i, ‖f i y‖ₑ ^ (2 : ℝ)) z ≠ ∞ := by
    have h := ballMaximal_enorm_sq_ne_top hWb z
    simpa only [Real.enorm_eq_ofReal (vectorNorm_nonneg _), enorm_vectorNorm_sq] using h
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  unfold convolutionEnvelope
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.add_ne_top.mpr
      constructor
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
      · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cubeBallRatio_lt_top n).ne)
          (ENNReal.rpow_ne_top_of_nonneg hθ (by simp))) hmid
    · exact ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (cubeBallRatio_lt_top n).ne hm₂))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.CombiningScales ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
public noncomputable def sharpParameter (n : ℕ) (p : ℝ) : ℝ :=
  (2 * (((2 : ℝ) ^ n + 1) ^ p))⁻¹
public noncomputable def sharpLpConstant (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  2 * ((ENNReal.ofReal (1 / (1 - sharpParameter n p * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
    ENNReal.ofReal (((2 : ℝ) ^ n + 1) / sharpParameter n p))
theorem sharpParameter_pos (n : ℕ) (p : ℝ) : 0 < sharpParameter n p := by
  unfold sharpParameter
  positivity
theorem sharpParameter_small (n : ℕ) (p : ℝ) :
    sharpParameter n p * ((2 : ℝ) ^ n + 1) ^ p < 1 := by
  have ha : 0 < ((2 : ℝ) ^ n + 1) ^ p := by positivity
  have he : sharpParameter n p * ((2 : ℝ) ^ n + 1) ^ p = 1 / 2 := by
    unfold sharpParameter
    field_simp
  rw [he]
  norm_num
theorem combining_scale_family {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    {p q C : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hf2 : ∀ i, MemLp (f i) 2 volume) {B₂ Bₚ : ℝ≥0∞} (hB₂ : B₂ ≠ ∞)
    (h2 : ∀ i (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (convolveKernel (K i) g) 2 volume ≤ B₂ * eLpNorm g 2 volume)
    (hBₚ : ∀ i, eLpNorm (convolveKernel (K i) (f i)) (ENNReal.ofReal p) volume ≤
      Bₚ * eLpNorm (f i) (ENNReal.ofReal p) volume)
    {L : ℤ} (hL : 0 < L) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) (f i) x))
      (ENNReal.ofReal p) volume ≤
      (sharpLpConstant n p * convolutionEnvelopeConstant n p q C B₂ Bₚ L) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKb (i : s) : ∀ x, ‖K i x‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n :=
    bounded_of_polynomial_decay (by positivity) hq0 hC (hK i)
  have hKB (i : s) : BddAbove (range fun x => ‖K i x‖) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hKb i x⟩
  have hKi (i : s) : Integrable (K i) := integrable_of_polynomial_decay
    (by positivity) (by linarith : (n : ℝ) < q) (hKd i).continuous.aestronglyMeasurable (hK i)
  have huc (i : s) : Continuous (convolveKernel (K i) (f i)) :=
    continuous_convolveKernel (hfi i) (hKd i).continuous (hKB i)
  have hui (i : s) : Integrable (convolveKernel (K i) (f i)) := integrable_convolveKernel (hfi i) (hKi i)
  have hub (i : s) : BddAbove (range fun x => ‖convolveKernel (K i) (f i) x‖) := by
    refine ⟨(∫ y, ‖f i y‖) * (C * ((2 : ℝ) ^ i.val) ^ n), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact norm_convolveKernel_le (hfi i) (hKd i).continuous (hKb i) x
  have hM (z : Space n) : ballMaximal volume
      (fun y => ENNReal.ofReal (vectorNorm (fun i => f i y))) z ≠ ∞ :=
    ballMaximal_ofReal_ne_top_of_bounded (bounded_vectorNorm f hfb) z
  have hos := convolution_cube_oscillation s K f hp.le hq hC hKd hK hK' hfm hfi hf2 h2 hL hM
  have hsharp := eLpNorm_le_of_centered_envelope
    (fun x => vectorNorm (fun i => convolveKernel (K i) (f i) x))
    (convolutionEnvelope s K f p q C B₂ L) (fun x => vectorNorm_nonneg _)
    (continuous_vectorNorm _ huc) (integrable_vectorNorm volume _ huc hui)
    (measurable_convolutionEnvelope s K f p q C B₂ L)
    (convolutionEnvelope_ne_top s K f hfb hub hp q C hB₂ L)
    (by linarith : 1 < p) (sharpParameter_pos n p) (sharpParameter_small n p) hos
  have hnorm := eLpNorm_convolutionEnvelope_le s K f (fun i => (huc i).measurable) hfm
    hp q C B₂ Bₚ L hBₚ
  exact hsharp.trans (by
    change sharpLpConstant n p * _ ≤ _
    simpa only [mul_assoc] using mul_le_mul_right hnorm (sharpLpConstant n p))
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.LogWindow ===
section
namespace OAI.Analysis.Fourier.SquareFunction
theorem exists_logarithmic_window {N δ : ℝ} (hN : 0 ≤ N)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℤ, 0 < L ∧ (2 : ℝ) ^ (-L) ≤ δ ^ (N + 1) ∧
      ((2 * L).toNat : ℝ) ≤
        (2 * (N + 1) / Real.log 2 + 4) * (1 + Real.log (1 / δ)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ1))
  let x := (N + 1) * Real.log (1 / δ) / Real.log 2
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  let L : ℤ := ⌈x⌉ + 1
  have hL : 0 < L := by
    have hc : (0 : ℤ) ≤ ⌈x⌉ := Int.ceil_nonneg hx
    dsimp only [L]
    omega
  have hxL : x ≤ (L : ℝ) := by
    have hc := Int.le_ceil x
    dsimp only [L]
    push_cast
    linarith
  have hLx : (L : ℝ) ≤ x + 2 := by
    have hc := Int.ceil_lt_add_one x
    dsimp only [L]
    push_cast
    linarith
  refine ⟨L, hL, ?_, ?_⟩
  · have hmul := (div_le_iff₀ hlog).mp hxL
    change (N + 1) * Real.log (1 / δ) ≤ (L : ℝ) * Real.log 2 at hmul
    rw [one_div, Real.log_inv] at hmul
    have he : Real.log 2 * (-(L : ℝ)) ≤ Real.log δ * (N + 1) := by nlinarith
    calc
      (2 : ℝ) ^ (-L) = Real.exp (Real.log 2 * (-(L : ℝ))) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        push_cast
        rfl
      _ ≤ Real.exp (Real.log δ * (N + 1)) := Real.exp_le_exp.mpr he
      _ = δ ^ (N + 1) := (Real.rpow_def_of_pos hδ (N + 1)).symm
  · have hcast : ((2 * L).toNat : ℝ) = 2 * (L : ℝ) := by
      have he : ((2 * L).toNat : ℤ) = 2 * L := Int.toNat_of_nonneg (by omega)
      exact_mod_cast he
    rw [hcast]
    have hc : 0 ≤ 2 * (N + 1) / Real.log 2 := by positivity
    have hh := mul_nonneg hc hlogδ
    have h₂ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlogδ
    dsimp only [x] at hLx
    ring_nf at hLx hc hh h₂ ⊢
    nlinarith
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.CombiningConstants ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open scoped ENNReal
open _root_.MeasureTheory Set
theorem scaleKernelConstant_small {n : ℕ} {q r C δ : ℝ} {L : ℤ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hL : (2 : ℝ) ^ (-L) ≤ δ ^ (q + 1)) :
    scaleKernelConstant n q r (C * δ ^ (-q)) L ≤
      scaleKernelConstant n q r 1 0 * (C * δ) := by
  have hprod : δ ^ (-q) * δ ^ (q + 1) = δ := by
    rw [← Real.rpow_add hδ, show -q + (q + 1) = 1 by ring, Real.rpow_one]
  have hs : C * δ ^ (-q) * (2 : ℝ) ^ (-L) ≤ C * δ := by
    calc
      _ ≤ C * δ ^ (-q) * δ ^ (q + 1) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by rw [mul_assoc, hprod]
  calc
    _ = (Real.sqrt (4 / 3) * 2 ^ q * (polynomialKernelMass n r).toReal) *
        (C * δ ^ (-q) * (2 : ℝ) ^ (-L)) := by unfold scaleKernelConstant; ring
    _ ≤ (Real.sqrt (4 / 3) * 2 ^ q * (polynomialKernelMass n r).toReal) * (C * δ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by simp only [scaleKernelConstant, neg_zero, zpow_zero, mul_one, one_mul]; ring
theorem ennreal_four_linear_le (a b c d x y z : ℝ≥0∞) :
    a * x + b * y + c * z + d * x ≤ (a + b + c + d) * (x + y + z) := by
  have hx : x ≤ x + y + z := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hy : y ≤ x + y + z := (le_add_left le_rfl).trans (le_add_right le_rfl)
  have hz : z ≤ x + y + z := le_add_left le_rfl
  calc
    _ ≤ a * (x + y + z) + b * (x + y + z) + c * (x + y + z) + d * (x + y + z) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _))
        (mul_le_mul_right hz _)) (mul_le_mul_right hx _)
    _ = _ := by ring
public noncomputable def combiningLogConstant (n : ℕ) (p q : ℝ) : ℝ≥0∞ :=
  sharpLpConstant n p *
    (ENNReal.ofReal (scaleKernelConstant n q q 1 0) * maximalLpConstant n p +
      (cubeBallRatio n ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^ (1 / 2 - 1 / p)) * squareMaximalLpConstant n p +
      cubeBallRatio n ^ (1 / 2 : ℝ) * squareMaximalLpConstant n p +
      ENNReal.ofReal (scaleKernelConstant n q (q - 1) 1 0) * maximalLpConstant n p)
theorem convolutionEnvelopeConstant_log_bound {n : ℕ} {p q C δ : ℝ} {L : ℤ}
    (hp : 2 < p) (hq : 0 ≤ q) (hC : 0 ≤ C) (hδ : 0 < δ) (_ : δ ≤ 1)
    (hL : (2 : ℝ) ^ (-L) ≤ δ ^ (q + 1))
    (hcard : ((2 * L).toNat : ℝ) ≤
      (2 * (q + 1) / Real.log 2 + 4) * (1 + Real.log (1 / δ)))
    (B₂ Bₚ : ℝ≥0∞) :
    sharpLpConstant n p * convolutionEnvelopeConstant n p q (C * δ ^ (-q)) B₂ Bₚ L ≤
      combiningLogConstant n p q *
        (ENNReal.ofReal (C * δ) +
          ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) * Bₚ + B₂) := by
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  have hk : 0 ≤ 2 * (q + 1) / Real.log 2 + 4 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hc : ((2 * L).toNat : ℝ≥0∞) ^ (1 / 2 - 1 / p) ≤
      ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^ (1 / 2 - 1 / p) *
        ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) := by
    have hh := ENNReal.ofReal_le_ofReal hcard
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hk] at hh
    exact (ENNReal.rpow_le_rpow hh hθ).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hθ)
  have hlo := ENNReal.ofReal_le_ofReal (scaleKernelConstant_small (n := n) (r := q) hC hδ hL)
  have hhi := ENNReal.ofReal_le_ofReal (scaleKernelConstant_small (n := n) (r := q - 1) hC hδ hL)
  rw [ENNReal.ofReal_mul (scaleKernelConstant_nonneg (by norm_num))] at hlo hhi
  apply le_trans (mul_le_mul_right (show convolutionEnvelopeConstant n p q (C * δ ^ (-q)) B₂ Bₚ L ≤
    (ENNReal.ofReal (scaleKernelConstant n q q 1 0) * maximalLpConstant n p) * ENNReal.ofReal (C * δ) +
      ((cubeBallRatio n ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^
          (1 / 2 - 1 / p)) * squareMaximalLpConstant n p) *
        (ENNReal.ofReal (1 + Real.log (1 / δ)) ^ (1 / 2 - 1 / p) * Bₚ) +
      (cubeBallRatio n ^ (1 / 2 : ℝ) * squareMaximalLpConstant n p) * B₂ +
      (ENNReal.ofReal (scaleKernelConstant n q (q - 1) 1 0) * maximalLpConstant n p) * ENNReal.ofReal (C * δ) from ?_) _)
  · unfold combiningLogConstant
    conv_rhs => rw [mul_assoc]
    exact mul_le_mul_right (ennreal_four_linear_le _ _ _ _ _ _ _) _
  · unfold convolutionEnvelopeConstant
    apply add_le_add
    · apply add_le_add
      · apply add_le_add
        · exact (mul_le_mul_left hlo _).trans_eq (by ring)
        · exact (mul_le_mul_left (mul_le_mul_right hc _) _).trans_eq (by ring)
      · apply le_of_eq
        ring
    · exact (mul_le_mul_left hhi _).trans_eq (by ring)
theorem combiningLogConstant_ne_top {n : ℕ} {p q : ℝ} (hp : 2 < p) :
    combiningLogConstant n p q ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le
    linarith
  have hm : maximalLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hs : squareMaximalLpConstant n p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) ENNReal.ofReal_ne_top)
  have hd : cubeBallRatio n ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cubeBallRatio_lt_top n).ne
  have hk : ENNReal.ofReal (2 * (q + 1) / Real.log 2 + 4) ^ (1 / 2 - 1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hθ ENNReal.ofReal_ne_top
  have ht : sharpLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top ht (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hd hk) hs⟩, ENNReal.mul_ne_top hd hs⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩)
theorem combining_dyadic_kernels {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : s → Space n → ℂ)
    {p q C δ : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ (C * δ ^ (-q)) * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ (C * δ ^ (-q)) *
      (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) * ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i))
    (hfb : ∀ i, BddAbove (range fun x => ‖f i x‖))
    (hf2 : ∀ i, MemLp (f i) 2 volume) {B₂ Bₚ : ℝ≥0∞} (hB₂ : B₂ ≠ ∞)
    (h2 : ∀ i (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (convolveKernel (K i) g) 2 volume ≤ B₂ * eLpNorm g 2 volume)
    (hBₚ : ∀ i, eLpNorm (convolveKernel (K i) (f i)) (ENNReal.ofReal p) volume ≤
      Bₚ * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) (f i) x))
      (ENNReal.ofReal p) volume ≤
      (combiningLogConstant n p q *
        (ENNReal.ofReal (C * δ) + ENNReal.ofReal (1 + Real.log (1 / δ)) ^
          (1 / 2 - 1 / p) * Bₚ + B₂)) *
        eLpNorm (fun x => vectorNorm (fun i => f i x)) (ENNReal.ofReal p) volume := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨L, hL, hpow, hcard⟩ := exists_logarithmic_window hq0 hδ hδ1
  have h := combining_scale_family s K f hp hq (by positivity : 0 ≤ C * δ ^ (-q))
    hKd hK hK' hfm hfi hfb hf2 hB₂ h2 hBₚ hL
  exact h.trans (mul_le_mul_left
    (convolutionEnvelopeConstant_log_bound hp hq0 hC hδ hδ1 hpow hcard B₂ Bₚ) _)
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.KernelDilation ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
public noncomputable def dilatedKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (a : ℝ) (x : Space n) : H :=
  ((a ^ n : ℝ) : ℂ) • K (a • x)
theorem differentiable_dilatedKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Space n → H} (hK : Differentiable ℝ K) (a : ℝ) :
    Differentiable ℝ (dilatedKernel K a) :=
  (hK.comp (differentiable_id.const_smul a)).const_smul ((a ^ n : ℝ) : ℂ)
theorem dilatedKernel_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Space n → H} {a q C : ℝ} (ha : 0 < a)
    (hK : ∀ u, ‖K u‖ ≤ C * (‖u‖ + 1) ^ (-q)) (x : Space n) :
    ‖dilatedKernel K a x‖ ≤ C * a ^ n * (a * ‖x‖ + 1) ^ (-q) := by
  unfold dilatedKernel
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _)]
  have h := mul_le_mul_of_nonneg_left (hK (a • x)) (pow_nonneg ha.le n)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_left_comm, mul_assoc] using h
theorem dilatedKernel_derivative_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Space n → H} {a q C : ℝ} (ha : 0 < a)
    (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (‖u‖ + 1) ^ (-q)) (x : Space n) :
    ‖fderiv ℝ (dilatedKernel K a) x‖ ≤ C * (a ^ n * a) * (a * ‖x‖ + 1) ^ (-q) := by
  let A : Space n →L[ℝ] Space n := a • ContinuousLinearMap.id ℝ (Space n)
  have hA : ‖A‖ ≤ a := by
    apply ContinuousLinearMap.opNorm_le_bound _ ha.le
    intro u
    simp only [A, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos ha, le_refl]
  have hd := ((hKd (a • x)).hasFDerivAt.comp x A.hasFDerivAt).const_smul ((a ^ n : ℝ) : ℂ)
  have hde : fderiv ℝ (dilatedKernel K a) x =
      ((a ^ n : ℝ) : ℂ) • ((fderiv ℝ K (a • x)).comp A) := hd.fderiv
  rw [hde, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _)]
  calc
    _ ≤ a ^ n * (‖fderiv ℝ K (a • x)‖ * ‖A‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (pow_nonneg ha.le _)
    _ ≤ a ^ n * (‖fderiv ℝ K (a • x)‖ * a) := by gcongr
    _ ≤ a ^ n * ((C * (‖a • x‖ + 1) ^ (-q)) * a) := by gcongr; exact hK _
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]; ring
theorem convolve_dilatedKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (K : Space n → H) (f : Space n → ℂ) {a : ℝ} (ha : 0 < a) (x : Space n) :
    convolveKernel (dilatedKernel K a) f x =
      convolveKernel K (fun y => f (a⁻¹ • y)) (a • x) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun y => f (a⁻¹ • y) • K (a • x - y)) a (hR := ha.le)
  simp only [Space, finrank_euclideanSpace_fin, inv_smul_smul₀ ha.ne'] at hchange
  have hscale : ((a ^ n : ℝ) : ℂ) •
      (∫ y, f y • K (a • x - a • y)) =
      ∫ y, f (a⁻¹ • y) • K (a • x - y) := by
    rw [hchange]
    change (a ^ n : ℝ) • ((a ^ n)⁻¹ • (∫ y, f (a⁻¹ • y) • K (a • x - y))) = _
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n ha.ne'), one_smul]
  calc
    _ = ((a ^ n : ℝ) : ℂ) • (∫ y, f y • K (a • x - a • y)) := by
      rw [convolveKernel, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [dilatedKernel, smul_sub]
      exact smul_comm _ _ _
    _ = _ := hscale
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.SchwartzKernel ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem schwartz_kernel_decay {n : ℕ} (K : SchwartzMap (Space n) ℂ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖K x‖ ≤ C * (‖x‖ + 1) ^ (-q) ∧
      ‖fderiv ℝ K x‖ ≤ C * (‖x‖ + 1) ^ (-q) := by
  obtain ⟨N, hN⟩ := exists_nat_gt q
  let B : ℝ := 2 ^ N * (Finset.Iic (N, 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) K
  have hB : 0 ≤ B := by positivity
  refine ⟨B + 1, by positivity, ?_⟩
  have hd (j : ℕ) (hj : j ≤ 1) (x : Space n) :
      ‖iteratedFDeriv ℝ j K x‖ ≤ (B + 1) * (‖x‖ + 1) ^ (-q) := by
    have hb : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ j K x‖ ≤ B :=
      SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℝ) (m := (N, 1)) (k := N) (n := j) le_rfl hj K x
    have ht : 0 < 1 + ‖x‖ := by positivity
    have hb' : ‖iteratedFDeriv ℝ j K x‖ ≤ (B + 1) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos ht N)).mpr
      nlinarith
    apply hb'.trans
    rw [add_comm ‖x‖ 1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith)
  intro x
  constructor
  · simpa using hd 0 (by omega) x
  · simpa only [norm_iteratedFDeriv_one] using hd 1 le_rfl x
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.AnnularKernel ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem exists_schwartz_angularInverse {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ K : SchwartzMap (Space n) ℂ, (K : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  refine ⟨𝓕⁻ g, ?_⟩
  funext x
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
  rfl
theorem angularInverse_kernel_decay {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Differentiable ℝ (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) ∧ ∀ x : Space n,
      ‖OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ x‖ ≤ C * (‖x‖ + 1) ^ (-q) ∧
      ‖fderiv ℝ (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) x‖ ≤ C * (‖x‖ + 1) ^ (-q) := by
  obtain ⟨K, hK⟩ := exists_schwartz_angularInverse hχ hc
  obtain ⟨C, hC, hb⟩ := schwartz_kernel_decay K q
  refine ⟨C, hC, ?_, ?_⟩
  · rw [← hK]
    exact K.differentiable
  · simpa only [hK] using hb
theorem dyadicAnnularKernel_eq_dilatedKernel {n : ℕ} (χ : Space n → ℂ) (k : ℤ) :
    dyadicAnnularKernel χ k = OAI.Analysis.Fourier.SquareFunction.dilatedKernel (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) ((2 : ℝ) ^ k) := by
  funext x
  have h := angularInverse_dilate χ (r := (2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _) x
  simpa only [dyadicAnnularKernel, OAI.Analysis.Fourier.SquareFunction.dilatedKernel, zpow_neg, inv_pow, inv_inv,
    Complex.real_smul, smul_eq_mul] using h
theorem convolveKernel_dyadicAnnularKernel {n : ℕ} (χ f : Space n → ℂ) (k : ℤ) :
    OAI.Analysis.Fourier.SquareFunction.convolveKernel (dyadicAnnularKernel χ k) f = dyadicAnnularConvolution χ k f := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.convolveKernel, dyadicAnnularConvolution, OAI.Analysis.Fourier.WavePackets.complexConvolution,
    smul_eq_mul]
  have h := integral_sub_left_eq_self
    (fun y : Space n ↦ dyadicAnnularKernel χ k y * f (x - y)) volume x
  simpa only [sub_sub_cancel, mul_comm] using h
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.CommonInput ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set Metric
open scoped ENNReal
theorem low_cube_common_input {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (hq : (n : ℝ) < q) (hC : 0 ≤ C)
    (K : s → Space n → H) (f : Space n → ℂ)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hB : ∀ i, BddAbove (range fun x => ‖K i x‖))
    (hfm : Measurable f) (hfi : Integrable f)
    {j L : ℤ} (hL : 0 ≤ L) (hj : (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d)) ≤ 1)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q)
    (hM : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞) :
    vectorNorm (lowScaleDifference Subtype.val j L
      (fun i => convolveKernel (K i) f x)
      (fun i => convolveKernel (K i) f (cubeCorner Q))) ≤
      scaleKernelConstant n q q C L * (ballMaximal volume (fun y => ‖f y‖ₑ) z).toReal := by
  classical
  let M := ballMaximal volume (fun y => ‖f y‖ₑ) z
  have hv : vectorNorm (lowScaleDifference Subtype.val j L
      (fun i => convolveKernel (K i) f x) (fun i => convolveKernel (K i) f (cubeCorner Q))) ≤
      Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * (C * 2 ^ q * (polynomialKernelMass n q).toReal * M.toReal) := by
    apply low_scale_vector_le s (j := j) (L := L) _ (by positivity)
    intro i
    by_cases hi : i.val ≤ j - L
    · have hij : i.val ≤ j := by omega
      have ha : 0 < (2 : ℝ) ^ i.val := zpow_pos (by norm_num) _
      have has : (2 : ℝ) ^ i.val * (2 * (n : ℝ) * d) ≤ 1 := by
        apply le_trans _ (reference_scale_unit hj hij)
        apply mul_le_mul_of_nonneg_left _ ha.le
        nlinarith
      have hfactor : (2 : ℝ) ^ i.val * ((n : ℝ) * d) ≤ (2 : ℝ) ^ (i.val - j) := by
        apply le_trans _ (reference_scale_upper hj i.val)
        apply mul_le_mul_of_nonneg_left _ ha.le
        nlinarith [mul_nonneg (Nat.cast_nonneg n) hd.le]
      have hh := low_convolution_on_cube Q hd hside ha (lt_of_le_of_lt (Nat.cast_nonneg n) hq)
        hC has (hKd i) (hK i) (hB i) hfm hfi hx hz
      have hh' : ‖convolveKernel (K i) f x - convolveKernel (K i) f (cubeCorner Q)‖ₑ ≤
          ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (i.val - j)) * (polynomialKernelMass n q * M) := by
        apply hh.trans
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_left hfactor (show 0 ≤ C * 2 ^ q by positivity)]
      have hn := norm_le_of_enorm_product (by positivity : 0 ≤ C * 2 ^ q * (2 : ℝ) ^ (i.val - j))
        (polynomialKernelMass_lt_top hq).ne hM hh'
      simp only [lowScaleDifference, hi, ite_true]
      convert hn using 1 ; ring
    · simp only [lowScaleDifference, hi, ite_false, norm_zero, zero_mul, le_refl]
  convert hv using 1
  unfold scaleKernelConstant
  ring
theorem high_cube_common_input {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (s : Finset ℤ) (Q : BoxIntegral.Box (Fin n)) {d q C : ℝ}
    (hd : 0 < d) (hside : ∀ i, Q.upper i - Q.lower i = d)
    (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (K : s → Space n → H) (f : Space n → ℂ)
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : Measurable f)
    {j L : ℤ} (hj : 1 / 2 < (2 : ℝ) ^ j * (2 * (((n : ℝ) + 1) * d)))
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q)
    (hM : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞) :
    vectorNorm (highScaleTerm Subtype.val j L (fun i => convolveKernel (K i)
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator f) x)) ≤
      scaleKernelConstant n q (q - 1) C L * (ballMaximal volume (fun y => ‖f y‖ₑ) z).toReal := by
  classical
  let M := ballMaximal volume (fun y => ‖f y‖ₑ) z
  have hv : vectorNorm (highScaleTerm Subtype.val j L (fun i => convolveKernel (K i)
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator f) x)) ≤
      Real.sqrt (4 / 3) * (2 : ℝ) ^ (-L) * (C * 2 ^ q * (polynomialKernelMass n (q - 1)).toReal * M.toReal) := by
    apply high_scale_vector_le s (j := j) (L := L) _ (by positivity)
    intro i
    by_cases hi : j + L ≤ i.val
    · have ha : 0 < (2 : ℝ) ^ i.val := zpow_pos (by norm_num) _
      have hr : 0 < q - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hfactor : ((2 : ℝ) ^ i.val * (4 * (((n : ℝ) + 1) * d)))⁻¹ ≤
          (2 : ℝ) ^ (-(i.val - j)) := by
        convert reference_tail_inverse hj i.val using 1 ; congr 2 ; ring
      have hh := tail_convolution_on_cube Q hd hside ha hr (by linarith : q - 1 ≤ q)
        hC (hK i) hfm hx hz
      rw [show q - 1 - q = (-1 : ℝ) by ring, Real.rpow_neg_one] at hh
      have hh' : ‖convolveKernel (K i)
          ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d)))ᶜ.indicator f) x‖ₑ ≤
          ENNReal.ofReal (C * 2 ^ q * (2 : ℝ) ^ (-(i.val - j))) *
            (polynomialKernelMass n (q - 1) * M) := by
        apply hh.trans
        apply mul_le_mul_left
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfactor (by positivity))
      have hn := norm_le_of_enorm_product (by positivity : 0 ≤ C * 2 ^ q * (2 : ℝ) ^ (-(i.val - j)))
        (polynomialKernelMass_lt_top (show (n : ℝ) < q - 1 by linarith)).ne hM hh'
      simp only [highScaleTerm, hi, ite_true]
      convert hn using 1 ; ring
    · simp only [highScaleTerm, hi, ite_false, norm_zero, zero_mul, le_refl]
  convert hv using 1
  unfold scaleKernelConstant
  ring
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.CommonSharp ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set Metric
open scoped ENNReal
theorem vectorNorm_unit_nonneg {r : ℝ} (hr : 0 ≤ r) :
    vectorNorm (fun _ : Unit => r) = r := by
  simp only [vectorNorm_eq_sqrt, Finset.univ_unique, Finset.sum_singleton]
  rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq hr]
theorem localized_common_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (Q : BoxIntegral.Box (Fin n)) {d : ℝ} (hd : 0 < d)
    (hside : ∀ i, Q.upper i - Q.lower i = d)
    (u : I → Space n → H) (f : Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : Measurable f) {B : ℝ≥0∞}
    (h2 : eLpNorm (fun x => vectorNorm (fun i => u i x)) 2 volume ≤ B * eLpNorm
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d))).indicator f) 2 volume)
    {z : Space n} (hz : z ∈ euclideanBox Q) :
    (∫⁻ x in euclideanBox Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) /
      volume (euclideanBox Q) ≤ B * (cubeBallRatio n * ballMaximal volume
        (fun x => ‖f x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) := by
  have hh := localized_cube_vector_average Q hd hside
    (fun _ : Unit => fun x => vectorNorm (fun i => u i x)) (fun _ : Unit => f)
    (fun _ => measurable_vectorNorm u hu) (fun _ => hf) (fun _ => h2) hz
  simpa only [vectorNorm_unit_nonneg (vectorNorm_nonneg _),
    Finset.univ_unique, Finset.sum_singleton] using hh
public noncomputable def commonInputEnvelope {n : ℕ} (f : Space n → ℂ)
    (q C : ℝ) (B : ℝ≥0∞) (z : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C 0) * ballMaximal volume (fun y => ‖f y‖ₑ) z +
    B * (cubeBallRatio n * ballMaximal volume (fun y => ‖f y‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C 1) * ballMaximal volume (fun y => ‖f y‖ₑ) z
theorem common_input_cube_oscillation {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : Space n → ℂ)
    {q C : ℝ} (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : Measurable f) (hfi : Integrable f) (hf2 : MemLp f 2 volume) {B : ℝ≥0∞}
    (h2 : ∀ (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) g x)) 2 volume ≤ B * eLpNorm g 2 volume)
    (hM : ∀ z, ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞)
    (Q : BoxIntegral.Box (Fin n)) (hQ : IsCubeBox Q) :
    ∃ c : ℝ, ∀ z ∈ euclideanBox Q,
      (∫⁻ x in euclideanBox Q, ‖vectorNorm (fun i => convolveKernel (K i) f x) - c‖ₑ) /
        volume (euclideanBox Q) ≤ commonInputEnvelope f q C B z := by
  classical
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  let d := Q.upper i₀ - Q.lower i₀
  have hd : 0 < d := sub_pos.mpr (Q.lower_lt_upper i₀)
  have hside : ∀ i, Q.upper i - Q.lower i = d := fun i => hQ i i₀
  obtain ⟨j, hjlo, hjhi⟩ := exists_dyadic_reference
    (show 0 < 2 * (((n : ℝ) + 1) * d) by positivity)
  let P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * d))
  have hP : MeasurableSet P := isOpen_ball.measurableSet
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB (i : s) : BddAbove (range fun x => ‖K i x‖) := by
    refine ⟨C * ((2 : ℝ) ^ i.val) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) hq0 hC (hK i) x
  let u := fun i x => convolveKernel (K i) f x
  let a := fun i x => lowScaleDifference Subtype.val j 0 (fun i => u i x)
    (fun i => u i (cubeCorner Q)) i
  let c := fun i x => highScaleTerm Subtype.val j 1
    (fun i => convolveKernel (K i) (P.indicator f) x) i
  let t := fun i x => highScaleTerm Subtype.val j 1
    (fun i => convolveKernel (K i) (Pᶜ.indicator f) x) i
  let w := lowScaleCenter Subtype.val j 0 (fun i => u i (cubeCorner Q))
  have hu (i : s) : Measurable (u i) :=
    (continuous_convolveKernel hfi (hKd i).continuous (hB i)).measurable
  have ha (i : s) : Measurable (a i) := by
    dsimp only [a, lowScaleDifference]
    split_ifs
    · exact (hu i).sub measurable_const
    · exact measurable_const
  have hc (i : s) : Measurable (c i) := by
    dsimp only [c, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel (hfi.indicator hP) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have ht (i : s) : Measurable (t i) := by
    dsimp only [t, highScaleTerm]
    split_ifs
    · exact (continuous_convolveKernel (hfi.indicator hP.compl) (hKd i).continuous (hB i)).measurable
    · exact measurable_const
  have hdecomp (x : Space n) (i : s) : u i x - w i = a i x + 0 + c i x + t i x := by
    by_cases hi : i.val ≤ j
    · have hi' : ¬j + 1 ≤ i.val := by omega
      simp only [w, a, c, t, lowScaleCenter, lowScaleDifference, highScaleTerm,
        sub_zero, hi, hi', ite_true, ite_false, add_zero]
    · have hi' : j + 1 ≤ i.val := by omega
      simpa only [u, w, a, c, t, lowScaleCenter, lowScaleDifference, highScaleTerm,
        sub_zero, hi, hi', ite_false, ite_true, add_zero, zero_add] using
        convolveKernel_indicator_add_compl hfi (hKd i).continuous (hB i) hP x
  refine ⟨vectorNorm w, ?_⟩
  intro z hz
  have havg := centered_vector_average_le_four volume (measurable_euclideanBox Q)
    u a (fun _ _ => (0 : H)) c t w ha (fun _ => measurable_const) hc ht (fun x _ => hdecomp x)
  have hzero : (∫⁻ x in euclideanBox Q,
      ENNReal.ofReal (vectorNorm (fun _ : s => (0 : H)))) / volume (euclideanBox Q) = 0 := by
    simp [vectorNorm_eq_sqrt]
  rw [hzero, add_zero] at havg
  apply havg.trans
  unfold commonInputEnvelope
  apply add_le_add
  · apply add_le_add
    · apply set_average_le_const volume (measurable_euclideanBox Q)
        (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
        (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
      intro x hx
      have hh := ENNReal.ofReal_le_ofReal (low_cube_common_input s Q hd hside
        (by linarith : (n : ℝ) < q) hC K f hKd hK' hB hfm hfi (L := 0)
        (by norm_num) hjhi hx hz (hM z))
      simpa only [ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC), ENNReal.ofReal_toReal (hM z)] using hh
    · apply localized_common_vector_average Q hd hside c f hc hfm (z := z) (hz := hz)
      apply le_trans _ (h2 _ (hfi.indicator hP) (hf2.indicator hP))
      apply eLpNorm_mono
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _)]
      apply vectorNorm_mono
      intro i
      dsimp only [c, highScaleTerm]
      split_ifs
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg (convolveKernel (K i) (P.indicator f) x)
  · apply set_average_le_const volume (measurable_euclideanBox Q)
      (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
      (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    intro x hx
    have hh := ENNReal.ofReal_le_ofReal (high_cube_common_input s Q hd hside hq hC K f hK hfm
      hjlo (L := 1) hx hz (hM z))
    simpa only [ENNReal.ofReal_mul (scaleKernelConstant_nonneg hC), ENNReal.ofReal_toReal (hM z)] using hh
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.LittlewoodPaley ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
public noncomputable def commonInputEnvelopeConstant (n : ℕ) (p q C : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleKernelConstant n q q C 0) * maximalLpConstant n p +
    (B * cubeBallRatio n ^ (1 / 2 : ℝ)) * squareMaximalLpConstant n p +
    ENNReal.ofReal (scaleKernelConstant n q (q - 1) C 1) * maximalLpConstant n p
public noncomputable def commonInputLpConstant (n : ℕ) (p q C : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  sharpLpConstant n p * commonInputEnvelopeConstant n p q C B
theorem commonInputLpConstant_ne_top {n : ℕ} {p q C : ℝ} {B : ℝ≥0∞}
    (hp : 2 < p) (hB : B ≠ ∞) : commonInputLpConstant n p q C B ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hm : maximalLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hs : squareMaximalLpConstant n p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) ENNReal.ofReal_ne_top)
  have hd : cubeBallRatio n ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (cubeBallRatio_lt_top n).ne
  have ht : sharpLpConstant n p ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top ht (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm, ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hd) hs⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩)
theorem measurable_commonInputEnvelope {n : ℕ} (f : Space n → ℂ) (q C : ℝ) (B : ℝ≥0∞) :
    Measurable (commonInputEnvelope f q C B) := by
  have hm := measurable_ballMaximal volume (fun y => ‖f y‖ₑ)
  have hs : Measurable (fun z => B * (cubeBallRatio n *
      ballMaximal volume (fun y => ‖f y‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ)) :=
    (((measurable_ballMaximal volume _).const_mul _).pow_const _).const_mul _
  exact ((hm.const_mul _).add hs).add (hm.const_mul _)
theorem commonInputEnvelope_ne_top {n : ℕ} (f : Space n → ℂ)
    (hfb : BddAbove (range fun x => ‖f x‖)) (q C : ℝ) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (z : Space n) : commonInputEnvelope f q C B z ≠ ∞ := by
  have hm : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞ := by
    simpa only [ofReal_norm] using ballMaximal_ofReal_ne_top_of_bounded hfb z
  have hs := ballMaximal_enorm_sq_ne_top hfb z
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm,
      ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (cubeBallRatio_lt_top n).ne hs))⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩
theorem eLpNorm_commonInputEnvelope_le {n : ℕ} (f : Space n → ℂ)
    (hf : Measurable f) {p : ℝ} (hp : 2 < p) (q C : ℝ) (B : ℝ≥0∞) :
    eLpNorm (commonInputEnvelope f q C B) (ENNReal.ofReal p) volume ≤
      commonInputEnvelopeConstant n p q C B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  let M := ballMaximal volume (fun y => ‖f y‖ₑ)
  let V := fun x => ballMaximal volume (fun y => ‖f y‖ₑ ^ (2 : ℝ)) x ^ (1 / 2 : ℝ)
  let A := ENNReal.ofReal (scaleKernelConstant n q q C 0)
  let E := B * cubeBallRatio n ^ (1 / 2 : ℝ)
  let T := ENNReal.ofReal (scaleKernelConstant n q (q - 1) C 1)
  have hM : Measurable M := measurable_ballMaximal volume _
  have hV : Measurable V := (measurable_ballMaximal volume _).pow_const _
  have hMl : eLpNorm M (ENNReal.ofReal p) volume ≤
      maximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume := by
    simpa only [M, maximalLpConstant, ofReal_norm, eLpNorm_norm] using
      eLpNorm_euclidean_ballMaximal_le (n := n) hf.norm (fun x => norm_nonneg (f x)) (by linarith : 1 < p)
  have hVl : eLpNorm V (ENNReal.ofReal p) volume ≤
      squareMaximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume := by
    simpa only [V, squareMaximalLpConstant, ofReal_norm_sq, eLpNorm_norm] using
      eLpNorm_square_maximal_le (n := n) hf.norm (fun x => norm_nonneg (f x)) hp
  have he : commonInputEnvelope f q C B = fun x => A * M x + 0 + E * V x + T * M x := by
    funext x
    dsimp only [commonInputEnvelope, A, M, E, V, T]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [add_zero, mul_assoc]
  rw [he]
  apply (eLpNorm_ennreal_four_add_le volume _ _ _ _ hp1 (hM.const_mul A).aestronglyMeasurable measurable_const.aestronglyMeasurable (hV.const_mul E).aestronglyMeasurable (hM.const_mul T).aestronglyMeasurable).trans
  rw [eLpNorm_ennreal_const_mul volume hM A hp0,
    eLpNorm_ennreal_const_mul volume hV E hp0, eLpNorm_ennreal_const_mul volume hM T hp0]
  have hz : eLpNorm (fun _ : Space n => (0 : ℝ≥0∞)) (ENNReal.ofReal p) volume = 0 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hp0.le, enorm_eq_self,
      ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
  rw [hz, add_zero]
  calc
    _ ≤ A * (maximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume) +
        E * (squareMaximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume) +
        T * (maximalLpConstant n p * eLpNorm f (ENNReal.ofReal p) volume) :=
      add_le_add (add_le_add (mul_le_mul_right hMl _) (mul_le_mul_right hVl _)) (mul_le_mul_right hMl _)
    _ = _ := by dsimp only [commonInputEnvelopeConstant, A, E, T]; ring
theorem littlewoodPaley_kernel_family {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Finset ℤ) (K : s → Space n → H) (f : Space n → ℂ)
    {p q C : ℝ} (hp : 2 < p) (hq : (n : ℝ) + 1 < q) (hC : 0 ≤ C)
    (hKd : ∀ i, Differentiable ℝ (K i))
    (hK : ∀ i u, ‖K i u‖ ≤ C * ((2 : ℝ) ^ i.val) ^ n *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hK' : ∀ i u, ‖fderiv ℝ (K i) u‖ ≤ C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
      ((2 : ℝ) ^ i.val * ‖u‖ + 1) ^ (-q))
    (hfm : Measurable f) (hfi : Integrable f) (hfb : BddAbove (range fun x => ‖f x‖))
    (hf2 : MemLp f 2 volume) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h2 : ∀ (g : Space n → ℂ), Integrable g → MemLp g 2 volume →
      eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) g x)) 2 volume ≤ B * eLpNorm g 2 volume) :
    eLpNorm (fun x => vectorNorm (fun i => convolveKernel (K i) f x)) (ENNReal.ofReal p) volume ≤
      commonInputLpConstant n p q C B * eLpNorm f (ENNReal.ofReal p) volume := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKB (i : s) : BddAbove (range fun x => ‖K i x‖) := by
    refine ⟨C * ((2 : ℝ) ^ i.val) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact bounded_of_polynomial_decay (by positivity) hq0 hC (hK i) x
  have hKi (i : s) : Integrable (K i) := integrable_of_polynomial_decay
    (by positivity) (by linarith : (n : ℝ) < q) (hKd i).continuous.aestronglyMeasurable (hK i)
  have huc (i : s) : Continuous (convolveKernel (K i) f) :=
    continuous_convolveKernel hfi (hKd i).continuous (hKB i)
  have hui (i : s) : Integrable (convolveKernel (K i) f) := integrable_convolveKernel hfi (hKi i)
  have hM (z : Space n) : ballMaximal volume (fun y => ‖f y‖ₑ) z ≠ ∞ := by
    simpa only [ofReal_norm] using ballMaximal_ofReal_ne_top_of_bounded hfb z
  have hos := common_input_cube_oscillation s K f hq hC hKd hK hK' hfm hfi hf2 h2 hM
  have hsharp := eLpNorm_le_of_centered_envelope
    (fun x => vectorNorm (fun i => convolveKernel (K i) f x))
    (commonInputEnvelope f q C B) (fun _ => vectorNorm_nonneg _)
    (continuous_vectorNorm _ huc) (integrable_vectorNorm volume _ huc hui)
    (measurable_commonInputEnvelope f q C B) (commonInputEnvelope_ne_top f hfb q C hB)
    (by linarith : 1 < p) (sharpParameter_pos n p) (sharpParameter_small n p) hos
  have hnorm := eLpNorm_commonInputEnvelope_le f hfm hp q C B
  exact hsharp.trans (by
    change sharpLpConstant n p * _ ≤ _
    simpa only [commonInputLpConstant, mul_assoc] using mul_le_mul_right hnorm (sharpLpConstant n p))
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.AnnularLittlewoodPaley ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Set
open scoped ContDiff ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem littlewoodPaley_annular_convolution {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℤ, ∀ f : Space n → ℂ,
      Measurable f → Integrable f → BddAbove (range (fun x ↦ ‖f x‖)) → MemLp f 2 →
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ dyadicAnnularConvolution χ i.val f x))
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨M, hM, hm⟩ := schwartz_kernel_decay (hc.toSchwartzMap hχ) 0
  have hb (ξ : Space n) : ‖χ ξ‖ ≤ M := by
    change ‖(hc.toSchwartzMap hχ) ξ‖ ≤ M
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hm ξ).1
  let q : ℝ := n + 2
  have hq : (n : ℝ) + 1 < q := by dsimp [q]; linarith
  obtain ⟨C, hC, hKd, hK⟩ := angularInverse_kernel_decay hχ hc q
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 * (N : ℝ) + 1) * M ^ 2) ^ (1 / 2 : ℝ)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  let D := OAI.Analysis.Fourier.SquareFunction.commonInputLpConstant n p q C B
  have hD : D ≠ ⊤ := OAI.Analysis.Fourier.SquareFunction.commonInputLpConstant_ne_top hp hB
  have hd : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro s f hfm hfi hfb hf2
  have hkD (i : s) : Differentiable ℝ (dyadicAnnularKernel χ i.val) := by
    rw [dyadicAnnularKernel_eq_dilatedKernel]
    exact OAI.Analysis.Fourier.SquareFunction.differentiable_dilatedKernel hKd _
  have hk (i : s) (x : Space n) : ‖dyadicAnnularKernel χ i.val x‖ ≤
      C * ((2 : ℝ) ^ i.val) ^ n * ((2 : ℝ) ^ i.val * ‖x‖ + 1) ^ (-q) := by
    rw [dyadicAnnularKernel_eq_dilatedKernel]
    exact OAI.Analysis.Fourier.SquareFunction.dilatedKernel_decay (by positivity) (fun y ↦ (hK y).1) x
  have hk' (i : s) (x : Space n) : ‖fderiv ℝ (dyadicAnnularKernel χ i.val) x‖ ≤
      C * (((2 : ℝ) ^ i.val) ^ n * (2 : ℝ) ^ i.val) *
        ((2 : ℝ) ^ i.val * ‖x‖ + 1) ^ (-q) := by
    rw [dyadicAnnularKernel_eq_dilatedKernel]
    exact OAI.Analysis.Fourier.SquareFunction.dilatedKernel_derivative_decay (by positivity) hKd (fun y ↦ (hK y).2) x
  have h2 (g : Space n → ℂ) (hg : Integrable g) (hg2 : MemLp g 2) :
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        OAI.Analysis.Fourier.SquareFunction.convolveKernel (dyadicAnnularKernel χ i.val) g x)) 2 volume ≤ B * eLpNorm g 2 volume := by
    simp only [convolveKernel_dyadicAnnularKernel]
    exact eLpNorm_dyadicAnnularConvolution_vector_two hχ.continuous hc hband hM.le hb hg hg2 s
  have H := OAI.Analysis.Fourier.SquareFunction.littlewoodPaley_kernel_family s (fun i ↦ dyadicAnnularKernel χ i.val) f
    hp hq hC.le hkD hk hk' hfm hfi hfb hf2 hB h2
  simp only [convolveKernel_dyadicAnnularKernel] at H
  exact H.trans (mul_le_mul' hd le_rfl)
theorem annularProject_eq_dyadicAnnularConvolution {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (k : ℤ) (f : SchwartzMap (Space n) ℂ) :
    (annularProject χ ((2 : ℝ) ^ (-k)) f : Space n → ℂ) =
      dyadicAnnularConvolution χ k f := by
  funext x
  rw [annularProject_eq_frequencyHalfWave hχ hc (by positivity)]
  exact frequencyHalfWave_zero_eq_convolution hχ.continuous hc (by positivity) f.integrable x
theorem littlewoodPaley_annular_projection {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ ((2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, h⟩ := littlewoodPaley_annular_convolution hχ hc hband hp
  refine ⟨A, hA, ?_⟩
  intro s f
  obtain ⟨M, hM, hm⟩ := schwartz_kernel_decay f 0
  have hfb : BddAbove (range (fun x : Space n ↦ ‖f x‖)) := by
    refine ⟨M, ?_⟩
    rintro y ⟨x, rfl⟩
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hm x).1
  simpa only [← annularProject_eq_dyadicAnnularConvolution hχ hc] using
    h s f f.continuous.measurable f.integrable hfb (f.memLp 2 volume)
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.MaximalSummation ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_rpow_eq_lintegral {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure X} {f : X → E}
    {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul]
  have h : (1 / p) * p = 1 := by field_simp
  rw [h, ENNReal.rpow_one]
theorem sum_rpow_le_vectorNorm_rpow {I : Type*} [Fintype I] (v : I → ℂ)
    {p : ℝ} (hp : 2 ≤ p) :
    ∑ i, ‖v i‖ₑ ^ p ≤ ‖OAI.Analysis.Fourier.SquareFunction.vectorNorm v‖ₑ ^ p := by
  have h := OAI.Analysis.Fourier.SquareFunction.sum_rpow_le_rpow_sum Finset.univ (fun i ↦ ‖v i‖ₑ ^ (2 : ℝ))
    (by linarith : 1 ≤ p / 2)
  rw [← OAI.Analysis.Fourier.SquareFunction.enorm_vectorNorm_sq, ← ENNReal.rpow_mul] at h
  rw [Real.enorm_eq_ofReal (OAI.Analysis.Fourier.SquareFunction.vectorNorm_nonneg v)]
  simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] using h
theorem sum_eLpNorm_rpow_le_vectorNorm {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : I → X → ℂ) (hQ : ∀ i, Measurable (Q i))
    (s : Finset I) {p : ℝ} (hp : 2 ≤ p) :
    ∑ i ∈ s, eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p ≤
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  have hv : Measurable (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) :=
    OAI.Analysis.Fourier.SquareFunction.measurable_vectorNorm _ (fun i ↦ hQ i.val)
  have he (i : I) := eLpNorm_rpow_eq_lintegral hp0 (hQ i).aestronglyMeasurable (μ := μ)
  simp_rw [he]
  rw [← lintegral_finsetSum s (fun i _ ↦ (hQ i).enorm.pow_const p),
    eLpNorm_rpow_eq_lintegral hp0 hv.aestronglyMeasurable]
  apply lintegral_mono
  intro x
  have h := sum_rpow_le_vectorNorm_rpow (fun i : s ↦ Q i.val x) hp
  rw [Finset.sum_coe_sort s (fun i ↦ ‖Q i x‖ₑ ^ p)] at h
  exact h
theorem tsum_eLpNorm_rpow_le_of_square_function {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : I → X → ℂ) (hQ : ∀ i, Measurable (Q i))
    {p : ℝ} (hp : 2 ≤ p) {A : ℝ≥0∞}
    (hbound : ∀ s : Finset I,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) μ ≤ A) :
    ∑' i, eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p ≤ A ^ p := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  exact (sum_eLpNorm_rpow_le_vectorNorm μ Q hQ s hp).trans
    (ENNReal.rpow_le_rpow (hbound s) (by linarith))
theorem eLpNorm_iSup_rpow_le_tsum {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (T : I → X → ℝ≥0∞) (hT : ∀ i, Measurable (T i))
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x ↦ ⨆ i, T i x) (ENNReal.ofReal p) μ ^ p ≤
      ∑' i, eLpNorm (T i) (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_rpow_eq_lintegral hp (Measurable.iSup hT).aestronglyMeasurable]
  simp only [enorm_eq_self]
  calc
    _ ≤ ∫⁻ x, ∑' i, T i x ^ p ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      have he : (⨆ i, T i x) ^ p = ⨆ i, T i x ^ p :=
        (ENNReal.orderIsoRpow p hp).map_iSup (fun i ↦ T i x)
      rw [he]
      exact iSup_le (fun i ↦ ENNReal.le_tsum (f := fun j ↦ T j x ^ p) i)
    _ = ∑' i, ∫⁻ x, T i x ^ p ∂μ := lintegral_tsum (fun i ↦ ((hT i).pow_const p).aemeasurable)
    _ = _ := by
      apply tsum_congr
      intro i
      simpa only [enorm_eq_self] using (eLpNorm_rpow_eq_lintegral hp (hT i).aestronglyMeasurable (μ := μ)).symm
theorem eLpNorm_iSup_le_from_square_function {X I : Type*} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (T : I → X → ℝ≥0∞) (Q : I → X → ℂ)
    (hT : ∀ i, Measurable (T i)) (hQ : ∀ i, Measurable (Q i))
    {p : ℝ} (hp : 2 ≤ p) {A C : ℝ≥0∞}
    (hlocal : ∀ i, eLpNorm (T i) (ENNReal.ofReal p) μ ≤ C * eLpNorm (Q i) (ENNReal.ofReal p) μ)
    (hsquare : ∀ s : Finset I,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) μ ≤ A) :
    eLpNorm (fun x ↦ ⨆ i, T i x) (ENNReal.ofReal p) μ ≤ C * A := by
  have hp0 : 0 < p := by linarith
  have hs := tsum_eLpNorm_rpow_le_of_square_function μ Q hQ hp hsquare
  have H : eLpNorm (fun x ↦ ⨆ i, T i x) (ENNReal.ofReal p) μ ^ p ≤ (C * A) ^ p := by
    calc
      _ ≤ ∑' i, eLpNorm (T i) (ENNReal.ofReal p) μ ^ p := eLpNorm_iSup_rpow_le_tsum μ T hT hp0
      _ ≤ ∑' i, C ^ p * eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p := by
        apply ENNReal.tsum_le_tsum
        intro i
        simpa only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] using ENNReal.rpow_le_rpow (hlocal i) hp0.le
      _ = C ^ p * ∑' i, eLpNorm (Q i) (ENNReal.ofReal p) μ ^ p := ENNReal.tsum_mul_left
      _ ≤ C ^ p * A ^ p := mul_le_mul' le_rfl hs
      _ = _ := (ENNReal.mul_rpow_of_nonneg _ _ hp0.le).symm
  have HH := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp0))
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] using HH
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.ScaledTime ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def scaledWeightedTimeFunction {n : ℕ} (M R : ℝ) (F : Space n × ℝ → ℂ)
    (z : Space n × ℝ) : ℂ := (1 + |z.2 / R|) ^ (-M) • F z
theorem continuous_scaledWeightedTimeFunction {n : ℕ} (M R : ℝ) {F : Space n × ℝ → ℂ}
    (hF : Continuous F) : Continuous (scaledWeightedTimeFunction M R F) := by
  change Continuous ((fun z : Space n × ℝ ↦ (1 + |z.2 / R|) ^ (-M)) • F)
  apply Continuous.smul _ hF
  apply Continuous.rpow_const (by fun_prop)
  intro z
  exact Or.inl (by positivity)
theorem localSmoothing_weighted_time_scale (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h R : ℝ, 0 < h → h ≤ R →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      MemLp (scaledWeightedTimeFunction M R (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ∧
      eLpNorm (scaledWeightedTimeFunction M R (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * R ^ (1 / p) * (h / R) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_weighted_all_time hls hn hχ hc hzero hp hε hM
  refine ⟨C, hC, ?_⟩
  intro h R hh hhr f hcut
  have hR : 0 < R := lt_of_lt_of_le hh hhr
  let g := schwartzDilate R hR.ne' f
  have hcutg : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ ≠ 0 → χ ((h / R) • ξ) = 1 := by
    intro ξ hξ
    have hnz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (R⁻¹ • ξ) ≠ 0 := by
      intro hz
      apply hξ
      change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (R • x)) ξ = 0
      rw [angularFourier_dilate f hR, hz, smul_zero]
    simpa only [smul_smul, div_eq_mul_inv] using hcut (R⁻¹ • ξ) hnz
  have hg := (hb (h / R) (div_pos hh hR) ((div_le_one hR).mpr hhr) g hcutg).2
  let F : Space n × ℝ → ℂ := scaledWeightedTimeFunction M R
    (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
  have hF : Continuous F := continuous_scaledWeightedTimeFunction M R (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)
  have heq : weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 g z.1) =
      (fun z : Space n × ℝ ↦ F (R • z.1, R * z.2)) := by
    funext z
    change (1 + |z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (fun x ↦ f (R • x)) z.1 = _
    rw [halfWaveIntegral_dilate f hR]
    simp [F, scaledWeightedTimeFunction, mul_div_cancel_left₀ _ hR.ne']
  rw [heq, eLpNorm_spacetime_dilate_univ F hF.measurable _ hR,
    eLpNorm_schwartzDilate f _ hR] at hg
  simp only [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] at hg
  let D : ℝ≥0∞ := ENNReal.ofReal ((R ^ (n + 1))⁻¹) ^ (1 / p)
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hDt : D ≠ ⊤ := by dsimp [D]; finiteness
  have H : eLpNorm F (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * R ^ (1 / p) * (h / R) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    apply (ENNReal.mul_le_mul_iff_right hD hDt).mp
    calc
      _ ≤ ENNReal.ofReal (C * (h / R) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
          (ENNReal.ofReal ((R ^ n)⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume) := hg
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hR.le _)),
          ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le]
        rw [← spacetime_dilation_factor hR (1 / p)]
        dsimp [D]
        ac_rfl
  exact ⟨⟨(continuous_scaledWeightedTimeFunction M R (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)).aestronglyMeasurable,
    H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Shell.Time ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem localSmoothing_shell_time (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ ξ = 1) →
      MemLp (fun z : Space n × ℝ ↦ (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (volume.prod volume) ∧
      eLpNorm (fun z : Space n × ℝ ↦ (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * δ ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - 1 / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_weighted_time_scale hls hn hχ hc hzero hp hε hM
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδone f hcut
  have hR : (1 : ℝ) ≤ δ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hδ).mpr (by simpa using hδone)
  have H := hb 1 δ⁻¹ zero_lt_one hR f (by simpa only [one_smul] using hcut)
  have heq : scaledWeightedTimeFunction M δ⁻¹ (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) =
      (fun z : Space n × ℝ ↦ (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) := by
    funext z
    simp [scaledWeightedTimeFunction, div_inv_eq_mul, mul_comm]
  have hpow : C * (δ⁻¹) ^ (1 / p) * (1 / δ⁻¹) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) =
      C * δ ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - 1 / p) := by
    rw [one_div (δ⁻¹), inv_inv, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
    rw [mul_assoc, ← Real.rpow_add hδ]
    congr 2
    ring
  simpa only [heq, hpow] using H
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Square.TimeHolder ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory
open scoped ENNReal
theorem eLpNorm_of_weighted_time_square_domination {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {κ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hκone : ∀ t, κ t ≤ 1)
    {F : Space n × ℝ → ℂ} (hF : Measurable F) {T : Space n → ℝ}
    (hT : AEStronglyMeasurable T volume) {A : ℝ≥0∞}
    (hdom : ∀ x, ‖T x‖ₑ ^ (2 : ℝ) ≤ A ^ (2 : ℝ) * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ (2 : ℝ)) :
    eLpNorm T (ENNReal.ofReal p) volume ≤
      A * (∫⁻ t : ℝ, κ t) ^ (1 / 2 - 1 / p) *
        eLpNorm F (ENNReal.ofReal p) (volume.prod volume) := by
  have hp0 : 0 < p := by linarith
  have hhalf : 0 ≤ p / 2 := by positivity
  have hp2 : (2 : ℝ) * (p / 2) = p := by ring
  have hpoint (x : Space n) : ‖T x‖ₑ ^ p ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
        ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
    calc
      _ = (‖T x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by rw [← ENNReal.rpow_mul, hp2]
      _ ≤ (A ^ (2 : ℝ) * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (p / 2) :=
        ENNReal.rpow_le_rpow (hdom x) hhalf
      _ = A ^ p * (∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ← ENNReal.rpow_mul, hp2]
      _ ≤ A ^ p * ((∫⁻ t : ℝ, κ t) ^ (p / 2 - 1) *
          ∫⁻ t : ℝ, κ t * (‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (p / 2)) := by
        apply mul_le_mul' le_rfl
        exact OAI.Analysis.Fourier.WavePackets.lintegral_weighted_rpow_le hκ
          ((hF.comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2) (by linarith)
      _ = _ := by simp only [← ENNReal.rpow_mul, hp2, mul_assoc]
  have hi : (∫⁻ x : Space n, ‖T x‖ₑ ^ p) ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume := by
    calc
      _ ≤ ∫⁻ x : Space n, (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
          ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := lintegral_mono hpoint
      _ = (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
        apply lintegral_const_mul''
        exact ((hκ.comp measurable_snd).mul (hF.enorm.pow_const p)).lintegral_prod_right.aemeasurable
      _ ≤ (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, ‖F (x, t)‖ₑ ^ p := by
        apply mul_le_mul' le_rfl
        apply lintegral_mono
        intro x
        apply lintegral_mono
        intro t
        simpa only [one_mul] using mul_le_mul' (hκone t) (le_refl (‖F (x, t)‖ₑ ^ p))
      _ = _ := by rw [lintegral_prod _ (hF.enorm.pow_const p).aemeasurable]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  calc
    _ ≤ ((A ^ p * (∫⁻ t : ℝ, κ t) ^ (p / 2 - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hi (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul]
      congr 2
      field_simp
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Shell.Mixed ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory FourierTransform
open scoped ENNReal
public noncomputable def thinShellSquareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ :=
  (eLpNorm (thinShellCycles φ δ f x) 2 volume).toReal
theorem enorm_thinShellSquareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellSquareNorm φ δ f x‖ₑ = eLpNorm (thinShellCycles φ δ f x) 2 volume := by
  rw [thinShellSquareNorm, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (memLp_thinShellCycles φ hδ f x).eLpNorm_ne_top]
theorem eLpNorm_two_rpow {g : ℝ → ℂ} (hg : Measurable g) :
    eLpNorm g 2 volume ^ (2 : ℝ) = ∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  change ((∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
  rw [← ENNReal.rpow_mul]
  norm_num
theorem measurable_slice_eLpNorm_two {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Measurable F) :
    Measurable (fun x => eLpNorm (fun t => F (x, t)) 2 volume) := by
  have he : (fun x => eLpNorm (fun t => F (x, t)) 2 volume) =
      fun x => (∫⁻ t : ℝ, ‖F (x, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    funext x
    have hs : Measurable (fun t : ℝ => F (x, t)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  rw [he]
  exact (hF.enorm.pow_const (2 : ℝ)).lintegral_prod_right.pow_const _
theorem measurable_thinShellSquareNorm {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    Measurable (thinShellSquareNorm φ δ f) := by
  have hF : Measurable (fun z : Space n × ℝ =>
      (𝓕 φ : SchwartzMap ℝ ℂ) (δ * z.2) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    ((𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.comp
      (measurable_const.mul measurable_snd)).mul (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable
  have he : thinShellSquareNorm φ δ f = fun x => (ENNReal.ofReal δ *
      eLpNorm (fun t : ℝ => (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) 2 volume).toReal := by
    funext x
    rw [thinShellSquareNorm, thinShellCycles_radius_L2_identity φ hδ f x]
  rw [he]
  exact ((measurable_slice_eLpNorm_two hF).const_mul _).ennreal_toReal
theorem lintegral_timeDensity_dilate {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)) =
      ENNReal.ofReal δ⁻¹ * ∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity t := by
  have hm : Measure.map (fun t : ℝ => δ * t) volume = ENNReal.ofReal δ⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hδ)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hδ.ne'
  have hd : Measurable (fun t : ℝ => δ * t) := measurable_const.mul measurable_id
  have hh := lintegral_map' (μ := (volume : Measure ℝ))
    OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity.aemeasurable hd.aemeasurable
  rw [hm, lintegral_smul_measure] at hh
  exact hh.symm
theorem thinShellSquareNorm_sq {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellSquareNorm φ δ f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal δ ^ (2 : ℝ) *
      ∫⁻ t : ℝ, ‖(𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
  rw [enorm_thinShellSquareNorm φ hδ f x, thinShellCycles_radius_L2_identity φ hδ f x,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), eLpNorm_two_rpow]
  exact ((𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.comp
    (measurable_const.mul measurable_id)).mul (OAI.Analysis.Fourier.BochnerRiesz.continuous_time_halfWave f x).measurable
theorem thinShell_square_decay_domination {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ A M : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A)
    (hφ : ∀ t : ℝ, ‖(𝓕 φ : SchwartzMap ℝ ℂ) t‖ ≤
      A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M))
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖thinShellSquareNorm φ δ f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (δ * A) ^ (2 : ℝ) * ∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) *
        ‖(1 + |δ * t|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
  let F := fun t : ℝ => (1 + |δ * t|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x
  have hFm : Measurable F := by
    have hw : Continuous (fun t : ℝ => (1 + |δ * t|) ^ (-M)) := by
      apply Continuous.rpow_const (by fun_prop)
      intro t
      left
      positivity
    exact hw.measurable.smul (OAI.Analysis.Fourier.BochnerRiesz.continuous_time_halfWave f x).measurable
  have hk : Measurable (fun t : ℝ => OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)) :=
    OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity.comp (measurable_const.mul measurable_id)
  have hpoint (t : ℝ) : ‖(𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal A ^ (2 : ℝ) * (OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) * ‖F t‖ₑ ^ (2 : ℝ)) := by
    let κ := OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)
    let w := (1 + |δ * t|) ^ (-M)
    have hw : 0 ≤ w := Real.rpow_nonneg (by positivity) _
    have hcoeff : ‖(𝓕 φ) (δ * t)‖ₑ ≤ ENNReal.ofReal A * κ * ENNReal.ofReal w := by
      have h := ENNReal.ofReal_le_ofReal (hφ (δ * t))
      rw [ofReal_norm, ENNReal.ofReal_mul (mul_nonneg hA (by positivity)), ENNReal.ofReal_mul hA] at h
      exact h
    have hκ : κ ^ (2 : ℝ) ≤ κ := by
      rw [ENNReal.rpow_two, pow_two]
      simpa only [κ, mul_one] using mul_le_mul_right (OAI.Analysis.Fourier.BochnerRiesz.timeDensity_le_one (δ * t)) κ
    have hFsq : ‖F t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal w ^ (2 : ℝ) *
        ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
      rw [show F t = w • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x from rfl, enorm_smul,
        Real.enorm_eq_ofReal hw, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = ‖(𝓕 φ) (δ * t)‖ₑ ^ (2 : ℝ) * ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) := by
        rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (ENNReal.ofReal A * κ * ENNReal.ofReal w) ^ (2 : ℝ) *
          ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ) :=
        mul_le_mul_left (ENNReal.rpow_le_rpow hcoeff (by norm_num)) _
      _ = ENNReal.ofReal A ^ (2 : ℝ) * (κ ^ (2 : ℝ) * (ENNReal.ofReal w ^ (2 : ℝ) *
          ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ))) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        ac_rfl
      _ ≤ ENNReal.ofReal A ^ (2 : ℝ) * (κ * (ENNReal.ofReal w ^ (2 : ℝ) *
          ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ))) :=
        mul_le_mul_right (mul_le_mul_left hκ _) _
      _ = _ := by rw [hFsq]
  rw [thinShellSquareNorm_sq φ hδ f x, ENNReal.ofReal_mul hδ.le,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hi := lintegral_mono (μ := (volume : Measure ℝ)) hpoint
  have hconst : (∫⁻ t : ℝ, ENNReal.ofReal A ^ (2 : ℝ) *
      (OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) * ‖F t‖ₑ ^ (2 : ℝ))) =
      ENNReal.ofReal A ^ (2 : ℝ) * ∫⁻ t : ℝ,
        OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t) * ‖F t‖ₑ ^ (2 : ℝ) :=
    lintegral_const_mul _ (hk.mul (hFm.enorm.pow_const (2 : ℝ)))
  rw [hconst] at hi
  simpa only [F, mul_assoc] using mul_le_mul_right hi (ENNReal.ofReal δ ^ (2 : ℝ))
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Shell.L2 ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory FourierTransform
open scoped ENNReal
theorem eLpNorm_two_rpow_general {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] (μ : Measure X) {g : X → H}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  change ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
  rw [← ENNReal.rpow_mul]
  norm_num
theorem lintegral_dilate_real (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ t : ℝ, g (δ * t)) = ENNReal.ofReal δ⁻¹ * ∫⁻ t : ℝ, g t := by
  have hm : Measure.map (fun t : ℝ => δ * t) volume = ENNReal.ofReal δ⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hδ)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hδ.ne'
  have hd : Measurable (fun t : ℝ => δ * t) := measurable_const.mul measurable_id
  have hh := lintegral_map' (μ := (volume : Measure ℝ)) hg.aemeasurable hd.aemeasurable
  rw [hm, lintegral_smul_measure] at hh
  exact hh.symm
theorem lintegral_enorm_two_eq_ofReal_integral {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] {μ : Measure X} {g : X → H} (hg : MemLp g 2 μ) :
    (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg ‖g x‖)]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
theorem halfWaveIntegral_lintegral_two {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ)) =
      eLpNorm f 2 volume ^ (2 : ℝ) := by
  rw [lintegral_enorm_two_eq_ofReal_integral (OAI.Analysis.Fourier.Wave.memLp_halfWaveIntegral_two t f),
    OAI.Analysis.Fourier.Wave.halfWaveIntegral_energy t f, eLpNorm_two_rpow_general volume f.continuous.aestronglyMeasurable]
  exact (lintegral_enorm_two_eq_ofReal_integral (μ := volume) (f.memLp 2)).symm
theorem weighted_energy_of_slice_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (w : ℝ → ℂ) (hw : Measurable w)
    (F : X × ℝ → ℂ) (hF : Measurable F) (B : ℝ≥0∞)
    (hB : ∀ t, (∫⁻ x, ‖F (x, t)‖ₑ ^ (2 : ℝ) ∂μ) = B) :
    (∫⁻ x, (∫⁻ t : ℝ, ‖w t * F (x, t)‖ₑ ^ (2 : ℝ)) ∂μ) =
      (∫⁻ t : ℝ, ‖w t‖ₑ ^ (2 : ℝ)) * B := by
  have hm : Measurable (fun z : X × ℝ => w z.2 * F z) :=
    (hw.comp measurable_snd).mul hF
  rw [lintegral_lintegral_swap (hm.enorm.pow_const (2 : ℝ)).aemeasurable]
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hi (t : ℝ) : (∫⁻ x, ‖w t‖ₑ ^ (2 : ℝ) * ‖F (x, t)‖ₑ ^ (2 : ℝ) ∂μ) =
      ‖w t‖ₑ ^ (2 : ℝ) * B := by
    have ht : Measurable (fun x : X => F (x, t)) := hF.comp (measurable_id.prodMk measurable_const)
    exact (lintegral_const_mul _ (ht.enorm.pow_const (2 : ℝ))).trans
      (congrArg (fun z => ‖w t‖ₑ ^ (2 : ℝ) * z) (hB t))
  simp_rw [hi]
  exact lintegral_mul_const _ (hw.enorm.pow_const (2 : ℝ))
theorem weighted_halfWave_energy {n : ℕ} (w : ℝ → ℂ) (hw : Measurable w)
    (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ∫⁻ t : ℝ, ‖w t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ ^ (2 : ℝ)) =
      (∫⁻ t : ℝ, ‖w t‖ₑ ^ (2 : ℝ)) * eLpNorm f 2 volume ^ (2 : ℝ) :=
  weighted_energy_of_slice_energy volume w hw (fun z => OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
    (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable _ (fun t => halfWaveIntegral_lintegral_two t f)
theorem thinShellSquareNorm_energy {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ‖thinShellSquareNorm φ δ f x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal δ * eLpNorm φ 2 volume ^ (2 : ℝ) * eLpNorm f 2 volume ^ (2 : ℝ) := by
  let w : ℝ → ℂ := fun t => (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)
  have hw : Measurable w := (𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.comp
    (measurable_const.mul measurable_id)
  have hm : Measurable (fun z : Space n × ℝ => w z.2 * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    (hw.comp measurable_snd).mul (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable
  simp_rw [thinShellSquareNorm_sq φ hδ f]
  rw [lintegral_const_mul _ (hm.enorm.pow_const (2 : ℝ)).lintegral_prod_right]
  rw [weighted_halfWave_energy w hw f]
  have hwt : (∫⁻ t : ℝ, ‖w t‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal δ⁻¹ * eLpNorm φ 2 volume ^ (2 : ℝ) := by
    rw [show (fun t => ‖w t‖ₑ ^ (2 : ℝ)) =
      (fun t => ‖(𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)‖ₑ ^ (2 : ℝ)) from rfl]
    rw [lintegral_dilate_real _ ((𝓕 φ : SchwartzMap ℝ ℂ).continuous.measurable.enorm.pow_const (2 : ℝ)) hδ,
      ← eLpNorm_two_rpow_general volume (𝓕 φ : SchwartzMap ℝ ℂ).continuous.aestronglyMeasurable,
      SchwartzMap.fourier_coe, eLpNorm_fourier_line φ.integrable (φ.memLp 2)]
  rw [hwt]
  have hc : ENNReal.ofReal δ ^ (2 : ℝ) * ENNReal.ofReal δ⁻¹ = ENNReal.ofReal δ := by
    rw [ENNReal.rpow_two, pow_two, ← ENNReal.ofReal_mul hδ.le,
      ← ENNReal.ofReal_mul (mul_nonneg hδ.le hδ.le), mul_inv_cancel_right₀ hδ.ne']
  calc
    _ = (ENNReal.ofReal δ ^ (2 : ℝ) * ENNReal.ofReal δ⁻¹) *
        eLpNorm φ 2 volume ^ (2 : ℝ) * eLpNorm f 2 volume ^ (2 : ℝ) := by ac_rfl
    _ = _ := by rw [hc]
theorem eLpNorm_thinShellSquareNorm_two {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (thinShellSquareNorm φ δ f) 2 volume =
      ENNReal.ofReal δ ^ (1 / 2 : ℝ) * eLpNorm φ 2 volume * eLpNorm f 2 volume := by
  have h := congrArg (fun z : ℝ≥0∞ => z ^ (1 / 2 : ℝ)) (thinShellSquareNorm_energy φ hδ f)
  rw [← eLpNorm_two_rpow_general volume (measurable_thinShellSquareNorm φ hδ f).aestronglyMeasurable,
    ← ENNReal.rpow_mul] at h
  have he : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [he, ENNReal.rpow_one] at h
  refine h.trans ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_mul, he, ENNReal.rpow_one]
theorem memLp_thinShellSquareNorm_two {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    MemLp (thinShellSquareNorm φ δ f) 2 volume := by
  refine ⟨(measurable_thinShellSquareNorm φ hδ f).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_thinShellSquareNorm_two φ hδ f]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ENNReal.ofReal_ne_top)
    (φ.memLp 2 volume).eLpNorm_lt_top) (f.memLp 2 volume).eLpNorm_lt_top
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Shell.MixedBound ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
theorem shell_time_factor {δ A C p σ : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hp : 2 ≤ p) (D : ℝ≥0∞) :
    (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ (1 / 2 - 1 / p)) *
        ENNReal.ofReal (C * δ ^ (-σ - 1 / p)) =
      (ENNReal.ofReal (A * C) * D ^ (1 / 2 - 1 / p)) *
        ENNReal.ofReal (δ ^ (1 / 2 - σ)) := by
  let θ : ℝ := 1 / 2 - 1 / p
  have hθ : 0 ≤ θ := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    dsimp only [θ]
    linarith
  have he : δ * A * δ ^ (-θ) * (C * δ ^ (-σ - 1 / p)) = (A * C) * δ ^ (1 / 2 - σ) := by
    calc
      _ = (A * C) * (δ ^ (1 : ℝ) * δ ^ (-θ) * δ ^ (-σ - 1 / p)) := by rw [Real.rpow_one]; ring
      _ = (A * C) * δ ^ ((1 : ℝ) + (-θ) + (-σ - 1 / p)) := by rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      _ = _ := by congr 2; dsimp only [θ]; ring
  change (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ θ) *
    ENNReal.ofReal (C * δ ^ (-σ - 1 / p)) = _
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ,
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hδ), Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
  calc
    _ = (ENNReal.ofReal (δ * A) * ENNReal.ofReal (δ ^ (-θ)) *
        ENNReal.ofReal (C * δ ^ (-σ - 1 / p))) * D ^ θ := by ac_rfl
    _ = ENNReal.ofReal (δ * A * δ ^ (-θ) * (C * δ ^ (-σ - 1 / p))) * D ^ θ := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hδ.le hA) (Real.rpow_nonneg hδ.le _)),
        ENNReal.ofReal_mul (mul_nonneg hδ.le hA)]
    _ = _ := by rw [he, ENNReal.ofReal_mul (mul_nonneg hA hC)]; ac_rfl
set_option maxHeartbeats 600000 in
theorem localSmoothing_thinShell_mixed (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ ξ = 1) →
      MemLp (thinShellSquareNorm φ δ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (thinShellSquareNorm φ δ f) (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  let σ := OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε
  let M := 1 / p + σ + 1
  have hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M := by dsimp only [M, σ]; linarith
  obtain ⟨C₀, hC₀, htime⟩ := OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_shell_time hls hn hχ hc hzero hp hε hM
  obtain ⟨A, hA, hdec⟩ := OAI.Analysis.Fourier.BochnerRiesz.schwartz_time_decay (𝓕 φ : SchwartzMap ℝ ℂ) M
  let D := ∫⁻ t : ℝ, OAI.Analysis.Fourier.BochnerRiesz.timeDensity t
  let C := ENNReal.ofReal (A * C₀) * D ^ (1 / 2 - 1 / p)
  have hθ : 0 ≤ 1 / 2 - 1 / p := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    linarith
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hθ OAI.Analysis.Fourier.BochnerRiesz.lintegral_timeDensity_lt_top.ne)
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδone f hcut
  let F := fun z : Space n × ℝ => (1 + |δ * z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1
  have hF : Measurable F := by
    have hw : Continuous (fun z : Space n × ℝ => (1 + |δ * z.2|) ^ (-M)) := by
      apply Continuous.rpow_const (by fun_prop)
      intro z
      left
      positivity
    exact hw.measurable.smul (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable
  have hk : Measurable (fun t : ℝ => OAI.Analysis.Fourier.BochnerRiesz.timeDensity (δ * t)) :=
    OAI.Analysis.Fourier.BochnerRiesz.measurable_timeDensity.comp (measurable_const.mul measurable_id)
  have hs := eLpNorm_of_weighted_time_square_domination hp hk
    (fun t => OAI.Analysis.Fourier.BochnerRiesz.timeDensity_le_one (δ * t)) hF
    (measurable_thinShellSquareNorm φ hδ f).aestronglyMeasurable
    (thinShell_square_decay_domination φ hδ hA.le hdec f)
  rw [lintegral_timeDensity_dilate hδ] at hs
  have ht := (htime δ hδ hδone f hcut).2
  have hnorm : eLpNorm (thinShellSquareNorm φ δ f) (ENNReal.ofReal p) volume ≤
      (C * ENNReal.ofReal (δ ^ (1 / 2 - σ))) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ (1 / 2 - 1 / p)) *
          eLpNorm F (ENNReal.ofReal p) (volume.prod volume) := hs
      _ ≤ (ENNReal.ofReal (δ * A) * (ENNReal.ofReal δ⁻¹ * D) ^ (1 / 2 - 1 / p)) *
          (ENNReal.ofReal (C₀ * δ ^ (-σ - 1 / p)) * eLpNorm f (ENNReal.ofReal p) volume) :=
        mul_le_mul_right ht _
      _ = _ := by rw [← mul_assoc, shell_time_factor hδ hA.le hC₀.le hp D]
  exact ⟨⟨(measurable_thinShellSquareNorm φ hδ f).aestronglyMeasurable,
    hnorm.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top)
      (f.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top)⟩, hnorm⟩
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Shell.Projected ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
theorem localSmoothing_projected_thinShell_mixed (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzero : (0 : Space n) ∉ tsupport ψ)
    (hcut : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (thinShellSquareNorm φ δ (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f))
        (ENNReal.ofReal p) volume ∧
      eLpNorm (thinShellSquareNorm φ δ (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f))
        (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hbase⟩ := localSmoothing_thinShell_mixed hls hn hψ hcψ hzero φ hp hε
  obtain ⟨A, hA, hproj⟩ := OAI.Analysis.Fourier.BochnerRiesz.annularProject_uniform_bound hχ hcχ
  refine ⟨C * ENNReal.ofReal A, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, ?_⟩
  intro δ hδ hδone f
  have hs : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f) ξ ≠ 0 → ψ ξ = 1 := by
    simpa only [one_smul] using OAI.Analysis.Fourier.BochnerRiesz.annularProject_support_cutoff hχ hcχ
      (by norm_num : (0 : ℝ) < 1) f hcut
  have hb := hbase δ hδ hδone (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f) hs
  refine ⟨hb.1, hb.2.trans ?_⟩
  have hpone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hnorm := hproj 1 (by norm_num) f (ENNReal.ofReal p) hpone ENNReal.ofReal_ne_top
  calc
    _ ≤ (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
        (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) := mul_le_mul_right hnorm _
    _ = _ := by ac_rfl
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Radius.Hilbert ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
public abbrev RadiusInterval := Icc (1 : ℝ) 2
public noncomputable def radiusMeasure : Measure RadiusInterval :=
  (volume : Measure ℝ).comap Subtype.val
theorem radiusMeasure_univ : radiusMeasure univ = 1 := by
  let := Measure.Subtype.measureSpace (p := fun r : ℝ => r ∈ Icc (1 : ℝ) 2)
  change (volume : Measure RadiusInterval) univ = 1
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  norm_num
public instance radiusMeasure_isFinite : IsFiniteMeasure radiusMeasure where
  measure_univ_lt_top := by rw [radiusMeasure_univ]; exact ENNReal.one_lt_top
public noncomputable abbrev RadiusHilbert := Lp ℂ 2 radiusMeasure
public noncomputable def radiusToL2 : C(RadiusInterval, ℂ) →L[ℂ] RadiusHilbert :=
  ContinuousMap.toLp 2 radiusMeasure ℂ
theorem radiusToL2_coe (f : C(RadiusInterval, ℂ)) :
    (radiusToL2 f : RadiusInterval → ℂ) =ᵐ[radiusMeasure] f :=
  ContinuousMap.coeFn_toLp radiusMeasure f
theorem enorm_radiusToL2 (f : C(RadiusInterval, ℂ)) :
    ‖radiusToL2 f‖ₑ = eLpNorm f 2 radiusMeasure := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (radiusToL2_coe f)]
theorem radiusToL2_norm_le : ‖radiusToL2‖ ≤ 1 := by
  have hm : measureUnivNNReal radiusMeasure = 1 := by
    apply ENNReal.coe_injective
    rw [coe_measureUnivNNReal, radiusMeasure_univ]
    rfl
  have h := ContinuousMap.toLp_norm_le (p := (2 : ℝ≥0∞)) (E := ℂ) radiusMeasure (𝕜 := ℂ)
  simpa only [radiusToL2, hm, NNReal.coe_one, Real.one_rpow] using h
theorem norm_radiusToL2_le (f : C(RadiusInterval, ℂ)) : ‖radiusToL2 f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ‖radiusToL2‖ * ‖f‖ := radiusToL2.le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right radiusToL2_norm_le (norm_nonneg _)
    _ = _ := one_mul _
theorem eLpNorm_radius_restriction (f : ℝ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun r : RadiusInterval => f r) p radiusMeasure =
      eLpNorm f p (volume.restrict (Icc (1 : ℝ) 2)) := by
  have h := (MeasurableEmbedding.subtype_coe measurableSet_Icc).eLpNorm_map_measure
    (g := f) (p := p) (μ := radiusMeasure)
  rw [radiusMeasure, map_comap_subtype_coe measurableSet_Icc] at h
  exact h.symm
theorem enorm_radiusToL2_le_global (f : ℝ → ℂ) (hf : Continuous f) :
    ‖radiusToL2 ⟨fun r : RadiusInterval => f r, hf.comp continuous_subtype_val⟩‖ₑ ≤
      eLpNorm f 2 volume := by
  rw [enorm_radiusToL2]
  change eLpNorm (fun r : RadiusInterval => f r) 2 radiusMeasure ≤ _
  rw [eLpNorm_radius_restriction]
  exact eLpNorm_mono_measure f Measure.restrict_le_self
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.KernelHilbert ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory FourierTransform
theorem integrable_spatialPhase_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Space n)
    {a : Space n → E} (ha : Integrable a) :
    Integrable (fun ξ => spatialPhase x ξ • a ξ) := by
  have hmeas : AEStronglyMeasurable (fun ξ => spatialPhase x ξ • a ξ) volume :=
    (continuous_spatialPhase x).aestronglyMeasurable.smul ha.aestronglyMeasurable
  have hn (ξ : Space n) : ‖spatialPhase x ξ • a ξ‖ ≤ ‖a ξ‖ := by
    rw [norm_smul, norm_spatialPhase, one_mul]
  exact ha.mono hmeas (Filter.Eventually.of_forall hn)
theorem fourierInv_eq_spatialPhase_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (a : Space n → E) (x : Space n) :
    𝓕⁻ a x = ∫ ξ, spatialPhase x ξ • a ξ := by
  rw [Real.fourierInv_eq']
  rfl
theorem fourierInv_continuousMap_apply {n : ℕ}
    {m : Space n → C(RadiusInterval, ℂ)} (hm : Integrable m)
    (x : Space n) (r : RadiusInterval) :
    (𝓕⁻ m x) r = 𝓕⁻ (fun ξ => m ξ r) x := by
  rw [fourierInv_eq_spatialPhase_smul, fourierInv_eq_spatialPhase_smul,
    ContinuousMap.integral_apply (integrable_spatialPhase_smul x hm)]
  rfl
public noncomputable def radiusFourierKernel {n : ℕ} (m : Space n → C(RadiusInterval, ℂ))
    (x : Space n) : RadiusHilbert := radiusToL2 (𝓕⁻ m x)
theorem radiusFourierKernel_coe {n : ℕ} {m : Space n → C(RadiusInterval, ℂ)}
    (hm : Integrable m) (x : Space n) :
    (radiusFourierKernel m x : RadiusInterval → ℂ) =ᵐ[radiusMeasure]
      (fun r => 𝓕⁻ (fun ξ => m ξ r) x) := by
  filter_upwards [radiusToL2_coe (𝓕⁻ m x)] with r hr
  exact hr.trans (fourierInv_continuousMap_apply hm x r)
theorem differentiable_fourierInv_compact {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : Space n → E} (hm : Continuous m) (hc : HasCompactSupport m) :
    Differentiable ℝ (𝓕⁻ m) := by
  have hi : Integrable m := hm.integrable_of_hasCompactSupport hc
  have hw : Integrable (fun ξ => ‖ξ‖ * ‖m ξ‖) :=
    (continuous_norm.mul hm.norm).integrable_of_hasCompactSupport hc.norm.mul_left
  have hn : Differentiable ℝ (fun x : Space n => -x) := differentiable_id.neg
  have h := (Real.differentiable_fourier hi hw).comp hn
  have he : 𝓕⁻ m = fun x => 𝓕 m (-x) := funext (Real.fourierInv_eq_fourier_neg m)
  rw [he]
  exact h
theorem differentiable_radiusFourierKernel {n : ℕ}
    {m : Space n → C(RadiusInterval, ℂ)} (hm : Continuous m) (hc : HasCompactSupport m) :
    Differentiable ℝ (radiusFourierKernel m) :=
  (radiusToL2.restrictScalars ℝ).differentiable.comp (differentiable_fourierInv_compact hm hc)
theorem norm_radiusFourierKernel_le {n : ℕ} {m : Space n → C(RadiusInterval, ℂ)}
    (hm : Integrable m) (x : Space n) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r : RadiusInterval, ‖𝓕⁻ (fun ξ => m ξ r) x‖ ≤ B) :
    ‖radiusFourierKernel m x‖ ≤ B := by
  apply (norm_radiusToL2_le _).trans
  apply (ContinuousMap.norm_le _ hB).2
  intro r
  rw [fourierInv_continuousMap_apply hm x r]
  exact hbound r
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.VectorConvolution ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory FourierTransform
theorem spatialPhase_sub {n : ℕ} (x y ξ : Space n) :
    spatialPhase x ξ * spatialPhase (-y) ξ = spatialPhase (x - y) ξ := by
  unfold spatialPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [inner_neg_right, inner_sub_right]
  push_cast
  ring
theorem fourier_eq_negative_spatialPhase {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    𝓕 f ξ = ∫ y, spatialPhase (-y) ξ * f y := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [spatialPhase, inner_neg_right, smul_eq_mul]
    congr 2
    push_cast
    rw [real_inner_comm ξ y]
    ring
theorem inverseFourier_smul_eq_convolve {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : Space n → E} {f : Space n → ℂ} (hm : Integrable m) (hf : Integrable f)
    (x : Space n) :
    Integrable (fun y => f y • 𝓕⁻ m (x - y)) ∧
      𝓕⁻ (fun ξ => 𝓕 f ξ • m ξ) x = convolveKernel (𝓕⁻ m) f x := by
  let G : Space n × Space n → E := fun z =>
    spatialPhase (x - z.2) z.1 • (f z.2 • m z.1)
  have hphase : Continuous (fun z : Space n × Space n => spatialPhase (x - z.2) z.1) := by
    unfold spatialPhase
    fun_prop
  have hG : Integrable G (volume.prod volume) := by
    apply (hm.norm.mul_prod hf.norm).mono
      (hphase.aestronglyMeasurable.smul
        (hf.aestronglyMeasurable.comp_snd.smul hm.aestronglyMeasurable.comp_fst))
    exact Filter.Eventually.of_forall fun z => by
      change ‖spatialPhase (x - z.2) z.1 • (f z.2 • m z.1)‖ ≤ ‖‖m z.1‖ * ‖f z.2‖‖
      simp only [norm_smul, norm_spatialPhase, Real.norm_eq_abs,
        abs_mul, abs_norm, mul_comm, mul_one, le_refl]
  have hinner (y : Space n) : (∫ ξ, G (ξ, y)) = f y • 𝓕⁻ m (x - y) := by
    rw [fourierInv_eq_spatialPhase_smul]
    simp_rw [G, smul_comm (spatialPhase (x - y) _) (f y)]
    exact integral_smul _ _
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG.integral_prod_right
  · rw [fourierInv_eq_spatialPhase_smul]
    trans ∫ ξ, ∫ y, G (ξ, y)
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        dsimp only
        rw [fourier_eq_negative_spatialPhase, ← integral_smul_const, ← integral_smul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          dsimp only [G]
          rw [mul_smul, ← smul_assoc, smul_eq_mul, spatialPhase_sub]
    · rw [integral_integral_swap hG]
      exact integral_congr_ae (Filter.Eventually.of_forall hinner)
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.FourierLimit ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem tendsto_fourierInv_bounded_symbols {n : ℕ} {m : ℕ → Space n → ℂ} {mlimit g : Space n → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (m j) volume) {C : ℝ}
    (hb : ∀ j ξ, ‖m j ξ‖ ≤ C) (hg : Integrable g)
    (hl : ∀ ξ, Tendsto (fun j ↦ m j ξ) atTop (𝓝 (mlimit ξ))) (x : Space n) :
    Tendsto (fun j ↦ 𝓕⁻ (fun ξ ↦ m j ξ * g ξ) x) atTop
      (𝓝 (𝓕⁻ (fun ξ ↦ mlimit ξ * g ξ) x)) := by
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul]
  apply tendsto_integral_of_dominated_convergence (fun ξ ↦ C * ‖g ξ‖)
  · intro j
    exact (OAI.Analysis.Fourier.SquareFunction.continuous_spatialPhase x).aestronglyMeasurable.smul ((hm j).mul hg.aestronglyMeasurable)
  · exact hg.norm.const_mul C
  · intro j
    exact Eventually.of_forall (fun ξ ↦ by
      simpa only [norm_smul, OAI.Analysis.Fourier.SquareFunction.norm_spatialPhase, one_mul, norm_mul] using
        mul_le_mul_of_nonneg_right (hb j ξ) (norm_nonneg (g ξ)))
  · exact Eventually.of_forall (fun ξ ↦ tendsto_const_nhds.smul ((hl ξ).mul tendsto_const_nhds))
theorem eLpNorm_le_of_tendsto_pointwise {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : ℕ → X → ℂ} {g : X → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : AEStronglyMeasurable g μ) (hlim : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x)))
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hb : ∀ j, eLpNorm (f j) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ B := by
  have he (j : ℕ) : (∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    rw [← eLpNorm_rpow_eq_lintegral hp (hf j)]
    exact ENNReal.rpow_le_rpow (hb j) hp.le
  have H : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ≤ B ^ p := by
    calc
      _ = ∫⁻ x, liminf (fun j ↦ ‖f j x‖ₑ ^ p) atTop ∂μ := by
        apply lintegral_congr
        intro x
        have ht : Tendsto (fun j ↦ ‖f j x‖ₑ ^ p) atTop (𝓝 (‖g x‖ₑ ^ p)) :=
          ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
            (continuous_enorm.continuousAt.tendsto.comp (hlim x))
        exact ht.liminf_eq.symm
      _ ≤ liminf (fun j ↦ ∫⁻ x, ‖f j x‖ₑ ^ p ∂μ) atTop :=
        lintegral_liminf_le' (fun j ↦ (hf j).enorm.pow_const p)
      _ ≤ B ^ p := liminf_le_of_frequently_le (Frequently.of_forall he)
  rw [← eLpNorm_rpow_eq_lintegral hp hg] at H
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.FiniteFourier ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem fourierInv_add_integrable {n : ℕ} {a b : Space n → ℂ}
    (ha : Integrable a) (hb : Integrable b) :
    𝓕⁻ (fun ξ ↦ a ξ + b ξ) = fun x ↦ 𝓕⁻ a x + 𝓕⁻ b x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, smul_add]
  exact integral_add (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x ha) (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x hb)
theorem fourierInv_finset_sum {n : ℕ} {I : Type*} (s : Finset I) (a : I → Space n → ℂ)
    (ha : ∀ i ∈ s, Integrable (a i)) :
    𝓕⁻ (fun ξ ↦ ∑ i ∈ s, a i ξ) = fun x ↦ ∑ i ∈ s, 𝓕⁻ (a i) x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, Finset.smul_sum]
  exact integral_finsetSum s (fun i hi ↦ OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x (ha i hi))
theorem fourierInv_const_mul {n : ℕ} (c : ℂ) (a : Space n → ℂ) :
    𝓕⁻ (fun ξ ↦ c * a ξ) = fun x ↦ c * 𝓕⁻ a x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, smul_eq_mul]
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul c _
theorem integrable_mul_of_bounded_left {n : ℕ} {a b : Space n → ℂ}
    (ha : AEStronglyMeasurable a volume) {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ ξ, ‖a ξ‖ ≤ C) (hb : Integrable b) : Integrable (fun ξ ↦ a ξ * b ξ) := by
  apply (hb.norm.const_mul C).mono (ha.mul hb.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ ↦ by
    simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC, abs_norm] using
      mul_le_mul_of_nonneg_right (hbnd ξ) (norm_nonneg (b ξ))
theorem eLpNorm_fourierInv_finite_sum_le {n : ℕ} {I : Type*} (s : Finset I)
    (a : Space n → ℂ) (b : I → Space n → ℂ) (ha : Integrable a)
    (hb : ∀ i ∈ s, Integrable (b i)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (𝓕⁻ (fun ξ ↦ a ξ + ∑ i ∈ s, b i ξ)) p volume ≤
      eLpNorm (𝓕⁻ a) p volume + ∑ i ∈ s, eLpNorm (𝓕⁻ (b i)) p volume := by
  have hs : Integrable (fun ξ : Space n ↦ ∑ i ∈ s, b i ξ) (volume : Measure (Space n)) :=
    integrable_finsetSum s hb
  rw [fourierInv_add_integrable ha hs, fourierInv_finset_sum s b hb]
  have hca : AEStronglyMeasurable (𝓕⁻ a) volume :=
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourierInv_of_integrable ha).aestronglyMeasurable
  have hcb : ∀ i ∈ s, AEStronglyMeasurable (𝓕⁻ (b i)) volume :=
    fun i hi ↦ (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourierInv_of_integrable (hb i hi)).aestronglyMeasurable
  have hsum := eLpNorm_sum_le (μ := (volume : Measure (Space n)))
    (f := fun i ↦ 𝓕⁻ (b i)) (s := s) hcb hp
  have hadd := eLpNorm_add_le (μ := (volume : Measure (Space n)))
    (f := 𝓕⁻ a) (g := fun x ↦ ∑ i ∈ s, 𝓕⁻ (b i) x) hca
    ((Finset.aestronglyMeasurable_sum s hcb).congr (Filter.Eventually.of_forall fun x => Finset.sum_apply x s _)) hp
  apply hadd.trans
  apply add_le_add le_rfl
  have he : (∑ i ∈ s, 𝓕⁻ (b i)) = fun x ↦ ∑ i ∈ s, 𝓕⁻ (b i) x := by
    funext x
    simp only [Finset.sum_apply]
  rw [he] at hsum
  exact hsum
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.DilationNorm ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory
open scoped ENNReal
theorem eLpNorm_dilate_any {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (f : Space n → H) (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x => f (a • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hm : MeasurableEmbedding (fun x : Space n => a • x) :=
    (OAI.Analysis.Fourier.BochnerRiesz.realDilationEquiv n a ha.ne').toHomeomorph.measurableEmbedding
  have hh := (hm.eLpNorm_map_measure (g := f) (p := p) (μ := volume)).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) ha.ne'] at hh
  simp only [Space, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ha n))] at hh
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at hh
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using hh
theorem dilation_norm_factor_cancel {n : ℕ} (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) *
      ENNReal.ofReal (((a⁻¹) ^ n)⁻¹) ^ (1 / p.toReal) = 1 := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ha.le n)), inv_pow, inv_inv,
    inv_mul_cancel₀ (pow_ne_zero n ha.ne'), ENNReal.ofReal_one, ENNReal.one_rpow]
theorem convolve_dilatedKernel_bound {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (K : Space n → H) (f : Space n → ℂ) {p B : ℝ≥0∞}
    (hfi : Integrable f) (hfp : MemLp f p volume)
    (hB : ∀ (g : Space n → ℂ), Integrable g → MemLp g p volume →
      eLpNorm (convolveKernel K g) p volume ≤ B * eLpNorm g p volume)
    {a : ℝ} (ha : 0 < a) :
    eLpNorm (convolveKernel (dilatedKernel K a) f) p volume ≤ B * eLpNorm f p volume := by
  let g := fun x => f (a⁻¹ • x)
  have hgi : Integrable g := hfi.comp_smul (inv_ne_zero ha.ne')
  have hgp : MemLp g p volume := by
    refine ⟨hgi.aestronglyMeasurable, ?_⟩
    rw [show g = fun x => f (a⁻¹ • x) from rfl, eLpNorm_dilate_any f p (inv_pos.mpr ha)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      hfp.eLpNorm_lt_top
  have he : convolveKernel (dilatedKernel K a) f = fun x => convolveKernel K g (a • x) :=
    funext (convolve_dilatedKernel K f ha)
  rw [he, eLpNorm_dilate_any _ p ha]
  calc
    _ ≤ ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) * (B * eLpNorm g p volume) :=
      mul_le_mul_right (hB g hgi hgp) _
    _ = B * eLpNorm f p volume := by
      rw [show g = fun x => f (a⁻¹ • x) from rfl, eLpNorm_dilate_any f p (inv_pos.mpr ha)]
      calc
        _ = (ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) *
            ENNReal.ofReal (((a⁻¹) ^ n)⁻¹) ^ (1 / p.toReal)) * (B * eLpNorm f p volume) := by ac_rfl
        _ = _ := by rw [dilation_norm_factor_cancel p ha, one_mul]
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.ProjectionDilation ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem frequencyHalfWave_zero_dilate {n : ℕ} (χ f : Space n → ℂ) (h : ℝ)
    {r : ℝ} (hr : 0 < r) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 (fun y ↦ f (r • y)) x =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ (h * r) 0 f (r • x) := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  let g : Space n → ℂ := fun ξ ↦ χ ((h * r) • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ
  have he : (fun ξ ↦ χ (h • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun y ↦ f (r • y)) ξ) =
      fun ξ ↦ (r ^ n)⁻¹ • g (r⁻¹ • ξ) := by
    funext ξ
    rw [angularFourier_dilate f hr ξ]
    have hs : (h * r) • (r⁻¹ • ξ) = h • ξ := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    dsimp only [g]
    rw [hs, mul_smul_comm]
  rw [he, angularInverse_smul_real, angularInverse_dilate g (inv_pos.mpr hr)]
  simp only [inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  rfl
theorem annularProject_schwartzDilate {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (f : SchwartzMap (Space n) ℂ) :
    annularProject χ h (schwartzDilate r hr.ne' f) =
      schwartzDilate r hr.ne' (annularProject χ (h * r) f) := by
  ext x
  rw [annularProject_eq_frequencyHalfWave hχ hc hh, schwartzDilate_apply,
    annularProject_eq_frequencyHalfWave hχ hc (mul_pos hh hr)]
  exact frequencyHalfWave_zero_dilate χ f h hr x
theorem eLpNorm_dilate_enormed {n : ℕ} {H : Type*} [TopologicalSpace H] [ContinuousENorm H]
    (f : Space n → H) (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x ↦ f (a • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((a ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hm : MeasurableEmbedding (fun x : Space n ↦ a • x) :=
    (realDilationEquiv n a ha.ne').toHomeomorph.measurableEmbedding
  have hh := (hm.eLpNorm_map_measure (g := f) (p := p) (μ := volume)).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) ha.ne'] at hh
  simp only [Space, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ha n))] at hh
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at hh
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using hh
theorem littlewoodPaley_annular_projection_uniform_dilation {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hLP⟩ := littlewoodPaley_annular_projection hχ hc hband hp
  refine ⟨A, hA, ?_⟩
  intro r hr s f
  have H := hLP s (schwartzDilate r hr.ne' f)
  have he : (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ ((2 : ℝ) ^ (-i.val)) (schwartzDilate r hr.ne' f) x)) =
      fun x ↦ (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (r • x) := by
    funext x
    congr 1
    funext i
    rw [annularProject_schwartzDilate hχ hc (by positivity) hr, schwartzDilate_apply, mul_comm r]
  have hd := eLpNorm_dilate_enormed (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
    annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (ENNReal.ofReal p) hr
  rw [he, hd, eLpNorm_schwartzDilate f _ hr] at H
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)
  have hD0 : D ≠ 0 := by dsimp [D]; positivity
  have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have H' : D * eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      D * (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) := by
    simpa only [D, mul_left_comm, mul_assoc] using H
  have HH := mul_le_mul' (le_refl D⁻¹) H'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul] using HH
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.LittlewoodPaleyEndpoint ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem littlewoodPaley_annular_projection_ge_two {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ ((2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases lt_or_eq_of_le hp with hp | hp
  · exact littlewoodPaley_annular_projection hχ hc hband hp
  subst p
  obtain ⟨M, hM, hm⟩ := schwartz_kernel_decay (hc.toSchwartzMap hχ) 0
  have hb (ξ : Space n) : ‖χ ξ‖ ≤ M := by
    change ‖(hc.toSchwartzMap hχ) ξ‖ ≤ M
    simpa only [neg_zero, Real.rpow_zero, mul_one] using (hm ξ).1
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 * (N : ℝ) + 1) * M ^ 2) ^ (1 / 2 : ℝ)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hBA : B ≤ ENNReal.ofReal (B.toReal + 1) := by
    calc
      B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨B.toReal + 1, by positivity, ?_⟩
  intro s f
  have H := eLpNorm_dyadicAnnularConvolution_vector_two hχ.continuous hc hband hM.le hb
    f.integrable (f.memLp 2 volume) s
  have H' := H.trans (mul_le_mul' hBA (le_refl (eLpNorm f 2 volume)))
  simpa only [← annularProject_eq_dyadicAnnularConvolution hχ hc, ENNReal.ofReal_ofNat] using H'
theorem littlewoodPaley_annular_projection_uniform_dilation_ge_two {n N : ℕ} [NeZero n] {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ s : Finset ℤ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hLP⟩ := littlewoodPaley_annular_projection_ge_two hχ hc hband hp
  refine ⟨A, hA, ?_⟩
  intro r hr s f
  have H := hLP s (schwartzDilate r hr.ne' f)
  have he : (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ ((2 : ℝ) ^ (-i.val)) (schwartzDilate r hr.ne' f) x)) =
      fun x ↦ (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
        annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (r • x) := by
    funext x
    congr 1
    funext i
    rw [annularProject_schwartzDilate hχ hc (by positivity) hr, schwartzDilate_apply, mul_comm r]
  have hd := eLpNorm_dilate_enormed (fun y ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
    annularProject χ (r * (2 : ℝ) ^ (-i.val)) f y)) (ENNReal.ofReal p) hr
  rw [he, hd, eLpNorm_schwartzDilate f _ hr] at H
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)
  have hD0 : D ≠ 0 := by dsimp [D]; positivity
  have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have H' : D * eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦
      annularProject χ (r * (2 : ℝ) ^ (-i.val)) f x)) (ENNReal.ofReal p) volume ≤
      D * (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) := by
    simpa only [D, mul_left_comm, mul_assoc] using H
  have HH := mul_le_mul' (le_refl D⁻¹) H'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul] using HH
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Shell.Maximal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem schwartz_time_decay_uniform_dilation (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ δ ∈ Icc (1 / 2 : ℝ) 1, ∀ t : ℝ,
      ‖(δ : ℂ) * φ (δ * t)‖ ≤ A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M + 2)
  let B : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hB : 0 ≤ B := by positivity
  refine ⟨2 ^ N * B + 1, by positivity, ?_⟩
  intro δ hδ t
  have hδ0 : 0 < δ := by linarith [hδ.1]
  have hb : (1 + |δ * t|) ^ N * ‖φ (δ * t)‖ ≤ B := by
    simpa [B] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl φ (δ * t)
  have ht : 1 + |t| ≤ 2 * (1 + |δ * t|) := by
    rw [abs_mul, abs_of_pos hδ0]
    nlinarith [hδ.1, abs_nonneg t]
  have hp : (1 + |t|) ^ N ≤ 2 ^ N * (1 + |δ * t|) ^ N := by
    calc
      _ ≤ (2 * (1 + |δ * t|)) ^ N := pow_le_pow_left₀ (by positivity) ht N
      _ = _ := mul_pow _ _ _
  have hc : ‖(δ : ℂ) * φ (δ * t)‖ ≤ ‖φ (δ * t)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
    exact mul_le_of_le_one_left (norm_nonneg _) hδ.2
  have hd : (1 + |t|) ^ N * ‖(δ : ℂ) * φ (δ * t)‖ ≤ 2 ^ N * B := by
    calc
      _ ≤ (2 ^ N * (1 + |δ * t|) ^ N) * ‖φ (δ * t)‖ :=
        mul_le_mul hp hc (norm_nonneg _) (by positivity)
      _ ≤ 2 ^ N * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
  have ht0 : 0 < 1 + |t| := by positivity
  have he : ‖(δ : ℂ) * φ (δ * t)‖ ≤
      (2 ^ N * B + 1) * (1 + |t|) ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg ht0.le, Real.rpow_natCast, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos ht0 N)).mpr
    nlinarith
  calc
    _ ≤ (2 ^ N * B + 1) * (1 + |t|) ^ (-(N : ℝ)) := he
    _ ≤ (2 ^ N * B + 1) * (1 + |t|) ^ ((-2 : ℝ) + (-M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
    _ = _ := by rw [Real.rpow_add ht0]; ring
theorem enorm_thinShellCycles_le_time_dilation {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (s : ℝ) (x : Space n) :
    ‖OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x s‖ₑ ≤
      ∫⁻ t : ℝ, ‖(δ : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)‖ₑ * ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ := by
  rw [thinShellCycles_eq_wave_integral φ hδ f x s]
  calc
    _ ≤ ∫⁻ t : ℝ, ‖Complex.exp ((2 * Real.pi * t * s : ℝ) * Complex.I) *
        ((δ : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x)‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ = _ := by
      apply lintegral_congr
      intro t
      have he : ‖Complex.exp ((2 * Real.pi * t * s : ℝ) * Complex.I)‖ₑ = 1 := by
        rw [← ofReal_norm]
        simp [Complex.norm_exp]
      rw [enorm_mul, he, one_mul, enorm_mul]
public def localThinShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (f : SchwartzMap (Space n) ℂ)
    (x : Space n) : ℝ≥0∞ :=
  ⨆ s : ℝ, ⨆ δ : Icc (1 / 2 : ℝ) 1, ‖OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ.val f x s‖ₑ
theorem measurable_localThinShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (f : SchwartzMap (Space n) ℂ) : Measurable (localThinShellMax φ f) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro s
  apply lowerSemicontinuous_iSup
  intro δ
  exact (continuous_thinShellCycles_space φ δ.val f s).enorm.lowerSemicontinuous
theorem localThinShellMax_weighted_domination (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (f : SchwartzMap (Space n) ℂ) (x : Space n),
      localThinShellMax φ f x ≤ ENNReal.ofReal A *
        ∫⁻ t : ℝ, timeDensity t *
          ‖weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) (x, t)‖ₑ := by
  obtain ⟨A, hA, hb⟩ := schwartz_time_decay_uniform_dilation (𝓕 φ : SchwartzMap ℝ ℂ) M
  refine ⟨A, hA, ?_⟩
  intro n f x
  apply iSup_le
  intro s
  apply iSup_le
  intro δ
  have hδ : 0 < δ.val := by linarith [δ.property.1]
  calc
    _ ≤ ∫⁻ t : ℝ, ‖(δ.val : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) (δ.val * t)‖ₑ *
        ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ := enorm_thinShellCycles_le_time_dilation φ hδ f s x
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal A * (timeDensity t *
        ‖weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) (x, t)‖ₑ) := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [enorm_weightedTimeFunction]
      have hd : ‖(δ.val : ℂ) * (𝓕 φ : SchwartzMap ℝ ℂ) (δ.val * t)‖ₑ ≤
          ENNReal.ofReal A * timeDensity t * ENNReal.ofReal ((1 + |t|) ^ (-M)) := by
        rw [← ofReal_norm]
        calc
          _ ≤ ENNReal.ofReal (A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M)) :=
            ENNReal.ofReal_le_ofReal (hb δ.val δ.property t)
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA.le]
            rfl
      simpa only [mul_assoc] using mul_le_mul' hd (le_refl ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ)
    _ = _ := by
      apply lintegral_const_mul''
      exact measurable_timeDensity.aemeasurable.mul
        (measurable_weightedTime_slice f M x).enorm.aemeasurable
theorem localSmoothing_localThinShellMax (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      MemLp (localThinShellMax φ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (localThinShellMax φ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  let M := 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) + 1
  have hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M := by dsimp [M]; linarith
  obtain ⟨B, hB, hb⟩ := localSmoothing_weighted_all_time hls hn hχ hc hzero hp hε hM
  obtain ⟨A, hA, ha⟩ := localThinShellMax_weighted_domination φ M
  let D : ℝ≥0∞ := ENNReal.ofReal A * (∫⁻ t : ℝ, timeDensity t) ^ ((p - 1) / p)
  have hpexp : 0 ≤ (p - 1) / p := div_nonneg (by linarith) (by linarith)
  have hD : D ≠ ⊤ := by
    apply ne_of_lt
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg hpexp lintegral_timeDensity_lt_top.ne
  have hDle : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ ENNReal.ofReal (D.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨(D.toReal + 1) * B, mul_pos (by positivity) hB, ?_⟩
  intro h hh hhone f hcut
  have hp1 : 1 ≤ p := by linarith
  have H := eLpNorm_of_weighted_time_domination hp1 measurable_timeDensity timeDensity_le_one
    (continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)).measurable
    (measurable_localThinShellMax φ f).aestronglyMeasurable (fun x ↦ by
      simpa only [enorm_eq_self] using ha n f x)
  have HL := (hb h hh hhone f hcut).2
  have HF : eLpNorm (localThinShellMax φ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((D.toReal + 1) * B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ D * eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
          (ENNReal.ofReal p) (volume.prod volume) := H
      _ ≤ ENNReal.ofReal (D.toReal + 1) *
          (ENNReal.ofReal (B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume) :=
        mul_le_mul' hDle HL
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  exact ⟨⟨(measurable_localThinShellMax φ f).aestronglyMeasurable, HF.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, HF⟩
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.LocalMaximal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def dilatedShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℂ :=
  𝓕⁻ (fun ξ : Space n ↦ φ (Λ - ρ * ‖ξ‖) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) x
theorem dilatedShellCycles_eq_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dilatedShellCycles φ Λ ρ f x = OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ (1 / ρ) f x (Λ / ρ) := by
  unfold dilatedShellCycles OAI.Analysis.Fourier.SquareFunction.thinShellCycles
  apply Real.fourierInv_congr_ae
  filter_upwards [] with ξ
  have h : (Λ / ρ - ‖ξ‖) / (1 / ρ) = Λ - ρ * ‖ξ‖ := by field_simp
  rw [h]
public def dyadicShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ ρ : Icc (1 : ℝ) 2, ‖dilatedShellCycles φ Λ ρ.val f x‖ₑ
theorem measurable_dyadicShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Measurable (dyadicShellMax φ Λ f) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro ρ
  have hρ : ρ.val ≠ 0 := by linarith [ρ.property.1]
  have he : dilatedShellCycles φ Λ ρ.val f =
      fun x ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ (1 / ρ.val) f x (Λ / ρ.val) :=
    funext (dilatedShellCycles_eq_thinShellCycles φ Λ hρ f)
  rw [he]
  exact (continuous_thinShellCycles_space φ (1 / ρ.val) f (Λ / ρ.val)).enorm.lowerSemicontinuous
theorem dyadicShellMax_le_localThinShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dyadicShellMax φ Λ f x ≤ localThinShellMax φ f x := by
  apply iSup_le
  intro ρ
  have hρ : 0 < ρ.val := by linarith [ρ.property.1]
  have hi : 1 / ρ.val ∈ Icc (1 / 2 : ℝ) 1 := by
    constructor
    · apply (le_div_iff₀ hρ).mpr
      linarith [ρ.property.2]
    · apply (div_le_iff₀ hρ).mpr
      linarith [ρ.property.1]
  rw [dilatedShellCycles_eq_thinShellCycles φ Λ hρ.ne']
  exact le_iSup_of_le (Λ / ρ.val) (le_iSup_of_le ⟨1 / ρ.val, hi⟩ le_rfl)
theorem dilatedShellCycles_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ) (f : SchwartzMap (Space n) ℂ)
    (hcut : ∀ ξ : Space n, φ (Λ - ρ * ‖ξ‖) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1)
    (x : Space n) :
    dilatedShellCycles φ Λ ρ (annularProject χ h f) x = dilatedShellCycles φ Λ ρ f x := by
  unfold dilatedShellCycles
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [fourier_annularProject hχ hc hh f]
    by_cases hz : φ (Λ - ρ * ‖ξ‖) = 0
    · simp only [hz, zero_mul]
    · rw [hcut ξ hz, one_mul]
theorem localSmoothing_dyadicShellMax (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzero : (0 : Space n) ∉ tsupport ψ) (hcover : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Λ : ℝ,
      (∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
        φ (Λ - ρ * ‖ξ‖) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1) →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hmax⟩ := localSmoothing_localThinShellMax hls hn hψ hcψ hzero φ hp hε
  obtain ⟨B, hB, hproj⟩ := annularProject_uniform_bound hχ hcχ
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro h hh hhone Λ hcut f
  have he : dyadicShellMax φ Λ (annularProject χ h f) = dyadicShellMax φ Λ f := by
    funext x
    unfold dyadicShellMax
    apply iSup_congr
    intro ρ
    rw [dilatedShellCycles_annularProject hχ hcχ hh φ Λ ρ.val f (hcut ρ.val ρ.property)]
  have hupper := eLpNorm_mono_enorm
    (p := ENNReal.ofReal p) (μ := volume) (f := dyadicShellMax φ Λ (annularProject χ h f)) (g := localThinShellMax φ (annularProject χ h f))
    (fun x ↦ by simpa only [enorm_eq_self] using dyadicShellMax_le_localThinShellMax φ Λ (annularProject χ h f) x)
  rw [he] at hupper
  have HM := (hmax h hh hhone (annularProject χ h f)
    (annularProject_support_cutoff hχ hcχ hh f hcover)).2
  have hp1 : 1 ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have HQ := hproj h hh f (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top
  have H : eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (A * B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ ENNReal.ofReal (A * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
          (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume) :=
        hupper.trans (HM.trans (mul_le_mul' le_rfl HQ))
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  exact ⟨⟨(measurable_dyadicShellMax φ Λ f).aestronglyMeasurable, H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.FixedLocalMaximal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem localSmoothing_dyadicShellMax_of_support (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) (φ : SchwartzMap ℝ ℂ) (R : ℝ)
    (hR : ∀ t, φ t ≠ 0 → |t| ≤ R) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → 2 * R ≤ Λ → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨χ, hχ, hcχ, hzeroχ, honeχ, hbandχ⟩ := exists_annular_cutoff (n := n)
    (a := Real.pi / 4) (b := Real.pi / 2) (c := 4 * Real.pi) (d := 8 * Real.pi)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  obtain ⟨ψ, hψ, hcψ, hzeroψ, honeψ, hbandψ⟩ := exists_annular_cutoff (n := n)
    (a := Real.pi / 8) (b := Real.pi / 4) (c := 8 * Real.pi) (d := 16 * Real.pi)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcover : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1 := by
    intro ξ hξ
    exact honeψ ξ (hbandχ ξ hξ).1.le (hbandχ ξ hξ).2.le
  obtain ⟨C, hC, hmax⟩ := localSmoothing_dyadicShellMax hls hn hχ hcχ hψ hcψ hzeroψ hcover φ hp hε
  refine ⟨C, hC, ?_⟩
  intro Λ hΛ hΛR f
  have hΛ0 : 0 < Λ := by linarith
  have hh : Λ⁻¹ ≤ 1 := (inv_le_one₀ hΛ0).mpr hΛ
  have hcut : ∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
      φ (Λ - ρ * ‖ξ‖) ≠ 0 → χ (Λ⁻¹ • ((2 * Real.pi) • ξ)) = 1 := by
    intro ρ hρ ξ hξ
    have hphase := abs_le.mp (hR (Λ - ρ * ‖ξ‖) hξ)
    have hlo : Λ / 4 ≤ ‖ξ‖ := by nlinarith [hρ.2, norm_nonneg ξ]
    have hhi : ‖ξ‖ ≤ 2 * Λ := by nlinarith [hρ.1, norm_nonneg ξ]
    have he : ‖Λ⁻¹ • ((2 * Real.pi) • ξ)‖ = (2 * Real.pi * ‖ξ‖) / Λ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hΛ0), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      ring
    apply honeχ
    · rw [he]
      apply (le_div_iff₀ hΛ0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Real.pi)]
    · rw [he]
      apply (div_le_iff₀ hΛ0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * Real.pi)]
  have H := hmax Λ⁻¹ (inv_pos.mpr hΛ0) hh Λ hcut f
  simpa only [Real.inv_rpow hΛ0.le, Real.rpow_neg hΛ0.le, inv_inv] using H
theorem localSmoothing_dyadicShellMax_compact (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) (φ : SchwartzMap ℝ ℂ) (hc : HasCompactSupport (φ : ℝ → ℂ))
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ Λ : ℝ, L ≤ Λ → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  have hr : ∀ t, φ t ≠ 0 → |t| ≤ R := by
    intro t ht
    have h := hR (subset_closure ht)
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h
  obtain ⟨C, hC, hmax⟩ := localSmoothing_dyadicShellMax_of_support hls hn φ R hr hp hε
  refine ⟨C, hC, max 1 (2 * R), le_max_left _ _, ?_⟩
  intro Λ hΛ f
  exact hmax Λ ((le_max_left _ _).trans hΛ) ((le_max_right _ _).trans hΛ) f
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Shell.Dilation ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem dilatedShellCycles_eq_frequencyHalfWave {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ ρ : ℝ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dilatedShellCycles φ Λ ρ f x =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ : Space n ↦ φ (Λ - ρ / (2 * Real.pi) * ‖ξ‖)) 1 0 f x := by
  rw [frequencyHalfWave_zero_eq_fourierInv]
  unfold dilatedShellCycles
  apply Real.fourierInv_congr_ae
  filter_upwards [] with ξ
  simp only [one_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), SchwartzMap.fourier_coe]
  congr 1
  congr 1
  field_simp
theorem dilatedShellCycles_schwartzDilate {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ ρ : ℝ) {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dilatedShellCycles φ Λ ρ (schwartzDilate r hr.ne' f) x =
      dilatedShellCycles φ Λ (ρ * r) f (r • x) := by
  rw [dilatedShellCycles_eq_frequencyHalfWave, dilatedShellCycles_eq_frequencyHalfWave]
  change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave _ 1 0 (fun y ↦ f (r • y)) x = _
  rw [frequencyHalfWave_zero_dilate _ _ _ hr, one_mul]
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, one_smul]
  apply congrArg (fun g : Space n → ℂ ↦ OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (r • x))
  funext ξ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  congr 1
  congr 1
  ring
public def shellBlockMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ r : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ ρ : Icc (1 : ℝ) 2, ‖dilatedShellCycles φ Λ (ρ.val * r) f x‖ₑ
theorem dyadicShellMax_schwartzDilate {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ : ℝ) {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dyadicShellMax φ Λ (schwartzDilate r hr.ne' f) x = shellBlockMax φ Λ r f (r • x) := by
  unfold dyadicShellMax shellBlockMax
  apply iSup_congr
  intro ρ
  rw [dilatedShellCycles_schwartzDilate φ Λ ρ.val hr]
theorem eLpNorm_shellBlockMax_bound {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {p B : ℝ≥0∞}
    (hlocal : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (dyadicShellMax φ Λ g) p volume ≤ B * eLpNorm g p volume)
    {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (shellBlockMax φ Λ r f) p volume ≤ B * eLpNorm f p volume := by
  have H := hlocal (schwartzDilate r hr.ne' f)
  have he : dyadicShellMax φ Λ (schwartzDilate r hr.ne' f) =
      fun x ↦ shellBlockMax φ Λ r f (r • x) := funext (dyadicShellMax_schwartzDilate φ Λ hr f)
  rw [he, eLpNorm_dilate_enormed (shellBlockMax φ Λ r f) p hr, eLpNorm_schwartzDilate f p hr] at H
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal)
  have hD0 : D ≠ 0 := by dsimp [D]; positivity
  have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have H' : D * eLpNorm (shellBlockMax φ Λ r f) p volume ≤ D * (B * eLpNorm f p volume) := by
    simpa only [D, mul_left_comm, mul_assoc] using H
  have HH := mul_le_mul' (le_refl D⁻¹) H'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDtop, one_mul] using HH
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Shell.Scales ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def maximalShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ ρ : Ioi (0 : ℝ), ‖dilatedShellCycles φ Λ ρ.val f x‖ₑ
theorem measurable_shellBlockMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) : Measurable (shellBlockMax φ Λ r f) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro ρ
  have hρ : 0 < ρ.val * r := mul_pos (by linarith [ρ.property.1]) hr
  have he : dilatedShellCycles φ Λ (ρ.val * r) f =
      fun x ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ (1 / (ρ.val * r)) f x (Λ / (ρ.val * r)) :=
    funext (dilatedShellCycles_eq_thinShellCycles φ Λ hρ.ne' f)
  rw [he]
  exact (continuous_thinShellCycles_space φ (1 / (ρ.val * r)) f (Λ / (ρ.val * r))).enorm.lowerSemicontinuous
theorem maximalShellCycles_eq_iSup_blocks {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    maximalShellCycles φ Λ f x = ⨆ k : ℤ, shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) f x := by
  apply le_antisymm
  · apply iSup_le
    intro ρ
    obtain ⟨j, hjlo, hjhi⟩ := exists_mem_Ico_zpow ρ.property (by norm_num : (1 : ℝ) < 2)
    have hjpos : 0 < (2 : ℝ) ^ j := by positivity
    have hq : ρ.val / (2 : ℝ) ^ j ∈ Icc (1 : ℝ) 2 := by
      constructor
      · apply (le_div_iff₀ hjpos).mpr
        simpa only [one_mul] using hjlo
      · apply (div_le_iff₀ hjpos).mpr
        have he : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
          rw [zpow_add₀ (by norm_num), zpow_one]
          ring
        exact (hjhi.trans_eq he).le
    have he : ρ.val = (ρ.val / (2 : ℝ) ^ j) * (2 : ℝ) ^ (-(-j)) := by
      simp only [neg_neg]
      exact (div_mul_cancel₀ _ hjpos.ne').symm
    conv_lhs => rw [he]
    exact le_iSup_of_le (-j) (le_iSup_of_le ⟨ρ.val / (2 : ℝ) ^ j, hq⟩ le_rfl)
  · apply iSup_le
    intro k
    apply iSup_le
    intro ρ
    have hp : 0 < ρ.val * (2 : ℝ) ^ (-k) := mul_pos (by linarith [ρ.property.1]) (by positivity)
    exact le_iSup_of_le ⟨ρ.val * (2 : ℝ) ^ (-k), hp⟩ le_rfl
theorem measurable_maximalShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Measurable (maximalShellCycles φ Λ f) := by
  have he : maximalShellCycles φ Λ f =
      fun x ↦ ⨆ k : ℤ, shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) f x :=
    funext (maximalShellCycles_eq_iSup_blocks φ Λ f)
  rw [he]
  exact Measurable.iSup (fun k ↦ measurable_shellBlockMax φ Λ (by positivity) f)
theorem shellBlockMax_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (φ : SchwartzMap ℝ ℂ) (Λ r : ℝ) (f : SchwartzMap (Space n) ℂ)
    (hcut : ∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
      φ (Λ - (ρ * r) * ‖ξ‖) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1) :
    shellBlockMax φ Λ r (annularProject χ h f) = shellBlockMax φ Λ r f := by
  funext x
  unfold shellBlockMax
  apply iSup_congr
  intro ρ
  rw [dilatedShellCycles_annularProject hχ hc hh φ Λ (ρ.val * r) f (hcut ρ.val ρ.property)]
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.MaximalShell ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem shell_support_scaled_annulus {n : ℕ} (φ : SchwartzMap ℝ ℂ) (R : ℝ)
    (hR : ∀ t, φ t ≠ 0 → |t| ≤ R) {Λ r ρ : ℝ} (hΛ : 1 ≤ Λ) (hΛR : 2 * R ≤ Λ)
    (hr : 0 < r) (hρ : ρ ∈ Icc (1 : ℝ) 2) (ξ : Space n)
    (hξ : φ (Λ - (ρ * r) * ‖ξ‖) ≠ 0) :
    Real.pi / 2 ≤ ‖(Λ⁻¹ * r) • ((2 * Real.pi) • ξ)‖ ∧
      ‖(Λ⁻¹ * r) • ((2 * Real.pi) • ξ)‖ ≤ 4 * Real.pi := by
  have hΛ0 : 0 < Λ := by linarith
  have hphase : -R ≤ Λ - ρ * (r * ‖ξ‖) ∧ Λ - ρ * (r * ‖ξ‖) ≤ R := by
    simpa only [mul_assoc] using abs_le.mp (hR (Λ - (ρ * r) * ‖ξ‖) hξ)
  have hu : 0 ≤ r * ‖ξ‖ := mul_nonneg hr.le (norm_nonneg ξ)
  have hlo : Λ / 4 ≤ r * ‖ξ‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hρ.2 hu]
  have hhi : r * ‖ξ‖ ≤ 2 * Λ := by
    nlinarith [mul_le_mul_of_nonneg_right hρ.1 hu]
  have he : ‖(Λ⁻¹ * r) • ((2 * Real.pi) • ξ)‖ = (2 * Real.pi * (r * ‖ξ‖)) / Λ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.mpr hΛ0) hr), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    ring
  rw [he]
  constructor
  · apply (le_div_iff₀ hΛ0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Real.pi)]
  · apply (div_le_iff₀ hΛ0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * Real.pi)]
theorem localSmoothing_maximalShellCycles (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) (φ : SchwartzMap ℝ ℂ) (hc : HasCompactSupport (φ : ℝ → ℂ))
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ Λ : ℝ, L ≤ Λ → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (maximalShellCycles φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (maximalShellCycles φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  have hradius : ∀ t, φ t ≠ 0 → |t| ≤ R := by
    intro t ht
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR (subset_closure ht)
  obtain ⟨C₀, hC₀, hlocal⟩ := localSmoothing_dyadicShellMax_of_support hls hn φ R hradius hp hε
  obtain ⟨χ, hχ, hcχ, hzeroχ, honeχ, hbandχ⟩ := exists_annular_cutoff (n := n)
    (a := Real.pi / 4) (b := Real.pi / 2) (c := 4 * Real.pi) (d := 8 * Real.pi)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(5 : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (5 : ℤ) := by
    intro ξ hξ
    obtain ⟨hlo, hhi⟩ := hbandχ ξ hξ
    norm_num
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
  obtain ⟨A, hA, hLP⟩ := littlewoodPaley_annular_projection_uniform_dilation_ge_two hχ hcχ (N := 5) hband hp
  refine ⟨C₀ * A, mul_pos hC₀ hA, max 1 (2 * R), le_max_left _ _, ?_⟩
  intro Λ hΛ f
  have hΛ1 : 1 ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛR : 2 * R ≤ Λ := (le_max_right _ _).trans hΛ
  have hΛ0 : 0 < Λ := by linarith
  let Q (k : ℤ) : SchwartzMap (Space n) ℂ := annularProject χ (Λ⁻¹ * (2 : ℝ) ^ (-k)) f
  let T (k : ℤ) : Space n → ℝ≥0∞ := shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) f
  have hQm (k : ℤ) : Measurable (Q k : Space n → ℂ) := (Q k).continuous.measurable
  have hTm (k : ℤ) : Measurable (T k) := measurable_shellBlockMax φ Λ (by positivity) f
  have hblock (k : ℤ) : eLpNorm (T k) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C₀ * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm (Q k) (ENNReal.ofReal p) volume := by
    have hk : 0 < (2 : ℝ) ^ (-k) := by positivity
    have hh : 0 < Λ⁻¹ * (2 : ℝ) ^ (-k) := mul_pos (inv_pos.mpr hΛ0) hk
    have hcut : ∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
        φ (Λ - (ρ * (2 : ℝ) ^ (-k)) * ‖ξ‖) ≠ 0 → χ ((Λ⁻¹ * (2 : ℝ) ^ (-k)) • ((2 * Real.pi) • ξ)) = 1 := by
      intro ρ hρ ξ hξ
      obtain ⟨hlo, hhi⟩ := shell_support_scaled_annulus φ R hradius hΛ1 hΛR hk hρ ξ hξ
      exact honeχ _ hlo hhi
    have he := shellBlockMax_annularProject hχ hcχ hh φ Λ ((2 : ℝ) ^ (-k)) f hcut
    have H := eLpNorm_shellBlockMax_bound φ Λ (fun g ↦ (hlocal Λ hΛ1 hΛR g).2) hk (Q k)
    change eLpNorm (shellBlockMax φ Λ ((2 : ℝ) ^ (-k)) (annularProject χ (Λ⁻¹ * (2 : ℝ) ^ (-k)) f)) _ _ ≤ _ at H
    rw [he] at H
    exact H
  have hsquare (s : Finset ℤ) :
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ Q i.val x)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := hLP Λ⁻¹ (inv_pos.mpr hΛ0) s f
  have H := eLpNorm_iSup_le_from_square_function volume T (fun k ↦ (Q k : Space n → ℂ)) hTm hQm hp hblock hsquare
  have he : maximalShellCycles φ Λ f = fun x ↦ ⨆ k : ℤ, T k x :=
    funext (maximalShellCycles_eq_iSup_blocks φ Λ f)
  have Hfinal : eLpNorm (maximalShellCycles φ Λ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C₀ * A * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [he]
    refine H.trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  exact ⟨⟨(measurable_maximalShellCycles φ Λ f).aestronglyMeasurable, Hfinal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, Hfinal⟩
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.RadialPartition ===
section
open _root_.MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def radialPartitionCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
public def positiveDyadicPower (δ s : ℝ) : ℝ :=
  if 0 < s then s ^ δ * (radialPartitionCutoff s - radialPartitionCutoff (2 * s)) else 0
theorem positiveDyadicPower_zero_near (δ : ℝ) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    positiveDyadicPower δ s = 0 := by
  have h1 : radialPartitionCutoff s = 1 := radialPartitionCutoff.one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using
      hs.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have h2 : radialPartitionCutoff (2 * s) = 1 := radialPartitionCutoff.one_of_mem_closedBall (by
    simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  simp [positiveDyadicPower, h1, h2]
theorem positiveDyadicPower_zero_far (δ : ℝ) {s : ℝ} (hs : 2 ≤ |s|) :
    positiveDyadicPower δ s = 0 := by
  have h1 : radialPartitionCutoff s = 0 := radialPartitionCutoff.zero_of_le_dist (by
    simpa only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using hs)
  have h2 : radialPartitionCutoff (2 * s) = 0 := radialPartitionCutoff.zero_of_le_dist (by
    simp only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  simp [positiveDyadicPower, h1, h2]
theorem contDiff_positiveDyadicPower (δ : ℝ) : ContDiff ℝ ∞ (positiveDyadicPower δ) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : 0 < s
  · have h : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ δ *
        (radialPartitionCutoff t - radialPartitionCutoff (2 * t))) s :=
      (Real.contDiffAt_rpow_const_of_ne hs.ne').mul
        (radialPartitionCutoff.contDiff.contDiffAt.sub
          (radialPartitionCutoff.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    change 0 < t at ht
    simp only [positiveDyadicPower, if_pos ht]
  · have h : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) s := contDiffAt_const
    apply h.congr_of_eventuallyEq
    by_cases hs' : s < 0
    · filter_upwards [isOpen_Iio.mem_nhds hs'] with t ht
      change t < 0 at ht
      simp only [positiveDyadicPower, if_neg (not_lt.mpr ht.le)]
    · have he : s = 0 := by linarith
      subst s
      filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      apply positiveDyadicPower_zero_near
      exact le_of_lt (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
theorem hasCompactSupport_positiveDyadicPower (δ : ℝ) : HasCompactSupport (positiveDyadicPower δ) := by
  apply (isCompact_closedBall (0 : ℝ) 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro s hs
  simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_contra h
  exact hs (positiveDyadicPower_zero_far δ (le_of_lt (lt_of_not_ge h)))
theorem hasCompactSupport_complexDyadicPower (δ : ℝ) :
    HasCompactSupport (fun s ↦ (positiveDyadicPower δ s : ℂ)) := by
  change IsCompact (tsupport (fun s ↦ (positiveDyadicPower δ s : ℂ)))
  have he : (Function.support (fun s ↦ (positiveDyadicPower δ s : ℂ))) =
      Function.support (positiveDyadicPower δ) := by
    ext s
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero]
  change IsCompact (closure (Function.support (fun s ↦ (positiveDyadicPower δ s : ℂ))))
  rw [he]
  exact hasCompactSupport_positiveDyadicPower δ
public def dyadicPowerProfile (δ : ℝ) : SchwartzMap ℝ ℂ :=
  (hasCompactSupport_complexDyadicPower δ).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_positiveDyadicPower δ))
theorem dyadicPowerProfile_apply (δ s : ℝ) :
    dyadicPowerProfile δ s = (positiveDyadicPower δ s : ℂ) := rfl
theorem hasCompactSupport_dyadicPowerProfile (δ : ℝ) :
    HasCompactSupport (dyadicPowerProfile δ : ℝ → ℂ) := by
  change HasCompactSupport (fun s ↦ (positiveDyadicPower δ s : ℂ))
  exact hasCompactSupport_complexDyadicPower δ
theorem positiveDyadicPower_support {δ s : ℝ} (hs : positiveDyadicPower δ s ≠ 0) :
    1 / 2 < s ∧ s < 2 := by
  have hpos : 0 < s := by
    by_contra h
    exact hs (by simp [positiveDyadicPower, h])
  constructor
  · by_contra h
    exact hs (positiveDyadicPower_zero_near δ (by rw [abs_of_pos hpos]; linarith))
  · by_contra h
    exact hs (positiveDyadicPower_zero_far δ (by rw [abs_of_pos hpos]; linarith))
theorem dyadicPower_term (δ : ℝ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ j * s) =
      s ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ j * s) -
        radialPartitionCutoff ((2 : ℝ) ^ (j + 1) * s)) := by
  have hj : 0 < (2 : ℝ) ^ j := by positivity
  rw [positiveDyadicPower, if_pos (mul_pos hj hs), Real.mul_rpow hj.le hs.le]
  have he : 2 * ((2 : ℝ) ^ j * s) = (2 : ℝ) ^ (j + 1) * s := by rw [pow_succ]; ring
  rw [he]
  calc
    _ = (((2 : ℝ) ^ j) ^ (-δ) * ((2 : ℝ) ^ j) ^ δ) *
        (s ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ j * s) -
          radialPartitionCutoff ((2 : ℝ) ^ (j + 1) * s))) := by ring
    _ = _ := by rw [← Real.rpow_add hj, neg_add_cancel, Real.rpow_zero, one_mul]
theorem dyadicPower_partial_sum (δ : ℝ) {s : ℝ} (hs : 0 < s) (J N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) =
      s ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ J * s) -
        radialPartitionCutoff ((2 : ℝ) ^ (J + N) * s)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, dyadicPower_term δ hs]
    rw [show J + (N + 1) = J + N + 1 by omega]
    ring
theorem hasSum_dyadicPower_positive (δ : ℝ) {s : ℝ} (hs : 0 < s) (J : ℕ) :
    HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (J + j)) ^ (-δ) *
      positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s))
      (s ^ δ * radialPartitionCutoff ((2 : ℝ) ^ J * s)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / s) (by norm_num : (1 : ℝ) < 2)
  have hlarge (j : ℕ) (hj : N ≤ j) : 2 ≤ (2 : ℝ) ^ (J + j) * s := by
    have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (J + j) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hNs : 2 < (2 : ℝ) ^ N * s := (div_lt_iff₀ hs).mp hN
    exact le_of_lt (lt_of_lt_of_le hNs (mul_le_mul_of_nonneg_right hpow hs.le))
  have htail (j : ℕ) (hj : j ∉ Finset.range N) :
      ((2 : ℝ) ^ (J + j)) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) = 0 := by
    have hpos : 0 < (2 : ℝ) ^ (J + j) * s := mul_pos (by positivity) hs
    rw [positiveDyadicPower_zero_far δ (by
      rw [abs_of_pos hpos]
      exact hlarge j (by simpa only [Finset.mem_range, not_lt] using hj)), mul_zero]
  have H : HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (J + j)) ^ (-δ) *
      positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s))
      (∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) *
        positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s)) :=
    hasSum_sum_of_ne_finset_zero htail
  rw [dyadicPower_partial_sum δ hs J N] at H
  have hz : radialPartitionCutoff ((2 : ℝ) ^ (J + N) * s) = 0 :=
    radialPartitionCutoff.zero_of_le_dist (by
      simpa only [dist_zero_right, Real.norm_eq_abs, radialPartitionCutoff] using
        (hlarge N le_rfl).trans (le_abs_self _))
  simpa only [hz, sub_zero] using H
theorem hasSum_dyadicPower {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (J : ℕ) :
    HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (J + j)) ^ (-δ) *
      positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s))
      ((max s 0) ^ δ * radialPartitionCutoff ((2 : ℝ) ^ J * s)) := by
  by_cases hs : 0 < s
  · simpa only [max_eq_left hs.le] using hasSum_dyadicPower_positive δ hs J
  · have hs' : s ≤ 0 := le_of_not_gt hs
    have he (j : ℕ) : positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) = 0 := by
      have hn : (2 : ℝ) ^ (J + j) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs'
      simp only [positiveDyadicPower, if_neg (not_lt.mpr hn)]
    simp only [he, mul_zero, max_eq_right hs', Real.zero_rpow hδ.ne', zero_mul]
    exact hasSum_zero
theorem dyadicPower_partial_sum_all {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (J N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) * positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) =
      (max s 0) ^ δ * (radialPartitionCutoff ((2 : ℝ) ^ J * s) -
        radialPartitionCutoff ((2 : ℝ) ^ (J + N) * s)) := by
  by_cases hs : 0 < s
  · simpa only [max_eq_left hs.le] using dyadicPower_partial_sum δ hs J N
  · have hs' : s ≤ 0 := le_of_not_gt hs
    have he (j : ℕ) : positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * s) = 0 := by
      have hn : (2 : ℝ) ^ (J + j) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs'
      simp only [positiveDyadicPower, if_neg (not_lt.mpr hn)]
    simp only [he, mul_zero, Finset.sum_const_zero, max_eq_right hs', Real.zero_rpow hδ.ne', zero_mul]
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.InteriorSymbol ===
section
open OAI.Analysis.Fourier.Wave
open Set Metric Filter _root_.MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem contDiffAt_bochnerRieszSymbol_unit {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ξ : Space n} (hξ : ‖ξ‖ ≠ 1) :
    ContDiffAt ℝ ∞ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1) ξ := by
  rcases lt_or_gt_of_ne hξ with hin | hout
  · have hbase : (1 : ℝ) - ‖ξ‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ξ]
    have H : ContDiffAt ℝ ∞ (fun y : Space n ↦ (1 - ‖y‖ ^ 2) ^ δ) ξ :=
      (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).rpow_const_of_ne hbase
    apply H.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hin] with y hy
    change ‖y‖ < 1 at hy
    have hb : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_left hb]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hout] with y hy
    change 1 < ‖y‖ at hy
    have hb : 1 - ‖y‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg y]
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_right hb, Real.zero_rpow hδ.ne']
public def brInteriorReal {n : ℕ} (δ : ℝ) (J : ℕ) (ξ : Space n) : ℝ :=
  OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ * (1 - radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)))
theorem two_pow_ge_four {J : ℕ} (hJ : 2 ≤ J) : (4 : ℝ) ≤ 2 ^ J := by
  calc
    (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hJ
theorem contDiff_brInteriorReal {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) : ContDiff ℝ ∞ (brInteriorReal (n := n) δ J) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hzero : ξ = 0
  · subst ξ
    have H := contDiffAt_bochnerRieszSymbol_unit (n := n) hδ (ξ := 0) (by simp)
    apply H.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : Space n) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have hy' : ‖y‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hy
    have harg : 2 ≤ (2 : ℝ) ^ J * (1 - ‖y‖) := by
      nlinarith [two_pow_ge_four hJ, norm_nonneg y]
    have hz : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖y‖)) = 0 :=
      radialPartitionCutoff.zero_of_le_dist (by
        simpa only [radialPartitionCutoff, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ J * (1 - ‖y‖))] using harg)
    simp only [brInteriorReal, hz, sub_zero, mul_one]
  · by_cases hunit : ‖ξ‖ = 1
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hcont : Continuous (fun y : Space n ↦ |(2 : ℝ) ^ J * (1 - ‖y‖)|) := by fun_prop
      have hlt : |(2 : ℝ) ^ J * (1 - ‖ξ‖)| < 1 := by simp [hunit]
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with y hy
      change |(2 : ℝ) ^ J * (1 - ‖y‖)| < 1 at hy
      have ho : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖y‖)) = 1 :=
        radialPartitionCutoff.one_of_mem_closedBall (by
          simpa only [radialPartitionCutoff, mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hy.le)
      simp only [brInteriorReal, ho, sub_self, mul_zero]
    · exact (contDiffAt_bochnerRieszSymbol_unit hδ hunit).mul
        (contDiffAt_const.sub (radialPartitionCutoff.contDiff.contDiffAt.comp ξ
          (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_norm ℝ hzero)))))
theorem hasCompactSupport_brInteriorReal {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    HasCompactSupport (brInteriorReal (n := n) δ J) := by
  apply (isCompact_closedBall (0 : Space n) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro ξ hξ
  simp only [mem_closedBall, dist_zero_right]
  by_contra h
  have hn : 1 < ‖ξ‖ := lt_of_not_ge h
  have hb : 1 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg ξ]
  exact hξ (by simp only [brInteriorReal, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_right hb,
    Real.zero_rpow hδ.ne', zero_mul])
public def brExteriorSymbol {n : ℕ} (δ : ℝ) (χ : Space n → ℂ) (ξ : Space n) : ℂ :=
  χ ξ * ((1 + ‖ξ‖) ^ δ : ℝ)
theorem contDiff_brExteriorSymbol {n : ℕ} (δ : ℝ) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) :
    ContDiff ℝ ∞ (brExteriorSymbol δ χ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hs : ξ ∈ tsupport χ
  · have hξ : ξ ≠ 0 := by intro h; subst ξ; exact hzero hs
    have hpos : 0 < 1 + ‖ξ‖ := by positivity
    exact hχ.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const.add (contDiffAt_norm ℝ hξ)).rpow_const_of_ne hpos.ne'))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
    simp only [brExteriorSymbol, hy, Pi.zero_apply, zero_mul]
theorem hasCompactSupport_brExteriorSymbol {n : ℕ} (δ : ℝ) {χ : Space n → ℂ}
    (hc : HasCompactSupport χ) : HasCompactSupport (brExteriorSymbol δ χ) := hc.mul_right
theorem radialCutoff_support_annulus {n : ℕ} {J : ℕ} (hJ : 2 ≤ J) {ξ : Space n}
    (hξ : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) ≠ 0) :
    1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 := by
  have hm : (2 : ℝ) ^ J * (1 - ‖ξ‖) ∈ Function.support radialPartitionCutoff := hξ
  rw [radialPartitionCutoff.support_eq] at hm
  have ha : |(2 : ℝ) ^ J * (1 - ‖ξ‖)| < 2 := by
    simpa only [radialPartitionCutoff, mem_ball, dist_zero_right, Real.norm_eq_abs] using hm
  have hs := abs_lt.mp ha
  have hpow := two_pow_ge_four hJ
  constructor <;> nlinarith [norm_nonneg ξ]
theorem bochnerRieszSymbol_unit_factor {n : ℕ} (δ : ℝ) (ξ : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ = (1 + ‖ξ‖) ^ δ * (max (1 - ‖ξ‖) 0) ^ δ := by
  have hbase : max (1 - ‖ξ‖ ^ 2) 0 = (1 + ‖ξ‖) * max (1 - ‖ξ‖) 0 := by
    by_cases h : ‖ξ‖ ≤ 1
    · rw [max_eq_left (by nlinarith [norm_nonneg ξ]), max_eq_left (by linarith)]
      ring
    · have hn : 1 < ‖ξ‖ := lt_of_not_ge h
      rw [max_eq_right (by nlinarith [norm_nonneg ξ]), max_eq_right (by linarith), mul_zero]
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, hbase]
  exact Real.mul_rpow (by positivity) (le_max_right _ _)
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.SymbolPartition ===
section
open OAI.Analysis.Fourier.Wave
open Set Metric Filter _root_.MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem exterior_times_radial_cutoff {n : ℕ} (δ : ℝ) {J : ℕ} (hJ : 2 ≤ J)
    {χ : Space n → ℂ} (hχ : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1) (ξ : Space n) :
    brExteriorSymbol δ χ ξ * (((max (1 - ‖ξ‖) 0) ^ δ *
      radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖))) : ℝ) =
      ((OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ * radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖))) : ℝ) := by
  by_cases hz : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) = 0
  · simp only [hz, mul_zero, Complex.ofReal_zero]
  · obtain ⟨hlo, hhi⟩ := radialCutoff_support_annulus hJ hz
    rw [brExteriorSymbol, hχ ξ hlo hhi, one_mul, bochnerRieszSymbol_unit_factor]
    simp only [Complex.ofReal_mul]
    ring
theorem hasSum_bochnerRiesz_symbol_shells {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {J : ℕ} (hJ : 2 ≤ J)
    {χ : Space n → ℂ} (hχ : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1) (ξ : Space n) :
    HasSum (fun j : ℕ ↦ Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brExteriorSymbol δ χ ξ *
      dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖)))
      ((OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ) - (brInteriorReal δ J ξ : ℂ)) := by
  have H := (Complex.hasSum_ofReal.mpr (hasSum_dyadicPower hδ (1 - ‖ξ‖) J)).mul_left
    (brExteriorSymbol δ χ ξ)
  have he : brExteriorSymbol δ χ ξ *
      (((max (1 - ‖ξ‖) 0) ^ δ * radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖))) : ℝ) =
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ) - (brInteriorReal δ J ξ : ℂ) := by
    rw [exterior_times_radial_cutoff δ hJ hχ, brInteriorReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he] at H
  have hfun : (fun j : ℕ => brExteriorSymbol δ χ ξ * ↑((2 ^ (J + j)) ^ (-δ) * positiveDyadicPower δ (2 ^ (J + j) * (1 - ‖ξ‖)))) =
      fun j : ℕ => Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brExteriorSymbol δ χ ξ *
        dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖)) := by
    funext j; rw [dyadicPowerProfile_apply, Complex.ofReal_mul]; ring
  rwa [hfun] at H
theorem bochnerRiesz_symbol_finite_partition {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) {χ : Space n → ℂ}
    (hχ : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1) (N : ℕ) (ξ : Space n) :
    (brInteriorReal δ J ξ : ℂ) +
      ∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brExteriorSymbol δ χ ξ *
        dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖)) =
      (brInteriorReal δ (J + N) ξ : ℂ) := by
  have hs : (∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brExteriorSymbol δ χ ξ *
        dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖))) =
      brExteriorSymbol δ χ ξ *
        ((∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) *
          positiveDyadicPower δ ((2 : ℝ) ^ (J + j) * (1 - ‖ξ‖))) : ℝ) := by
    simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, dyadicPowerProfile_apply]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs, dyadicPower_partial_sum_all hδ]
  rw [mul_sub, Complex.ofReal_sub, mul_sub]
  rw [exterior_times_radial_cutoff δ hJ hχ,
    exterior_times_radial_cutoff δ (show 2 ≤ J + N by omega) hχ]
  simp only [brInteriorReal, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Geometric ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem sum_geometric_shift_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (J N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ (J + j) ≤ (1 - q)⁻¹ := by
  have hpow : ∀ j : ℕ, q ^ j ≤ 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      nlinarith [pow_nonneg hq0 j]
  have hgeom : ∀ k : ℕ, (1 - q) * (∑ j ∈ Finset.range k, q ^ j) = 1 - q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith
  have hb : (∑ j ∈ Finset.range N, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    nlinarith [hgeom N, pow_nonneg hq0 N]
  apply le_trans _ hb
  apply Finset.sum_le_sum
  intro j hj
  rw [pow_add]
  nlinarith [pow_nonneg hq0 j, hpow J]
theorem dyadic_rpow_product {δ σ : ℝ} (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (-δ) * ((2 : ℝ) ^ j) ^ σ = ((2 : ℝ) ^ (σ - δ)) ^ j := by
  rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    show (j : ℝ) * (-δ + σ) = (σ - δ) * j by ring,
    Real.rpow_mul_natCast (by norm_num)]
theorem sum_dyadic_rpow_product_le {δ σ : ℝ} (h : σ < δ) (J N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (J + j)) ^ (-δ) * ((2 : ℝ) ^ (J + j)) ^ σ ≤
      (1 - (2 : ℝ) ^ (σ - δ))⁻¹ := by
  simp_rw [dyadic_rpow_product]
  exact sum_geometric_shift_le (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) J N
theorem dyadic_rpow_sum_constant_pos {δ σ : ℝ} (h : σ < δ) :
    0 < (1 - (2 : ℝ) ^ (σ - δ))⁻¹ :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.FiniteNorm ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem finite_dyadic_eLpNorm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a : X → ℂ) (T : ℕ → X → ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {A B δ σ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hgap : σ < δ)
    (J N : ℕ) (F : ℝ≥0∞) (ha : eLpNorm a p μ ≤ ENNReal.ofReal B * F)
    (hT : ∀ j, eLpNorm (T j) p μ ≤
      ENNReal.ofReal (A * (((2 : ℝ) ^ (J + j)) ^ (-δ) * ((2 : ℝ) ^ (J + j)) ^ σ)) * F)
    (ha_m : AEStronglyMeasurable a μ)
    (hTm : ∀ j, AEStronglyMeasurable (T j) μ) :
    eLpNorm (fun x ↦ a x + ∑ j ∈ Finset.range N, T j x) p μ ≤
      ENNReal.ofReal (B + A * (1 - (2 : ℝ) ^ (σ - δ))⁻¹) * F := by
  let w (j : ℕ) : ℝ := ((2 : ℝ) ^ (J + j)) ^ (-δ) * ((2 : ℝ) ^ (J + j)) ^ σ
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have hs : eLpNorm (fun x ↦ ∑ j ∈ Finset.range N, T j x) p μ ≤
      ∑ j ∈ Finset.range N, eLpNorm (T j) p μ := by
    have he : (∑ j ∈ Finset.range N, T j) = fun x ↦ ∑ j ∈ Finset.range N, T j x := by
      funext x
      simp only [Finset.sum_apply]
    rw [← he]
    exact eLpNorm_sum_le (fun j _ ↦ hTm j) hp
  have hsum : (∑ j ∈ Finset.range N, eLpNorm (T j) p μ) ≤
      ENNReal.ofReal (A * (1 - (2 : ℝ) ^ (σ - δ))⁻¹) * F := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (A * w j) * F :=
        Finset.sum_le_sum (fun j _ ↦ hT j)
      _ = ENNReal.ofReal (A * (∑ j ∈ Finset.range N, w j)) * F := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg hA (hw j)),
          ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (sum_dyadic_rpow_product_le hgap J N) hA)) le_rfl
  calc
    _ ≤ eLpNorm a p μ + eLpNorm (fun x ↦ ∑ j ∈ Finset.range N, T j x) p μ := eLpNorm_add_le ha_m ((Finset.aestronglyMeasurable_sum (Finset.range N) fun j _ ↦ hTm j).congr (Filter.Eventually.of_forall fun x => Finset.sum_apply x (Finset.range N) T)) hp
    _ ≤ ENNReal.ofReal B * F + ENNReal.ofReal (A * (1 - (2 : ℝ) ^ (σ - δ))⁻¹) * F :=
      add_le_add ha (hs.trans hsum)
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add hB (mul_nonneg hA (dyadic_rpow_sum_constant_pos hgap).le)]
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Basic ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open FourierTransform
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem bochnerRieszSymbol_nonneg {n : ℕ} (δ R : ℝ) (ξ : Space n) :
    0 ≤ OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ R ξ :=
  Real.rpow_nonneg (le_max_right _ _) _
theorem bochnerRieszSymbol_le_one {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (ξ : Space n) : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ R ξ ≤ 1 := by
  apply Real.rpow_le_one (le_max_right _ _) _ hδ
  exact max_le (by nlinarith [sq_nonneg (‖ξ‖ / R)]) zero_le_one
theorem continuous_bochnerRieszSymbol {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) : Continuous (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) δ R) := by
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol
  exact (Real.continuous_rpow_const hδ).comp (by fun_prop)
public def bochnerRieszCyclesSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℂ :=
  OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ R ((2 * Real.pi) • ξ)
theorem measurable_bochnerRieszCyclesSymbol {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) : AEStronglyMeasurable (bochnerRieszCyclesSymbol (n := n) δ R) volume := by
  apply Continuous.aestronglyMeasurable
  exact Complex.continuous_ofReal.comp
    ((continuous_bochnerRieszSymbol hδ R).comp (by fun_prop))
theorem norm_bochnerRieszCyclesSymbol_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (ξ : Space n) : ‖bochnerRieszCyclesSymbol δ R ξ‖ ≤ 1 := by
  rw [bochnerRieszCyclesSymbol, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bochnerRieszSymbol_nonneg _ _ _)]
  exact bochnerRieszSymbol_le_one hδ _ _
public def bochnerRieszL2 {n : ℕ} (δ R : ℝ) (hδ : 0 ≤ δ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) : OAI.Analysis.Fourier.Wave.WaveL2 n :=
  OAI.Analysis.Fourier.Wave.fourierMultiplierL2 (bochnerRieszCyclesSymbol δ R) f
    (OAI.Analysis.Fourier.Wave.memLp_mul_bounded_symbol _ (measurable_bochnerRieszCyclesSymbol hδ R) 1
      (Filter.Eventually.of_forall (norm_bochnerRieszCyclesSymbol_le hδ R))
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))
theorem norm_bochnerRieszL2_le {n : ℕ} (δ R : ℝ) (hδ : 0 ≤ δ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    ‖bochnerRieszL2 δ R hδ f‖ ≤ ‖f‖ := by
  simpa only [bochnerRieszL2, one_mul] using OAI.Analysis.Fourier.Wave.norm_fourierMultiplierL2_le
    (bochnerRieszCyclesSymbol δ R) f (measurable_bochnerRieszCyclesSymbol hδ R)
    1 zero_le_one (Filter.Eventually.of_forall (norm_bochnerRieszCyclesSymbol_le hδ R))
theorem bochnerRiesz_eq_fourierInv {n : ℕ} (δ R : ℝ) (f : Space n → ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f =
      𝓕⁻ (fun ξ ↦ bochnerRieszCyclesSymbol δ R ξ * 𝓕 f ξ) := by
  funext x
  rw [OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz, OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply congrArg (fun g : Space n → ℂ ↦ 𝓕⁻ g x)
  funext ξ
  simp only [OAI.Analysis.Fourier.Wave.angularFourier_scaled, bochnerRieszCyclesSymbol, Complex.real_smul]
theorem integrable_bochnerRieszSymbol_mul {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (g : Space n → ℂ) (hg : Integrable g) :
    Integrable (fun ξ ↦ bochnerRieszCyclesSymbol δ R ξ * g ξ) := by
  apply hg.norm.mono'
  · exact (measurable_bochnerRieszCyclesSymbol hδ R).mul hg.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      simpa only [norm_mul, one_mul] using
        mul_le_mul_of_nonneg_right (norm_bochnerRieszCyclesSymbol_le hδ R ξ) (norm_nonneg (g ξ))
theorem bochnerRieszL2_schwartz_coe {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (fun x ↦ bochnerRieszL2 δ R hδ (f.toLp 2) x) =ᵐ[volume] OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f := by
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2) = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  let hm := OAI.Analysis.Fourier.Wave.memLp_mul_bounded_symbol (bochnerRieszCyclesSymbol δ R)
    (measurable_bochnerRieszCyclesSymbol hδ R) 1
    (Filter.Eventually.of_forall (norm_bochnerRieszCyclesSymbol_le hδ R))
    ((Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2))
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hm.toLp _
  have hcoe : (g : Space n → ℂ) =ᵐ[volume]
      fun ξ ↦ bochnerRieszCyclesSymbol δ R ξ * (𝓕 f) ξ := by
    filter_upwards [hm.coeFn_toLp, (𝓕 f).coeFn_toLp 2 volume] with ξ h₁ h₂
    dsimp only [g]
    rw [h₁, hF, h₂]
  have hg : Integrable (g : Space n → ℂ) :=
    (integrable_bochnerRieszSymbol_mul hδ R (⇑(𝓕 f : SchwartzMap (Space n) ℂ))
      (𝓕 f).integrable).congr hcoe.symm
  have hInv := OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg
  have heq : bochnerRieszL2 δ R hδ (f.toLp 2) =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm g := rfl
  rw [heq, bochnerRiesz_eq_fourierInv]
  filter_upwards [hInv] with x hx
  rw [hx, Real.fourierInv_congr_ae hcoe x]
  simp only [SchwartzMap.fourier_coe]
theorem bochnerRiesz_L2 {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (R : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) 2 ∧
    eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) 2 volume ≤ eLpNorm f 2 volume := by
  let u : OAI.Analysis.Fourier.Wave.WaveL2 n := bochnerRieszL2 δ R hδ (f.toLp 2 volume)
  have hcoe : (u : Space n → ℂ) =ᵐ[volume] OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f :=
    bochnerRieszL2_schwartz_coe (n := n) (δ := δ) hδ R f
  constructor
  · have hmem : MemLp (u : Space n → ℂ) 2 := Lp.memLp u
    exact hmem.ae_eq hcoe
  · have hnorm : ‖u‖ ≤ ‖(f.toLp 2 volume : OAI.Analysis.Fourier.Wave.WaveL2 n)‖ := by
      exact norm_bochnerRieszL2_le (n := n) δ R hδ (f.toLp 2 volume)
    have henorm := ENNReal.ofReal_le_ofReal hnorm
    rw [ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def] at henorm
    rw [← eLpNorm_congr_ae hcoe]
    exact henorm.trans_eq (eLpNorm_congr_ae (f.coeFn_toLp 2 volume))
theorem enorm_bochnerRiesz_le_maximal {n : ℕ} (δ : ℝ) {R : ℝ} (hR : 0 < R)
    (f : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f x‖ₑ ≤ OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszMaximal δ f x :=
  le_iSup_of_le R (le_iSup_of_le hR le_rfl)
theorem bochnerRiesz_bound_of_maximal {n : ℕ} {p : ℝ≥0∞} {δ R C : ℝ}
    (hR : 0 < R) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) volume)
    (hmax : MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszMaximal δ f) p)
    (hbound : eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszMaximal δ f) p volume ≤
      ENNReal.ofReal C * eLpNorm f p volume) :
    MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p ∧
    eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have hdom : ∀ᵐ x ∂volume,
      ‖OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f x‖ₑ ≤ ‖OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszMaximal δ f x‖ₑ :=
    Filter.Eventually.of_forall (enorm_bochnerRiesz_le_maximal δ hR f)
  exact ⟨⟨hf, (eLpNorm_mono_enorm_ae hdom).trans_lt hmax.eLpNorm_lt_top⟩, (eLpNorm_mono_enorm_ae hdom).trans hbound⟩
theorem bochnerRieszIndex_of_two_le {n : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) = OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := by
  have hp0 : 0 < p := by linarith
  have hinv : 1 / p ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) hp
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le]
  rw [← one_div p]
  rw [abs_of_nonpos (sub_nonpos.mpr hinv)]
  have heq : (n : ℝ) * -(1 / p - 1 / 2) - 1 / 2 = ((n : ℝ) - 1) / 2 - n / p := by ring
  rw [heq, max_comm]
theorem maximalBochnerRiesz_implies_uniform_ge_two (hmax : OAI.Analysis.Fourier.BochnerRiesz.MaximalBochnerRieszConjecture)
    (n : ℕ) (hn : 2 ≤ n) (p δ : ℝ) (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hCf⟩ := hmax n hn p δ hp hδ
  refine ⟨C, hC, fun R hR f ↦ ?_⟩
  have hδ0 : 0 ≤ δ := (le_max_left 0 _).trans hδ.le
  have hm := (bochnerRiesz_L2 hδ0 R f).1.aestronglyMeasurable
  exact bochnerRiesz_bound_of_maximal hR f hm (hCf f).1 (hCf f).2
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.SmoothFactor ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem fourierInv_mul_smooth_eq_convolution {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hb : Integrable b) :
    𝓕⁻ (fun ξ ↦ a ξ * b ξ) = OAI.Analysis.Fourier.WavePackets.complexConvolution (𝓕⁻ a) (𝓕⁻ b) volume := by
  let aS : SchwartzMap (Space n) ℂ := hc.toSchwartzMap ha
  let k : SchwartzMap (Space n) ℂ := 𝓕⁻ aS
  have hk : (k : Space n → ℂ) = 𝓕⁻ a := SchwartzMap.fourierInv_coe aS
  have hFk : 𝓕 (k : Space n → ℂ) = a := by
    change (⇑(𝓕 k : SchwartzMap (Space n) ℂ)) = a
    rw [show 𝓕 k = aS from fourier_fourierInv_eq aS]
    rfl
  funext x
  have H := (OAI.Analysis.Fourier.SquareFunction.inverseFourier_smul_eq_convolve hb k.integrable x).2
  rw [hFk] at H
  simpa only [OAI.Analysis.Fourier.SquareFunction.convolveKernel, OAI.Analysis.Fourier.WavePackets.complexConvolution, smul_eq_mul, hk] using H
theorem eLpNorm_fourierInv_mul_smooth_le {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hb : Integrable b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (𝓕⁻ (fun ξ ↦ a ξ * b ξ)) p volume ≤
      eLpNorm (𝓕⁻ a) 1 volume * eLpNorm (𝓕⁻ b) p volume := by
  rw [fourierInv_mul_smooth_eq_convolution ha hc hb]
  exact OAI.Analysis.Fourier.WavePackets.eLpNorm_complexConvolution_le
    (continuous_fourierInv_of_integrable (ha.continuous.integrable_of_hasCompactSupport hc)).aestronglyMeasurable
    (continuous_fourierInv_of_integrable hb).aestronglyMeasurable hp hpt
theorem eLpNorm_fourierInv_dilated_smooth_factor_le {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {h : ℝ} (hh : 0 < h)
    (hb : Integrable b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (𝓕⁻ (fun ξ ↦ a (h • ((2 * Real.pi) • ξ)) * b ξ)) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume * eLpNorm (𝓕⁻ b) p volume := by
  have ham : ContDiff ℝ ∞ (fun ξ : Space n ↦ a (h • ((2 * Real.pi) • ξ))) := by fun_prop
  have hcm : HasCompactSupport (fun ξ : Space n ↦ a (h • ((2 * Real.pi) • ξ))) :=
    (hc.comp_smul hh.ne').comp_smul (by positivity)
  have H := eLpNorm_fourierInv_mul_smooth_le ham hcm hb hp hpt
  have he : (𝓕⁻ (fun ξ : Space n ↦ a (h • ((2 * Real.pi) • ξ)))) =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (h • ξ)) := by
    funext x
    rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  rw [he, eLpNorm_angularInverse_dilate_one (ha.continuous.integrable_of_hasCompactSupport hc) hh] at H
  exact H
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Shell.Operator ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem integrable_dilatedShellSymbol {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ : Space n ↦ φ (Λ - ρ * ‖ξ‖) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  apply integrable_mul_of_bounded_left
    (show AEStronglyMeasurable (fun ξ : Space n ↦ φ (Λ - ρ * ‖ξ‖)) (volume : Measure (Space n)) from
      (φ.continuous.comp (continuous_const.sub (continuous_const.mul continuous_norm))).aestronglyMeasurable)
    (show 0 ≤ SchwartzMap.seminorm ℝ 0 0 φ from by positivity)
    (fun ξ ↦ SchwartzMap.norm_le_seminorm ℝ φ _)
    (𝓕 f).integrable
theorem continuous_dilatedShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Continuous (dilatedShellCycles φ Λ ρ f) :=
  continuous_fourierInv_of_integrable (integrable_dilatedShellSymbol φ Λ ρ f)
theorem eLpNorm_dilatedShellCycles_le_maximal {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (dilatedShellCycles φ Λ ρ f) p volume ≤
      eLpNorm (maximalShellCycles φ Λ f) p volume := by
  apply eLpNorm_mono_enorm
  intro x
  rw [enorm_eq_self]
  exact le_iSup_of_le ⟨ρ, hρ⟩ le_rfl
theorem eLpNorm_smooth_dilatedShell_le {n : ℕ} {a : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (𝓕⁻ (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ) *
      (φ (Λ - ρ * ‖ξ‖) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ))) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume * eLpNorm (maximalShellCycles φ Λ f) p volume := by
  have H := eLpNorm_fourierInv_dilated_smooth_factor_le ha hc (show (0 : ℝ) < 1 by norm_num)
    (integrable_dilatedShellSymbol φ Λ ρ f) hp hpt
  simp only [one_smul] at H
  exact H.trans (mul_le_mul' le_rfl (eLpNorm_dilatedShellCycles_le_maximal φ Λ hρ f p))
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.SymbolLimit ===
section
open OAI.Analysis.Fourier.Wave
open Set Metric Filter _root_.MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem bochnerRieszSymbol_unit_mem_Icc {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ξ : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ ∈ Icc (0 : ℝ) 1 := by
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, mem_Icc]
  have h0 : 0 ≤ max (1 - ‖ξ‖ ^ 2) 0 := le_max_right _ _
  have h1 : max (1 - ‖ξ‖ ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)
  exact ⟨Real.rpow_nonneg h0 _, Real.rpow_le_one h0 h1 hδ⟩
theorem brInteriorReal_mem_Icc {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (J : ℕ) (ξ : Space n) :
    brInteriorReal δ J ξ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := bochnerRieszSymbol_unit_mem_Icc hδ ξ
  have hc0 : 0 ≤ radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) := radialPartitionCutoff.nonneg
  have hc1 : radialPartitionCutoff ((2 : ℝ) ^ J * (1 - ‖ξ‖)) ≤ 1 := radialPartitionCutoff.le_one
  constructor
  · exact mul_nonneg h0 (sub_nonneg.mpr hc1)
  · dsimp only [brInteriorReal]
    nlinarith
theorem eventually_brInteriorReal_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) (ξ : Space n) :
    ∀ᶠ N : ℕ in atTop, brInteriorReal δ (J + N) ξ = OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ := by
  by_cases hunit : ‖ξ‖ = 1
  · exact Eventually.of_forall (fun N ↦ by
      simp only [brInteriorReal, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, hunit, one_pow, sub_self,
        max_self, Real.zero_rpow hδ.ne', zero_mul])
  · have hs : 0 < |1 - ‖ξ‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hunit))
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 / |1 - ‖ξ‖|) (by norm_num : (1 : ℝ) < 2)
    filter_upwards [eventually_ge_atTop M] with N hN
    have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (J + N) := pow_le_pow_right₀ (by norm_num) (by omega)
    have harg : 2 ≤ |(2 : ℝ) ^ (J + N) * (1 - ‖ξ‖)| := by
      rw [abs_mul, abs_of_pos (pow_pos (by norm_num) _)]
      exact ((div_lt_iff₀ hs).mp hM).le.trans (mul_le_mul_of_nonneg_right hpow hs.le)
    have hz : radialPartitionCutoff ((2 : ℝ) ^ (J + N) * (1 - ‖ξ‖)) = 0 :=
      radialPartitionCutoff.zero_of_le_dist (by
        simpa only [radialPartitionCutoff, dist_zero_right, Real.norm_eq_abs] using harg)
    simp only [brInteriorReal, hz, sub_zero, mul_one]
theorem tendsto_brInteriorReal {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) (ξ : Space n) :
    Tendsto (fun N : ℕ ↦ brInteriorReal δ (J + N) ξ) atTop (𝓝 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_brInteriorReal_eq hδ J ξ] with N hN
  exact hN.symm
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.OperatorPartition ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Filter
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def brInteriorSymbol {n : ℕ} (δ : ℝ) (J : ℕ) (ξ : Space n) : ℂ :=
  brInteriorReal δ J ξ
theorem contDiff_brInteriorSymbol {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {J : ℕ} (hJ : 2 ≤ J) :
    ContDiff ℝ ∞ (brInteriorSymbol (n := n) δ J) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_brInteriorReal hδ hJ)
theorem hasCompactSupport_brInteriorSymbol {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    HasCompactSupport (brInteriorSymbol (n := n) δ J) := by
  have he : tsupport (brInteriorSymbol (n := n) δ J) = tsupport (brInteriorReal (n := n) δ J) := by
    apply congrArg (closure : Set (Space n) → Set (Space n))
    ext ξ
    simp [Function.mem_support, brInteriorSymbol]
  unfold HasCompactSupport
  rw [he]
  exact hasCompactSupport_brInteriorReal hδ J
theorem integrable_smooth_cycles_mul {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hb : Integrable b) :
    Integrable (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ) * b ξ) := by
  let aS : SchwartzMap (Space n) ℂ := hc.toSchwartzMap ha
  apply integrable_mul_of_bounded_left
    (show AEStronglyMeasurable (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ)) (volume : Measure (Space n)) from
      (show Continuous (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ)) from by fun_prop).aestronglyMeasurable)
    (show 0 ≤ SchwartzMap.seminorm ℝ 0 0 aS from by positivity)
    (fun ξ ↦ SchwartzMap.norm_le_seminorm ℝ aS _) hb
public def brInteriorCycles {n : ℕ} (δ : ℝ) (J : ℕ) (f : SchwartzMap (Space n) ℂ) : Space n → ℂ :=
  𝓕⁻ (fun ξ : Space n ↦ brInteriorSymbol δ J ((2 * Real.pi) • ξ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ)
public def brShellPacket {n : ℕ} (δ : ℝ) (χ : Space n → ℂ) (j : ℕ)
    (f : SchwartzMap (Space n) ℂ) : Space n → ℂ :=
  𝓕⁻ (fun ξ : Space n ↦ brExteriorSymbol δ χ ((2 * Real.pi) • ξ) *
    (dyadicPowerProfile δ ((2 : ℝ) ^ j - (2 * Real.pi * (2 : ℝ) ^ j) * ‖ξ‖) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ))
theorem bochnerRiesz_unit_fourierInv {n : ℕ} (δ : ℝ) (f : SchwartzMap (Space n) ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f = 𝓕⁻ (fun ξ : Space n ↦
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ((2 * Real.pi) • ξ) : ℂ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  funext x
  rw [OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz, OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  filter_upwards [] with ξ
  rw [Complex.real_smul, OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  rfl
theorem brInteriorCycles_finite_partition {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : 0 ∉ tsupport χ)
    (hone : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1)
    (N : ℕ) (f : SchwartzMap (Space n) ℂ) :
    brInteriorCycles δ (J + N) f = fun x ↦ brInteriorCycles δ J f x +
      ∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brShellPacket δ χ (J + j) f x := by
  have ha := contDiff_brExteriorSymbol δ hχ hzero
  have hca := hasCompactSupport_brExteriorSymbol δ hc
  let b (j : ℕ) (ξ : Space n) : ℂ := brExteriorSymbol δ χ ((2 * Real.pi) • ξ) *
    (dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) - (2 * Real.pi * (2 : ℝ) ^ (J + j)) * ‖ξ‖) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ)
  have hb (j : ℕ) : Integrable (b j) :=
    integrable_smooth_cycles_mul ha hca (integrable_dilatedShellSymbol _ _ _ f)
  have he : (fun ξ : Space n ↦ brInteriorSymbol δ (J + N) ((2 * Real.pi) • ξ) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ) = fun ξ ↦
      brInteriorSymbol δ J ((2 * Real.pi) • ξ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ +
        ∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * b j ξ := by
    funext ξ
    rw [brInteriorSymbol, ← bochnerRiesz_symbol_finite_partition hδ hJ hone N]
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [show (2 : ℝ) ^ (J + j) * (1 - 2 * Real.pi * ‖ξ‖) =
      (2 : ℝ) ^ (J + j) - (2 * Real.pi * (2 : ℝ) ^ (J + j)) * ‖ξ‖ by ring]
    ring
  change 𝓕⁻ _ = _
  rw [he, fourierInv_add_integrable
    (integrable_smooth_cycles_mul (contDiff_brInteriorSymbol hδ hJ)
      (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 f).integrable)
    (integrable_finsetSum _ (fun j _ ↦ (hb j).const_mul _)),
    fourierInv_finset_sum _ _ (fun j _ ↦ (hb j).const_mul _)]
  simp_rw [fourierInv_const_mul]
  rfl
theorem continuous_brInteriorCycles {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f : SchwartzMap (Space n) ℂ) :
    Continuous (brInteriorCycles δ J f) :=
  continuous_fourierInv_of_integrable (integrable_smooth_cycles_mul
    (contDiff_brInteriorSymbol hδ hJ) (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 f).integrable)
theorem continuous_bochnerRiesz_schwartz {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (f : SchwartzMap (Space n) ℂ) : Continuous (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) := by
  rw [bochnerRiesz_eq_fourierInv]
  exact continuous_fourierInv_of_integrable (integrable_bochnerRieszSymbol_mul hδ R
    (⇑(𝓕 f : SchwartzMap (Space n) ℂ)) (𝓕 f).integrable)
theorem tendsto_brInteriorCycles {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦ brInteriorCycles δ (J + N) f x) atTop (𝓝 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x)) := by
  rw [bochnerRiesz_unit_fourierInv]
  refine tendsto_fourierInv_bounded_symbols
    (m := fun N ξ ↦ brInteriorSymbol δ (J + N) ((2 * Real.pi) • ξ))
    (C := 1) ?_ ?_ (𝓕 f).integrable ?_ x
  · intro N
    apply Continuous.aestronglyMeasurable
    exact (contDiff_brInteriorSymbol hδ (show 2 ≤ J + N by omega)).continuous.comp
      (show Continuous (fun ξ : Space n ↦ (2 * Real.pi) • ξ) from by fun_prop)
  · intro N ξ
    rw [brInteriorSymbol, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (brInteriorReal_mem_Icc hδ.le (J + N) _).1]
    exact (brInteriorReal_mem_Icc hδ.le (J + N) _).2
  · intro ξ
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_brInteriorReal hδ J ((2 * Real.pi) • ξ))
theorem eLpNorm_brInteriorCycles_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (brInteriorCycles δ J f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (brInteriorSymbol (n := n) δ J)) 1 volume * eLpNorm f p volume := by
  have H := eLpNorm_frequencyHalfWave_zero_le
    (contDiff_brInteriorSymbol hδ hJ).continuous (hasCompactSupport_brInteriorSymbol hδ J)
    (show (0 : ℝ) < 1 by norm_num) f.integrable hp hpt
  rw [frequencyHalfWave_zero_eq_fourierInv] at H
  rw [← SchwartzMap.fourier_coe] at H
  simpa only [one_smul, brInteriorCycles, SchwartzMap.fourier_coe] using H
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.PacketNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_weighted_brShellPacket_le {n : ℕ} {δ σ C K : ℝ}
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hzero : 0 ∉ tsupport χ) (hK : 0 ≤ K) (_ : 0 ≤ C)
    (hkernel : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (brExteriorSymbol δ χ)) 1 volume ≤ ENNReal.ofReal K)
    (j : ℕ) (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hshell : eLpNorm (maximalShellCycles (dyadicPowerProfile δ) ((2 : ℝ) ^ j) f) p volume ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ σ) * eLpNorm f p volume) :
    eLpNorm (fun x ↦ Complex.ofReal (((2 : ℝ) ^ j) ^ (-δ)) * brShellPacket δ χ j f x) p volume ≤
      ENNReal.ofReal ((K * C) * (((2 : ℝ) ^ j) ^ (-δ) * ((2 : ℝ) ^ j) ^ σ)) * eLpNorm f p volume := by
  have H := eLpNorm_smooth_dilatedShell_le (contDiff_brExteriorSymbol δ hχ hzero)
    (hasCompactSupport_brExteriorSymbol δ hc) (dyadicPowerProfile δ) ((2 : ℝ) ^ j)
    (show 0 < 2 * Real.pi * (2 : ℝ) ^ j by positivity) f hp hpt
  have H' : eLpNorm (brShellPacket δ χ j f) p volume ≤
      ENNReal.ofReal K * (ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ σ) * eLpNorm f p volume) :=
    H.trans (mul_le_mul' hkernel hshell)
  change eLpNorm ((Complex.ofReal (((2 : ℝ) ^ j) ^ (-δ))) • brShellPacket δ χ j f) p volume ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ j) ^ (-δ))]
  apply (mul_le_mul' le_rfl H').trans_eq
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring
theorem exists_angularInverse_kernel_bound {n : ℕ} {a : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ K : ℝ, 0 < K ∧ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume ≤ ENNReal.ofReal K := by
  let D := eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume
  have hD : D ≠ ⊤ := (memLp_one_iff_integrable.mpr (integrable_angularInverse_cutoff ha hc)).eLpNorm_ne_top
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  calc
    D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Pairing ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem schwartz_fourierInv_apply_eq_fourier_neg {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) : (𝓕⁻ f) ξ = (𝓕 f) (-ξ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  exact congrFun (SchwartzMap.fourier_coe f).symm (-ξ)
theorem even_multiplier_integral_pairing {n : ℕ} {m : Space n → ℂ}
    (heven : ∀ ξ, m (-ξ) = m ξ) (f g : SchwartzMap (Space n) ℂ)
    (hf : Integrable (fun ξ ↦ m ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ))
    (hg : Integrable (fun ξ ↦ m ξ * (𝓕 g : SchwartzMap (Space n) ℂ) ξ)) :
    (∫ x, g x * 𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) x) =
      ∫ x, f x * 𝓕⁻ (fun ξ ↦ m ξ * (𝓕 g : SchwartzMap (Space n) ℂ) ξ) x := by
  rw [← OAI.Analysis.Fourier.Wave.inverseFourier_integral_pairing _ hf g, ← OAI.Analysis.Fourier.Wave.inverseFourier_integral_pairing _ hg f]
  rw [← integral_neg_eq_self (fun ξ : Space n ↦ (𝓕⁻ g : SchwartzMap (Space n) ℂ) ξ *
    (m ξ * (𝓕 f : SchwartzMap (Space n) ℂ) ξ)) volume]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [heven, schwartz_fourierInv_apply_eq_fourier_neg, neg_neg,
    schwartz_fourierInv_apply_eq_fourier_neg]
  ring
theorem even_brInteriorSymbol {n : ℕ} (δ : ℝ) (J : ℕ) (ξ : Space n) :
    brInteriorSymbol δ J (-ξ) = brInteriorSymbol δ J ξ := by
  simp only [brInteriorSymbol, brInteriorReal, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, norm_neg]
theorem brInteriorCycles_integral_pairing {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f g : SchwartzMap (Space n) ℂ) :
    (∫ x, g x * brInteriorCycles δ J f x) = ∫ x, f x * brInteriorCycles δ J g x := by
  apply even_multiplier_integral_pairing
    (fun ξ ↦ by rw [smul_neg, even_brInteriorSymbol]) f g
  · exact integrable_smooth_cycles_mul (contDiff_brInteriorSymbol hδ hJ)
      (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 f).integrable
  · exact integrable_smooth_cycles_mul (contDiff_brInteriorSymbol hδ hJ)
      (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 g).integrable
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.DualityPartner ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def complexDualityPartner (p : ℝ) (z : ℂ) : ℂ := ‖z‖ ^ (p - 2) • star z
theorem measurable_complexDualityPartner (p : ℝ) : Measurable (complexDualityPartner p) := by
  unfold complexDualityPartner
  fun_prop
theorem norm_complexDualityPartner {p : ℝ} (hp : 1 < p) (z : ℂ) :
    ‖complexDualityPartner p z‖ = ‖z‖ ^ (p - 1) := by
  by_cases hz : z = 0
  · simp [complexDualityPartner, hz, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    _ = ‖z‖ ^ (p - 2) * ‖z‖ := by
      simp only [complexDualityPartner, norm_smul, norm_star, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    _ = ‖z‖ ^ (p - 2) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ‖z‖ ^ (p - 1) := by rw [← Real.rpow_add hn]; congr 1 ; ring
theorem complexDualityPartner_mul {p : ℝ} (hp : 1 < p) (z : ℂ) :
    complexDualityPartner p z * z = Complex.ofReal (‖z‖ ^ p) := by
  by_cases hz : z = 0
  · simp [complexDualityPartner, hz, Real.zero_rpow (by linarith : p ≠ 0)]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [complexDualityPartner, Complex.real_smul, mul_assoc]
  change Complex.ofReal (‖z‖ ^ (p - 2)) * (star z * z) = _
  rw [show star z * z = Complex.ofReal (‖z‖ ^ 2) by simpa using Complex.conj_mul' z,
    ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hn]
  congr 1
  norm_num
theorem aestronglyMeasurable_complexDualityPartner {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) (p : ℝ) :
    AEStronglyMeasurable (fun x ↦ complexDualityPartner p (f x)) μ :=
  ((measurable_complexDualityPartner p).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
theorem eLpNorm_complexDualityPartner {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun x ↦ complexDualityPartner p (f x)) (ENNReal.ofReal (p / (p - 1))) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ (p - 1) := by
  have he : ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by linarith)]
  rw [← he, ← eLpNorm_norm_rpow f (show 0 < p - 1 by linarith)]
  rw [← eLpNorm_norm (fun x ↦ complexDualityPartner p (f x))]
  congr 1
  funext x
  exact norm_complexDualityPartner hp (f x)
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.DualityNorm ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem enorm_integral_mul_le_eLpNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ‖∫ x, f x * g x ∂μ‖ₑ ≤ eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  calc
    _ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := lintegral_congr fun x ↦ enorm_mul _ _
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ^ (1 / q) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.enorm hg.enorm
    _ = _ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hpq.pos.le, ENNReal.toReal_ofReal hpq.symm.pos.le]
theorem enorm_integral_complexDualityPartner {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {f : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ‖∫ x, complexDualityPartner p (f x) * f x ∂μ‖ₑ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  have hi : Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hf.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  simp_rw [complexDualityPartner_mul hp]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x ↦ by positivity))]
  rw [eLpNorm_rpow_eq_lintegral hp0 hf.aestronglyMeasurable]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
theorem eLpNorm_le_of_integral_mul_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {f : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) {A : ℝ≥0∞}
    (hbound : ∀ g : X → ℂ, MemLp g (ENNReal.ofReal (p / (p - 1))) μ →
      ‖∫ x, g x * f x ∂μ‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ A := by
  by_cases hAt : A = ⊤
  · simp [hAt]
  let N := eLpNorm f (ENNReal.ofReal p) μ
  have hNt : N ≠ ⊤ := hf.eLpNorm_lt_top.ne
  by_cases hN0 : N = 0
  · change N ≤ A
    simp [hN0]
  have hNpos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  have hpartner : MemLp (fun x ↦ complexDualityPartner p (f x))
      (ENNReal.ofReal (p / (p - 1))) μ := by
    refine ⟨aestronglyMeasurable_complexDualityPartner hf.aestronglyMeasurable p, ?_⟩
    rw [eLpNorm_complexDualityPartner μ hf.aestronglyMeasurable hp]
    exact (ENNReal.rpow_ne_top_of_nonneg (by linarith) hf.eLpNorm_lt_top.ne).lt_top
  have H := hbound (fun x ↦ complexDualityPartner p (f x)) hpartner
  rw [enorm_integral_complexDualityPartner μ hp hf,
    eLpNorm_complexDualityPartner μ hf.aestronglyMeasurable hp] at H
  change N ^ p ≤ A * N ^ (p - 1) at H
  have Hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hAt (ENNReal.rpow_ne_top_of_nonneg (by linarith) hNt)) H
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at Hr
  have he : N.toReal ^ p = N.toReal * N.toReal ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [he] at Hr
  have Hfinal : N.toReal ≤ A.toReal := by
    by_contra h
    have Hpos := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (Real.rpow_pos_of_pos hNpos (p - 1))
    nlinarith
  exact (ENNReal.toReal_le_toReal hNt hAt).mp Hfinal
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.SchwartzDuality ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_le_of_schwartz_pairing {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Space n → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) {A : ℝ≥0∞}
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      ‖∫ x, g x * f x‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ A := by
  by_cases hAt : A = ⊤
  · simp [hAt]
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have := hpq.symm.ennrealOfReal
  have hq1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (Real.holderConjugate_iff.mp hpq.symm).1.le
  apply eLpNorm_le_of_integral_mul_bound volume hp hf
  intro g hg
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η, hη, hηbound⟩ := OAI.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := A + eLpNorm f (ENNReal.ofReal p) volume) (ENNReal.add_ne_top.mpr ⟨hAt, hf.eLpNorm_lt_top.ne⟩) hε
  obtain ⟨u, hu⟩ := OAI.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hq1 ENNReal.ofReal_ne_top hg hη
  have hnormu : eLpNorm u (ENNReal.ofReal (p / (p - 1))) volume ≤
      eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume + ENNReal.ofReal η := by
    have he : (u : Space n → ℂ) = g - (g - (u : Space n → ℂ)) := by ext x; simp
    rw [he]
    exact (eLpNorm_sub_le hg.aestronglyMeasurable (hg.aestronglyMeasurable.sub u.continuous.aestronglyMeasurable) hq1).trans (add_le_add le_rfl hu)
  have hui : Integrable (fun x ↦ u x * f x) :=
    (u.memLp (ENNReal.ofReal (p / (p - 1))) volume).integrable_mul hf
  have hri : Integrable (fun x ↦ (g - (u : Space n → ℂ)) x * f x) :=
    (hg.sub (u.memLp (ENNReal.ofReal (p / (p - 1))) volume)).integrable_mul hf
  have he : (∫ x, g x * f x) =
      (∫ x, u x * f x) + ∫ x, (g - (u : Space n → ℂ)) x * f x := by
    rw [← integral_add hui hri]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Pi.sub_apply]
    ring
  calc
    _ = ‖(∫ x, u x * f x) + ∫ x, (g - (u : Space n → ℂ)) x * f x‖ₑ := congrArg (fun z : ℂ ↦ ‖z‖ₑ) he
    _ ≤ ‖∫ x, u x * f x‖ₑ + ‖∫ x, (g - (u : Space n → ℂ)) x * f x‖ₑ := enorm_add_le _ _
    _ ≤ A * eLpNorm u (ENNReal.ofReal (p / (p - 1))) volume +
        eLpNorm (g - (u : Space n → ℂ)) (ENNReal.ofReal (p / (p - 1))) volume *
          eLpNorm f (ENNReal.ofReal p) volume :=
      add_le_add (hbound u) (enorm_integral_mul_le_eLpNorm volume
        (hg.aestronglyMeasurable.sub u.continuous.aestronglyMeasurable) hf.aestronglyMeasurable hpq.symm)
    _ ≤ A * (eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume + ENNReal.ofReal η) +
        ENNReal.ofReal η * eLpNorm f (ENNReal.ofReal p) volume :=
      add_le_add (mul_le_mul' le_rfl hnormu) (mul_le_mul' hu le_rfl)
    _ = A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume +
        (A + eLpNorm f (ENNReal.ofReal p) volume) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl hηbound
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.DualBound ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem brInteriorCycles_dual_bound {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) {p : ℝ} (hp : 1 < p) {C : ℝ}
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (brInteriorCycles δ J g) (ENNReal.ofReal (p / (p - 1))) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume)
    (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (brInteriorCycles δ J f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨K, hK, hkernel⟩ := exists_angularInverse_kernel_bound
    (contDiff_brInteriorSymbol hδ hJ) (hasCompactSupport_brInteriorSymbol hδ J)
  have hfp : MemLp (brInteriorCycles δ J f) (ENNReal.ofReal p) volume := by
    have H := (eLpNorm_brInteriorCycles_le hδ hJ f hp1 ENNReal.ofReal_ne_top).trans
      (mul_le_mul' hkernel le_rfl)
    exact ⟨(continuous_brInteriorCycles hδ hJ f).aestronglyMeasurable, H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩
  apply eLpNorm_le_of_schwartz_pairing hp hfp
  intro g
  rw [brInteriorCycles_integral_pairing hδ hJ f g]
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  calc
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        eLpNorm (brInteriorCycles δ J g) (ENNReal.ofReal (p / (p - 1))) volume :=
      enorm_integral_mul_le_eLpNorm volume f.continuous.aestronglyMeasurable
        (continuous_brInteriorCycles hδ hJ g).aestronglyMeasurable hpq
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :=
      mul_le_mul' le_rfl (hbound g)
    _ = _ := by ring
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.InteriorUniform ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem localSmoothing_brInteriorCycles_uniform (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ J : ℕ, 2 ≤ J ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (brInteriorCycles δ (J + N) f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδ
  let ε : ℝ := (δ - OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hgap : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε < δ := by dsimp [ε]; linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨χ, hχ, hc, hzero, hone, _⟩ := exists_annular_cutoff (n := n)
    (a := 1 / 4) (b := 1 / 2) (c := 2) (d := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, L, hL, hmax⟩ := localSmoothing_maximalShellCycles hls hn
    (dyadicPowerProfile δ) (hasCompactSupport_dyadicPowerProfile δ) hp hε
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 2)
  let J : ℕ := J₀ + 2
  have hJ : 2 ≤ J := by dsimp [J]; omega
  have hlarge (j : ℕ) : L ≤ (2 : ℝ) ^ (J + j) := by
    exact hJ₀.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [J]; omega))
  obtain ⟨K, hK, hkernel⟩ := exists_angularInverse_kernel_bound
    (contDiff_brExteriorSymbol δ hχ hzero) (hasCompactSupport_brExteriorSymbol δ hc)
  obtain ⟨B, hB, hinterior⟩ := exists_angularInverse_kernel_bound
    (contDiff_brInteriorSymbol hδ0 hJ) (hasCompactSupport_brInteriorSymbol hδ0 J)
  let G : ℝ := (1 - (2 : ℝ) ^ ((OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - δ))⁻¹
  have hG : 0 < G := dyadic_rpow_sum_constant_pos hgap
  refine ⟨J, hJ, B + (K * C₀) * G, by positivity, ?_⟩
  intro N f
  rw [brInteriorCycles_finite_partition hδ0 hJ hχ hc hzero hone N f]
  apply finite_dyadic_eLpNorm_bound volume (brInteriorCycles δ J f)
    (fun j x ↦ Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brShellPacket δ χ (J + j) f x)
    hp1 (mul_nonneg hK.le hC₀.le) hB.le hgap J N (eLpNorm f (ENNReal.ofReal p) volume)
  · exact (eLpNorm_brInteriorCycles_le hδ0 hJ f hp1 ENNReal.ofReal_ne_top).trans
      (mul_le_mul' hinterior le_rfl)
  · intro j
    exact eLpNorm_weighted_brShellPacket_le hχ hc hzero hK.le hC₀.le hkernel
      (J + j) f hp1 ENNReal.ofReal_ne_top (hmax _ (hlarge j) f).2
  · exact (continuous_brInteriorCycles hδ0 hJ f).aestronglyMeasurable
  · intro j
    exact (continuous_const.mul (continuous_fourierInv_of_integrable
      (integrable_smooth_cycles_mul (contDiff_brExteriorSymbol δ hχ hzero)
        (hasCompactSupport_brExteriorSymbol δ hc) (integrable_dilatedShellSymbol _ _ _ f)))).aestronglyMeasurable
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.RadiusDilation ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem bochnerRiesz_eq_frequencyHalfWave {n : ℕ} (δ : ℝ) {R : ℝ} (hR : 0 < R)
    (f : Space n → ℂ) : OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ : Space n ↦ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ)) R⁻¹ 0 f := by
  funext x
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    div_one, Complex.real_smul]
  rw [div_eq_mul_inv, mul_comm ‖ξ‖ R⁻¹]
theorem bochnerRiesz_unit_schwartzDilate {n : ℕ} (δ : ℝ) {R : ℝ} (hR : 0 < R)
    (f : SchwartzMap (Space n) ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 (schwartzDilate R⁻¹ (inv_ne_zero hR.ne') f) =
      fun x ↦ OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f (R⁻¹ • x) := by
  rw [bochnerRiesz_eq_frequencyHalfWave δ (show (0 : ℝ) < 1 by norm_num),
    bochnerRiesz_eq_frequencyHalfWave δ hR]
  funext x
  change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave _ (1 : ℝ)⁻¹ 0 (fun y ↦ f (R⁻¹ • y)) x = _
  rw [frequencyHalfWave_zero_dilate _ _ _ (inv_pos.mpr hR)]
  simp only [inv_one, one_mul]
theorem bochnerRiesz_uniform_radius_of_unit {n : ℕ} {δ : ℝ} {p : ℝ≥0∞} {C : ℝ}
    (hunit : ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume)
    {R : ℝ} (hR : 0 < R) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have H := hunit (schwartzDilate R⁻¹ (inv_ne_zero hR.ne') f)
  rw [bochnerRiesz_unit_schwartzDilate δ hR f,
    eLpNorm_dilate_enormed _ _ (inv_pos.mpr hR),
    eLpNorm_schwartzDilate f p (inv_pos.mpr hR)] at H
  let D : ℝ≥0∞ := ENNReal.ofReal (((R⁻¹) ^ n)⁻¹) ^ (1 / p.toReal)
  have hD0 : D ≠ 0 := by dsimp [D]; positivity
  have hDt : D ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · positivity
    · exact ENNReal.ofReal_ne_top
  change D * _ ≤ ENNReal.ofReal C * (D * _) at H
  have H' := mul_le_mul' (le_refl D⁻¹) H
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul,
    show D⁻¹ * ENNReal.ofReal C * D = ENNReal.ofReal C from by
      rw [mul_right_comm, ENNReal.inv_mul_cancel hD0 hDt, one_mul]] using H'
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.UnitBound ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem localSmoothing_bochnerRiesz_unit (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδ
  let ε : ℝ := (δ - OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hgap : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε < δ := by dsimp [ε]; linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  obtain ⟨χ, hχ, hc, hzero, hone, _⟩ := exists_annular_cutoff (n := n)
    (a := 1 / 4) (b := 1 / 2) (c := 2) (d := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, L, hL, hmax⟩ := localSmoothing_maximalShellCycles hls hn
    (dyadicPowerProfile δ) (hasCompactSupport_dyadicPowerProfile δ) hp hε
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 2)
  let J : ℕ := J₀ + 2
  have hJ : 2 ≤ J := by dsimp [J]; omega
  have hlarge (j : ℕ) : L ≤ (2 : ℝ) ^ (J + j) := by
    exact hJ₀.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [J]; omega))
  obtain ⟨K, hK, hkernel⟩ := exists_angularInverse_kernel_bound
    (contDiff_brExteriorSymbol δ hχ hzero) (hasCompactSupport_brExteriorSymbol δ hc)
  obtain ⟨B, hB, hinterior⟩ := exists_angularInverse_kernel_bound
    (contDiff_brInteriorSymbol hδ0 hJ) (hasCompactSupport_brInteriorSymbol hδ0 J)
  let G : ℝ := (1 - (2 : ℝ) ^ ((OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) - δ))⁻¹
  have hG : 0 < G := dyadic_rpow_sum_constant_pos hgap
  refine ⟨B + (K * C₀) * G, by positivity, ?_⟩
  intro f
  have hfinite (N : ℕ) : eLpNorm (brInteriorCycles δ (J + N) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (B + (K * C₀) * G) * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [brInteriorCycles_finite_partition hδ0 hJ hχ hc hzero hone N f]
    apply finite_dyadic_eLpNorm_bound volume (brInteriorCycles δ J f)
      (fun j x ↦ Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brShellPacket δ χ (J + j) f x)
      hp1 (mul_nonneg hK.le hC₀.le) hB.le hgap J N (eLpNorm f (ENNReal.ofReal p) volume)
    · exact (eLpNorm_brInteriorCycles_le hδ0 hJ f hp1 ENNReal.ofReal_ne_top).trans
        (mul_le_mul' hinterior le_rfl)
    · intro j
      exact eLpNorm_weighted_brShellPacket_le hχ hc hzero hK.le hC₀.le hkernel
        (J + j) f hp1 ENNReal.ofReal_ne_top (hmax _ (hlarge j) f).2
    · exact (continuous_brInteriorCycles hδ0 hJ f).aestronglyMeasurable
    · intro j
      exact (continuous_const.mul (continuous_fourierInv_of_integrable
        (integrable_smooth_cycles_mul (contDiff_brExteriorSymbol δ hχ hzero)
          (hasCompactSupport_brExteriorSymbol δ hc) (integrable_dilatedShellSymbol _ _ _ f)))).aestronglyMeasurable
  have H : eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (B + (K * C₀) * G) * eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_le_of_tendsto_pointwise volume
      (fun N ↦ (continuous_brInteriorCycles hδ0 (show 2 ≤ J + N by omega) f).aestronglyMeasurable)
      (continuous_bochnerRiesz_schwartz hδ0.le 1 f).aestronglyMeasurable
      (tendsto_brInteriorCycles hδ0 hJ f) (by linarith) hfinite
  exact ⟨⟨(continuous_bochnerRiesz_schwartz hδ0.le 1 f).aestronglyMeasurable, H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.StrictRange ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem localSmoothing_bochnerRiesz_ge_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 2 ≤ p) (hδ : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hunit⟩ := localSmoothing_bochnerRiesz_unit hls hn hp hδ
  refine ⟨C, hC, ?_⟩
  intro R hR f
  have H := bochnerRiesz_uniform_radius_of_unit (fun g ↦ (hunit g).2) hR f
  exact ⟨⟨(continuous_bochnerRiesz_schwartz (lt_of_le_of_lt (le_max_left _ _) hδ).le R f).aestronglyMeasurable, H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩
theorem bochnerRieszIndex_ofReal_ge_two (n : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) = OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := by
  have hp0 : 0 ≤ p := by linarith
  have hi : p⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0, abs_of_nonpos (by linarith), max_comm 0]
  congr 1
  ring
theorem localSmoothing_bochnerRiesz_strict_ge_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ⊤) {δ : ℝ}
    (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have hpR : 2 ≤ p.toReal := by
    have H := ENNReal.toReal_mono hpt hp
    norm_num at H
    exact H
  have he : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have hδR : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p.toReal < δ := by
    rw [← bochnerRieszIndex_ofReal_ge_two n hpR, he]
    exact hδ
  simpa only [he] using localSmoothing_bochnerRiesz_ge_two hls hn hpR hδR
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.LowerRange ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem bochnerRieszIndex_ofReal_le_two (n : ℕ) {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) = OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hi : 1 / 2 ≤ p⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hp0 hp2
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hqi : (p / (p - 1))⁻¹ = 1 - p⁻¹ := by
    have H := (Real.holderConjugate_iff.mp hpq).2
    linarith
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, abs_of_nonneg (by linarith), max_comm 0]
  rw [show (n : ℝ) / (p / (p - 1)) = (n : ℝ) * (1 - p⁻¹) by rw [div_eq_mul_inv, hqi]]
  congr 1
  ring
theorem localSmoothing_bochnerRiesz_le_two (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p) < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hq2 : 2 ≤ p / (p - 1) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hδq : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n (p / (p - 1)) < δ := by
    rwa [← bochnerRieszIndex_ofReal_le_two n hp hp2]
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_left _ _) hδq
  obtain ⟨J, hJ, C, hC, hpartial⟩ := localSmoothing_brInteriorCycles_uniform hls hn hq2 hδq
  have hunit (f : SchwartzMap (Space n) ℂ) :
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
    apply eLpNorm_le_of_tendsto_pointwise volume
      (fun N ↦ (continuous_brInteriorCycles hδ0 (show 2 ≤ J + N by omega) f).aestronglyMeasurable)
      (continuous_bochnerRiesz_schwartz hδ0.le 1 f).aestronglyMeasurable
      (tendsto_brInteriorCycles hδ0 hJ f) (by linarith)
    intro N
    exact brInteriorCycles_dual_bound hδ0 (by omega) hp (hpartial N) f
  refine ⟨C, hC, ?_⟩
  intro R hR f
  have H := bochnerRiesz_uniform_radius_of_unit hunit hR f
  exact ⟨⟨(continuous_bochnerRiesz_schwartz hδ0.le R f).aestronglyMeasurable, H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩
theorem localSmoothing_bochnerRiesz_strict_finite (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {δ : ℝ}
    (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ∧
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  by_cases hp2 : 2 ≤ p
  · exact localSmoothing_bochnerRiesz_strict_ge_two hls hn hp2 hpt hδ
  have he : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt
  have hpR : 1 < p.toReal := by
    by_contra h
    have H := ENNReal.ofReal_le_ofReal (le_of_not_gt h)
    rw [he, ENNReal.ofReal_one] at H
    exact (not_le_of_gt hp) H
  have hpR2 : p.toReal ≤ 2 := by
    have H := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (le_of_not_ge hp2)
    simpa using H
  have hδR : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal p.toReal) < δ := by simpa only [he] using hδ
  simpa only [he] using localSmoothing_bochnerRiesz_le_two hls hn hpR hpR2 hδR
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.PositivePower ===
section
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
public def positivePower (p x : ℝ) : ℝ := (max x 0) ^ p
theorem continuous_positivePower {p : ℝ} (hp : 0 ≤ p) : Continuous (positivePower p) := by
  exact (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hp)
theorem hasDerivAt_positivePower_of_ne {p x : ℝ} (hp : 1 < p) (hx : x ≠ 0) :
    HasDerivAt (positivePower p) (p * positivePower (p - 1) x) x := by
  rcases lt_or_gt_of_ne hx with hn | hn
  · have H : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (p * positivePower (p - 1) x) x := by
      simpa only [positivePower, max_eq_right hn.le, Real.zero_rpow (by linarith : p - 1 ≠ 0),
        mul_zero] using hasDerivAt_const x (0 : ℝ)
    apply H.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp only [positivePower, max_eq_right (le_of_lt hy), Real.zero_rpow (by linarith : p ≠ 0)]
  · have H : HasDerivAt (fun y : ℝ => y ^ p) (p * positivePower (p - 1) x) x := by
      simpa only [positivePower, max_eq_left hn.le] using
        (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx))
    apply H.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hn] with y hy
    simp only [positivePower, max_eq_left (le_of_lt hy)]
theorem hasDerivAt_positivePower {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (positivePower p) (p * positivePower (p - 1) x) x := by
  by_cases hx : x = 0
  · subst x
    apply hasDerivAt_of_hasDerivAt_of_ne (fun y hy => hasDerivAt_positivePower_of_ne hp hy)
    · exact (continuous_positivePower (by linarith)).continuousAt
    · exact (continuous_const.mul (continuous_positivePower (by linarith))).continuousAt
  · exact hasDerivAt_positivePower_of_ne hp hx
theorem contDiff_positivePower {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (positivePower p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_positivePower hp x).differentiableAt, ?_⟩
  have hd : deriv (positivePower p) = fun x => p * positivePower (p - 1) x :=
    funext (fun x => (hasDerivAt_positivePower hp x).deriv)
  rw [hd]
  exact continuous_const.mul (continuous_positivePower (by linarith))
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BRWeight ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Metric Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem bochnerRieszSymbol_unit_eq_positivePower {n : ℕ} (p : ℝ) (x : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 x = positivePower p (1 - ‖x‖ ^ 2) := by
  simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, positivePower, div_one]
theorem bochnerRieszSymbol_unit_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    {x : Space n} (hx : 1 ≤ ‖x‖) : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 x = 0 := by
  rw [bochnerRieszSymbol_unit_eq_positivePower]
  have hbase : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
  simp only [positivePower, max_eq_right hbase, Real.zero_rpow hp.ne']
theorem hasCompactSupport_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 0 < p) :
    HasCompactSupport (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 1)
  intro x hx
  apply bochnerRieszSymbol_unit_zero hp
  have h : 1 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  exact h.le
theorem integrable_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 0 < p) :
    Integrable (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1) :=
  (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1).integrable_of_hasCompactSupport
    (hasCompactSupport_bochnerRieszSymbol_unit hp)
theorem contDiff_one_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (n := n) p 1) := by
  have hs : ContDiff ℝ 1 (fun x : Space n => (1 : ℝ) - ‖x‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have H := (contDiff_positivePower hp).comp hs
  simpa only [Function.comp_def, ← bochnerRieszSymbol_unit_eq_positivePower] using H
theorem hasFDerivAt_bochnerRieszSymbol_unit {n : ℕ} {p : ℝ} (hp : 1 < p)
    (x : Space n) :
    HasFDerivAt (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1)
      ((-2 * p * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p - 1) 1 x) • innerSL ℝ x) x := by
  have H := (hasDerivAt_positivePower hp (1 - ‖x‖ ^ 2)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1)
  have hfun : (positivePower p ∘ fun y : Space n => 1 - ‖y‖ ^ 2) =
      OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 :=
    funext fun y => (bochnerRieszSymbol_unit_eq_positivePower p y).symm
  have hval : ((-2 * p * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p - 1) 1 x) • innerSL ℝ x) =
      (p * positivePower (p - 1) (1 - ‖x‖ ^ 2)) • -(2 • innerSL ℝ x) := by
    ext v
    simp only [smul_apply, smul_eq_mul, neg_apply, ← bochnerRieszSymbol_unit_eq_positivePower]
    ring
  rw [hfun, ← hval] at H
  exact H
theorem fderiv_bochnerRieszSymbol_unit_apply {n : ℕ} {p : ℝ} (hp : 1 < p)
    (x v : Space n) :
    fderiv ℝ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x v =
      -2 * p * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p - 1) 1 x * inner ℝ x v := by
  rw [(hasFDerivAt_bochnerRieszSymbol_unit hp x).fderiv]
  rfl
theorem bochnerRieszSymbol_succ {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1 x =
      (1 - ‖x‖ ^ 2) * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 x := by
  by_cases hx : ‖x‖ < 1
  · have hbase : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, div_one, max_eq_left hbase.le,
      Real.rpow_add hbase, Real.rpow_one]
    ring
  · rw [bochnerRieszSymbol_unit_zero (by linarith : 0 < p + 1) (le_of_not_gt hx),
      bochnerRieszSymbol_unit_zero hp (le_of_not_gt hx), mul_zero]
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Curve ===
section
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
public def radialTransverseCurve (r t : ℝ) : ℝ := Real.sqrt (r ^ 2 + t ^ 2)
theorem radialTransverseCurve_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < radialTransverseCurve r t := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])
theorem radialTransverseCurve_zero {r : ℝ} (hr : 0 < r) :
    radialTransverseCurve r 0 = r := by
  simp only [radialTransverseCurve, sq, zero_mul, add_zero, Real.sqrt_mul_self hr.le]
theorem hasDerivAt_radialTransverseCurve {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (radialTransverseCurve r) (t / radialTransverseCurve r t) t := by
  have H := (((hasDerivAt_id t).pow 2).const_add (r ^ 2)).sqrt
    (by nlinarith [sq_nonneg t] : r ^ 2 + t ^ 2 ≠ 0)
  unfold radialTransverseCurve
  convert H using 1
  · rfl
  · change t / Real.sqrt (r ^ 2 + t ^ 2) =
      (2 : ℝ) * t ^ (2 - 1 : ℕ) * 1 / (2 * Real.sqrt (r ^ 2 + t ^ 2))
    norm_num
    ring
theorem hasDerivAt_radialTransverseSlope {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t / radialTransverseCurve r t) (1 / r) 0 := by
  have H := (hasDerivAt_id (0 : ℝ)).div (hasDerivAt_radialTransverseCurve hr 0)
    (radialTransverseCurve_pos hr 0).ne'
  change HasDerivAt (fun t => t / radialTransverseCurve r t)
    ((1 * radialTransverseCurve r 0 - 0 * (0 / radialTransverseCurve r 0)) /
      radialTransverseCurve r 0 ^ 2) 0 at H
  convert H using 1
  rw [radialTransverseCurve_zero hr]
  field_simp
  ; ring
theorem hasDerivAt_radialTransverseSecond {r h : ℝ} {g : ℝ → ℝ}
    (hr : 0 < r) (hg : HasDerivAt g h r) :
    HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
      (g r / r) 0 := by
  have hq : HasDerivAt (radialTransverseCurve r) 0 0 := by
    simpa only [zero_div] using hasDerivAt_radialTransverseCurve hr 0
  have hgq : HasDerivAt (fun t => g (radialTransverseCurve r t)) 0 0 := by
    have hg' : HasDerivAt g h (radialTransverseCurve r 0) := by
      simpa only [radialTransverseCurve_zero hr] using hg
    have H := hg'.comp 0 hq
    simpa only [radialTransverseCurve_zero hr, mul_zero, Function.comp_def] using H
  have H := hgq.mul (hasDerivAt_radialTransverseSlope hr)
  change HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
    (0 * (0 / radialTransverseCurve r 0) + g (radialTransverseCurve r 0) * (1 / r)) 0 at H
  simpa only [zero_mul, add_zero, zero_div, radialTransverseCurve_zero hr,
    zero_add, mul_one_div] using H
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Sphere.Measure ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped Pointwise ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem sphereMeasure_apply_cone {n : ℕ} {s : Set (Space n)} (hs : MeasurableSet s) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n s = (n : ℝ≥0∞) *
      volume (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space n) 1)) := by
  have he : (Subtype.val : sphere (0 : Space n) 1 → Space n) ''
      ((Subtype.val : sphere (0 : Space n) 1 → Space n) ⁻¹' s) =
      s ∩ sphere (0 : Space n) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨x, hxS⟩, hx, rfl⟩
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' _ (hs.preimage measurable_subtype_coe), he]
  simp [Space]
theorem volume_preimage_orthogonal {n : ℕ} (e : Space n ≃ₗᵢ[ℝ] Space n)
    (s : Set (Space n)) : volume (e ⁻¹' s) = volume s := by
  calc
    _ = (Measure.map e volume) s := (e.toHomeomorph.measurableEmbedding.map_apply _ _).symm
    _ = _ := congrArg (fun μ : Measure (Space n) => μ s) e.measurePreserving.map_eq
theorem orthogonal_preimage_cone {n : ℕ} (e : Space n ≃ₗᵢ[ℝ] Space n)
    (s : Set (Space n)) :
    Ioo (0 : ℝ) 1 • ((e ⁻¹' s) ∩ sphere (0 : Space n) 1) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (s ∩ sphere (0 : Space n) 1)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, hy, rfl⟩
    refine ⟨r, hr, e y, ⟨hy.1, ?_⟩, ?_⟩
    · simpa only [mem_sphere, dist_zero_right, e.norm_map] using hy.2
    · simp only [map_smul]
  · rintro ⟨r, hr, y, hy, he⟩
    refine ⟨r, hr, e.symm y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [mem_preimage, e.apply_symm_apply] using hy.1
    · simpa only [mem_sphere, dist_zero_right, e.symm.norm_map] using hy.2
    · apply e.injective
      simpa only [map_smul, e.apply_symm_apply] using he
theorem measurePreserving_sphere_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving e (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  refine ⟨e.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs,
    sphereMeasure_apply_cone (hs.preimage e.continuous.measurable),
    orthogonal_preimage_cone, volume_preimage_orthogonal, sphereMeasure_apply_cone hs]
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Basic ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public instance sphereMeasure_isFinite (n : ℕ) : IsFiniteMeasure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  infer_instance
theorem norm_spherical_character {n : ℕ} (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))‖ = 1 := by
  simp [Complex.norm_exp]
theorem norm_spherical_integrand {n : ℕ} (g : Space n → ℂ) (x ω : Space n) :
    ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ = ‖g ω‖ := by
  rw [norm_mul, norm_spherical_character, one_mul]
theorem spherical_integrand_integrable {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω)
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply hg.norm.mono'
  · have hchar : Continuous (fun ω : Space n ↦
        Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ))) := by fun_prop
    exact hchar.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact Eventually.of_forall fun ω ↦ (norm_spherical_integrand g x ω).le
theorem norm_sphericalExtension_le {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  calc
    ‖∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤
      ∫ ω, ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        norm_integral_le_integral_norm _
    _ = ∫ ω, ‖g ω‖ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by simp only [norm_spherical_integrand]
theorem continuous_sphericalExtension {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) : Continuous (OAI.Analysis.Fourier.Restriction.sphericalExtension g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖g ω‖)
  · exact Eventually.of_forall fun z ↦ (spherical_integrand_integrable hg z).aestronglyMeasurable
  · exact Eventually.of_forall fun z ↦
      Eventually.of_forall fun ω ↦ (norm_spherical_integrand g z ω).le
  · exact hg.norm
  · exact Eventually.of_forall fun ω ↦ Continuous.tendsto (by fun_prop) x
theorem enorm_sphericalExtension_le {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ≤ ∫⁻ ω, ‖g ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  calc
    ‖∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ₑ ≤
      ∫⁻ ω, ‖Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ ω, ‖g ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      congr 1
      funext ω
      simp only [← ofReal_norm, norm_spherical_integrand]
theorem sphericalExtension_L1_Linfty {n : ℕ} {g : Space n → ℂ}
    (hg : MemLp g 1 (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    MemLp (OAI.Analysis.Fourier.Restriction.sphericalExtension g) ∞ ∧
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) ∞ volume ≤ eLpNorm g 1 (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := memLp_one_iff_integrable.mp hg
  have hm := (continuous_sphericalExtension hgi).aestronglyMeasurable (μ := volume)
  have hb : eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) ∞ volume ≤ eLpNorm g 1 (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    rw [eLpNorm_exponent_top, eLpNorm_one_eq_lintegral_enorm]
    exact eLpNormEssSup_le_of_ae_enorm_bound
      (Eventually.of_forall (enorm_sphericalExtension_le g))
  exact ⟨⟨hm, hb.trans_lt hg.eLpNorm_lt_top⟩, hb⟩
theorem sphericalExtension_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Space n → ℂ) (hg : ∀ i ∈ s, Integrable (g i) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ ∑ i ∈ s, g i ω) x = ∑ i ∈ s, OAI.Analysis.Fourier.Restriction.sphericalExtension (g i) x := by
  simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, Finset.mul_sum]
  exact integral_finsetSum s fun i hi ↦ spherical_integrand_integrable (hg i hi) x
theorem sphericalExtension_const_mul {n : ℕ} (c : ℂ) (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ c * g ω) x = c * OAI.Analysis.Fourier.Restriction.sphericalExtension g x := by
  unfold OAI.Analysis.Fourier.Restriction.sphericalExtension
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ by ring
theorem integral_norm_rpow_le_of_eLpNorm_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℂ} {g : β → ℂ}
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) ν)
    (hbound : eLpNorm g (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ) :
    (∫ y, ‖g y‖ ^ q ∂ν) ≤ C ^ q * (∫ x, ‖f x‖ ^ p ∂μ) ^ (q / p) := by
  have hg_eq : (eLpNorm g (ENNReal.ofReal q) ν).toReal = (∫ y, ‖g y‖ ^ q ∂ν) ^ (1 / q) := by
    have hi : Integrable (fun y ↦ ‖g y‖ ^ q) ν := by
      simpa only [ENNReal.toReal_ofReal hq.le] using
        hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq.le]
    have hlint : ∫⁻ y, ‖g y‖ₑ ^ q ∂ν = ENNReal.ofReal (∫ y, ‖g y‖ ^ q ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y ↦ by positivity)]
      exact lintegral_congr fun y ↦ by rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  have hf_eq : (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
    have hi : Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
      simpa only [ENNReal.toReal_ofReal hp.le] using
        hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    have hlint : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦ by positivity)]
      exact lintegral_congr fun x ↦ by rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  have hr := (ENNReal.toReal_le_toReal hg.eLpNorm_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne)).mpr hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hr
  have hpower := Real.rpow_le_rpow ENNReal.toReal_nonneg hr hq.le
  rw [Real.mul_rpow hC ENNReal.toReal_nonneg, hg_eq, hf_eq] at hpower
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hq.ne', Real.rpow_one,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hpower
  simpa only [one_div_mul_eq_div] using hpower
theorem small_phase_integral_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (θ : α → ℝ) (hθ : Measurable θ)
    (hsmall : ∀ᵐ a ∂μ, |θ a| ≤ 1 / 4) :
    μ.real Set.univ / 2 ≤ ‖∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ‖ := by
  have hn (a : α) : ‖Complex.exp (Complex.I * (θ a : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  have hi : Integrable (fun a ↦ Complex.exp (Complex.I * (θ a : ℂ))) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((Complex.measurable_ofReal.comp hθ).const_mul Complex.I).cexp.aestronglyMeasurable
    · exact Eventually.of_forall fun a ↦ (hn a).le
  have hre : ∀ᵐ a ∂μ, (1 / 2 : ℝ) ≤
      (Complex.exp (Complex.I * (θ a : ℂ))).re := by
    filter_upwards [hsmall] with a ha
    have habs := abs_le.mp ha
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ a)
    have hr : (Complex.exp (Complex.I * (θ a : ℂ))).re = Real.cos (θ a) := by
      simp [Complex.exp_re]
    rw [hr]
    nlinarith
  calc
    μ.real Set.univ / 2 = ∫ _ : α, (1 / 2 : ℝ) ∂μ := by
      simp [integral_const, smul_eq_mul, div_eq_mul_inv]
    _ ≤ ∫ a, (Complex.exp (Complex.I * (θ a : ℂ))).re ∂μ :=
      integral_mono_ae (integrable_const _) hi.re hre
    _ = (∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ).re := integral_re hi
    _ ≤ ‖∫ a, Complex.exp (Complex.I * (θ a : ℂ)) ∂μ‖ := Complex.re_le_norm _
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Geometry ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace OAI.MeasureTheory.Kakeya
theorem isOpen_tube {n : ℕ} (δ : ℝ) (ω x : Space n) : IsOpen (OAI.MeasureTheory.Kakeya.tube δ ω x) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
theorem measurableSet_tube {n : ℕ} (δ : ℝ) (ω x : Space n) :
    MeasurableSet (OAI.MeasureTheory.Kakeya.tube δ ω x) := (isOpen_tube δ ω x).measurableSet
theorem mem_tube_iff {n : ℕ} {δ : ℝ} {ω x y : Space n} :
    y ∈ OAI.MeasureTheory.Kakeya.tube δ ω x ↔
      ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), dist y (x + t • ω) < δ := by
  simp [OAI.MeasureTheory.Kakeya.tube, Metric.mem_ball]
theorem center_ball_subset_tube {n : ℕ} (δ : ℝ) (ω x : Space n) :
    Metric.ball x δ ⊆ OAI.MeasureTheory.Kakeya.tube δ ω x := by
  intro y hy
  apply mem_tube_iff.mpr
  exact ⟨0, by norm_num, by simpa using hy⟩
theorem unitSegment_subset_tube {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ω x : Space n) :
    OAI.MeasureTheory.Kakeya.unitSegment ω x ⊆ OAI.MeasureTheory.Kakeya.tube δ ω x := by
  rintro y ⟨t, ht, rfl⟩
  exact mem_tube_iff.mpr ⟨t, ht, by simpa using hδ⟩
theorem tube_mono {n : ℕ} {δ η : ℝ} (hδη : δ ≤ η) (ω x : Space n) :
    OAI.MeasureTheory.Kakeya.tube δ ω x ⊆ OAI.MeasureTheory.Kakeya.tube η ω x := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  exact mem_tube_iff.mpr ⟨t, ht, hyt.trans_le hδη⟩
theorem corresponding_segment_points_close {n : ℕ} {η t : ℝ} {ω v x : Space n}
    (ht : t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2)) (hωv : dist ω v ≤ η) :
    dist (x + t • ω) (x + t • v) ≤ η / 2 := by
  rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have ht' : |t| ≤ 1 / 2 := abs_le.mpr ht
  have hnorm : ‖ω - v‖ ≤ η := by simpa only [dist_eq_norm] using hωv
  calc
    |t| * ‖ω - v‖ ≤ (1 / 2) * ‖ω - v‖ :=
      mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
    _ ≤ (1 / 2) * η := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = η / 2 := by ring
theorem tube_direction_inclusion {n : ℕ} {δ η : ℝ} {ω v x : Space n}
    (hωv : dist ω v ≤ η) : OAI.MeasureTheory.Kakeya.tube δ ω x ⊆ OAI.MeasureTheory.Kakeya.tube (δ + η / 2) v x := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  apply mem_tube_iff.mpr
  refine ⟨t, ht, ?_⟩
  calc
    dist y (x + t • v) ≤ dist y (x + t • ω) + dist (x + t • ω) (x + t • v) :=
      dist_triangle _ _ _
    _ < δ + η / 2 := add_lt_add_of_lt_of_le hyt (corresponding_segment_points_close ht hωv)
theorem tube_direction_inclusion_double {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {ω v x : Space n} (hωv : dist ω v ≤ δ) : OAI.MeasureTheory.Kakeya.tube δ ω x ⊆ OAI.MeasureTheory.Kakeya.tube (2 * δ) v x :=
  (tube_direction_inclusion hωv).trans (tube_mono (by linarith) _ _)
theorem tube_subset_ball {n : ℕ} (δ : ℝ) (ω x : Space n) :
    OAI.MeasureTheory.Kakeya.tube δ ω x ⊆ Metric.ball x (δ + ‖ω‖ / 2) := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  have hp : dist (x + t • ω) x ≤ ‖ω‖ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hta : |t| ≤ 1 / 2 := abs_le.mpr ht
    nlinarith [mul_le_mul_of_nonneg_right hta (norm_nonneg ω)]
  exact lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add_of_lt_of_le hyt hp)
theorem volume_tube_lt_top {n : ℕ} (δ : ℝ) (ω x : Space n) :
    volume (OAI.MeasureTheory.Kakeya.tube δ ω x) < ∞ :=
  (measure_mono (tube_subset_ball δ ω x)).trans_lt measure_ball_lt_top
theorem volume_tube_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ω x : Space n) :
    0 < volume (OAI.MeasureTheory.Kakeya.tube δ ω x) :=
  (Metric.measure_ball_pos volume x hδ).trans_le (measure_mono (center_ball_subset_tube δ ω x))
theorem one_le_kakeyaMaximal_indicator {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {A : Set (Space n)} {ω x : Space n} (hA : OAI.MeasureTheory.Kakeya.tube δ ω x ⊆ A) :
    1 ≤ OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω := by
  have hi : (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
      volume (OAI.MeasureTheory.Kakeya.tube δ ω x) := by
    calc
      (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
          ∫⁻ _y in OAI.MeasureTheory.Kakeya.tube δ ω x, (1 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_tube δ ω x)] with y hy
        simp [Set.indicator_of_mem (hA hy)]
      _ = _ := by simp
  have hq : (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) /
      volume (OAI.MeasureTheory.Kakeya.tube δ ω x) = 1 := by
    rw [hi, ENNReal.div_self (ne_of_gt (volume_tube_pos hδ ω x)) (volume_tube_lt_top δ ω x).ne]
  exact hq.symm.le.trans (le_iSup (fun x ↦
    (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x)) x)
theorem sphere_phase_identity {n : ℕ} {ω v : Space n} (hω : ‖ω‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ v (ω - v) = -(‖ω - v‖ ^ 2) / 2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have h := norm_sub_sq_real ω v
  rw [hω, hv] at h
  rw [hv]
  nlinarith [real_inner_comm ω v]
theorem cap_packet_phase_bound {n : ℕ} {δ c t : ℝ} {ω v z : Space n}
    (hδ : 0 < δ) (hc : 0 ≤ c) (hω : ‖ω‖ = 1) (hv : ‖v‖ = 1)
    (ht : |t| ≤ 1 / 2) (hz : ‖z‖ ≤ 2 * δ) (hcap : ‖ω - v‖ ≤ c * δ) :
    |inner ℝ (t • v + z) (ω - v) / δ ^ 2| ≤ c ^ 2 / 4 + 2 * c := by
  have hq := norm_nonneg (ω - v)
  have hq2 : ‖ω - v‖ ^ 2 ≤ (c * δ) ^ 2 := sq_le_sq₀ hq (mul_nonneg hc hδ.le) |>.mpr hcap
  have hqmul : δ * ‖ω - v‖ ≤ c * δ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcap hδ.le]
  rw [abs_div, abs_of_pos (sq_pos_of_pos hδ)]
  apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
  calc
    |inner ℝ (t • v + z) (ω - v)| ≤
      |inner ℝ (t • v) (ω - v)| + |inner ℝ z (ω - v)| := by
        rw [inner_add_left]
        exact abs_add_le _ _
    _ = |t| * (‖ω - v‖ ^ 2 / 2) + |inner ℝ z (ω - v)| := by
      rw [real_inner_smul_left, sphere_phase_identity hω hv, abs_mul, neg_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ ‖ω - v‖ ^ 2 / 2)]
    _ ≤ (1 / 2) * (‖ω - v‖ ^ 2 / 2) + (2 * δ) * ‖ω - v‖ := by
      apply add_le_add (mul_le_mul_of_nonneg_right ht (by positivity))
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz hq)
    _ ≤ (c ^ 2 / 4 + 2 * c) * δ ^ 2 := by nlinarith
theorem cap_packet_phase_bound_small {n : ℕ} {δ t : ℝ} {ω v z : Space n}
    (hδ : 0 < δ) (hω : ‖ω‖ = 1) (hv : ‖v‖ = 1)
    (ht : |t| ≤ 1 / 2) (hz : ‖z‖ ≤ 2 * δ) (hcap : ‖ω - v‖ ≤ δ / 32) :
    |inner ℝ (t • v + z) (ω - v) / δ ^ 2| < 1 / 4 := by
  have h := cap_packet_phase_bound hδ (by norm_num : (0 : ℝ) ≤ 1 / 32)
    hω hv ht hz (by simpa only [one_div_mul_eq_div] using hcap)
  norm_num at h ⊢
  exact h.trans_lt (by norm_num)
end OAI.MeasureTheory.Kakeya
end

-- === MOD: OAI.MeasureTheory.Kakeya.Maximal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
public def openNeighborhood {n : ℕ} (δ : ℝ) (F : Set (Space n)) : Set (Space n) :=
  ⋃ x ∈ F, Metric.ball x δ
theorem isOpen_openNeighborhood {n : ℕ} (δ : ℝ) (F : Set (Space n)) :
    IsOpen (openNeighborhood δ F) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
theorem tube_subset_openNeighborhood {n : ℕ} {δ : ℝ} {F : Set (Space n)}
    {ω x : Space n} (hF : OAI.MeasureTheory.Kakeya.unitSegment ω x ⊆ F) :
    OAI.MeasureTheory.Kakeya.tube δ ω x ⊆ openNeighborhood δ F := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  exact Set.mem_iUnion.mpr ⟨x + t • ω,
    Set.mem_iUnion.mpr ⟨hF ⟨t, ht, rfl⟩, hyt⟩⟩
theorem ae_sphereMeasure_norm (n : ℕ) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, ‖ω‖ = 1 := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
theorem kakeya_neighborhood_maximal_lower {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : Set (Space n)} (hF : OAI.MeasureTheory.Kakeya.IsKakeyaSet F) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n,
      1 ≤ OAI.MeasureTheory.Kakeya.kakeyaMaximal δ ((openNeighborhood δ F).indicator (fun _ ↦ (1 : ℂ))) ω := by
  filter_upwards [ae_sphereMeasure_norm n] with ω hω
  obtain ⟨x, hx⟩ := hF ω hω
  exact one_le_kakeyaMaximal_indicator hδ (tube_subset_openNeighborhood hx)
theorem kakeyaMaximal_implies_neighborhood_bound (hK : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture)
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ F : Set (Space n),
      OAI.MeasureTheory.Kakeya.IsKakeyaSet F → volume (openNeighborhood δ F) ≠ ∞ →
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / (n : ℝ)) ≤
        ENNReal.ofReal (C * δ ^ (-ε)) *
          volume (openNeighborhood δ F) ^ (1 / (n : ℝ)) := by
  obtain ⟨C, hC, hCf⟩ := hK n hn ε hε
  refine ⟨C, hC, fun δ hδ hδ1 F hF hfinite ↦ ?_⟩
  have hmeas := (isOpen_openNeighborhood δ F).measurableSet
  let f : Space n → ℂ := (openNeighborhood δ F).indicator (fun _ ↦ 1)
  have hf : MemLp f n := memLp_indicator_const n hmeas 1 (.inr hfinite)
  obtain ⟨_, hbound⟩ := hCf δ hδ hδ1 f hf
  have hlo : eLpNorm (fun _ : Space n ↦ (1 : ℝ≥0∞)) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_mono_enorm_ae
    exact kakeya_neighborhood_maximal_lower hδ hF
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hninf : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hnorm : eLpNorm f n volume = volume (openNeighborhood δ F) ^ (1 / (n : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn0 hninf]
    simp only [ENNReal.toReal_natCast]
    have hl : ∫⁻ x, ‖f x‖ₑ ^ (n : ℝ) ∂volume = volume (openNeighborhood δ F) := by
      have he : (fun x ↦ ‖f x‖ₑ ^ (n : ℝ)) = (openNeighborhood δ F).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext x
        by_cases hx : x ∈ openNeighborhood δ F <;> simp [f, hx, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
      rw [he, lintegral_indicator hmeas, setLIntegral_one]
    rw [hl]
  have hone : eLpNorm (fun _ : Space n ↦ (1 : ℝ≥0∞)) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ^ (1 / (n : ℝ)) := by
    simpa only [enorm_eq_self, one_mul, ENNReal.toReal_natCast] using
      (eLpNorm_const' (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ≥0∞) hn0 hninf)
  rw [← hone, ← hnorm]
  exact hlo.trans hbound
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Sphere.Kernel ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
public def sphereCosineKernel {n : ℕ} (x : Space n) : ℝ :=
  ∫ ω, Real.cos (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n
public def axisSphereCosineKernel {n : ℕ} (v : Space n) (r : ℝ) : ℝ :=
  sphereCosineKernel (r • v)
theorem sphereCosineKernel_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) :
    sphereCosineKernel (e x) = sphereCosineKernel x := by
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.cos (inner ℝ (e x) ω))
  simpa only [sphereCosineKernel, e.inner_map_map] using H.symm
theorem sphereCosineKernel_eq_of_norm_eq {n : ℕ} {x y : Space n}
    (h : ‖x‖ = ‖y‖) : sphereCosineKernel x = sphereCosineKernel y := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := (ℝ ∙ (x - y))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  rw [← he]
  exact (sphereCosineKernel_orthogonal e x).symm
theorem sphereCosineKernel_radial {n : ℕ} {v : Space n} (hv : ‖v‖ = 1)
    (x : Space n) : sphereCosineKernel x = axisSphereCosineKernel v ‖x‖ := by
  apply sphereCosineKernel_eq_of_norm_eq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hv, mul_one]
theorem integrable_sphere_cosine {n : ℕ} (x : Space n) :
    Integrable (fun ω => Real.cos (inner ℝ x ω)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ)).mono'
    (by fun_prop)
  filter_upwards [] with ω
  exact Real.abs_cos_le_one _
theorem continuous_sphereCosineKernel (n : ℕ) : Continuous (sphereCosineKernel (n := n)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall (fun z => (integrable_sphere_cosine z).aestronglyMeasurable)
  · exact Eventually.of_forall (fun z => Eventually.of_forall (fun ω => Real.abs_cos_le_one _))
  · exact integrable_const _
  · exact Eventually.of_forall (fun ω => (by fun_prop : Continuous (fun z : Space n =>
      Real.cos (inner ℝ z ω))).tendsto x)
theorem axisSphereCosineKernel_zero {n : ℕ} (v : Space n) :
    axisSphereCosineKernel v 0 = (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ := by
  simp [axisSphereCosineKernel, sphereCosineKernel]
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.TrigIntegral ===
section
open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem hasDerivAt_trigIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (ψ t) t) (hψ : Measurable ψ)
    (hφbound : ∀ t, |φ t| ≤ 1) (hψbound : ∀ t, |ψ t| ≤ 1) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * φ (a y + t * b y) ∂μ)
      (∫ y, w y * b y * ψ (a y + x * b y) ∂μ) x := by
  have hφm : Measurable φ := (show Continuous φ from
    (show Differentiable ℝ φ from fun t => (hφ t).differentiableAt).continuous).measurable
  have hm (t : ℝ) : Measurable (fun y => a y + t * b y) := ha.add (hb.const_mul t)
  have hi (t : ℝ) : Integrable (fun y => w y * φ (a y + t * b y)) μ := by
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul ((hφm.comp (hm t)).aestronglyMeasurable))
    filter_upwards [] with y
    change |w y * φ (a y + t * b y)| ≤ |w y|
    rw [abs_mul]
    nlinarith [abs_nonneg (w y), hφbound (a y + t * b y)]
  have hd (t : ℝ) (y : X) : HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * b y * ψ (a y + t * b y)) t := by
    have H := ((hφ (a y + t * b y)).comp t
      (((hasDerivAt_id t).mul_const (b y)).const_add (a y))).const_mul (w y)
    change HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * (ψ (a y + t * b y) * (1 * b y))) t at H
    convert H using 1 ; ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t y => w y * φ (a y + t * b y))
    (F' := fun t y => w y * b y * ψ (a y + t * b y))
    (s := Set.univ) (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi x)
    ((hw.aestronglyMeasurable.mul hb.aestronglyMeasurable).mul
      (hψ.comp (hm x)).aestronglyMeasurable)
    (bound := fun y => |w y| * K) ?_ (hw.abs.mul_const K)
    (Eventually.of_forall fun y t _ => hd t y)
  · exact H.2
  · filter_upwards [hK] with y hy
    intro t ht
    simp only [Real.norm_eq_abs, abs_mul]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans hy
    calc
      |w y| * |b y| * |ψ (a y + t * b y)| ≤ |w y| * K * 1 := by
        gcongr
        exact hψbound _
      _ = _ := mul_one _
theorem hasDerivAt_cosineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.cos (a y + t * b y) ∂μ)
      (∫ y, -(w y * b y * Real.sin (a y + x * b y)) ∂μ) x := by
  convert hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_cos
    Real.measurable_sin.neg Real.abs_cos_le_one
    (fun t => by simpa only [abs_neg] using Real.abs_sin_le_one t) x using 1
  congr 1
  funext y
  ring
theorem hasDerivAt_sineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.sin (a y + t * b y) ∂μ)
      (∫ y, w y * b y * Real.cos (a y + x * b y) ∂μ) x :=
  hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_sin
    Real.measurable_cos Real.abs_sin_le_one Real.abs_cos_le_one x
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Sphere.Derivatives ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem ae_sphere_inner_bound {n : ℕ} (v : Space n) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, |inner ℝ v ω| ≤ ‖v‖ := by
  filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
  simpa only [hω, mul_one] using abs_real_inner_le_norm v ω
theorem integrable_sphere_inner {n : ℕ} (v : Space n) :
    Integrable (fun ω => inner ℝ v ω) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) ‖v‖).mono' (by fun_prop)
  exact ae_sphere_inner_bound v
public def sphereCosineLineDeriv {n : ℕ} (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) * Real.sin (inner ℝ (x + t • v) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n
public def sphereCosineLineSecond {n : ℕ} (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ω, -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ (x + t • v) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n
theorem hasDerivAt_sphereCosineLine {n : ℕ} (x v : Space n) (t : ℝ) :
    HasDerivAt (fun s => sphereCosineKernel (x + s • v)) (sphereCosineLineDeriv x v t) t := by
  have H := hasDerivAt_cosineIntegral
    (w := fun _ : Space n => (1 : ℝ))
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (integrable_const _) (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  simpa only [sphereCosineKernel, sphereCosineLineDeriv, one_mul, neg_mul,
    inner_add_left, real_inner_smul_left] using H
theorem hasDerivAt_sphereCosineLineDeriv {n : ℕ} (x v : Space n) (t : ℝ) :
    HasDerivAt (sphereCosineLineDeriv x v) (sphereCosineLineSecond x v t) t := by
  have H := hasDerivAt_sineIntegral (integrable_sphere_inner v).neg
    (a := fun ω => inner ℝ x ω) (b := fun ω => inner ℝ v ω)
    (by fun_prop) (by fun_prop) (ae_sphere_inner_bound v) t
  convert H using 1
  · funext s
    simp only [sphereCosineLineDeriv, inner_add_left, real_inner_smul_left, Pi.neg_apply]
  · apply integral_congr_ae
    filter_upwards [] with ω
    simp only [inner_add_left, real_inner_smul_left, Pi.neg_apply]
    ring
theorem hasDerivAt_axisSphereCosineKernel {n : ℕ} (v : Space n) (t : ℝ) :
    HasDerivAt (axisSphereCosineKernel v) (sphereCosineLineDeriv 0 v t) t := by
  change HasDerivAt (fun s => sphereCosineKernel (s • v)) _ t
  simpa only [zero_add] using hasDerivAt_sphereCosineLine 0 v t
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Sphere.Transverse ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem norm_orthogonal_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) (r t : ℝ) :
    ‖r • v + t • w‖ = radialTransverseCurve r t := by
  have H : ‖r • v + t • w‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv, hw, mul_one,
      real_inner_smul_left, real_inner_smul_right, hvw, mul_zero, add_zero,
      sq_abs]
  calc
    _ = Real.sqrt (‖r • v + t • w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = radialTransverseCurve r t := congrArg Real.sqrt H
theorem sphereCosine_transverse_deriv {n : ℕ} {v w : Space n}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sphereCosineLineDeriv (r • v) w t =
      sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t) := by
  have H := (hasDerivAt_axisSphereCosineKernel v (radialTransverseCurve r t)).comp t
    (hasDerivAt_radialTransverseCurve hr t)
  have Heq : (fun s => sphereCosineKernel (r • v + s • w)) =
      (fun s => axisSphereCosineKernel v (radialTransverseCurve r s)) := by
    funext s
    rw [sphereCosineKernel_radial hv, norm_orthogonal_line hv hw hvw]
  apply (hasDerivAt_sphereCosineLine (r • v) w t).unique
  rw [Heq]
  exact H
theorem sphereCosine_transverse_second {n : ℕ} {v w : Space n}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond (r • v) w 0 = sphereCosineLineDeriv 0 v r / r := by
  have H := hasDerivAt_radialTransverseSecond hr
    (hasDerivAt_sphereCosineLineDeriv 0 v r)
  apply (hasDerivAt_sphereCosineLineDeriv (r • v) w 0).unique
  have Heq : sphereCosineLineDeriv (r • v) w =
      (fun t => sphereCosineLineDeriv 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t)) := by
    funext t
    exact sphereCosine_transverse_deriv hv hw hvw hr t
  rw [Heq]
  exact H
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BallKernel ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
public def unitBallVolume (n : ℕ) : Measure (Space n) :=
  volume.restrict (closedBall 0 1)
theorem integrable_unitBallVolume {n : ℕ} {w : Space n → ℝ} (hw : Continuous w) :
    Integrable w (unitBallVolume n) :=
  hw.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
theorem ae_unitBall_inner_bound {n : ℕ} (v : Space n) :
    ∀ᵐ ξ ∂unitBallVolume n, |inner ℝ v ξ| ≤ ‖v‖ := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space n)))
    measurableSet_closedBall] with ξ hξ
  have hnorm : ‖ξ‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hξ
  exact (abs_real_inner_le_norm v ξ).trans (by nlinarith [norm_nonneg v])
theorem measurePreserving_unitBall_orthogonal {n : ℕ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving e (unitBallVolume n) (unitBallVolume n) := by
  have he : e ⁻¹' closedBall (0 : Space n) 1 = closedBall 0 1 := by
    ext x
    simp only [mem_preimage, mem_closedBall, dist_zero_right, e.norm_map]
  simpa only [unitBallVolume, he] using e.measurePreserving.restrict_preimage
    (s := closedBall 0 1) measurableSet_closedBall
public def ballCosineKernel {n : ℕ} (w : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ ξ, w ξ * Real.cos (inner ℝ x ξ) ∂unitBallVolume n
public def ballCosineLineDeriv {n : ℕ} (w : Space n → ℝ) (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ξ, -(w ξ * inner ℝ v ξ) * Real.sin (inner ℝ (x + t • v) ξ) ∂unitBallVolume n
public def ballCosineLineSecond {n : ℕ} (w : Space n → ℝ) (x v : Space n) (t : ℝ) : ℝ :=
  ∫ ξ, -(w ξ * (inner ℝ v ξ) ^ 2) * Real.cos (inner ℝ (x + t • v) ξ) ∂unitBallVolume n
theorem ballCosineKernel_orthogonal {n : ℕ} {w : Space n → ℝ}
    (hw : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    (e : Space n ≃ₗᵢ[ℝ] Space n) (x : Space n) :
    ballCosineKernel w (e x) = ballCosineKernel w x := by
  have H := (measurePreserving_unitBall_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ξ => w ξ * Real.cos (inner ℝ (e x) ξ))
  simpa only [ballCosineKernel, e.inner_map_map, hw] using H.symm
theorem ballCosineKernel_radial {n : ℕ} {w : Space n → ℝ}
    (hw : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    {v : Space n} (hv : ‖v‖ = 1) (x : Space n) :
    ballCosineKernel w x = ballCosineKernel w (‖x‖ • v) := by
  have hn : ‖x‖ = ‖‖x‖ • v‖ := by simp only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x), hv, mul_one]
  let e : Space n ≃ₗᵢ[ℝ] Space n := (ℝ ∙ (x - ‖x‖ • v))ᗮ.reflection
  have he : e x = ‖x‖ • v := Submodule.reflection_sub hn
  rw [← he]
  exact (ballCosineKernel_orthogonal hw e x).symm
theorem hasDerivAt_ballCosineLine {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (x v : Space n) (t : ℝ) :
    HasDerivAt (fun s => ballCosineKernel w (x + s • v))
      (ballCosineLineDeriv w x v t) t := by
  have H := hasDerivAt_cosineIntegral (integrable_unitBallVolume hw)
    (a := fun ξ => inner ℝ x ξ) (b := fun ξ => inner ℝ v ξ)
    (by fun_prop) (by fun_prop) (ae_unitBall_inner_bound v) t
  simpa only [ballCosineKernel, ballCosineLineDeriv, inner_add_left, neg_mul,
    real_inner_smul_left] using H
theorem hasDerivAt_ballCosineLineDeriv {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (x v : Space n) (t : ℝ) :
    HasDerivAt (ballCosineLineDeriv w x v) (ballCosineLineSecond w x v t) t := by
  have hi : Integrable (fun ξ => -(w ξ * inner ℝ v ξ)) (unitBallVolume n) :=
    integrable_unitBallVolume (by fun_prop)
  have H := hasDerivAt_sineIntegral hi
    (a := fun ξ => inner ℝ x ξ) (b := fun ξ => inner ℝ v ξ)
    (by fun_prop) (by fun_prop) (ae_unitBall_inner_bound v) t
  convert H using 1
  · funext s
    simp only [ballCosineLineDeriv, inner_add_left, real_inner_smul_left]
  · apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [inner_add_left, real_inner_smul_left]
    ring
theorem ballCosine_transverse_deriv {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (hrot : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    {v z : Space n} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (hvz : inner ℝ v z = 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ballCosineLineDeriv w (r • v) z t =
      ballCosineLineDeriv w 0 v (radialTransverseCurve r t) * (t / radialTransverseCurve r t) := by
  have ha : HasDerivAt (fun s => ballCosineKernel w (s • v))
      (ballCosineLineDeriv w 0 v (radialTransverseCurve r t)) (radialTransverseCurve r t) := by
    simpa only [zero_add] using hasDerivAt_ballCosineLine hw 0 v (radialTransverseCurve r t)
  have H := ha.comp t (hasDerivAt_radialTransverseCurve hr t)
  apply (hasDerivAt_ballCosineLine hw (r • v) z t).unique
  have hfun : (fun s => ballCosineKernel w (radialTransverseCurve r s • v)) =
      fun s => ballCosineKernel w (r • v + s • z) :=
    funext fun s => by rw [ballCosineKernel_radial hrot hv (r • v + s • z), norm_orthogonal_line hv hz hvz]
  exact hfun ▸ H
theorem ballCosine_transverse_second {n : ℕ} {w : Space n → ℝ}
    (hw : Continuous w) (hrot : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) ξ, w (e ξ) = w ξ)
    {v z : Space n} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (hvz : inner ℝ v z = 0)
    {r : ℝ} (hr : 0 < r) :
    ballCosineLineSecond w (r • v) z 0 = ballCosineLineDeriv w 0 v r / r := by
  have H := hasDerivAt_radialTransverseSecond hr (hasDerivAt_ballCosineLineDeriv hw 0 v r)
  apply (hasDerivAt_ballCosineLineDeriv hw (r • v) z 0).unique
  have he : ballCosineLineDeriv w (r • v) z =
      (fun t => ballCosineLineDeriv w 0 v (radialTransverseCurve r t) *
        (t / radialTransverseCurve r t)) := by
    funext t
    exact ballCosine_transverse_deriv hw hrot hv hz hvz hr t
  rw [he]
  exact H
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BRIntegration ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Metric Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem integral_bochnerRiesz_mul_eq_ball {n : ℕ} {p : ℝ} (hp : 0 < p)
    (f : Space n → ℝ) :
    (∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * f ξ) =
      ∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * f ξ ∂unitBallVolume n := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hn : 1 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  rw [bochnerRieszSymbol_unit_zero hp hn.le, zero_mul]
theorem integral_mul_fderiv_compact_real {n : ℕ} {K f : Space n → ℝ}
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (v : Space n) :
    (∫ y, K y * fderiv ℝ f y v) = -∫ y, fderiv ℝ K y v * f y := by
  have hDK : Continuous (fun y => fderiv ℝ K y v) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDf : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hDK.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    ((hK.continuous.mul hDf).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ v).mul_left)
    ((hK.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    (fun y _ => hK.differentiable one_ne_zero y) (fun y _ => hf.differentiable one_ne_zero y)
theorem fderiv_sine_inner_unit {n : ℕ} {v : Space n} (hv : ‖v‖ = 1)
    (r : ℝ) (y : Space n) :
    fderiv ℝ (fun z => Real.sin (inner ℝ (r • v) z)) y v =
      r * Real.cos (inner ℝ (r • v) y) := by
  have H := ((innerSL ℝ (r • v)).hasFDerivAt (x := y)).sin
  change HasFDerivAt (fun z => Real.sin (inner ℝ (r • v) z))
    (Real.cos (inner ℝ (r • v) y) • innerSL ℝ (r • v)) y at H
  rw [H.fderiv]
  change Real.cos (inner ℝ (r • v) y) * inner ℝ (r • v) v = _
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  ring
theorem bochnerRiesz_ball_integration_by_parts {n : ℕ} {p : ℝ} (hp : 0 < p)
    {v : Space n} (hv : ‖v‖ = 1) (r : ℝ) :
    r * ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) (r • v) =
      -2 * (p + 1) * ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 v r := by
  have hp1 : 1 < p + 1 := by linarith
  have hK : ContDiff ℝ 1 (fun y : Space n => Real.sin (inner ℝ (r • v) y)) :=
    (innerSL ℝ (r • v)).contDiff.sin
  have H := integral_mul_fderiv_compact_real hK (contDiff_one_bochnerRieszSymbol_unit hp1)
    (hasCompactSupport_bochnerRieszSymbol_unit (by linarith : 0 < p + 1)) v
  simp_rw [fderiv_bochnerRieszSymbol_unit_apply hp1, fderiv_sine_inner_unit hv,
    show p + 1 - 1 = p by ring] at H
  have hleft : (fun y : Space n => Real.sin (inner ℝ (r • v) y) *
      (-2 * (p + 1) * OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 y * inner ℝ y v)) =
      (fun y => (2 * (p + 1)) * (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 y *
        (-(inner ℝ v y) * Real.sin (inner ℝ (r • v) y)))) := by
    funext y
    rw [real_inner_comm y v]
    ring
  have hright : (fun y : Space n => (r * Real.cos (inner ℝ (r • v) y)) *
      OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1 y) =
      (fun y => r * (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1 y *
        Real.cos (inner ℝ (r • v) y))) := by funext y; ring
  rw [hleft, hright, integral_const_mul, integral_const_mul,
    integral_bochnerRiesz_mul_eq_ball hp,
    integral_bochnerRiesz_mul_eq_ball (by linarith : 0 < p + 1)] at H
  have hg : (∫ y, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 y *
      (-(inner ℝ v y) * Real.sin (inner ℝ (r • v) y)) ∂unitBallVolume n) =
      ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 v r := by
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [zero_add]
    ring
  rw [hg] at H
  change 2 * (p + 1) * ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 v r =
    -(r * ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) (r • v)) at H
  linarith
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BRODE ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem bochnerRiesz_ball_trace {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (x : Space n) :
    ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) x =
      ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x +
        ∑ j, ballCosineLineSecond (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x (b j) 0 := by
  let w : Space n → ℝ := OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1
  have hw : Continuous w := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1
  have hi (j : Fin n) : Integrable (fun ξ => -(w ξ * (inner ℝ (b j) ξ) ^ 2) *
      Real.cos (inner ℝ x ξ)) (unitBallVolume n) := integrable_unitBallVolume (by fun_prop)
  change _ = ballCosineKernel w x + ∑ j, ballCosineLineSecond w x (b j) 0
  simp only [ballCosineKernel, ballCosineLineSecond, zero_smul, add_zero]
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_add
    (integrable_unitBallVolume (by fun_prop)) (MeasureTheory.integrable_finsetSum _ (fun j _ => hi j))]
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hs : (∑ j, -(w ξ * (inner ℝ (b j) ξ) ^ 2) * Real.cos (inner ℝ x ξ)) =
      -(w ξ * Real.cos (inner ℝ x ξ)) * ‖ξ‖ ^ 2 := by
    rw [← b.sum_sq_inner_right ξ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs, bochnerRieszSymbol_succ hp]
  change (1 - ‖ξ‖ ^ 2) * w ξ * Real.cos (inner ℝ x ξ) = _
  ring
theorem bochnerRiesz_ball_bessel_equation {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    ballCosineLineSecond (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r =
      -((n : ℝ) + 2 * p + 1) / r *
          ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r -
        ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) := by
  let w : Space n → ℝ := OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1
  have hw : Continuous w := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1
  have hrot (e : Space n ≃ₗᵢ[ℝ] Space n) (ξ : Space n) : w (e ξ) = w ξ := by
    simp only [w, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, e.norm_map]
  have H := bochnerRiesz_ball_trace hp b (r • b i)
  have heq (j : Fin n) : ballCosineLineSecond w (r • b i) (b j) 0 =
      ballCosineLineDeriv w 0 (b i) r / r +
        if j = i then ballCosineLineSecond w 0 (b i) r -
          ballCosineLineDeriv w 0 (b i) r / r else 0 := by
    by_cases hji : j = i
    · subst j
      simp only [ballCosineLineSecond, zero_smul, add_zero, zero_add, ite_true]
      ring
    · rw [if_neg hji, add_zero]
      exact ballCosine_transverse_second hw hrot (b.norm_eq_one i) (b.norm_eq_one j)
        (b.inner_eq_zero (Ne.symm hji)) hr
  change _ = ballCosineKernel w (r • b i) + ∑ j, ballCosineLineSecond w (r • b i) (b j) 0 at H
  simp_rw [heq] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  have HI := bochnerRiesz_ball_integration_by_parts hp (b.norm_eq_one i) r
  have Hnext : ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol (p + 1) 1) (r • b i) =
      -2 * (p + 1) / r * ballCosineLineDeriv w 0 (b i) r := by
    apply (mul_left_cancel₀ hr.ne')
    rw [HI]
    dsimp only [w]
    field_simp
  rw [Hnext] at H
  change ballCosineLineSecond w 0 (b i) r =
    -((n : ℝ) + 2 * p + 1) / r * ballCosineLineDeriv w 0 (b i) r -
      ballCosineKernel w (r • b i)
  linear_combination -H
theorem hasDerivAt_bochnerRiesz_ball_bessel {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i))
      (-((n : ℝ) + 2 * p + 1) / r *
          ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r -
        ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i)) r := by
  rw [← bochnerRiesz_ball_bessel_equation hp b i hr]
  exact hasDerivAt_ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1) 0 (b i) r
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.ODE ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
public def oscillatorEnergy (u v : ℝ → ℝ) (t : ℝ) : ℝ := u t ^ 2 + v t ^ 2
public def outgoingCosine (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * Real.cos t - v t * Real.sin t
public def outgoingSine (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * Real.sin t + v t * Real.cos t
theorem hasDerivAt_oscillatorEnergy {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (oscillatorEnergy u v) (2 * κ / t ^ 2 * u t * v t) t := by
  unfold oscillatorEnergy
  exact ((hu.pow 2).add (hv.pow 2)).congr_deriv (by norm_num; ring)
theorem oscillatorEnergy_deriv_bound (κ t U V : ℝ) :
    |2 * κ / t ^ 2 * U * V| ≤ |κ| / t ^ 2 * (U ^ 2 + V ^ 2) := by
  have h : |2 * U * V| ≤ U ^ 2 + V ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (U - V), sq_nonneg (U + V)]
  calc
    _ = |κ| / t ^ 2 * |2 * U * V| := by
      rw [show 2 * κ / t ^ 2 * U * V = (κ / t ^ 2) * (2 * U * V) by ring,
        abs_mul, abs_div, abs_of_nonneg (sq_nonneg t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
theorem hasDerivAt_outgoingCosine {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (outgoingCosine u v) (-κ / t ^ 2 * u t * Real.sin t) t := by
  unfold outgoingCosine
  exact ((hu.mul (Real.hasDerivAt_cos t)).sub (hv.mul (Real.hasDerivAt_sin t))).congr_deriv (by ring)
theorem hasDerivAt_outgoingSine {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (outgoingSine u v) (κ / t ^ 2 * u t * Real.cos t) t := by
  unfold outgoingSine
  exact ((hu.mul (Real.hasDerivAt_sin t)).add (hv.mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
theorem outgoing_energy (u v : ℝ → ℝ) (t : ℝ) :
    outgoingCosine u v t ^ 2 + outgoingSine u v t ^ 2 = oscillatorEnergy u v t := by
  have h := Real.sin_sq_add_cos_sq t
  dsimp [outgoingCosine, outgoingSine, oscillatorEnergy]
  nlinarith [sq_nonneg (u t), sq_nonneg (v t)]
theorem outgoing_reconstruct (u v : ℝ → ℝ) (t : ℝ) :
    u t = outgoingCosine u v t * Real.cos t + outgoingSine u v t * Real.sin t ∧
    v t = -outgoingCosine u v t * Real.sin t + outgoingSine u v t * Real.cos t := by
  have h := Real.sin_sq_add_cos_sq t
  have hU := congrArg (fun z => u t * z) h
  have hV := congrArg (fun z => v t * z) h
  dsimp [outgoingCosine, outgoingSine]
  constructor <;> nlinarith [hU, hV]
theorem hasDerivAt_exp_inv_mul {F : ℝ → ℝ} {d t : ℝ}
    (hF : HasDerivAt F d t) (ht : t ≠ 0) (c : ℝ) :
    HasDerivAt (fun r => Real.exp (c / r) * F r)
      (Real.exp (c / t) * (d - c / t ^ 2 * F t)) t := by
  have hq := (hasDerivAt_const t c).div (hasDerivAt_id t) ht
  change HasDerivAt (fun r : ℝ => c / r) ((0 * t - c * 1) / t ^ 2) t at hq
  have H := hq.exp.mul hF
  change HasDerivAt (fun r => Real.exp (c / r) * F r)
    ((Real.exp (c / t) * ((0 * t - c * 1) / t ^ 2)) * F t + Real.exp (c / t) * d) t at H
  convert H using 1 ; ring
theorem inverseSquare_energy_bounds {F d : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ t, 1 ≤ t → HasDerivAt F (d t) t)
    (hpos : ∀ t, 1 ≤ t → 0 ≤ F t)
    (hd : ∀ t, 1 ≤ t → |d t| ≤ c / t ^ 2 * F t) :
    ∀ r, 1 ≤ r → Real.exp (-c) * F 1 ≤ F r ∧ F r ≤ Real.exp c * F 1 := by
  let P := fun r => Real.exp (c / r) * F r
  let Q := fun r => Real.exp (-c / r) * F r
  have hP (r : ℝ) (hr : 1 ≤ r) :=
    hasDerivAt_exp_inv_mul (hF r hr) (by linarith : r ≠ 0) c
  have hQ (r : ℝ) (hr : 1 ≤ r) :=
    hasDerivAt_exp_inv_mul (hF r hr) (by linarith : r ≠ 0) (-c)
  have hpm : AntitoneOn P (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun r hr => (hP r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (hP r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hP r hr.le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr ((le_abs_self _).trans (hd r hr.le)))
  have hqm : MonotoneOn Q (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun r hr => (hQ r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (hQ r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hQ r hr.le).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have H := (neg_le_abs (d r)).trans (hd r hr.le)
      simp only [neg_div, neg_mul, sub_neg_eq_add]
      linarith
  intro r hr
  have hrp : 0 < r := by linarith
  have HP : P r ≤ Real.exp c * F 1 := by simpa [P] using hpm (by simp) hr hr
  have HQ : Real.exp (-c) * F 1 ≤ Q r := by simpa [Q] using hqm (by simp) hr hr
  constructor
  · apply HQ.trans
    have he : Real.exp (-c / r) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hrp.le)
    dsimp [Q]
    nlinarith [hpos r hr]
  · apply le_trans _ HP
    have he : 1 ≤ Real.exp (c / r) := Real.one_le_exp_iff.mpr (div_nonneg hc hrp.le)
    dsimp [P]
    nlinarith [hpos r hr]
theorem oscillatorEnergy_bounds {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    ∀ r, 1 ≤ r →
      Real.exp (-|κ|) * oscillatorEnergy u v 1 ≤ oscillatorEnergy u v r ∧
      oscillatorEnergy u v r ≤ Real.exp |κ| * oscillatorEnergy u v 1 := by
  apply inverseSquare_energy_bounds (abs_nonneg κ)
  · intro t ht
    exact hasDerivAt_oscillatorEnergy (hu t ht) (hv t ht)
  · intro t ht
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro t ht
    exact oscillatorEnergy_deriv_bound κ t (u t) (v t)
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Tail ===
section
open _root_.MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem integrable_inverseSquare {r : ℝ} (hr : 0 < r) (C : ℝ) :
    IntegrableOn (fun t : ℝ => C / t ^ 2) (Ioi r) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hr).const_mul C
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hr.trans ht
  rw [Real.rpow_neg ht0.le, Real.rpow_two]
  rfl
theorem integral_inverseSquare {r : ℝ} (hr : 0 < r) (C : ℝ) :
    (∫ t in Ioi r, C / t ^ 2) = C / r := by
  have hd : ∀ t ∈ Ici r, HasDerivAt (fun s : ℝ => -C / s) (C / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hr.trans_le ht).ne'
    have H := (hasDerivAt_const t (-C)).div (hasDerivAt_id t) ht0
    change HasDerivAt (fun s : ℝ => -C / s) ((0 * t - -C * 1) / t ^ 2) t at H
    convert H using 1 ; ring
  have ht : Tendsto (fun t : ℝ => -C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable_inverseSquare hr C) ht
  simpa only [zero_sub, neg_div, neg_neg] using H
theorem inverseSquare_derivative_limit {F d : ℝ → ℝ} {C : ℝ}
    (_ : 0 ≤ C) (hdc : ContinuousOn d (Ici 1))
    (hd : ∀ t, 1 ≤ t → HasDerivAt F (d t) t)
    (hb : ∀ t, 1 ≤ t → |d t| ≤ C / t ^ 2) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) ∧ ∀ r, 1 ≤ r → |F r - L| ≤ C / r := by
  have hi : IntegrableOn d (Ioi 1) := by
    apply (integrable_inverseSquare (by norm_num : (0 : ℝ) < 1) C).mono'
      ((hdc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hb t ht.le
  have hlim : Tendsto F atTop (𝓝 (limUnder atTop F)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t ht => hd t ht.le) hi
  refine ⟨limUnder atTop F, hlim, ?_⟩
  intro r hr
  have hir : IntegrableOn d (Ioi r) := hi.mono_set (Ioi_subset_Ioi hr)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : t ∈ Ici r) => hd t (hr.trans ht)) hir hlim
  calc
    |F r - limUnder atTop F| = |∫ t in Ioi r, d t| := by rw [he, abs_sub_comm]
    _ ≤ ∫ t in Ioi r, |d t| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioi r)) d
    _ ≤ ∫ t in Ioi r, C / t ^ 2 := by
      apply integral_mono_ae hir.abs (integrable_inverseSquare (by linarith) C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hb t (hr.trans ht.le)
    _ = C / r := integral_inverseSquare (by linarith) C
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Asymptotic ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem oscillator_uniform_bound {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, 1 ≤ t → |u t| ≤ B ∧ |v t| ≤ B := by
  let M := Real.exp |κ| * oscillatorEnergy u v 1
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (by
    exact add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨M + 1, by linarith, ?_⟩
  intro t ht
  have H : u t ^ 2 + v t ^ 2 ≤ M := (oscillatorEnergy_bounds hu hv t ht).2
  constructor
  · nlinarith [sq_nonneg (v t), sq_nonneg M, sq_abs (u t), abs_nonneg (u t)]
  · nlinarith [sq_nonneg (u t), sq_nonneg M, sq_abs (v t), abs_nonneg (v t)]
theorem abs_inverseSquare_trig_mul_le {κ t U B h : ℝ}
    (hU : |U| ≤ B) (hh : |h| ≤ 1) :
    |κ / t ^ 2 * U * h| ≤ |κ| * B / t ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg U).trans hU
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg t)]
  calc
    _ ≤ (|κ| / t ^ 2) * B * 1 := by gcongr
    _ = _ := by ring
theorem two_trig_errors_le {a b c s D : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ D)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) : |a * c + b * s| ≤ 2 * D := by
  have hD : 0 ≤ D := (abs_nonneg a).trans ha
  calc
    _ ≤ |a * c| + |b * s| := abs_add_le _ _
    _ = |a| * |c| + |b| * |s| := by rw [abs_mul, abs_mul]
    _ ≤ D * 1 + D * 1 := by gcongr
    _ = _ := by ring
theorem oscillator_asymptotic {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t)
    (hne : 0 < oscillatorEnergy u v 1) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |u r - (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |v r - (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  obtain ⟨K, hK, hbound⟩ := oscillator_uniform_bound hu hv
  let D := |κ| * K
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) hK.le
  have huc : ContinuousOn u (Ici 1) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hdiv : ContinuousOn (fun t : ℝ => κ / t ^ 2) (Ici 1) :=
    continuousOn_const.div (continuousOn_id.pow 2) (by
      intro t ht
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one ht)))
  have hca : ContinuousOn (fun t : ℝ => -κ / t ^ 2 * u t * Real.sin t) (Ici 1) := by
    have H := ((hdiv.neg).mul huc).mul Real.continuous_sin.continuousOn
    change ContinuousOn (fun t : ℝ => -(κ / t ^ 2) * u t * Real.sin t) (Ici 1) at H
    simpa only [neg_div] using H
  have hcb : ContinuousOn (fun t : ℝ => κ / t ^ 2 * u t * Real.cos t) (Ici 1) :=
    (hdiv.mul huc).mul Real.continuous_cos.continuousOn
  obtain ⟨A, hA, hAe⟩ := inverseSquare_derivative_limit hD hca
    (fun t ht => hasDerivAt_outgoingCosine (hu t ht) (hv t ht)) (by
      intro t ht
      simpa only [abs_neg] using abs_inverseSquare_trig_mul_le (κ := -κ)
        (hbound t ht).1 (Real.abs_sin_le_one t))
  obtain ⟨B, hB, hBe⟩ := inverseSquare_derivative_limit hD hcb
    (fun t ht => hasDerivAt_outgoingSine (hu t ht) (hv t ht)) (by
      intro t ht
      exact abs_inverseSquare_trig_mul_le (hbound t ht).1 (Real.abs_cos_le_one t))
  have hn : Real.exp (-|κ|) * oscillatorEnergy u v 1 ≤ A ^ 2 + B ^ 2 := by
    apply ge_of_tendsto ((hA.pow 2).add (hB.pow 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [outgoing_energy]
    exact (oscillatorEnergy_bounds hu hv t ht).1
  refine ⟨A, B, 2 * D, by positivity, (mul_pos (Real.exp_pos _) hne).trans_le hn, ?_⟩
  intro r hr
  obtain ⟨hur, hvr⟩ := outgoing_reconstruct u v r
  constructor
  · have he : u r - (A * Real.cos r + B * Real.sin r) =
        (outgoingCosine u v r - A) * Real.cos r + (outgoingSine u v r - B) * Real.sin r := by
      rw [hur]
      ring
    rw [he]
    simpa only [mul_div_assoc] using two_trig_errors_le (hAe r hr) (hBe r hr)
      (Real.abs_cos_le_one r) (Real.abs_sin_le_one r)
  · have he : v r - (-A * Real.sin r + B * Real.cos r) =
        (outgoingCosine u v r - A) * (-Real.sin r) + (outgoingSine u v r - B) * Real.cos r := by
      rw [hvr]
      ring
    rw [he]
    simpa only [mul_div_assoc] using two_trig_errors_le (hAe r hr) (hBe r hr)
      (by simpa only [abs_neg] using Real.abs_sin_le_one r) (Real.abs_cos_le_one r)
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Bessel ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
public def besselNormalize (m : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := t ^ m * f t
public def besselNormalizeDeriv (m : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ m * g t + m * t ^ (m - 1) * f t
theorem hasDerivAt_besselNormalize {m t : ℝ} {f g : ℝ → ℝ}
    (ht : 0 < t) (hf : HasDerivAt f (g t) t) :
    HasDerivAt (besselNormalize m f) (besselNormalizeDeriv m f g t) t := by
  have hp : HasDerivAt (fun r : ℝ => r ^ m) (m * t ^ (m - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := m) (Or.inl ht.ne')
  unfold besselNormalize besselNormalizeDeriv
  exact (hp.mul hf).congr_deriv (by ring)
theorem hasDerivAt_besselNormalizeDeriv {m t : ℝ} {f g : ℝ → ℝ}
    (ht : 0 < t) (hf : HasDerivAt f (g t) t)
    (hg : HasDerivAt g (-2 * m / t * g t - f t) t) :
    HasDerivAt (besselNormalizeDeriv m f g)
      ((m * (m - 1) / t ^ 2 - 1) * besselNormalize m f t) t := by
  have hp (a : ℝ) : HasDerivAt (fun r : ℝ => r ^ a) (a * t ^ (a - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := a) (Or.inl ht.ne')
  have H := ((hp m).mul hg).add (((hp (m - 1)).mul hf).const_mul m)
  have h1 : t ^ (m - 1) = t ^ m / t := by rw [Real.rpow_sub ht, Real.rpow_one]
  have h2 : t ^ (m - 1 - 1) = t ^ m / t ^ 2 := by
    rw [show m - 1 - 1 = m - 2 by ring, Real.rpow_sub ht, Real.rpow_two]
  unfold besselNormalize besselNormalizeDeriv
  exact (H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
    simp only [Pi.add_apply, Pi.mul_apply]; ring)).congr_deriv (by
    rw [h1, h2]; field_simp; ring)
theorem bessel_normalized_asymptotic {m : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t, 1 ≤ t → HasDerivAt f (g t) t)
    (hg : ∀ t, 1 ≤ t → HasDerivAt g (-2 * m / t * g t - f t) t)
    (hne : f 1 ≠ 0 ∨ g 1 ≠ 0) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ m * f r - (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ m * g r + m * r ^ (m - 1) * f r -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply oscillator_asymptotic
    (fun t ht => hasDerivAt_besselNormalize (by linarith) (hf t ht))
    (fun t ht => hasDerivAt_besselNormalizeDeriv (by linarith) (hf t ht) (hg t ht))
  simp only [oscillatorEnergy, besselNormalize, besselNormalizeDeriv, Real.one_rpow, one_mul]
  rcases hne with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · by_cases h0 : f 1 = 0
    · simp only [h0, mul_zero, add_zero, zero_pow two_ne_zero, zero_add]
      exact sq_pos_of_ne_zero h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BRAsymptotic ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem bochnerRiesz_weight_integral_pos {n : ℕ} {p : ℝ} (hp : 0 < p) :
    0 < ∫ ξ : Space n, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ := by
  have hw := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (n := n) hp.le 1
  apply hw.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (hasCompactSupport_bochnerRieszSymbol_unit hp)
    (fun x => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 x)
  simp [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol]
theorem bochnerRiesz_ball_kernel_one_pos {n : ℕ} {p : ℝ} (hp : 0 < p)
    {v : Space n} (hv : ‖v‖ = 1) :
    0 < ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) v := by
  let w : Space n → ℝ := OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1
  have hw : Continuous w := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1
  have hwpos : 0 < ∫ ξ, w ξ ∂unitBallVolume n := by
    have H := integral_bochnerRiesz_mul_eq_ball (n := n) hp (fun _ => 1)
    simp only [mul_one] at H
    rw [← H]
    exact bochnerRiesz_weight_integral_pos hp
  have hb : ∀ᵐ ξ ∂unitBallVolume n, w ξ / 2 ≤ w ξ * Real.cos (inner ℝ v ξ) := by
    filter_upwards [ae_unitBall_inner_bound v] with ξ hξ
    rw [hv] at hξ
    have hsq : (inner ℝ v ξ) ^ 2 ≤ 1 := by
      have H := (sq_le_sq₀ (abs_nonneg (inner ℝ v ξ)) zero_le_one).mpr hξ
      simpa only [sq_abs, one_pow] using H
    have hc : (1 / 2 : ℝ) ≤ Real.cos (inner ℝ v ξ) := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := inner ℝ v ξ)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hc
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)
  have H := integral_mono_ae ((integrable_unitBallVolume hw).div_const 2)
    (integrable_unitBallVolume (by fun_prop)) hb
  rw [integral_div] at H
  exact (half_pos hwpos).trans_le H
theorem bochnerRiesz_ball_axis_asymptotic {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ (((n : ℝ) + 2 * p + 1) / 2) *
          ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) -
        (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ (((n : ℝ) + 2 * p + 1) / 2) *
          ballCosineLineDeriv (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) 0 (b i) r +
        (((n : ℝ) + 2 * p + 1) / 2) * r ^ (((n : ℝ) + 2 * p + 1) / 2 - 1) *
          ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) (r • b i) -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply bessel_normalized_asymptotic
  · intro t _
    simpa only [zero_add] using hasDerivAt_ballCosineLine
      (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hp.le 1) 0 (b i) t
  · intro t ht
    convert hasDerivAt_bochnerRiesz_ball_bessel hp b i (by linarith : 0 < t) using 1
    ring
  · left
    simpa only [one_smul] using (bochnerRiesz_ball_kernel_one_pos hp (b.norm_eq_one i)).ne'
theorem bochnerRiesz_ball_radial_asymptotic {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      |‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) *
          ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨A, B, C, hC, hAB, h⟩ := bochnerRiesz_ball_axis_asymptotic hp b i
  refine ⟨A, B, C, hC, hAB, fun x hx => ?_⟩
  rw [ballCosineKernel_radial (fun e ξ => by
    simp only [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, e.norm_map]) (b.norm_eq_one i)]
  exact (h ‖x‖ hx).1
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BRFourier ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
public def bochnerRieszKernel {n : ℕ} (p : ℝ) (x : Space n) : ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)) x
theorem integral_ball_bochnerRiesz_sine_eq_zero {n : ℕ} (p : ℝ) (x : Space n) :
    (∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * Real.sin (inner ℝ x ξ)
      ∂unitBallVolume n) = 0 := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := LinearIsometryEquiv.neg ℝ
  have H := (measurePreserving_unitBall_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ *
      Real.sin (inner ℝ x ξ))
  have he (ξ : Space n) : e ξ = -ξ := rfl
  simp only [he, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, norm_neg, inner_neg_right,
    Real.sin_neg, mul_neg, integral_neg] at H
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol
  linarith
theorem ball_bochnerRiesz_exp_eq_cosine {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    (∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ) ∂unitBallVolume n) =
      (ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x : ℂ) := by
  have hw := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (n := n) hp.le 1
  have hi : Integrable (fun ξ : Space n => Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)) (unitBallVolume n) := by
    have hc : Continuous (fun ξ : Space n => Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)) := by fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  apply Complex.ext
  · change RCLike.re (∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ) ∂unitBallVolume n) = _
    rw [← integral_re hi]
    change (∫ ξ, (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)).re ∂unitBallVolume n) = _
    simp [Complex.exp_re, ballCosineKernel, mul_comm]
  · change RCLike.im (∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ) ∂unitBallVolume n) = 0
    rw [← integral_im hi]
    change (∫ ξ, (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ : ℂ)).im ∂unitBallVolume n) = 0
    simpa [Complex.exp_im, mul_comm] using integral_ball_bochnerRiesz_sine_eq_zero p x
theorem bochnerRieszKernel_eq_cosine {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    bochnerRieszKernel p x = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
      (ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x : ℂ) := by
  unfold bochnerRieszKernel OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  congr 1
  rw [← ball_bochnerRiesz_exp_eq_cosine hp]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro ξ hξ
  have hn : 1 < ‖ξ‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hξ
  rw [bochnerRieszSymbol_unit_zero hp hn.le, Complex.ofReal_zero, mul_zero]
theorem abs_bochnerRiesz_ballKernel_le_mass {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Space n) :
    |ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x| ≤
      ∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ ∂unitBallVolume n := by
  have hw := OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol (n := n) hp.le 1
  change ‖∫ ξ, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * Real.cos (inner ℝ x ξ)
    ∂unitBallVolume n‖ ≤ _
  calc
    _ ≤ ∫ ξ, ‖OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ * Real.cos (inner ℝ x ξ)‖
        ∂unitBallVolume n := norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply integral_mono_ae (integrable_unitBallVolume (by fun_prop)) (integrable_unitBallVolume hw)
      filter_upwards [] with ξ
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)]
      exact mul_le_of_le_one_right (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)
        (Real.abs_cos_le_one _)
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Decay ===
section
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem abs_cos_sin_combination_le (A B r : ℝ) :
    |A * Real.cos r + B * Real.sin r| ≤ |A| + |B| := by
  calc
    _ ≤ |A * Real.cos r| + |B * Real.sin r| := abs_add_le _ _
    _ = |A| * |Real.cos r| + |B| * |Real.sin r| := by rw [abs_mul, abs_mul]
    _ ≤ |A| * 1 + |B| * 1 := by
      gcongr
      · exact Real.abs_cos_le_one r
      · exact Real.abs_sin_le_one r
    _ = _ := by ring
theorem normalized_asymptotic_bound {r m F A B C : ℝ}
    (hr : 1 ≤ r) (hC : 0 ≤ C)
    (h : |r ^ m * F - (A * Real.cos r + B * Real.sin r)| ≤ C / r) :
    |r ^ m * F| ≤ C + |A| + |B| := by
  have hCr : C / r ≤ C := (div_le_self hC hr)
  calc
    _ = |(r ^ m * F - (A * Real.cos r + B * Real.sin r)) +
        (A * Real.cos r + B * Real.sin r)| := by congr 1; ring
    _ ≤ |r ^ m * F - (A * Real.cos r + B * Real.sin r)| +
        |A * Real.cos r + B * Real.sin r| := abs_add_le _ _
    _ ≤ C + (|A| + |B|) := add_le_add (h.trans hCr) (abs_cos_sin_combination_le A B r)
    _ = _ := by ring
theorem decay_from_normalized_bound {m M D : ℝ} (hm : 0 ≤ m)
    (hM : 0 ≤ M) (hD : 0 ≤ D) {r F : ℝ} (hr : 0 ≤ r)
    (hsmall : |F| ≤ M) (hlarge : 1 ≤ r → |r ^ m * F| ≤ D) :
    |F| ≤ ((M + D + 1) * (2 : ℝ) ^ m) * (1 + r) ^ (-m) := by
  have hp : 0 < (1 + r) ^ m := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + r), ← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  by_cases h : 1 ≤ r
  · have hrp : 0 < r := by linarith
    have hb : (1 + r) ^ m ≤ (2 : ℝ) ^ m * r ^ m := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hm
    have hn : |F| * r ^ m ≤ D := by
      simpa only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hrp m), mul_comm]
        using hlarge h
    calc
      |F| * (1 + r) ^ m ≤ |F| * ((2 : ℝ) ^ m * r ^ m) := by gcongr
      _ = (|F| * r ^ m) * (2 : ℝ) ^ m := by ring
      _ ≤ D * (2 : ℝ) ^ m := by gcongr
      _ ≤ (M + D + 1) * (2 : ℝ) ^ m := by gcongr; linarith
  · have hb : (1 + r) ^ m ≤ (2 : ℝ) ^ m :=
      Real.rpow_le_rpow (by linarith) (by linarith) hm
    calc
      |F| * (1 + r) ^ m ≤ M * (2 : ℝ) ^ m := mul_le_mul hsmall hb
        (Real.rpow_nonneg (by linarith) _) hM
      _ ≤ (M + D + 1) * (2 : ℝ) ^ m := by gcongr; linarith
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BRDecay ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem bochnerRiesz_ballKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      |ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x| ≤
        C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * p + 1) / 2) := by
  obtain ⟨A, B, D, hD, _, h⟩ := bochnerRiesz_ball_radial_asymptotic hn hp
  let M := ∫ ξ : Space n, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ ∂unitBallVolume n
  let K := D + |A| + |B|
  have hM : 0 ≤ M := integral_nonneg (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hm : 0 ≤ ((n : ℝ) + 2 * p + 1) / 2 := by positivity
  refine ⟨(M + K + 1) * (2 : ℝ) ^ (((n : ℝ) + 2 * p + 1) / 2), by positivity, ?_⟩
  intro x
  convert decay_from_normalized_bound hm hM hK (norm_nonneg x)
    (abs_bochnerRiesz_ballKernel_le_mass hp x)
    (fun hx => normalized_asymptotic_bound hx hD (h x hx)) using 1
  ring_nf
theorem bochnerRieszKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖bochnerRieszKernel p x‖ ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * p + 1) / 2) := by
  obtain ⟨C, hC, h⟩ := bochnerRiesz_ballKernel_polynomial_decay hn hp
  let c : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * C, mul_pos hc hC, fun x => ?_⟩
  rw [bochnerRieszKernel_eq_cosine hp, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ c * (C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * p + 1) / 2)) :=
      mul_le_mul_of_nonneg_left (h x) hc.le
    _ = _ := by ring
theorem bochnerRieszKernel_asymptotic {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖((‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) : ℝ) : ℂ) * bochnerRieszKernel p x -
        ((A * Real.cos ‖x‖ + B * Real.sin ‖x‖ : ℝ) : ℂ)‖ ≤ C / ‖x‖ := by
  obtain ⟨A, B, C, hC, hAB, h⟩ := bochnerRiesz_ball_radial_asymptotic hn hp
  let c : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hABc : 0 < (c * A) ^ 2 + (c * B) ^ 2 := by
    have H := mul_pos (sq_pos_of_pos hc) hAB
    nlinarith
  refine ⟨c * A, c * B, c * C, mul_nonneg hc.le hC, hABc, fun x hx => ?_⟩
  have he : ((‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) : ℝ) : ℂ) * bochnerRieszKernel p x -
      ((c * A * Real.cos ‖x‖ + c * B * Real.sin ‖x‖ : ℝ) : ℂ) =
      ((c * (‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) *
        ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)) : ℝ) : ℂ) := by
    rw [bochnerRieszKernel_eq_cosine hp]
    change _ * ((c : ℂ) * _) - _ = _
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  calc
    _ ≤ c * (C / ‖x‖) := mul_le_mul_of_nonneg_left (h x hx) hc.le
    _ = _ := by ring
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BRIntegrable ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem integrable_complex_bochnerRieszSymbol_unit {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ)) := by
  exact Complex.ofRealCLM.integrable_comp (integrable_bochnerRieszSymbol_unit hδ)
theorem continuous_bochnerRieszKernel {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (bochnerRieszKernel (n := n) δ) := by
  exact OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse (integrable_complex_bochnerRieszSymbol_unit hδ)
theorem integrable_bochnerRieszKernel {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : ((n : ℝ) - 1) / 2 < δ) : Integrable (bochnerRieszKernel (n := n) δ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < δ := by linarith
  obtain ⟨C, _, hC⟩ := bochnerRieszKernel_polynomial_decay hn hd
  have hi : Integrable (fun x : Space n => (1 + ‖x‖) ^ (-((n : ℝ) + 2 * δ + 1) / 2)) := by
    have H : Integrable (fun x : Space n => (1 + ‖x‖) ^ (-(((n : ℝ) + 2 * δ + 1) / 2))) := by
      apply integrable_one_add_norm
      simp only [Space, finrank_euclideanSpace, Fintype.card_fin]
      linarith
    convert H using 1
    funext x
    congr 1
    ring
  apply (hi.const_mul C).mono' (continuous_bochnerRieszKernel hd).aestronglyMeasurable
  exact Filter.Eventually.of_forall hC
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BREndpoints ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Metric Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem hasCompactSupport_complex_bochnerRieszSymbol_unit {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 1)
  intro x hx
  have h : 1 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  simp only [bochnerRieszSymbol_unit_zero hδ h.le, Complex.ofReal_zero]
theorem eLpNorm_complexConvolution_top_le {n : ℕ} {k f : Space n → ℂ}
    (hk : AEStronglyMeasurable k volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (OAI.Analysis.Fourier.WavePackets.complexConvolution k f volume) ∞ volume ≤
      eLpNorm k 1 volume * eLpNorm f ∞ volume := by
  have hm := OAI.Analysis.Fourier.WavePackets.aestronglyMeasurable_complexConvolution hk hf
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  apply Eventually.of_forall
  intro x
  have hbound : ∀ᵐ y ∂(volume : Measure (Space n)),
      ‖f (x - y)‖ₑ ≤ eLpNorm f ∞ volume := by
    have H := ((volume : Measure (Space n)).measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (enorm_ae_le_eLpNormEssSup f volume)
    simpa only [eLpNorm_exponent_top] using H
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    _ ≤ ∫⁻ y, ‖k y * f (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖k y‖ₑ * eLpNorm f ∞ volume := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with y hy
      rw [enorm_mul]
      exact mul_le_mul' le_rfl hy
    _ = _ := lintegral_mul_const'' _ hk.enorm
theorem eLpNorm_frequencyHalfWave_zero_top_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) ∞ volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f ∞ volume := by
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hscaled : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hh.ne')
  have he : OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => φ (h • ξ))) f volume := by
    funext x
    exact OAI.Analysis.Fourier.BochnerRiesz.frequencyHalfWave_zero_eq_convolution hφ hc hh hf x
  rw [he, ← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one hi hh]
  exact eLpNorm_complexConvolution_top_le
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hscaled).aestronglyMeasurable hf.aestronglyMeasurable
theorem aestronglyMeasurable_frequencyHalfWave_zero {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) :
    AEStronglyMeasurable (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) volume := by
  have hi : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hh.ne')
  have he : OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => φ (h • ξ))) f volume := by
    funext x
    exact OAI.Analysis.Fourier.BochnerRiesz.frequencyHalfWave_zero_eq_convolution hφ hc hh hf x
  rw [he]
  exact OAI.Analysis.Fourier.WavePackets.aestronglyMeasurable_complexConvolution
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hi).aestronglyMeasurable hf.aestronglyMeasurable
theorem eLpNorm_frequencyHalfWave_zero_all_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f p volume := by
  by_cases ht : p = ∞
  · subst p
    exact eLpNorm_frequencyHalfWave_zero_top_le hφ hc hh hf
  · exact OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_frequencyHalfWave_zero_le hφ hc hh hf hp ht
theorem bochnerRiesz_high_order_all_exponents {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : ((n : ℝ) - 1) / 2 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∀ R : ℝ, 0 < R →
      ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ∧
        eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤
          ENNReal.ofReal C * eLpNorm f p volume := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < δ := by linarith
  let φ : Space n → ℂ := fun ξ => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ
  have hφ : Continuous φ := Complex.continuous_ofReal.comp
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hd.le 1)
  have hc : HasCompactSupport φ := hasCompactSupport_complex_bochnerRieszSymbol_unit hd
  let A := eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume
  have hA : A ≠ ∞ := (memLp_one_iff_integrable.mpr (integrable_bochnerRieszKernel hn hδ)).eLpNorm_ne_top
  have hb : A ≤ ENNReal.ofReal (A.toReal + 1) := by
    calc
      A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
      _ ≤ ENNReal.ofReal (A.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨A.toReal + 1, by positivity, fun p hp R hR f => ?_⟩
  have he := OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz_eq_frequencyHalfWave δ hR f
  have H : eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ A * eLpNorm f p volume := by
    rw [he]
    exact eLpNorm_frequencyHalfWave_zero_all_le hφ hc (inv_pos.mpr hR) f.integrable hp
  have H' := H.trans (mul_le_mul' hb le_rfl)
  exact ⟨⟨(OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRiesz_schwartz hd.le R f).aestronglyMeasurable, H'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p volume).eLpNorm_lt_top)⟩, H'⟩
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.BRConjecture ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem bochnerRieszIndex_one {n : ℕ} (hn : 1 ≤ n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n 1 = ((n : ℝ) - 1) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex]
  rw [max_eq_left (by linarith)]
  ring
theorem bochnerRieszIndex_top {n : ℕ} (hn : 1 ≤ n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n ∞ = ((n : ℝ) - 1) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num [OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex]
  rw [max_eq_left (by linarith)]
  ring
theorem localSmoothing_bochnerRieszConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.Analysis.Fourier.BochnerRiesz.BochnerRieszConjecture := by
  intro n hn p hp δ hδ
  have hn1 : 1 ≤ n := by omega
  by_cases ht : p = ∞
  · subst p
    rw [bochnerRieszIndex_top hn1] at hδ
    obtain ⟨C, hC, h⟩ := bochnerRiesz_high_order_all_exponents hn1 hδ
    exact ⟨C, hC, fun R hR f => h ∞ (by simp) R hR f⟩
  by_cases h1 : p = 1
  · subst p
    rw [bochnerRieszIndex_one hn1] at hδ
    obtain ⟨C, hC, h⟩ := bochnerRiesz_high_order_all_exponents hn1 hδ
    exact ⟨C, hC, fun R hR f => h 1 le_rfl R hR f⟩
  exact OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_bochnerRiesz_strict_finite hls hn
    (lt_of_le_of_ne hp (Ne.symm h1)) ht hδ
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.CompactInput ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem norm_convolveKernel_sub_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) {B : ℝ}
    (hB : ∀ x, ‖K x‖ ≤ B) {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) {ε : ℝ} (hε : 0 ≤ ε)
    (he : eLpNorm (f - g) 1 volume ≤ ENNReal.ofReal ε) (x : Space n) :
    ‖OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x - OAI.Analysis.Fourier.SquareFunction.convolveKernel K g x‖ ≤ ε * B := by
  have hBb : BddAbove (range fun x => ‖K x‖) :=
    ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  have hB0 : 0 ≤ B := (norm_nonneg (K 0)).trans (hB 0)
  have hei : (∫ y, ‖(f - g) y‖) ≤ ε := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (hf.sub hg)] at he
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp he
  have hid : f = g + (f - g) := by ext y; simp
  have hsum := congrFun ((congrArg (OAI.Analysis.Fourier.SquareFunction.convolveKernel K) hid).trans
    (OAI.Analysis.Fourier.SquareFunction.convolveKernel_add hK hBb hg (hf.sub hg))) x
  rw [hsum, add_sub_cancel_left]
  exact (OAI.Analysis.Fourier.SquareFunction.norm_convolveKernel_le (hf.sub hg) hK hB x).trans
    (mul_le_mul_of_nonneg_right hei hB0)
theorem convolution_bound_of_schwartz_compact {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K)
    (hKb : BddAbove (range fun x => ‖K x‖)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K g) p volume ≤ A * eLpNorm g p volume)
    {f : Space n → ℂ} (hfi : Integrable f) (hfp : MemLp f p volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K f) p volume ≤ A * eLpNorm f p volume := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε (k) : 0 < ε k := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hgp hg1 using fun k =>
    exists_schwartz_compact_approx_two_norms hp hpt hfi.aestronglyMeasurable hfp hR hs (hε k)
  obtain ⟨B, hB⟩ := hKb
  have hB' (x) : ‖K x‖ ≤ B := hB (mem_range_self x)
  have hKb : BddAbove (range fun x => ‖K x‖) := ⟨B, hB⟩
  have hlim (x) : Tendsto (fun k => OAI.Analysis.Fourier.SquareFunction.convolveKernel K (g k) x) atTop
      (𝓝 (OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun k => norm_nonneg _) _ (by simpa using hεlim.mul_const B)
    intro k
    rw [norm_sub_rev]
    exact norm_convolveKernel_sub_le hK hB' hfi (g k).integrable (hε k).le (hg1 k) x
  have hnorm (k) : eLpNorm (g k) p volume ≤ eLpNorm f p volume + ENNReal.ofReal (ε k) := by
    have hid : (g k : Space n → ℂ) = f - (f - (g k : Space n → ℂ)) := by ext x; simp
    rw [hid]
    exact (eLpNorm_sub_le hfi.aestronglyMeasurable (hfi.aestronglyMeasurable.sub (g k).continuous.aestronglyMeasurable) hp).trans (add_le_add le_rfl (hgp k))
  have hb (k) : eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K (g k)) p volume ≤
      A * (eLpNorm f p volume + ENNReal.ofReal (ε k)) :=
    (hbound (g k)).trans (mul_le_mul' le_rfl (hnorm k))
  have hright : Tendsto (fun k => A * (eLpNorm f p volume + ENNReal.ofReal (ε k)))
      atTop (𝓝 (A * eLpNorm f p volume)) := by
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hεlim
    simpa using ENNReal.Tendsto.const_mul
      ((tendsto_const_nhds (x := eLpNorm f p volume)).add he) (Or.inr hA)
  calc
    _ ≤ atTop.liminf (fun k => eLpNorm (OAI.Analysis.Fourier.SquareFunction.convolveKernel K (g k)) p volume) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun k => (OAI.Analysis.Fourier.SquareFunction.continuous_convolveKernel (g k).integrable hK hKb).aestronglyMeasurable)
        _ (Eventually.of_forall hlim)
    _ ≤ atTop.liminf (fun k => A * (eLpNorm f p volume + ENNReal.ofReal (ε k))) :=
      liminf_le_liminf (Eventually.of_forall hb)
    _ = _ := hright.liminf_eq
theorem convolveKernel_bochnerRiesz_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : Space n → ℂ} (hf : Integrable f) :
    OAI.Analysis.Fourier.SquareFunction.convolveKernel (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f = OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f := by
  rw [OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz_eq_frequencyHalfWave δ (by norm_num : (0 : ℝ) < 1)]
  funext x
  rw [OAI.Analysis.Fourier.BochnerRiesz.frequencyHalfWave_zero_eq_convolution
    (φ := fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ))
    (Complex.continuous_ofReal.comp (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hδ.le 1))
    (OAI.Analysis.Fourier.Radial.hasCompactSupport_complex_bochnerRieszSymbol_unit hδ) (by norm_num) hf]
  simp only [inv_one, one_smul]
  rw [OAI.Analysis.Fourier.SquareFunction.convolveKernel_commuted]
  unfold OAI.Analysis.Fourier.WavePackets.complexConvolution OAI.Analysis.Fourier.Radial.bochnerRieszKernel
  congr 1
  funext y
  simp only [smul_eq_mul, mul_comm]
theorem bddAbove_norm_bochnerRieszKernel {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    BddAbove (range fun x : Space n => ‖OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ x‖) := by
  obtain ⟨C, hC, hb⟩ := OAI.Analysis.Fourier.Radial.bochnerRieszKernel_polynomial_decay hn hδ
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  apply (hb x).trans
  calc
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)) hC.le
    _ = C := mul_one _
theorem localSmoothing_bochnerRiesz_compact_convolution (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {δ : ℝ} (hδ : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n p < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℂ, Integrable f → MemLp f p volume →
      ∀ R : ℝ, 0 ≤ R → (∀ x, R < ‖x‖ → f x = 0) →
      MemLp (fun x => ∫ y, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) * f y) p volume ∧
      eLpNorm (fun x => ∫ y, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) * f y) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  have hd : 0 < δ := lt_of_le_of_lt (le_max_right _ _) hδ
  obtain ⟨C, hC, hb⟩ := OAI.Analysis.Fourier.Radial.localSmoothing_bochnerRieszConjecture hls n hn p hp δ hδ
  refine ⟨C, hC, fun f hf hfp R hR hs => ?_⟩
  have he : (fun x => ∫ y, OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ (x - y) * f y) =
      OAI.Analysis.Fourier.SquareFunction.convolveKernel (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f := by
    funext x
    unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel
    congr 1
    funext y
    simp only [smul_eq_mul, mul_comm]
  rw [he]
  have H := convolution_bound_of_schwartz_compact
    (OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hd) (bddAbove_norm_bochnerRieszKernel (by omega) hd)
    hp hpt ENNReal.ofReal_ne_top
    (fun g => by
      rw [convolveKernel_bochnerRiesz_eq hd g.integrable]
      exact (hb 1 (by norm_num) g).2) hf hfp hR hs
  exact ⟨⟨(OAI.Analysis.Fourier.SquareFunction.continuous_convolveKernel hf (OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hd) (bddAbove_norm_bochnerRieszKernel (by omega) hd)).aestronglyMeasurable, H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.eLpNorm_lt_top)⟩, H⟩
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Polar ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_polar_sphereMeasure {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ ω, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (n - 1)) * F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  let : NeZero n := ⟨by omega⟩
  let E := Space n
  let H := homeomorphUnitSphereProd E
  have h1 : (∫⁻ x, F x) = ∫⁻ x : ({(0 : E)}ᶜ : Set E), F x ∂volume.comap Subtype.val := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 : (∫⁻ x : ({(0 : E)}ᶜ : Set E), F x ∂volume.comap Subtype.val) =
      ∫⁻ z : sphere (0 : E) 1 × Ioi (0 : ℝ), F (z.2.1 • z.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
      H.measurableEmbedding (fun z ↦ F (H.symm z))
    simpa only [H, Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe,
      E, Space, finrank_euclideanSpace, Fintype.card_fin] using h
  rw [h1, h2, lintegral_prod _ (by fun_prop)]
  have hinner (ω : sphere (0 : E) 1) :
      (∫⁻ t : Ioi (0 : ℝ), F (t.1 • ω.1) ∂Measure.volumeIoiPow (n - 1)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) * F (t • ω.1) := by
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
    · exact lintegral_subtype_comap measurableSet_Ioi
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1)) * F (t • ω.1))
    · fun_prop
    · fun_prop
  simp_rw [hinner]
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, lintegral_map]
  · fun_prop
  · exact measurable_subtype_coe
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.AnnularIntegral ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫⁻ ω, ∫⁻ t in Icc a b, F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (ENNReal.ofReal (a ^ (n - 1)))⁻¹ * ∫⁻ x, F x := by
  let c := ENNReal.ofReal (a ^ (n - 1))
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ha _))
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let L := ∫⁻ ω, ∫⁻ t in Icc a b, F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n
  have hL : c * L ≤ ∫⁻ x, F x := by
    calc
      c * L = ∫⁻ ω, ∫⁻ t in Icc a b, c * F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        dsimp [L]
        rw [← lintegral_const_mul'' c (by fun_prop)]
        apply lintegral_congr
        intro ω
        exact (lintegral_const_mul'' c (by fun_prop)).symm
      _ ≤ ∫⁻ ω, ∫⁻ t in Icc a b, ENNReal.ofReal (t ^ (n - 1)) * F (t • ω)
          ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        apply lintegral_mono
        intro ω
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hpow : a ^ (n - 1) ≤ t ^ (n - 1) := pow_le_pow_left₀ ha.le ht.1 _
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl
      _ ≤ ∫⁻ ω, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) * F (t • ω)
          ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        apply lintegral_mono
        intro ω
        apply lintegral_mono' (Measure.restrict_mono (fun t ht ↦ ha.trans_le ht.1) le_rfl)
        exact le_rfl
      _ = ∫⁻ x, F x := (lintegral_polar_sphereMeasure hn hF).symm
  calc
    L = c⁻¹ * (c * L) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul]
    _ ≤ c⁻¹ * ∫⁻ x, F x := mul_le_mul' le_rfl hL
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.ProductNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_fun_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun z : X × Y ↦ f z.1) (ENNReal.ofReal p) (μ.prod ν) =
      eLpNorm f (ENNReal.ofReal p) μ * ν univ ^ (1 / p) := by
  have hm : AEStronglyMeasurable (fun z : X × Y ↦ f z.1) (μ.prod ν) :=
    (hf.comp measurable_fst).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const]
  rw [lintegral_mul_const'' _ (by fun_prop), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
theorem eLpNorm_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    eLpNorm (fun z : Space n × ℝ ↦ f (z.2 • z.1)) (ENNReal.ofReal p)
      ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).prod (volume.restrict (Icc a b))) ≤
    ((ENNReal.ofReal (a ^ (n - 1)))⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hm : Measurable (fun z : Space n × ℝ ↦ f (z.2 • z.1)) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,
    lintegral_prod _ (by fun_prop)]
  have H := lintegral_radial_annulus_le hn (hf.enorm.pow_const p) ha b
  have H' := ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hp.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)] using H'
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.RateAlgebra ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem radial_jacobian_factor (n : ℕ) {T : ℝ} (hT : 0 < T) (p : ℝ) :
    ((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) =
      ENNReal.ofReal T ^ (-((n - 1 : ℕ) : ℝ) / p) := by
  rw [ENNReal.ofReal_pow hT.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul]
  congr 1
  ring
theorem annular_time_rate {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) (p β : ℝ) :
    (ENNReal.ofReal T ^ (1 / p))⁻¹ *
      (ENNReal.ofReal ((3 * T) ^ β) *
        (2 * ((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p))) =
      ENNReal.ofReal (2 * 3 ^ β * T ^ (β - (n : ℝ) / p)) := by
  rw [← ENNReal.rpow_neg, radial_jacobian_factor n hT]
  simp only [ENNReal.ofReal_rpow_of_pos hT]
  have he : T ^ (-(1 / p)) * ((3 * T) ^ β * (2 * T ^ (-((n - 1 : ℕ) : ℝ) / p))) =
      2 * 3 ^ β * T ^ (β - (n : ℝ) / p) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hT.le]
    calc
      _ = 2 * 3 ^ β * (T ^ (-(1 / p)) * T ^ β * T ^ (-((n - 1 : ℕ) : ℝ) / p)) := by ring
      _ = 2 * 3 ^ β * T ^ (-(1 / p) + β + -((n - 1 : ℕ) : ℝ) / p) := by
        rw [← Real.rpow_add hT, ← Real.rpow_add hT]
      _ = _ := by
        congr 2
        rw [Nat.cast_sub hn]
        push_cast
        ring
  rw [← he]
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ T ^ (-(1 / p))),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (3 * T) ^ β),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
theorem annular_time_mass_cancel {T p : ℝ} (hT : 0 < T) (hp : 0 < p) (m : ℝ≥0∞) :
    (ENNReal.ofReal T ^ (1 / p))⁻¹ * (m * ENNReal.ofReal T) ^ (1 / p) = m ^ (1 / p) := by
  have hc : ENNReal.ofReal T ^ (1 / p) ≠ 0 :=
    ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top)
  have hct : ENNReal.ofReal T ^ (1 / p) ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p), mul_left_comm,
    ENNReal.inv_mul_cancel hc hct, mul_one]
theorem annular_inequality_normalize {n : ℕ} (hn : 1 ≤ n) {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) (β : ℝ) (c F U E m : ℝ≥0∞)
    (h : c * (F * ENNReal.ofReal T ^ (1 / p)) ≤
      ENNReal.ofReal ((3 * T) ^ β) *
        (2 * (((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) * U)) +
      E * (m * ENNReal.ofReal T) ^ (1 / p)) :
    c * F ≤ ENNReal.ofReal (2 * 3 ^ β * T ^ (β - (n : ℝ) / p)) * U + E * m ^ (1 / p) := by
  let v := ENNReal.ofReal T ^ (1 / p)
  have hv : v ≠ 0 := ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top)
  have hvt : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  calc
    c * F = v⁻¹ * (c * (F * v)) := by
      calc
        _ = c * F * (v⁻¹ * v) := by rw [ENNReal.inv_mul_cancel hv hvt, mul_one]
        _ = _ := by ring
    _ ≤ v⁻¹ * (ENNReal.ofReal ((3 * T) ^ β) *
        (2 * (((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) * U)) +
        E * (m * ENNReal.ofReal T) ^ (1 / p)) := mul_le_mul' le_rfl h
    _ = (v⁻¹ * (ENNReal.ofReal ((3 * T) ^ β) *
          (2 * ((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p)))) * U +
        E * (v⁻¹ * (m * ENNReal.ofReal T) ^ (1 / p)) := by ring
    _ = _ := by rw [annular_time_rate hn hT, annular_time_mass_cancel hT hp]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.NormPair ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_le_norm_pair {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F G H : X → ℂ} (hF : AEStronglyMeasurable F μ)
    (hG : AEStronglyMeasurable G μ) (hH : AEStronglyMeasurable H μ)
    {p W E : ℝ} (hp : 1 ≤ p) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ W * (‖G x‖ + ‖H x‖) + E) :
    eLpNorm F (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal W * (eLpNorm G (ENNReal.ofReal p) μ + eLpNorm H (ENNReal.ofReal p) μ) +
      ENNReal.ofReal E * μ univ ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let N : X → ℝ := fun x ↦ ‖G x‖ + ‖H x‖
  have hN : AEStronglyMeasurable N μ := hG.norm.add hH.norm
  have hnorm : eLpNorm N (ENNReal.ofReal p) μ ≤
      eLpNorm G (ENNReal.ofReal p) μ + eLpNorm H (ENNReal.ofReal p) μ := by
    calc
      _ ≤ eLpNorm (fun x ↦ ‖G x‖) (ENNReal.ofReal p) μ +
          eLpNorm (fun x ↦ ‖H x‖) (ENNReal.ofReal p) μ := eLpNorm_add_le hG.norm hH.norm hp1
      _ = _ := by rw [eLpNorm_norm, eLpNorm_norm]
  have hconst : eLpNorm (fun _ : X ↦ E) (ENNReal.ofReal p) μ =
      ENNReal.ofReal E * μ univ ^ (1 / p) := by
    rw [eLpNorm_const' _ (by positivity) ENNReal.ofReal_ne_top,
      Real.enorm_eq_ofReal hE, ENNReal.toReal_ofReal hp0.le]
  calc
    _ ≤ eLpNorm (fun x ↦ W * N x + E) (ENNReal.ofReal p) μ :=
      eLpNorm_mono_ae_real hbound
    _ ≤ eLpNorm (W • N) (ENNReal.ofReal p) μ + eLpNorm (fun _ : X ↦ E) (ENNReal.ofReal p) μ :=
      eLpNorm_add_le (hN.const_mul W) aestronglyMeasurable_const hp1
    _ = ENNReal.ofReal W * eLpNorm N (ENNReal.ofReal p) μ +
        ENNReal.ofReal E * μ univ ^ (1 / p) := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hW, hconst]
    _ ≤ _ := by gcongr
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.ShiftedAnnulus ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_Icc_add_right {F : ℝ → ℝ≥0∞} (hF : Measurable F) (a b d : ℝ) :
    (∫⁻ t in Icc a b, F (t + d)) = ∫⁻ t in Icc (a + d) (b + d), F t := by
  have H := (measurePreserving_add_right (volume : Measure ℝ) d).setLIntegral_comp_preimage
    (s := Icc (a + d) (b + d)) measurableSet_Icc hF
  have he : (fun t : ℝ ↦ t + d) ⁻¹' Icc (a + d) (b + d) = Icc a b := by
    ext t
    simp only [mem_preimage, mem_Icc, add_le_add_iff_right]
  simpa only [he] using H
theorem lintegral_shifted_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) {a : ℝ} (ha : 0 < a) (b : ℝ)
    {d : ℝ} (hd : 0 ≤ d) :
    (∫⁻ ω, ∫⁻ t in Icc a b, F ((t + d) • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (ENNReal.ofReal (a ^ (n - 1)))⁻¹ * ∫⁻ x, F x := by
  calc
    _ = ∫⁻ ω, ∫⁻ t in Icc (a + d) (b + d), F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_congr
      intro ω
      exact lintegral_Icc_add_right (F := fun t : ℝ ↦ F (t • ω)) (by fun_prop) a b d
    _ ≤ ∫⁻ ω, ∫⁻ t in Icc a (b + d), F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_mono
      intro ω
      apply lintegral_mono_set
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    _ ≤ _ := lintegral_radial_annulus_le hn hF ha (b + d)
theorem eLpNorm_shifted_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p)
    {a : ℝ} (ha : 0 < a) (b : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    eLpNorm (fun z : Space n × ℝ ↦ f ((z.2 + d) • z.1)) (ENNReal.ofReal p)
      ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).prod (volume.restrict (Icc a b))) ≤
    ((ENNReal.ofReal (a ^ (n - 1)))⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hm : Measurable (fun z : Space n × ℝ ↦ f ((z.2 + d) • z.1)) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, lintegral_prod _ (by fun_prop)]
  have H := lintegral_shifted_radial_annulus_le hn (hf.enorm.pow_const p) ha b hd
  have H' := ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hp.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)] using H'
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.AnnularNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem annular_norm_pair_bound {n : ℕ} (hn : 1 ≤ n)
    {G U : Space n → ℂ} (hG : Measurable G) (hU : Measurable U)
    {p c W E a b d : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (ha : 0 < a) (hd : 0 ≤ d)
    (hbound : ∀ ω : Space n, ‖ω‖ = 1 → ∀ t ∈ Icc a b,
      c * ‖G ω‖ ≤ W * (‖U (t • ω)‖ + ‖U ((t + d) • ω)‖) + E) :
    ENNReal.ofReal c * (eLpNorm G (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
      ENNReal.ofReal (b - a) ^ (1 / p)) ≤
    ENNReal.ofReal W * (2 * (((ENNReal.ofReal (a ^ (n - 1)))⁻¹) ^ (1 / p) *
      eLpNorm U (ENNReal.ofReal p) volume)) +
    ENNReal.ofReal E * (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ * ENNReal.ofReal (b - a)) ^ (1 / p) := by
  let μ := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).prod (volume.restrict (Icc a b))
  let F : Space n × ℝ → ℂ := fun z ↦ (c : ℂ) * G z.1
  let V : Space n × ℝ → ℂ := fun z ↦ U (z.2 • z.1)
  let Z : Space n × ℝ → ℂ := fun z ↦ U ((z.2 + d) • z.1)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hV : Measurable V := by dsimp [V]; fun_prop
  have hZ : Measurable Z := by dsimp [Z]; fun_prop
  have ho : ∀ᵐ z : Space n × ℝ ∂μ, ‖z.1‖ = 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet :
        MeasurableSet {z : Space n × ℝ | ‖z.1‖ = 1})).mpr
    filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
    exact Filter.Eventually.of_forall fun _ ↦ hω
  have ht : ∀ᵐ z : Space n × ℝ ∂μ, z.2 ∈ Icc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
  have hpoint : ∀ᵐ z ∂μ, ‖F z‖ ≤ W * (‖V z‖ + ‖Z z‖) + E := by
    filter_upwards [ho, ht] with z hz ht
    simpa only [F, V, Z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
      using hbound z.1 hz z.2 ht
  have H := eLpNorm_le_norm_pair μ hF.aestronglyMeasurable hV.aestronglyMeasurable
    hZ.aestronglyMeasurable hp hW hE hpoint
  have hnorm : eLpNorm F (ENNReal.ofReal p) μ =
      ENNReal.ofReal c * (eLpNorm G (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
        ENNReal.ofReal (b - a) ^ (1 / p)) := by
    change eLpNorm ((c : ℂ) • (fun z : Space n × ℝ ↦ G z.1)) _ _ = _
    have hc' : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    rw [eLpNorm_const_smul, hc']
    rw [eLpNorm_fun_fst (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (volume.restrict (Icc a b)) hG (by linarith)]
    simp only [Measure.restrict_apply_univ, Real.volume_Icc]
  rw [hnorm] at H
  have hVb := eLpNorm_radial_annulus_le hn hU (by linarith : 0 < p) ha b
  have hZb := eLpNorm_shifted_radial_annulus_le hn hU (by linarith : 0 < p) ha b hd
  have hmass : μ univ = OAI.Analysis.Fourier.Restriction.sphereMeasure n univ * ENNReal.ofReal (b - a) := by
    dsimp [μ]
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc]
  rw [hmass] at H
  apply H.trans
  gcongr
  simpa only [two_mul] using add_le_add hVb hZb
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Interpolation ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_le_of_enorm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {B : ℝ≥0∞} (hB : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ B) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      B ^ ((q - p) / q) * eLpNorm f (ENNReal.ofReal p) μ ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hdiff : 0 ≤ q - p := sub_nonneg.mpr hpq
  have H : eLpNorm f (ENNReal.ofReal q) μ ^ q ≤
      B ^ (q - p) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hf, OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hf,
      ← lintegral_const_mul'' _ (hf.enorm.pow_const p)]
    apply lintegral_mono_ae
    filter_upwards [hB] with x hx
    calc
      ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (q - p) * ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff hp.le]
        congr 1
        ring
      _ ≤ B ^ (q - p) * ‖f x‖ₑ ^ p := by
        exact mul_le_mul (ENNReal.rpow_le_rpow hx hdiff) le_rfl zero_le zero_le
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hq))
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hq)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at H'
  simpa only [div_eq_mul_inv, one_mul] using H'
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Truncation ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def amplitudeLow {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | ‖f x‖ ≤ t}.indicator f
public def amplitudeHigh {X : Type*} (f : X → ℂ) (t : ℝ) : X → ℂ :=
  {x | t < ‖f x‖}.indicator f
theorem amplitudeHigh_add_low {X : Type*} (f : X → ℂ) (t : ℝ) :
    (fun x ↦ amplitudeHigh f t x + amplitudeLow f t x) = f := by
  funext x
  by_cases hx : ‖f x‖ ≤ t
  · simp [amplitudeHigh, amplitudeLow, hx, not_lt.mpr hx]
  · simp [amplitudeHigh, amplitudeLow, hx, lt_of_not_ge hx]
theorem integrable_amplitudeLow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ) (t : ℝ) :
    Integrable (amplitudeLow f t) μ :=
  hf1.indicator (measurableSet_le hf.norm measurable_const)
theorem integrable_amplitudeHigh {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ) (t : ℝ) :
    Integrable (amplitudeHigh f t) μ :=
  hf1.indicator (measurableSet_lt measurable_const hf.norm)
theorem enorm_amplitudeLow_le {X : Type*} (f : X → ℂ) {t : ℝ} (_ : 0 ≤ t) (x : X) :
    ‖amplitudeLow f t x‖ₑ ≤ ENNReal.ofReal t := by
  by_cases hx : ‖f x‖ ≤ t
  · simpa [amplitudeLow, hx, ← ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  · simp [amplitudeLow, hx]
theorem memLp_amplitudeLow_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (amplitudeLow f t) 2 μ := by
  have hlow := integrable_amplitudeLow hf hf1 t
  have H := eLpNorm_le_of_enorm_bound μ hlow.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
    (Filter.Eventually.of_forall (enorm_amplitudeLow_le f ht))
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at H
  refine ⟨hlow.aestronglyMeasurable, H.trans_lt ?_⟩
  apply ENNReal.mul_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (memLp_one_iff_integrable.mpr hlow).eLpNorm_lt_top.ne
theorem lintegral_amplitudeHigh {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) = ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ∂μ := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  congr 1
  funext x
  by_cases hx : t < ‖f x‖ <;> simp [amplitudeHigh, hx]
theorem lintegral_amplitudeLow_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [← lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  congr 1
  funext x
  by_cases hx : ‖f x‖ ≤ t <;> simp [amplitudeLow, hx]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Amplitude ===
section
open _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def amplitudeBand {X : Type*} (f : X → ℂ) (l u : ℝ) : X → ℂ :=
  {x | l < ‖f x‖ ∧ ‖f x‖ ≤ u}.indicator f
theorem amplitudeBand_eq_high_sub_high {X : Type*} (f : X → ℂ)
    {l u : ℝ} (hlu : l ≤ u) (x : X) :
    amplitudeBand f l u x = amplitudeHigh f l x - amplitudeHigh f u x := by
  by_cases hl : l < ‖f x‖
  · by_cases hu : ‖f x‖ ≤ u
    · simp [amplitudeBand, amplitudeHigh, hl, hu, not_lt.mpr hu]
    · simp [amplitudeBand, amplitudeHigh, hl, hu, lt_of_not_ge hu]
  · have hu : ¬ u < ‖f x‖ := fun hu ↦ hl (hlu.trans_lt hu)
    simp [amplitudeBand, amplitudeHigh, hl, hu]
theorem measurable_amplitudeBand {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (l u : ℝ) :
    Measurable (amplitudeBand f l u) :=
  hf.indicator ((measurableSet_lt measurable_const hf.norm).inter
    (measurableSet_le hf.norm measurable_const))
theorem integrable_amplitudeBand {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (l u : ℝ) :
    Integrable (amplitudeBand f l u) μ :=
  hfi.indicator ((measurableSet_lt measurable_const hf.norm).inter
    (measurableSet_le hf.norm measurable_const))
theorem norm_amplitudeBand_le {X : Type*} (f : X → ℂ) (l u : ℝ) (x : X) :
    ‖amplitudeBand f l u x‖ ≤ ‖f x‖ := by
  by_cases hx : l < ‖f x‖ ∧ ‖f x‖ ≤ u <;> simp [amplitudeBand, hx]
theorem norm_amplitudeBand_le_upper {X : Type*} (f : X → ℂ) (l : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (x : X) : ‖amplitudeBand f l u x‖ ≤ u := by
  by_cases hx : l < ‖f x‖ ∧ ‖f x‖ ≤ u
  · simp [amplitudeBand, hx]
  · simp [amplitudeBand, hx, hu]
theorem amplitudeBand_eq_zero_of_le {X : Type*} (f : X → ℂ) (l u : ℝ)
    {x : X} (hx : ‖f x‖ ≤ l) : amplitudeBand f l u x = 0 := by
  simp [amplitudeBand, not_lt.mpr hx]
theorem sum_amplitudeBand_high {X : Type*} (f : X → ℂ) (a : ℕ → ℝ)
    (ha : Monotone a) (N : ℕ) (x : X) :
    (∑ k ∈ Finset.range N, amplitudeBand f (a k) (a (k + 1)) x) =
      amplitudeHigh f (a 0) x - amplitudeHigh f (a N) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, amplitudeBand_eq_high_sub_high f (ha (Nat.le_succ N))]
    ring
theorem sum_amplitudeBand_low {X : Type*} (f : X → ℂ) (a : ℕ → ℝ)
    (ha : Antitone a) (N : ℕ) (x : X) :
    (∑ k ∈ Finset.range N, amplitudeBand f (a (k + 1)) (a k) x) =
      amplitudeHigh f (a N) x - amplitudeHigh f (a 0) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, amplitudeBand_eq_high_sub_high f (ha (Nat.le_succ N))]
    ring
theorem tendsto_amplitudeBand {X : Type*} (f : X → ℂ) (x : X) :
    Tendsto (fun N : ℕ ↦ amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x)
      atTop (𝓝 (f x)) := by
  by_cases hz : f x = 0
  · have he : (fun N : ℕ ↦ amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x) =
        (fun _ ↦ 0) := by
      funext N
      simp [amplitudeBand, hz]
    rw [he, hz]
    exact tendsto_const_nhds
  · have hn : 0 < ‖f x‖ := norm_pos_iff.mpr hz
    have hlo : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ^ N < ‖f x‖ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds hn)
    have hhi : ∀ᶠ N : ℕ in atTop, ‖f x‖ ≤ (2 : ℝ) ^ N :=
      (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))) ‖f x‖
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hlo, hhi] with N hN hN'
    exact (Set.indicator_of_mem (show x ∈ {y | (1 / 2 : ℝ) ^ N < ‖f y‖ ∧
      ‖f y‖ ≤ (2 : ℝ) ^ N} from ⟨hN, hN'⟩) f).symm
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.FourierAmplitude ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem angularFourier_const_mul {n : ℕ} (c : ℂ) (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ c * f x) ξ = c * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring
theorem angularFourier_congr_ae {n : ℕ} {f g : Space n → ℂ}
    (h : f =ᵐ[volume] g) (ξ : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [hx]
theorem angularFourier_integrand_integrable {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (ξ : Space n) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x) := by
  have hm : AEStronglyMeasurable
      (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) volume :=
    (show Continuous (fun x : Space n ↦
      Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) by fun_prop).aestronglyMeasurable
  apply hf.norm.mono' (hm.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  simp [Complex.norm_exp]
theorem angularFourier_add {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x + g x) ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ + OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  simp_rw [mul_add]
  exact integral_add (angularFourier_integrand_integrable hf ξ)
    (angularFourier_integrand_integrable hg ξ)
theorem angularFourier_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Space n → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (f i) ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s (fun i hi ↦ angularFourier_integrand_integrable (hf i hi) ξ)
theorem angularFourier_eq_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  simpa only [smul_smul, mul_inv_cancel₀ hπ, one_smul] using
    OAI.Analysis.Fourier.Wave.angularFourier_scaled f ((2 * Real.pi)⁻¹ • ξ)
theorem continuous_angularFourier {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) : Continuous (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) := by
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  convert hF.comp (show Continuous (fun ξ : Space n ↦ (2 * Real.pi)⁻¹ • ξ) by fun_prop) using 1
  funext ξ
  exact angularFourier_eq_scaled f ξ
theorem tendsto_angularFourier_amplitudeBand {n : ℕ} {f : Space n → ℂ}
    (hf : Measurable f) (hfi : Integrable f) (ξ : Space n) :
    Tendsto (fun N : ℕ ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      (amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) ξ)
      atTop (𝓝 (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
  · intro N
    exact (angularFourier_integrand_integrable
      (integrable_amplitudeBand hf hfi _ _) ξ).aestronglyMeasurable
  · exact hfi.norm
  · intro N
    filter_upwards [] with x
    simpa [norm_mul, Complex.norm_exp] using
      norm_amplitudeBand_le f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x
  · filter_upwards [] with x
    exact tendsto_const_nhds.mul (tendsto_amplitudeBand f x)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Translations ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem angularFourier_translate {n : ℕ} (f : Space n → ℂ) (z ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z)) ξ =
      Complex.exp (-Complex.I * ((inner ℝ z ξ : ℝ) : ℂ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_add_right_eq_self (fun x : Space n ↦
    Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f (x - z)) z]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring
theorem angularFourier_indicator_ball {n : ℕ} (r : ℝ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ))) ξ =
      ∫ x in ball (0 : Space n) r, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  have he : (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      (ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ)) x) =
      (ball (0 : Space n) r).indicator (fun x ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) := by
    funext x
    by_cases hx : x ∈ ball (0 : Space n) r <;> simp [hx]
  rw [he, integral_indicator measurableSet_ball]
theorem small_ball_fourier_lower {n : ℕ} {r : ℝ} (hr : r ≤ 1 / 4)
    {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    volume.real (ball (0 : Space n) r) / 2 ≤
      ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ))) ξ‖ := by
  let μ := (volume : Measure (Space n)).restrict (ball 0 r)
  have : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (ball (0 : Space n) r) < ⊤)⟩
  have hm : Measurable (fun x : Space n ↦ -(inner ℝ x ξ)) := by fun_prop
  have hs : ∀ᵐ x ∂μ, |-(inner ℝ x ξ)| ≤ 1 / 4 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx
    rw [abs_neg]
    calc
      _ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
      _ ≤ 1 / 4 := by linarith
  have H := small_phase_integral_lower_bound μ (fun x : Space n ↦ -(inner ℝ x ξ)) hm hs
  rw [angularFourier_indicator_ball]
  simpa only [Measure.real, μ, Measure.restrict_apply_univ, Complex.ofReal_neg, mul_neg, neg_mul] using H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.FarField ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem farField_distance_error {n : ℕ} {ω y : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) (hy : ‖y‖ ≤ t / 2) :
    |‖t • ω - y‖ - t + inner ℝ ω y| ≤ ‖y‖ ^ 2 / t := by
  have hi : |inner ℝ ω y| ≤ ‖y‖ := by
    simpa only [hω, one_mul] using abs_real_inner_le_norm ω y
  have htω : ‖t • ω‖ = t := by simp [norm_smul, hω, abs_of_pos ht]
  have ha : t / 2 ≤ ‖t • ω - y‖ := by
    have H := norm_sub_norm_le (t • ω) y
    rw [htω] at H
    linarith
  have hb : t / 2 ≤ t - inner ℝ ω y := by
    have := (abs_le.mp hi).2
    linarith
  have hs : ‖t • ω - y‖ ^ 2 =
      t ^ 2 - 2 * t * inner ℝ ω y + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, htω, real_inner_smul_left]
    ring
  have hisq : (inner ℝ ω y) ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hi
  have hd : 0 ≤ ‖t • ω - y‖ - t + inner ℝ ω y := by
    nlinarith [norm_nonneg (t • ω - y)]
  rw [abs_of_nonneg hd, le_div_iff₀ ht]
  have H := mul_nonneg hd (show 0 ≤ ‖t • ω - y‖ + (t - inner ℝ ω y) - t by linarith)
  nlinarith
theorem farField_norm_comparable {n : ℕ} {ω y : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) (hy : ‖y‖ ≤ t / 2) :
    t / 2 ≤ ‖t • ω - y‖ ∧ ‖t • ω - y‖ ≤ 3 * t / 2 := by
  have htω : ‖t • ω‖ = t := by simp [norm_smul, hω, abs_of_pos ht]
  have H := norm_sub_norm_le (t • ω) y
  have J := norm_sub_le (t • ω) y
  rw [htω] at H J
  constructor <;> linarith
theorem farField_norm_ratio {n : ℕ} {ω y : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    |‖t • ω - y‖ / t - 1| ≤ ‖y‖ / t := by
  have htω : ‖t • ω‖ = t := by simp [norm_smul, hω, abs_of_pos ht]
  have H := norm_sub_norm_le (t • ω) y
  have J := norm_sub_le (t • ω) y
  rw [htω] at H J
  have he : ‖t • ω - y‖ / t - 1 = (‖t • ω - y‖ - t) / t := by
    field_simp
  rw [he, abs_div, abs_of_pos ht, div_le_div_iff_of_pos_right ht, abs_le]
  constructor <;> linarith
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.RadialModel ===
section
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem exists_rpow_local_lipschitz (β : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 2),
      |s ^ β - 1| ≤ L * |s - 1| ∧ |s ^ β| ≤ 1 + L := by
  have hd : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ β) (Icc (1 / 2 : ℝ) (3 / 2)) := by
    apply contDiffOn_id.rpow_const_of_ne
    intro s hs
    change s ≠ 0
    linarith [hs.1]
  obtain ⟨L, hL⟩ := hd.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro s hs
  have H : |s ^ β - 1| ≤ (L : ℝ) * |s - 1| := by
    simpa only [Real.dist_eq, Real.one_rpow] using hL.dist_le_mul s hs 1 (by norm_num)
  refine ⟨H, ?_⟩
  have J : |s - 1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hs.1, hs.2])
  have K := abs_add_le (s ^ β - 1) (1 : ℝ)
  have H' := H.trans (mul_le_mul_of_nonneg_left J L.coe_nonneg)
  simp only [sub_add_cancel, abs_one] at K
  linarith
public def radialOscillation (A B t : ℝ) : ℝ := A * Real.cos t + B * Real.sin t
theorem abs_radialOscillation_le (A B t : ℝ) :
    |radialOscillation A B t| ≤ |A| + |B| := by
  unfold radialOscillation
  calc
    _ ≤ |A * Real.cos t| + |B * Real.sin t| := abs_add_le _ _
    _ = |A| * |Real.cos t| + |B| * |Real.sin t| := by simp only [abs_mul]
    _ ≤ |A| * 1 + |B| * 1 := add_le_add
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = _ := by ring
theorem radialOscillation_lipschitz (A B s t : ℝ) :
    |radialOscillation A B s - radialOscillation A B t| ≤
      (|A| + |B|) * |s - t| := by
  have he : radialOscillation A B s - radialOscillation A B t =
      A * (Real.cos s - Real.cos t) + B * (Real.sin s - Real.sin t) := by
    unfold radialOscillation
    ring
  rw [he]
  calc
    _ ≤ |A * (Real.cos s - Real.cos t)| + |B * (Real.sin s - Real.sin t)| := abs_add_le _ _
    _ = |A| * |Real.cos s - Real.cos t| + |B| * |Real.sin s - Real.sin t| := by
      simp only [abs_mul]
    _ ≤ |A| * |s - t| + |B| * |s - t| := add_le_add
      (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _))
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.KernelExpansion ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem farField_kernel_expansion {n : ℕ} (K : Space n → ℂ) (β A B C : ℝ)
    (hC : 0 ≤ C)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖(‖x‖ ^ β : ℝ) * K x - (radialOscillation A B ‖x‖ : ℝ)‖ ≤ C / ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ω y : Space n) (t : ℝ), ‖ω‖ = 1 → 2 ≤ t →
      ‖y‖ ≤ t / 2 →
      ‖(t ^ β : ℝ) * K (t • ω - y) -
        (radialOscillation A B (t - inner ℝ ω y) : ℝ)‖ ≤
          D * (1 + ‖y‖ ^ 2) / t := by
  obtain ⟨L, hL, hLip⟩ := exists_rpow_local_lipschitz (-β)
  let H := |A| + |B|
  have hH : 0 ≤ H := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨2 * (L + 1) * C + (L + 1) * H, by positivity, ?_⟩
  intro ω y t hω ht hy
  have ht0 : 0 < t := by linarith
  let r := ‖t • ω - y‖
  let b := t - inner ℝ ω y
  have hr := farField_norm_comparable hω ht0 hy
  have hr0 : 0 < r := by dsimp [r]; linarith [hr.1]
  have hr1 : 1 ≤ r := by dsimp [r]; linarith [hr.1]
  have hrs : r / t ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor
    · apply (le_div_iff₀ ht0).mpr
      dsimp [r]; linarith [hr.1]
    · apply (div_le_iff₀ ht0).mpr
      dsimp [r]; linarith [hr.2]
  let q := (r / t) ^ (-β)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (div_nonneg hr0.le ht0.le) _
  have hq1 : |q - 1| ≤ L * (‖y‖ / t) :=
    (hLip _ hrs).1.trans (mul_le_mul_of_nonneg_left (farField_norm_ratio hω ht0) hL)
  have hq : |q| ≤ L + 1 := by simpa only [add_comm] using (hLip _ hrs).2
  have hqr : q * r ^ β = t ^ β := by
    dsimp [q]
    rw [Real.rpow_neg (div_nonneg hr0.le ht0.le), Real.div_rpow hr0.le ht0.le, inv_div]
    exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hr0 _))
  have he : ((t ^ β : ℝ) : ℂ) * K (t • ω - y) - (radialOscillation A B b : ℝ) =
      (q : ℂ) * ((r ^ β : ℝ) * K (t • ω - y) - (radialOscillation A B r : ℝ)) +
      ((q - 1 : ℝ) : ℂ) * (radialOscillation A B r : ℝ) +
      ((radialOscillation A B r - radialOscillation A B b : ℝ) : ℂ) := by
    rw [← hqr]
    push_cast
    ring
  have hphase : |radialOscillation A B r - radialOscillation A B b| ≤ H * (‖y‖ ^ 2 / t) := by
    apply (radialOscillation_lipschitz A B r b).trans
    apply mul_le_mul_of_nonneg_left _ hH
    rw [show r - b = ‖t • ω - y‖ - t + inner ℝ ω y by dsimp [r, b]; ring]
    exact farField_distance_error hω ht0 hy
  have hrem : C / r ≤ 2 * C / t := by
    apply (div_le_div_iff₀ hr0 ht0).mpr
    have H' := mul_le_mul_of_nonneg_left hr.1 (show 0 ≤ 2 * C by positivity)
    dsimp [r]
    nlinarith
  calc
    _ ≤ |q| * ‖(r ^ β : ℝ) * K (t • ω - y) - (radialOscillation A B r : ℝ)‖ +
        |q - 1| * |radialOscillation A B r| +
        |radialOscillation A B r - radialOscillation A B b| := by
      rw [he]
      calc
        _ ≤ ‖(q : ℂ) * ((r ^ β : ℝ) * K (t • ω - y) - (radialOscillation A B r : ℝ))‖ +
            ‖((q - 1 : ℝ) : ℂ) * (radialOscillation A B r : ℝ)‖ +
            ‖((radialOscillation A B r - radialOscillation A B b : ℝ) : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (L + 1) * (2 * C / t) + (L * (‖y‖ / t)) * H + H * (‖y‖ ^ 2 / t) := by
      gcongr
      · exact (hK _ hr1).trans hrem
      · exact abs_radialOscillation_le A B r
    _ = (2 * (L + 1) * C + L * H * ‖y‖ + H * ‖y‖ ^ 2) / t := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ ht0.le
      have hy' : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 by nlinarith [sq_nonneg ‖y‖])
        (show 0 ≤ 2 * (L + 1) * C by positivity)
      have h2 := mul_le_mul_of_nonneg_left hy' (mul_nonneg hL hH)
      have h3 := mul_le_mul_of_nonneg_left (show ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 by linarith) hH
      nlinarith
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Outgoing ===
section
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem radialOscillation_outgoing (A B θ : ℝ) :
    (radialOscillation A B θ : ℂ) - Complex.I *
      (radialOscillation A B (θ + Real.pi / 2) : ℝ) =
    ((A : ℂ) - Complex.I * (B : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp only [radialOscillation, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring_nf
  simp [Complex.I_sq]
theorem outgoing_coefficient_ne_zero {A B : ℝ} (h : 0 < A ^ 2 + B ^ 2) :
    (A : ℂ) - Complex.I * (B : ℂ) ≠ 0 := by
  intro H
  have hr := congrArg Complex.re H
  have hi := congrArg Complex.im H
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, mul_zero, zero_mul, Complex.I_im, sub_self, sub_zero, Complex.zero_re] at hr
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.ofReal_re, Complex.I_im, one_mul, mul_zero, zero_add, zero_sub, Complex.zero_im, neg_eq_zero] at hi
  nlinarith
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.ConvolutionExpansion ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def radialConvolutionModel {n : ℕ} (A B : ℝ) (f : Space n → ℂ)
    (ω : Space n) (t : ℝ) : ℂ :=
  ∫ y, (radialOscillation A B (t - inner ℝ ω y) : ℝ) * f y
theorem integrable_radialConvolutionModel {n : ℕ} (A B t : ℝ) (ω : Space n)
    {f : Space n → ℂ} (hf : Integrable f) :
    Integrable (fun y ↦ (radialOscillation A B (t - inner ℝ ω y) : ℝ) * f y) := by
  apply hf.bdd_mul (c := |A| + |B|)
  · have hm : Continuous (fun y : Space n ↦
        ((radialOscillation A B (t - inner ℝ ω y) : ℝ) : ℂ)) := by
      dsimp [radialOscillation]
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [] with y
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_radialOscillation_le A B (t - inner ℝ ω y)
theorem radialConvolutionModel_outgoing {n : ℕ} (A B t : ℝ) (ω : Space n)
    {f : Space n → ℂ} (hf : Integrable f) :
    radialConvolutionModel A B f ω t - Complex.I *
      radialConvolutionModel A B f ω (t + Real.pi / 2) =
    ((A : ℂ) - Complex.I * (B : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) *
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω := by
  unfold radialConvolutionModel OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_const_mul, ← integral_sub (integrable_radialConvolutionModel A B t ω hf)
    ((integrable_radialConvolutionModel A B (t + Real.pi / 2) ω hf).const_mul Complex.I),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  have he := radialOscillation_outgoing A B (t - inner ℝ ω y)
  rw [show t - inner ℝ ω y + Real.pi / 2 = t + Real.pi / 2 - inner ℝ ω y by ring] at he
  have hp : Complex.exp (Complex.I * ((t - inner ℝ ω y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) *
        Complex.exp (-Complex.I * ((inner ℝ y ω : ℝ) : ℂ)) := by
    rw [real_inner_comm y ω, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    rw [div_eq_mul_inv, ← Complex.exp_neg]
    congr 2
    ring
  rw [hp] at he
  calc
    _ = (((radialOscillation A B (t - inner ℝ ω y) : ℝ) : ℂ) - Complex.I *
      (radialOscillation A B (t + Real.pi / 2 - inner ℝ ω y) : ℝ)) * f y := by ring
    _ = _ := by rw [he]; ring
public def sphericalKernelConvolution {n : ℕ} (K f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y, K (x - y) * f y
theorem integrable_sphericalKernelConvolution {n : ℕ} {K f : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M)
    (hf : Integrable f) (x : Space n) : Integrable (fun y ↦ K (x - y) * f y) := by
  exact hf.bdd_mul ((hKm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ hK (x - y))
theorem convolution_radialModel_error {n : ℕ} {K f : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f)
    (A B t P R E : ℝ) (ω : Space n) (_ : 0 ≤ E)
    (hfs : ∀ y, R < ‖y‖ → f y = 0)
    (herror : ∀ y, ‖y‖ ≤ R →
      ‖(P : ℂ) * K (t • ω - y) - (radialOscillation A B (t - inner ℝ ω y) : ℝ)‖ ≤ E) :
    ‖(P : ℂ) * sphericalKernelConvolution K f (t • ω) -
      radialConvolutionModel A B f ω t‖ ≤ E * ∫ y, ‖f y‖ := by
  let g := fun y : Space n ↦ ((P : ℂ) * K (t • ω - y) -
    (radialOscillation A B (t - inner ℝ ω y) : ℝ)) * f y
  have hg : Integrable g := by
    have H := ((integrable_sphericalKernelConvolution hKm hK hf (t • ω)).const_mul (P : ℂ)).sub
      (integrable_radialConvolutionModel A B t ω hf)
    convert H using 1
    funext y
    dsimp [g]
    ring
  have heq : (P : ℂ) * sphericalKernelConvolution K f (t • ω) -
      radialConvolutionModel A B f ω t = ∫ y, g y := by
    unfold sphericalKernelConvolution radialConvolutionModel
    rw [← integral_const_mul, ← integral_sub
      ((integrable_sphericalKernelConvolution hKm hK hf (t • ω)).const_mul (P : ℂ))
      (integrable_radialConvolutionModel A B t ω hf)]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [g]
    ring
  rw [heq, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono hg.norm (hf.norm.const_mul E)
  intro y
  by_cases hy : ‖y‖ ≤ R
  · dsimp [g]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (herror y hy) (norm_nonneg _)
  · simp only [g, hfs y (lt_of_not_ge hy), mul_zero, norm_zero, le_refl]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.TwoRadius ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem twoRadius_fourier_bound {n : ℕ} {K : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    (β A B C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖(‖x‖ ^ β : ℝ) * K x - (radialOscillation A B ‖x‖ : ℝ)‖ ≤ C / ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℝ), 0 ≤ R → ∀ (f : Space n → ℂ), Integrable f →
      (∀ y, R < ‖y‖ → f y = 0) → ∀ (ω : Space n) (t : ℝ),
      ‖ω‖ = 1 → 2 ≤ t → 2 * R ≤ t →
      ‖(A : ℂ) - Complex.I * (B : ℂ)‖ * ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω‖ ≤
        t ^ β * ‖sphericalKernelConvolution K f (t • ω)‖ +
        (t + Real.pi / 2) ^ β * ‖sphericalKernelConvolution K f ((t + Real.pi / 2) • ω)‖ +
        D * (1 + R ^ 2) / t * ∫ y, ‖f y‖ := by
  obtain ⟨D, hD, hExp⟩ := farField_kernel_expansion K β A B C hC hK
  refine ⟨2 * D, by positivity, ?_⟩
  intro R hR f hf hfs ω t hω ht hRt
  have ht0 : 0 < t := by linarith
  have herr (s : ℝ) (hs : t ≤ s) :
      ‖(s ^ β : ℝ) * sphericalKernelConvolution K f (s • ω) - radialConvolutionModel A B f ω s‖ ≤
        (D * (1 + R ^ 2) / t) * ∫ y, ‖f y‖ := by
    apply convolution_radialModel_error hKm hKb hf A B s (s ^ β) R
      (D * (1 + R ^ 2) / t) ω (by positivity) hfs
    intro y hy
    have hs0 : 0 < s := ht0.trans_le hs
    have hy' : ‖y‖ ≤ s / 2 := by linarith
    apply (hExp ω y s hω (ht.trans hs) hy').trans
    have hsq : ‖y‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).mpr hy
    calc
      _ ≤ D * (1 + R ^ 2) / s := by gcongr
      _ ≤ D * (1 + R ^ 2) / t := div_le_div_of_nonneg_left (by positivity) ht0 hs
  have hmodel (s : ℝ) (hs : t ≤ s) :
      ‖radialConvolutionModel A B f ω s‖ ≤
        s ^ β * ‖sphericalKernelConvolution K f (s • ω)‖ +
        (D * (1 + R ^ 2) / t) * ∫ y, ‖f y‖ := by
    have H := norm_sub_norm_le (radialConvolutionModel A B f ω s)
      (((s ^ β : ℝ) : ℂ) * sphericalKernelConvolution K f (s • ω))
    rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (ht0.trans_le hs) _)] at H
    linarith [herr s hs]
  have hs : t ≤ t + Real.pi / 2 := by linarith [Real.pi_pos]
  have H := norm_sub_le (radialConvolutionModel A B f ω t)
    (Complex.I * radialConvolutionModel A B f ω (t + Real.pi / 2))
  rw [radialConvolutionModel_outgoing A B t ω hf, norm_mul, norm_mul,
    norm_mul, Complex.norm_I, one_mul] at H
  have hexp : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [hexp, mul_one] at H
  have H1 := hmodel t le_rfl
  have H2 := hmodel (t + Real.pi / 2) hs
  calc
    _ ≤ (t ^ β * ‖sphericalKernelConvolution K f (t • ω)‖ +
          D * (1 + R ^ 2) / t * ∫ y, ‖f y‖) +
        ((t + Real.pi / 2) ^ β * ‖sphericalKernelConvolution K f ((t + Real.pi / 2) • ω)‖ +
          D * (1 + R ^ 2) / t * ∫ y, ‖f y‖) := H.trans (add_le_add H1 H2)
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.TwoRadiusNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem measurable_sphericalKernelConvolution {n : ℕ} {K f : Space n → ℂ}
    (hK : Measurable K) (hf : Measurable f) : Measurable (sphericalKernelConvolution K f) := by
  have H : Measurable (fun z : Space n × Space n ↦ K (z.1 - z.2) * f z.2) := by fun_prop
  exact H.stronglyMeasurable.integral_prod_right'.measurable
theorem twoRadius_fourier_norm_bound {n : ℕ} (hn : 1 ≤ n) {K : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    (β A B C : ℝ) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖(‖x‖ ^ β : ℝ) * K x - (radialOscillation A B ‖x‖ : ℝ)‖ ≤ C / ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℝ), 0 ≤ R → ∀ (f : Space n → ℂ), Measurable f → Integrable f →
      (∀ y, R < ‖y‖ → f y = 0) → ∀ (p T : ℝ), 1 ≤ p → 2 ≤ T → 2 * R ≤ T → Real.pi / 2 ≤ T →
      ENNReal.ofReal ‖(A : ℂ) - Complex.I * (B : ℂ)‖ *
        (eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) * ENNReal.ofReal T ^ (1 / p)) ≤
      ENNReal.ofReal ((3 * T) ^ β) * (2 * (((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) *
        eLpNorm (sphericalKernelConvolution K f) (ENNReal.ofReal p) volume)) +
      ENNReal.ofReal (D * (1 + R ^ 2) / T * ∫ y, ‖f y‖) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ * ENNReal.ofReal T) ^ (1 / p) := by
  obtain ⟨D, hD, hpoint⟩ := twoRadius_fourier_bound hKm hKb β A B C hC hK
  refine ⟨D, hD, ?_⟩
  intro R hR f hfm hfi hfs p T hp hT hRT hpi
  have hT0 : 0 < T := by linarith
  have H := annular_norm_pair_bound (c := ‖(A : ℂ) - Complex.I * (B : ℂ)‖)
    (W := (3 * T) ^ β) (E := D * (1 + R ^ 2) / T * ∫ y, ‖f y‖)
    hn (continuous_angularFourier hfi).measurable
    (measurable_sphericalKernelConvolution hKm hfm) hp (norm_nonneg _)
    (Real.rpow_nonneg (by positivity) β)
    (show 0 ≤ D * (1 + R ^ 2) / T * ∫ y, ‖f y‖ by positivity) hT0
    (show 0 ≤ Real.pi / 2 by positivity) (b := 2 * T) ?_
  · simpa only [show 2 * T - T = T by ring] using H
  intro ω hω t ht
  have ht0 : 0 < t := hT0.trans_le ht.1
  have H := hpoint R hR f hfi hfs ω t hω (hT.trans ht.1) (hRT.trans ht.1)
  apply H.trans
  have htl : t ≤ 3 * T := by linarith [ht.2]
  have htu : t + Real.pi / 2 ≤ 3 * T := by linarith [ht.2]
  have htp : 0 ≤ t + Real.pi / 2 := by positivity
  have h1 := Real.rpow_le_rpow ht0.le htl hβ
  have h2 := Real.rpow_le_rpow htp htu hβ
  have h3 : D * (1 + R ^ 2) / t ≤ D * (1 + R ^ 2) / T :=
    div_le_div_of_nonneg_left (by positivity) hT0 ht.1
  calc
    _ ≤ (3 * T) ^ β * ‖sphericalKernelConvolution K f (t • ω)‖ +
        (3 * T) ^ β * ‖sphericalKernelConvolution K f ((t + Real.pi / 2) • ω)‖ +
        D * (1 + R ^ 2) / T * ∫ y, ‖f y‖ := by gcongr
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.BRFarField ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem bochnerRiesz_farField_norm {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ R : ℝ, 0 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ y, R < ‖y‖ → f y = 0) →
      ∀ p T : ℝ, 1 ≤ p → 2 ≤ T → 2 * R ≤ T → Real.pi / 2 ≤ T →
      ENNReal.ofReal c * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (2 * 3 ^ (((n : ℝ) + 2 * δ + 1) / 2) *
        T ^ (((n : ℝ) + 2 * δ + 1) / 2 - (n : ℝ) / p)) *
        eLpNorm (sphericalKernelConvolution (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f) (ENNReal.ofReal p) volume +
      ENNReal.ofReal (D * (1 + R ^ 2) / T * ∫ y, ‖f y‖) *
        OAI.Analysis.Fourier.Restriction.sphereMeasure n univ ^ (1 / p) := by
  obtain ⟨A, B, C, hC, hAB, hAs⟩ := OAI.Analysis.Fourier.Radial.bochnerRieszKernel_asymptotic hn hδ
  obtain ⟨M, hM⟩ := OAI.Analysis.Fourier.BochnerRiesz.bddAbove_norm_bochnerRieszKernel hn hδ
  have hKb (x : Space n) : ‖OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ x‖ ≤ M := hM (mem_range_self x)
  have hβ : 0 ≤ ((n : ℝ) + 2 * δ + 1) / 2 := by positivity
  obtain ⟨D, hD, H⟩ := twoRadius_fourier_norm_bound hn
    (OAI.Analysis.Fourier.Radial.continuous_bochnerRieszKernel hδ).measurable hKb
    (((n : ℝ) + 2 * δ + 1) / 2) A B C hβ hC hAs
  refine ⟨‖(A : ℂ) - Complex.I * (B : ℂ)‖, D,
    norm_pos_iff.mpr (outgoing_coefficient_ne_zero hAB), hD, ?_⟩
  intro R hR f hfm hfi hfs p T hp hT hRT hpi
  exact annular_inequality_normalize hn (by linarith) (by linarith)
    (((n : ℝ) + 2 * δ + 1) / 2) _ _ _ _ _ (H R hR f hfm hfi hfs p T hp hT hRT hpi)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.CriticalInput ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def restrictionInputExponent (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) + 1)
theorem restrictionInputExponent_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 < restrictionInputExponent n ∧ restrictionInputExponent n < 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold restrictionInputExponent
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith
theorem div_restrictionInputExponent {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / restrictionInputExponent n = ((n : ℝ) + 1) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold restrictionInputExponent
  field_simp
theorem bochnerRieszIndex_restrictionInputExponent {n : ℕ} (hn : 2 ≤ n) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal (restrictionInputExponent n)) = 0 := by
  have hp := restrictionInputExponent_bounds hn
  have hp0 : 0 < restrictionInputExponent n := by linarith
  have hi : 0 ≤ (restrictionInputExponent n)⁻¹ - 1 / 2 := by
    have : 1 / 2 < 1 / restrictionInputExponent n := by
      exact one_div_lt_one_div_of_lt hp0 hp.2
    simpa only [one_div] using sub_nonneg.mpr this.le
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, abs_of_nonneg hi]
  have he : (n : ℝ) * ((restrictionInputExponent n)⁻¹ - 1 / 2) - 1 / 2 = 0 := by
    have H := div_restrictionInputExponent hn
    rw [div_eq_mul_inv] at H
    linarith
  rw [he, max_self]
theorem bochnerRiesz_critical_farField (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D B : ℝ, 0 < c ∧ 0 ≤ D ∧ 0 < B ∧ ∀ R : ℝ, 0 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → MemLp f (ENNReal.ofReal (restrictionInputExponent n)) volume →
      (∀ y, R < ‖y‖ → f y = 0) → ∀ T : ℝ, 2 ≤ T → 2 * R ≤ T → Real.pi / 2 ≤ T →
      ENNReal.ofReal c * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n))
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (B * T ^ δ) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume +
      ENNReal.ofReal (D * (1 + R ^ 2) / T * ∫ y, ‖f y‖) *
        OAI.Analysis.Fourier.Restriction.sphereMeasure n univ ^ (1 / restrictionInputExponent n) := by
  have hp := restrictionInputExponent_bounds hn
  obtain ⟨c, D, hc, hD, H⟩ := bochnerRiesz_farField_norm (by omega : 1 ≤ n) hδ
  obtain ⟨B, hB, HB⟩ := OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_bochnerRiesz_compact_convolution hls hn
    (ENNReal.one_le_ofReal.mpr hp.1.le) ENNReal.ofReal_ne_top
    (show OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (ENNReal.ofReal (restrictionInputExponent n)) < δ by
      rw [bochnerRieszIndex_restrictionInputExponent hn]; exact hδ)
  refine ⟨c, D, 2 * 3 ^ (((n : ℝ) + 2 * δ + 1) / 2) * B, hc, hD, by positivity, ?_⟩
  intro R hR f hfm hfi hfp hfs T hT hRT hpi
  have he : ((n : ℝ) + 2 * δ + 1) / 2 - (n : ℝ) / restrictionInputExponent n = δ := by
    rw [div_restrictionInputExponent hn]
    ring
  have H := H R hR f hfm hfi hfs (restrictionInputExponent n) T hp.1.le hT hRT hpi
  rw [he] at H
  have HB := (HB f hfi hfp R hR hfs).2
  change eLpNorm (sphericalKernelConvolution (OAI.Analysis.Fourier.Radial.bochnerRieszKernel δ) f) _ _ ≤ _ at HB
  apply H.trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ ENNReal.ofReal (2 * 3 ^ (((n : ℝ) + 2 * δ + 1) / 2) * T ^ δ) *
        (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) :=
      mul_le_mul' le_rfl HB
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.CompactNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_compact_eq_restrict {n : ℕ} {f : Space n → ℂ} {R : ℝ}
    (hs : ∀ x, R < ‖x‖ → f x = 0) (p : ℝ≥0∞) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict (closedBall 0 R)) := by
  have he : (closedBall (0 : Space n) R).indicator f = f := by
    funext x
    by_cases hx : x ∈ closedBall (0 : Space n) R
    · simp only [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hs x (by simpa only [mem_closedBall, dist_zero_right, not_le] using hx)]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall, he]
theorem integral_norm_le_compact_Lp {n : ℕ} {f : Space n → ℂ} {R p : ℝ}
    (hf : Integrable f) (hs : ∀ x, R < ‖x‖ → f x = 0) (hp : 1 ≤ p) :
    ENNReal.ofReal (∫ x, ‖f x‖) ≤ eLpNorm f (ENNReal.ofReal p) volume *
      volume (closedBall (0 : Space n) R) ^ (1 - 1 / p) := by
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.one_le_ofReal.mpr hp)
    (hf.aestronglyMeasurable.mono_measure
      (Measure.restrict_le_self (s := closedBall (0 : Space n) R)))
  rw [← eLpNorm_compact_eq_restrict hs 1,
    ← eLpNorm_compact_eq_restrict hs (ENNReal.ofReal p),
    Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith),
    div_one, eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hf] at H
  exact H
theorem compact_ball_volume_factor {n : ℕ} {R p : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) :
    volume (closedBall (0 : Space n) R) ^ (1 - 1 / p) ≤
      ENNReal.ofReal (R ^ n) * volume (ball (0 : Space n) 1) ^ (1 - 1 / p) := by
  have hs : 0 ≤ 1 - 1 / p := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
    simpa only [div_one] using sub_nonneg.mpr this
  rw [Measure.addHaar_closedBall volume _ (by linarith : 0 ≤ R)]
  simp only [Space, finrank_euclideanSpace_fin]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs]
  apply mul_le_mul' _ le_rfl
  calc
    _ ≤ ENNReal.ofReal (R ^ n) ^ (1 : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_le
        (ENNReal.one_le_ofReal.mpr (one_le_pow₀ hR)) (sub_le_self _ (by positivity))
    _ = _ := ENNReal.rpow_one _
theorem integral_norm_le_compact_Lp_polynomial {n : ℕ} {f : Space n → ℂ} {R p : ℝ}
    (hf : Integrable f) (hs : ∀ x, R < ‖x‖ → f x = 0) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ENNReal.ofReal (∫ x, ‖f x‖) ≤ ENNReal.ofReal (R ^ n) *
      volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  calc
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume * volume (closedBall (0 : Space n) R) ^ (1 - 1 / p) :=
      integral_norm_le_compact_Lp hf hs hp
    _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
        (ENNReal.ofReal (R ^ n) * volume (ball (0 : Space n) 1) ^ (1 - 1 / p)) :=
      mul_le_mul' le_rfl (compact_ball_volume_factor hR hp)
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.ObservationRadius ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def restrictionObservationRadius (n : ℕ) (R : ℝ) : ℝ := (2 + Real.pi) * R ^ (n + 2)
theorem restrictionObservationRadius_bounds (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    2 ≤ restrictionObservationRadius n R ∧ 2 * R ≤ restrictionObservationRadius n R ∧
      Real.pi / 2 ≤ restrictionObservationRadius n R := by
  have h1 : 1 ≤ R ^ (n + 2) := one_le_pow₀ hR
  have h2 : R ≤ R ^ (n + 2) := by
    calc
      R = R ^ 1 := (pow_one R).symm
      _ ≤ _ := pow_le_pow_right₀ hR (by omega)
  have hpi := Real.pi_pos
  unfold restrictionObservationRadius
  constructor
  · nlinarith
  constructor <;> nlinarith
theorem restrictionObservationRadius_error (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    (1 + R ^ 2) / restrictionObservationRadius n R * R ^ n ≤ 1 := by
  have hT : 0 < restrictionObservationRadius n R := by
    have := (restrictionObservationRadius_bounds n hR).1
    linarith
  rw [div_mul_eq_mul_div, div_le_one hT]
  have h1 : R ^ n ≤ R ^ (n + 2) := pow_le_pow_right₀ hR (by omega)
  have h2 : R ^ 2 * R ^ n = R ^ (n + 2) := by rw [← pow_add]; congr 1; omega
  unfold restrictionObservationRadius
  have hpi := mul_nonneg Real.pi_pos.le (pow_nonneg (by linarith : 0 ≤ R) (n + 2))
  nlinarith
theorem restrictionObservationRadius_power (n : ℕ) {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    restrictionObservationRadius n R ^ δ =
      (2 + Real.pi) ^ δ * R ^ (((n : ℝ) + 2) * δ) := by
  unfold restrictionObservationRadius
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le]
  norm_num
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.LocalError ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem restriction_local_error_bound {n : ℕ} {f : Space n → ℂ} {R p D : ℝ}
    (hf : Integrable f) (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hR : 1 ≤ R) (hp : 1 ≤ p) (hD : 0 ≤ D) (S : ℝ≥0∞) :
    ENNReal.ofReal (D * (1 + R ^ 2) / restrictionObservationRadius n R * ∫ y, ‖f y‖) * S ≤
      ENNReal.ofReal D * volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * S *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hT : 0 < restrictionObservationRadius n R := by
    have := (restrictionObservationRadius_bounds n hR).1
    linarith
  have he : D * (1 + R ^ 2) / restrictionObservationRadius n R * R ^ n ≤ D := by
    calc
      _ = D * ((1 + R ^ 2) / restrictionObservationRadius n R * R ^ n) := by ring
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left (restrictionObservationRadius_error n hR) hD
      _ = D := mul_one D
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * (1 + R ^ 2) / restrictionObservationRadius n R)]
  calc
    _ ≤ ENNReal.ofReal (D * (1 + R ^ 2) / restrictionObservationRadius n R) *
        (ENNReal.ofReal (R ^ n) * volume (ball (0 : Space n) 1) ^ (1 - 1 / p) *
          eLpNorm f (ENNReal.ofReal p) volume) * S := by
      gcongr
      exact integral_norm_le_compact_Lp_polynomial hf hs hR hp
    _ = (ENNReal.ofReal (D * (1 + R ^ 2) / restrictionObservationRadius n R) *
        ENNReal.ofReal (R ^ n)) *
        (volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * S * eLpNorm f (ENNReal.ofReal p) volume) := by ring
    _ ≤ ENNReal.ofReal D *
        (volume (ball (0 : Space n) 1) ^ (1 - 1 / p) * S * eLpNorm f (ENNReal.ofReal p) volume) := by
      apply mul_le_mul' _ le_rfl
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal he
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.LocalCritical ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_local_restriction_critical (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → MemLp f (ENNReal.ofReal (restrictionInputExponent n)) volume →
      (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  let p := restrictionInputExponent n
  have hp : 1 < p := (restrictionInputExponent_bounds hn).1
  have hp0 : 0 < p := by linarith
  let δ := ε / ((n : ℝ) + 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : ((n : ℝ) + 2) * δ = ε := by
    dsimp [δ]
    field_simp
  obtain ⟨c, D, B, hc, hD, hB, H⟩ := bochnerRiesz_critical_farField hls hn hδ
  let A := ENNReal.ofReal (B * (2 + Real.pi) ^ δ)
  let S := OAI.Analysis.Fourier.Restriction.sphereMeasure n univ ^ (1 / p)
  let V := volume (ball (0 : Space n) 1) ^ (1 - 1 / p)
  let E := ENNReal.ofReal D * V * S
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hs0 : 0 ≤ 1 - 1 / p := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp.le
    simpa only [div_one] using sub_nonneg.mpr hh
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0
    (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne
  have hS : S ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (measure_lt_top (OAI.Analysis.Fourier.Restriction.sphereMeasure n) univ).ne
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) hS
  refine ⟨(ENNReal.ofReal c)⁻¹ * (A + E),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hE⟩), ?_⟩
  intro R hR f hfm hfi hfp hfs
  have hR0 : 0 < R := by linarith
  obtain ⟨hT, hRT, hpi⟩ := restrictionObservationRadius_bounds n hR
  have H := H R hR0.le f hfm hfi hfp hfs (restrictionObservationRadius n R) hT hRT hpi
  have HE := restriction_local_error_bound hfi hfs hR hp.le hD S
  change _ ≤ E * eLpNorm f (ENNReal.ofReal p) volume at HE
  rw [restrictionObservationRadius_power n hR0 δ, hδε] at H
  have hmain : ENNReal.ofReal (B * ((2 + Real.pi) ^ δ * R ^ ε)) =
      A * ENNReal.ofReal (R ^ ε) := by
    dsimp [A]
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  rw [hmain] at H
  have HQ : 1 ≤ ENNReal.ofReal (R ^ ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hR hε.le)
  have HH : ENNReal.ofReal c *
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (A + E) * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ A * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal p) volume +
          E * eLpNorm f (ENNReal.ofReal p) volume := H.trans (add_le_add le_rfl HE)
      _ ≤ A * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal p) volume +
          (E * ENNReal.ofReal (R ^ ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
        gcongr
        simpa only [mul_one] using mul_le_mul' (le_refl E) HQ
      _ = _ := by ring
  calc
    _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c *
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * ((A + E) * ENNReal.ofReal (R ^ ε) *
        eLpNorm f (ENNReal.ofReal p) volume) := mul_le_mul' le_rfl HH
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Local ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_local_restriction (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, H⟩ := localSmoothing_local_restriction_critical hls hn hε
  refine ⟨C + 1, by finiteness, ?_⟩
  intro R hR f hfm hfi hfs
  by_cases hp : MemLp f (ENNReal.ofReal (restrictionInputExponent n)) volume
  · exact (H R hR f hfm hfi hp hfs).trans (by gcongr; exact le_self_add)
  · have he : eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume = ⊤ :=
      top_le_iff.mp (not_lt.mp fun hlt => hp ⟨hfm.aestronglyMeasurable, hlt⟩)
    have hpos : 0 < R ^ ε := Real.rpow_pos_of_pos (by linarith) ε
    have hc0 : C + 1 ≠ 0 := by positivity
    rw [he, ENNReal.mul_top (mul_ne_zero hc0 (ENNReal.ofReal_pos.mpr hpos).ne')]
    exact le_top
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Modulation ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (x : Space n) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ x v : ℝ) : ℂ)) * f x
theorem norm_restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (x : Space n) :
    ‖restrictionModulate v f x‖ = ‖f x‖ := by
  simp [restrictionModulate, Complex.norm_exp]
theorem measurable_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Measurable f) : Measurable (restrictionModulate v f) := by
  unfold restrictionModulate
  fun_prop
theorem integrable_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Integrable f) : Integrable (restrictionModulate v f) := by
  apply hf.norm.mono'
  · exact ((show Continuous (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x v : ℝ) : ℂ)))
      by fun_prop).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x ↦ (norm_restrictionModulate v f x).le
theorem eLpNorm_restrictionModulate {n : ℕ} (v : Space n) {f : Space n → ℂ}
    (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (restrictionModulate v f) p volume = eLpNorm f p volume := by
  exact eLpNorm_congr_norm_ae (Filter.Eventually.of_forall (norm_restrictionModulate v f))
theorem angularFourier_restrictionModulate {n : ℕ} (v : Space n) (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (restrictionModulate v f) ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ξ + v) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier restrictionModulate
  apply integral_congr_ae
  filter_upwards [] with x
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring
theorem localSmoothing_local_restriction_translated (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) → ∀ v : Space n,
      eLpNorm (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω + v)) (ENNReal.ofReal (restrictionInputExponent n))
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, H⟩ := localSmoothing_local_restriction hls hn hε
  refine ⟨C, hC, ?_⟩
  intro R hR f hfm hfi hfs v
  have HM := H R hR (restrictionModulate v f) (measurable_restrictionModulate v hfm)
    (integrable_restrictionModulate v hfi) (fun x hx ↦ by simp [restrictionModulate, hfs x hx])
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularFourier (restrictionModulate v f) = fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω + v) :=
    funext (angularFourier_restrictionModulate v f)
  rwa [he, eLpNorm_restrictionModulate v hfm] at HM
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Sphere.ODE ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem integrable_sphereCosine_second {n : ℕ} (x v : Space n) :
    Integrable (fun ω => -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ x ω))
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (‖v‖ ^ 2)).mono'
    (by fun_prop)
  filter_upwards [ae_sphere_inner_bound v] with ω hω
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
  calc
    _ ≤ ‖v‖ ^ 2 * 1 := mul_le_mul (by gcongr) (Real.abs_cos_le_one _)
      (abs_nonneg _) (sq_nonneg _)
    _ = _ := mul_one _
theorem sum_sphereCosineLineSecond {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (x : Space n) :
    ∑ j, sphereCosineLineSecond x (b j) 0 = -sphereCosineKernel x := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero]
  rw [← MeasureTheory.integral_finsetSum _ (fun j _ => integrable_sphereCosine_second x (b j))]
  calc
    _ = ∫ ω, -Real.cos (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply integral_congr_ae
      filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, b.sum_sq_inner_right, hω]
      ring
    _ = -sphereCosineKernel x := integral_neg _
theorem sphereCosineLineSecond_axis {n : ℕ} (v : Space n) (r : ℝ) :
    sphereCosineLineSecond (r • v) v 0 = sphereCosineLineSecond 0 v r := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero, zero_add]
theorem sphereCosine_bessel_equation {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond 0 (b i) r =
      -((n : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r := by
  have H := sum_sphereCosineLineSecond b (r • b i)
  have heq (j : Fin n) : sphereCosineLineSecond (r • b i) (b j) 0 =
      sphereCosineLineDeriv 0 (b i) r / r +
        if j = i then sphereCosineLineSecond 0 (b i) r -
          sphereCosineLineDeriv 0 (b i) r / r else 0 := by
    by_cases hji : j = i
    · subst j
      rw [sphereCosineLineSecond_axis, if_pos rfl]
      ring
    · rw [if_neg hji, add_zero]
      exact sphereCosine_transverse_second (b.norm_eq_one i) (b.norm_eq_one j)
        (b.inner_eq_zero (Ne.symm hji)) hr
  simp_rw [heq] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  change _ = -axisSphereCosineKernel (b i) r at H
  linear_combination H
theorem hasDerivAt_sphereCosine_bessel {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sphereCosineLineDeriv 0 (b i))
      (-((n : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r) r := by
  rw [← sphereCosine_bessel_equation b i hr]
  exact hasDerivAt_sphereCosineLineDeriv 0 (b i) r
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Packets ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
public def packetCap {n : ℕ} (δ : ℝ) (v : Space n) : Set (Space n) :=
  {ω | ‖ω‖ = 1 ∧ ‖ω - v‖ ≤ δ / 32}
theorem measurableSet_packetCap {n : ℕ} (δ : ℝ) (v : Space n) :
    MeasurableSet (packetCap δ v) := by
  have hc : Continuous (fun ω : Space n ↦ ‖ω - v‖) := by fun_prop
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet
theorem packetCaps_disjoint {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {v w : Space n} (hsep : δ ≤ dist v w) :
    Disjoint (packetCap δ v) (packetCap δ w) := by
  apply Set.disjoint_left.mpr
  intro ω hωv hωw
  have ht := dist_triangle v ω w
  have hv : dist v ω ≤ δ / 32 := by simpa only [dist_comm v ω, dist_eq_norm] using hωv.2
  have hw : dist ω w ≤ δ / 32 := by simpa only [dist_eq_norm] using hωw.2
  linarith
public def capPacket {n : ℕ} (δ : ℝ) (v x : Space n) : Space n → ℂ :=
  (packetCap δ v).indicator (fun ω ↦
    Complex.exp (-Complex.I * ((inner ℝ x ω / δ ^ 2 : ℝ) : ℂ)))
theorem integrable_capPacket {n : ℕ} (δ : ℝ) (v x : Space n) :
    Integrable (capPacket δ v x) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hm : AEStronglyMeasurable
      (fun ω : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ω / δ ^ 2 : ℝ) : ℂ)))
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by fun_prop
  apply Integrable.indicator _ (measurableSet_packetCap δ v)
  apply (integrable_const (1 : ℝ)).mono' hm
  exact Filter.Eventually.of_forall fun ω ↦ by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, mul_zero, sub_zero, Real.exp_zero, le_refl]
theorem norm_capPacket {n : ℕ} (δ : ℝ) (v x ω : Space n) :
    ‖capPacket δ v x ω‖ = (packetCap δ v).indicator (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hω : ω ∈ packetCap δ v
  · simp only [capPacket, Set.indicator_of_mem hω, Complex.norm_exp, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero, Real.exp_zero]
  · simp [capPacket, hω]
theorem norm_mul_capPacket_rpow {n : ℕ} (δ : ℝ) (v x ω : Space n)
    (c : ℂ) {p : ℝ} (hp : 0 < p) :
    ‖c * capPacket δ v x ω‖ ^ p =
      (packetCap δ v).indicator (fun _ ↦ ‖c‖ ^ p) ω := by
  rw [norm_mul, norm_capPacket]
  by_cases hω : ω ∈ packetCap δ v <;> simp [hω, Real.zero_rpow hp.ne']
theorem integrable_norm_mul_capPacket_rpow {n : ℕ} (δ : ℝ) (v x : Space n)
    (c : ℂ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ ‖c * capPacket δ v x ω‖ ^ p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  simp_rw [norm_mul_capPacket_rpow δ v x _ c hp]
  exact (integrable_const _).indicator (measurableSet_packetCap δ v)
theorem integral_norm_mul_capPacket_rpow {n : ℕ} (δ : ℝ) (v x : Space n)
    (c : ℂ) {p : ℝ} (hp : 0 < p) :
    (∫ ω, ‖c * capPacket δ v x ω‖ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ‖c‖ ^ p * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ v) := by
  simp_rw [norm_mul_capPacket_rpow δ v x _ c hp]
  rw [integral_indicator (measurableSet_packetCap δ v), setIntegral_const]
  simp only [smul_eq_mul, mul_comm]
theorem packet_phase_factorization {n : ℕ} (δ : ℝ) (x y v ω : Space n) :
    Complex.exp (Complex.I * ((inner ℝ ((δ ^ 2)⁻¹ • y) ω : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((inner ℝ x ω / δ ^ 2 : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (y - x) v / δ ^ 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ (y - x) (ω - v) / δ ^ 2 : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [real_inner_smul_left, inner_sub_left, inner_sub_right]
  push_cast
  ring
theorem norm_extension_capPacket {n : ℕ} (δ : ℝ) (v x y : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (capPacket δ v x) ((δ ^ 2)⁻¹ • y)‖ =
      ‖∫ ω in packetCap δ v,
        Complex.exp (Complex.I * ((inner ℝ (y - x) (ω - v) / δ ^ 2 : ℝ) : ℂ))
          ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ := by
  have heq : OAI.Analysis.Fourier.Restriction.sphericalExtension (capPacket δ v x) ((δ ^ 2)⁻¹ • y) =
      Complex.exp (Complex.I * ((inner ℝ (y - x) v / δ ^ 2 : ℝ) : ℂ)) *
      ∫ ω in packetCap δ v,
        Complex.exp (Complex.I * ((inner ℝ (y - x) (ω - v) / δ ^ 2 : ℝ) : ℂ))
          ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
    calc
      OAI.Analysis.Fourier.Restriction.sphericalExtension (capPacket δ v x) ((δ ^ 2)⁻¹ • y) =
        ∫ ω in packetCap δ v,
          Complex.exp (Complex.I * ((inner ℝ ((δ ^ 2)⁻¹ • y) ω : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((inner ℝ x ω / δ ^ 2 : ℝ) : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
            rw [OAI.Analysis.Fourier.Restriction.sphericalExtension, ← integral_indicator (measurableSet_packetCap δ v)]
            apply integral_congr_ae
            exact Eventually.of_forall fun ω ↦ by
              by_cases hω : ω ∈ packetCap δ v <;> simp [capPacket, hω]
      _ = _ := by
        simp_rw [packet_phase_factorization δ x y v]
        exact integral_const_mul _ _
  rw [heq, norm_mul]
  have hnorm : ‖Complex.exp (Complex.I * ((inner ℝ (y - x) v / δ ^ 2 : ℝ) : ℂ))‖ = 1 := by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]
  rw [hnorm, one_mul]
theorem cap_packet_lower_bound {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {v x y : Space n} (hv : ‖v‖ = 1) (hy : y ∈ OAI.MeasureTheory.Kakeya.tube (2 * δ) v x) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ v) / 2 ≤
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (capPacket δ v x) ((δ ^ 2)⁻¹ • y)‖ := by
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  let z := y - (x + t • v)
  have hz : ‖z‖ ≤ 2 * δ := by simpa only [z, dist_eq_norm] using hyt.le
  have hyz : y - x = t • v + z := by dsimp [z]; abel
  have hsmall : ∀ᵐ ω ∂(OAI.Analysis.Fourier.Restriction.sphereMeasure n).restrict (packetCap δ v),
      |inner ℝ (y - x) (ω - v) / δ ^ 2| ≤ 1 / 4 := by
    filter_upwards [ae_restrict_mem (measurableSet_packetCap δ v)] with ω hω
    rw [hyz]
    exact (cap_packet_phase_bound_small hδ hω.1 hv (abs_le.mpr ht) hz hω.2).le
  have h := OAI.Analysis.Fourier.Restriction.small_phase_integral_lower_bound
    ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).restrict (packetCap δ v))
    (fun ω ↦ inner ℝ (y - x) (ω - v) / δ ^ 2) (by fun_prop) hsmall
  rw [norm_extension_capPacket]
  simpa [Measure.real] using h
end OAI.MeasureTheory.Kakeya
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m2 : Prop := OAI.Analysis.Fourier.SquareFunction.radiusMeasure Set.univ = 1
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1
def H1 : Prop := OAI.LS_SM.m2
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3.H2 :=
  fun hk h a0 => h a0 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1
end
