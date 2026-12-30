import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R3_H1_R1_H1_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral
open Filter MeasureTheory Metric Set Topology
variable {Ω E : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
theorem hasDerivAt_integral {x : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 x) {f : ℂ → Ω → E} {μ : Measure Ω}
    (hm : ∀ z ∈ s, AEStronglyMeasurable (f z) μ) {b : Ω → ℝ} (hb : Integrable b μ)
    (h : ∀ᵐ w ∂μ, ∀ z ∈ s, DifferentiableAt ℂ (f · w) z ∧ ‖f z w‖ ≤ b w) :
    HasDerivAt (fun z => ∫ w, f z w ∂μ) (∫ w, deriv (f · w) x ∂μ) x := by
  have hx := mem_of_mem_nhds hs
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have hi (z : ℂ) (hz : z ∈ s) : Integrable (f z) μ :=
    hb.mono' (hm z hz) (h.mono fun _ hw => (hw z hz).2)
  rw [hasDerivAt_iff_tendsto_slope]
  have sp : s ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds hs
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun z w => slope (f · w) x z)
    (f := fun w => deriv (f · w) x) (l := 𝓝[≠] x)
    _ ?_ ?_ ((hb.add hb).div_const r) ?_).congr' ?_
  · filter_upwards [sp] with z hz
    simp_rw [slope_def_module]
    exact ((hm _ hz).sub (hm _ hx)).const_smul ((z - x)⁻¹)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), self_mem_nhdsWithin]
      with z hz (hne : z ≠ x)
    filter_upwards [h] with w hw
    rw [slope_def_module, norm_smul, norm_inv, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
      inv_mul_le_iff₀ (dist_pos.mpr hne), mul_comm (dist z _)]
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := (f · w))
      (fun y hy => (hw y (hrs hy)).1.differentiableWithinAt) ?_ hz
    intro y hy
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hw y (hrs hy)).2 (hw x hx).2)
  · exact h.mono fun _ hw => hasDerivAt_iff_tendsto_slope.mp (hw x hx).1.hasDerivAt
  · filter_upwards [sp] with z hz
    simp_rw [slope_def_module, integral_smul, integral_sub (hi _ hz) (hi _ hx)]
theorem differentiableAt_integral {x : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 x) {f : ℂ → Ω → E} {μ : Measure Ω}
    (hm : ∀ z ∈ s, AEStronglyMeasurable (f z) μ) {b : Ω → ℝ} (hb : Integrable b μ)
    (h : ∀ᵐ w ∂μ, ∀ z ∈ s, DifferentiableAt ℂ (f · w) z ∧ ‖f z w‖ ≤ b w) :
    DifferentiableAt ℂ (fun z => ∫ w, f z w ∂μ) x :=
  (hasDerivAt_integral hs hm hb h).differentiableAt
end OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open NumberField Arith Filter
open scoped Topology
namespace Artin.Dedekind
variable (K : Type) [Field K] [NumberField K]
def weight (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (I.absNorm : ℂ) ^ (-s)
abbrev count (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
variable {s : ℂ}
lemma lsum (hs : 1 < s.re) : LSeriesSummable (fun n => count K n) s := by
  obtain ⟨x,hx,hx'⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hs))).exists
  have h : LSeriesSummable (fun n => count K n) x := by
    by_contra hn
    exact right_ne_zero_of_mul hx (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (h.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hx'))
lemma weight_sum (hs : 1 < s.re) : HasSum (weight K s) (dedekindZeta K s) := by
  let T (n : ℕ) := {I : Ideal (𝓞 K) // I.absNorm = n}
  let e : (Σ n, T n) ≃ Ideal (𝓞 K) := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => I.absNorm)
  have hfin (n) : Finite (T n) := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  let ft (n) := Fintype.ofFinite (T n)
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  apply e.hasSum_iff.mp
  have hw : weight K s ∘ e = (fun i => (i.1 : ℂ)^(-s)) := by
    funext ⟨n,I⟩; change ((I.val.absNorm : ℕ) : ℂ)^_ = _
    rw [I.prop]
  let f (n : ℕ) := LSeries.term (fun n => count K n) s n
  have hf (n) : f n = (Nat.card (T n) : ℂ) * (n : ℂ)^(-s) := by
    rw [Complex.cpow_neg, ← div_eq_mul_inv]
    unfold f LSeries.term; split
    · subst n; simp [Complex.zero_cpow hz]
    rfl
  have hsum : Summable f := lsum K hs
  rw [hw]
  let g (i : Σ n, T n) := (i.1 : ℂ)^(-s)
  have hg : Summable g := by
    refine (summable_sigma_of_nonneg (fun i => norm_nonneg (g i)) |>.mpr
      ⟨fun _ => (hasSum_fintype _).summable, hsum.norm.congr (fun n => ?_)⟩).of_norm
    rw [hf]; simp [g]
  apply hg.hasSum_iff.mpr
  rw [hg.tsum_sigma]
  change _ = ∑' n, f n
  exact tsum_congr fun n => by rw [hf]; simp [g]
open scoped Classical
variable {K}
def omitWeight (S : Finset (FinPlace K)) (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ v ∈ S, ¬ v.asIdeal ∣ I then weight K s I else 0
lemma omitWeight_le (S : Finset (FinPlace K)) (I) :
    ‖omitWeight S s I‖ ≤ ‖weight K s I‖ := by unfold omitWeight; split <;> simp
lemma weight_insert (S : Finset (FinPlace K)) {v} (hv : v ∉ S) (I) :
    omitWeight S s (v.asIdeal * I) = weight K s v.asIdeal * omitWeight S s I := by
  have he : (∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal * I) ↔ (∀ w ∈ S, ¬ w.asIdeal ∣ I) := by
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    have h : ¬ w.asIdeal ∣ v.asIdeal := fun hd =>
      hv ((IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le (w.isPrime.ne_top) (Ideal.dvd_iff_le.mp hd))).symm ▸ hw)
    simp only [w.prime.dvd_mul,h,false_or]
  rw [omitWeight, omitWeight]
  simp only [he]; split
  · simp [weight,Complex.natCast_mul_natCast_cpow]
  · rw [mul_zero]
lemma excise (S : Finset (FinPlace K)) (hs : 1 < s.re) :
    ∑' I, omitWeight S s I =
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s := by
  have hw (T) : Summable (omitWeight T s) :=
    (weight_sum K hs).summable.norm.of_norm_bounded (omitWeight_le T)
  induction S using Finset.induction_on with
  | empty => simpa [omitWeight] using (weight_sum K hs).tsum_eq
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv,mul_assoc,← ih,sub_mul,one_mul]
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← (hw S).tsum_sub (hw _)]
    have hj := mul_right_injective₀ v.prime.ne_zero
    rw [← hj.tsum_eq (f := fun I => omitWeight S s I - omitWeight (insert v S) s I)]
    · rw [← tsum_mul_left]
      refine tsum_congr fun I => ?_
      rw [weight_insert S hv, show omitWeight (insert v S) s (v.asIdeal * I) = 0 from
        if_neg (fun h => h v (by simp) (dvd_mul_right ..)),sub_zero]
    · intro I hI
      by_cases hd : v.asIdeal ∣ I
      · obtain ⟨J,rfl⟩ := hd
        exact ⟨J,rfl⟩
      · simp [omitWeight,hd] at hI
variable (K)
lemma excise_tendsto (hs : 1 < s.re) :
    Tendsto (fun S : Finset (FinPlace K) =>
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s) atTop (𝓝 1) := by
  simp_rw [← fun S => excise S hs]
  rw [show (1 : ℂ) = ∑' I : Ideal (𝓞 K), if I = 1 then (1 : ℂ) else 0 from by simp]
  refine tendsto_tsum_of_dominated_convergence (weight_sum K hs).summable.norm
    (fun I => ?_) (Eventually.of_forall omitWeight_le)
  refine tendsto_nhds_of_eventually_eq ?_
  split
  · next h =>
    subst I
    exact Eventually.of_forall fun S => by
      rw [omitWeight,if_pos (fun v _ => v.prime.not_dvd_one)]; simp [weight]
  next hi =>
    by_cases hz : I = 0
    · have h : s ≠ 0 := by rintro rfl; norm_num at hs
      subst I
      exact Eventually.of_forall fun S => by simp [omitWeight,weight,h]
    obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal I (by simpa using hi)
    let v : FinPlace K := ⟨M,hM.isPrime,ne_bot_of_le_ne_bot hz hm⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset (FinPlace K))] with S hS
    exact if_neg (fun h => h v (hS (by simp)) (Ideal.dvd_iff_le.mpr hm))
theorem euler (hs : 1 < s.re) :
    HasProd (fun v : FinPlace K => (1 - weight K s v.asIdeal)⁻¹) (dedekindZeta K s) := by
  have h := excise_tendsto K hs
  rw [← div_one (dedekindZeta K s)]
  refine Tendsto.congr' ?_ (tendsto_const_nhds.div h one_ne_zero)
  filter_upwards [h.eventually_ne one_ne_zero] with S hS
  dsimp
  rw [Finset.prod_inv_distrib, mul_comm _ (dedekindZeta K s), ← div_div,
    div_self (right_ne_zero_of_mul hS), one_div]
variable {K}
theorem transport {F : Type} [Field F] [NumberField F] (e : F ≃+* K) :
    dedekindZeta F = dedekindZeta K := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply,Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))
end Artin.Dedekind
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Summable ===
section
section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
lemma FinPlace.summable_absNorm {s : ℝ} (hs : 1 < s) :
    Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).mul_left (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (fun v => Real.rpow_nonneg (by positivity) _) fun S =>
    le_trans ?_ (h.sum_le_tsum (S.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-s)) ?_) ?_
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, v.absNorm_eq]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr v.resPrime.property.pos)
      (Nat.cast_le.mpr (Nat.le_self_pow v.f_pos.ne' _)) (neg_nonpos.mpr (zero_le_one.trans hs.le))
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
        (card_pPlaces_le K (p w)))) (by positivity)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian
open Filter MeasureTheory FourierTransform
open scoped Topology ComplexConjugate SchwartzMap
structure Pair where
  K : ℝ → ℝ
  g : ℝ → ℂ
  nn (t) : 0 ≤ K t
  int : Integrable K
  pos : 0 < ∫ t, K t
  cts : Continuous g
  cpt : HasCompactSupport g
  fourier (t) : 𝓕 g t = K t
theorem kernel : Nonempty Pair := by
  obtain ⟨b, _, bp, bc, br, b0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (x := (0 : ℝ)) univ_mem
  have cp := bp.comp_left Complex.ofReal_zero
  let h := cp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bc)
  have hp : HasCompactSupport (⇑h) := cp
  have hh (x) : h x = b x := rfl
  let j := fun x => h (-x)
  have jp : HasCompactSupport j := hp.comp_homeomorph (Homeomorph.neg ℝ)
  have jc : Continuous j := h.continuous.comp continuous_neg
  have ji : Integrable j := jc.integrable_of_hasCompactSupport jp
  have fj (t) : 𝓕 j t = conj (𝓕 (⇑h) t) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg_eq_self, ← integral_conj]
    simp [j, hh, smul_eq_mul, ← Complex.exp_conj, map_ofNat]
  let K (t) := ‖(𝓕 h) t‖ ^ 2
  have nn t : 0 ≤ K t := sq_nonneg _
  have hi : Integrable K := ((𝓕 h).memLp _ volume).integrable_norm_pow (by norm_num)
  refine ⟨K, convolution (⇑h) j (ContinuousLinearMap.mul ℂ ℂ) volume, nn, hi, ?_,
    jp.continuous_convolution_right _ h.integrable.locallyIntegrable jc,
    hp.convolution _ jp, ?_⟩
  · apply integral_pos_of_integrable_nonneg_nonzero ((𝓕 h).continuous.norm.pow 2) hi nn (x := 0)
    have hb : 0 < ∫ t, b t := integral_pos_of_integrable_nonneg_nonzero bc.continuous
      (bc.continuous.integrable_of_hasCompactSupport bp)
      (fun t => (br ⟨t, rfl⟩).1) (x := 0) (by rw [b0]; simp)
    have : (𝓕 h) 0 = ((∫ t, b t : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
      simp [hh, integral_complex_ofReal]
    simp [K, this, hb.ne']
  · intro t
    rw [Real.fourier_mul_convolution_eq h.integrable ji, fj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
theorem swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕 f x * g x = ∫ y, f y * 𝓕 g y := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg)
structure Data (f : ℝ → ℝ) (B : ℝ) (L : ℂ → ℂ) : Prop where
  meas : Measurable f
  bound (t) : |f t| ≤ B
  neg (t) : t < 0 → f t = 0
  cts : ContinuousOn L {s | 0 ≤ s.re}
  laplace (s : ℂ) : 0 < s.re →
    L s = ∫ t : ℝ, Complex.exp (-s * t) * f t
variable {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ} (d : Data f B L)
def damp (f : ℝ → ℝ) (ε t : ℝ) := Complex.exp (-(ε:ℂ) * t) * f t
def z (ε c y : ℝ) : ℂ := ε + 2 * Real.pi * Complex.I * (y / c : ℝ)
theorem z_cts (c : ℝ) : Continuous (fun p : ℝ × ℝ => z p.1 c p.2) := by
  unfold z
  fun_prop
theorem z_re (ε c y) : (z ε c y).re = ε := by simp [z, Complex.div_re]
namespace Data
include d
theorem Bnn : 0 ≤ B := (abs_nonneg _).trans (d.bound 0)
theorem damp_norm {ε} (h : 0 ≤ ε) (t : ℝ) : ‖damp f ε t‖ ≤ B := by
  by_cases ht : t < 0
  · simpa [damp, d.neg t ht] using d.Bnn
  rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (d.bound t)
  simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (not_lt.mp ht)
theorem damp_meas (ε) : Measurable (damp f ε) := by
  unfold damp
  have := d.meas
  fun_prop
theorem damp_int {ε} (h : 0 < ε) : Integrable (damp f ε) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) (-1)).integrable_indicator
    measurableSet_Ioi
  apply (hi.mul_const B).mono' (d.damp_meas _).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : -1 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (d.bound t) (Real.exp_pos (-ε*t)).le
  · simp [damp, d.neg t (by linarith), ht]
theorem transformed {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x y : ℝ) :
    𝓕 (fun t => damp f ε (x + c * t)) y =
    Complex.exp ((↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I) *
      ((|c⁻¹|:ℝ) • L (z ε c y)) := by
  rw [d.laplace _ (by rwa [z_re]), ← integral_add_left_eq_self _ x,
    ← Measure.integral_comp_mul_left, ← integral_const_mul,
    Real.fourier_real_eq_integral_exp_smul]
  congr with t
  rw [damp, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  suffices (↑(-2 * Real.pi * t * y) : ℂ) * Complex.I + -(ε:ℂ) * ↑(x+c*t) =
      (↑(-2 * Real.pi * y * (-(x/c))) : ℂ) * Complex.I + -z ε c y * ↑(x+c*t) by rw [this]
  unfold z
  push_cast
  have : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring
variable (p : Pair)
theorem prelimit {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x : ℝ) :
    ∫ t, (p.K t : ℂ) * damp f ε (x + c*t) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [← p.fourier]
  rw [swap (p.cts.integrable_of_hasCompactSupport p.cpt)
    (((d.damp_int h).comp_add_left x).comp_mul_left' hc)]
  congr with y
  rw [d.transformed h hc, smul_eq_mul, mul_left_comm]
theorem limit {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ) =
    𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z 0 c y))) (-(x/c)) := by
  have hl : Tendsto (fun ε => ∫ t, (p.K t : ℂ) * damp f ε (x + c*t))
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ)) := by
    rw [← integral_complex_ofReal]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => p.K t * B)
    · exact Eventually.of_forall fun ε => (p.int.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
        ((d.damp_meas ε).comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε h
      filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nn t)]
      exact mul_le_mul_of_nonneg_left (d.damp_norm (le_of_lt h) _) (p.nn t)
    · exact p.int.mul_const B
    · filter_upwards with t
      have : ContinuousWithinAt (fun ε => (p.K t : ℂ) * damp f ε (x+c*t)) (Set.Ioi 0) 0 := by
        unfold damp
        fun_prop
      simpa [ContinuousWithinAt, damp] using this
  have hr : ContinuousOn
      (fun ε => 𝓕 (fun y => p.g y * ((|c⁻¹|:ℝ) • L (z ε c y))) (-(x/c))) (Set.Ici 0) := by
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    apply continuousOn_integral_of_compact_support p.cpt
    · have hc' : ContinuousOn (fun w : ℝ × ℝ => L (z w.1 c w.2))
          (Set.Ici 0 ×ˢ Set.univ) := d.cts.comp' (z_cts c).continuousOn fun _ hw =>
            Set.mem_ofPred.mpr (by rw [z_re]; exact hw.1)
      have ce : Continuous (fun w : ℝ × ℝ =>
          Complex.exp ((↑(-2 * Real.pi * w.2 * (-(x/c))) : ℂ) * Complex.I)) := by fun_prop
      exact ce.continuousOn.smul ((p.cts.comp continuous_snd).continuousOn.mul
        ((continuousOn_const (c := |c⁻¹|)).smul hc'))
    · intro ε t _ ht
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, smul_zero]
  apply tendsto_nhds_unique hl
  apply ((hr 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact (d.prelimit p h hc x).symm
def test (p : Pair) (f : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ t, p.K t * f (x + c*t)
theorem tendsto_test {c : ℝ} (hc : 0 < c) :
    Tendsto (test p f c) atTop (𝓝 0) := by
  have : Tendsto (fun x => (test p f c x : ℂ)) atTop (𝓝 0) := by
    simp_rw [test, d.limit p hc.ne']
    exact (Real.zero_at_infty_fourier _).comp <| Tendsto.mono_right
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hc)) atBot_le_cocompact
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp this
theorem int_test (c x : ℝ) :
    Integrable (fun t => p.K t * f (x + c*t)) := by
  refine (p.int.mul_const B).mono'
    (p.int.aestronglyMeasurable.mul (d.meas.comp (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
  exact mul_le_mul_of_nonneg_left (d.bound _) (p.nn t)
theorem visits {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (s : ℝ) (hs : |s| = 1) :
    ∀ᶠ x in atTop, ∃ y : ℝ, |y - x| < δ ∧ s * f y < ε := by
  obtain ⟨p⟩ := kernel
  let w (c t : ℝ) := if |c*t| < δ then ε else -B
  have wm c : Measurable (w c) := by
    unfold w
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hm c : AEStronglyMeasurable (fun t => p.K t * w c t) volume :=
    p.int.aestronglyMeasurable.mul (wm c).aestronglyMeasurable
  have hb c t : ‖p.K t * w c t‖ ≤ p.K t * (ε + B) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nn t)]
    apply mul_le_mul_of_nonneg_left _ (p.nn t)
    unfold w
    rw [abs_le]
    split <;> constructor <;> linarith [d.Bnn]
  have ht : Tendsto (fun c => ∫ t, p.K t * w c t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t) * ε)) := by
    rw [← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hm)
      (Eventually.of_forall fun c => Eventually.of_forall (hb c))
      (p.int.mul_const _)
    filter_upwards with t
    have hw : Tendsto (fun c => |c*t|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have tt : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (tt.mul_const t).abs
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually (gt_mem_nhds hδ)] with c (hc : |c*t| < δ)
    simp only [w, if_pos hc]
  obtain ⟨c,hpos,hc⟩ := ((ht.eventually (lt_mem_nhds (mul_pos p.pos hε))).and self_mem_nhdsWithin).exists
  have htt : Tendsto (fun x => s * test p f c x) atTop (𝓝 0) := by
    simpa using (d.tendsto_test p hc).const_mul s
  filter_upwards [htt.eventually (gt_mem_nhds hpos)] with x hx
  by_contra! h
  apply not_le.mpr hx
  rw [test, ← integral_const_mul]
  apply integral_mono
    ((p.int.mul_const _).mono' (hm c) (Eventually.of_forall (hb c)))
    ((d.int_test p c x).const_mul _)
  intro t
  dsimp only
  rw [mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ (p.nn t)
  unfold w
  split
  · exact h _ (by rwa [add_sub_cancel_left])
  · apply (abs_le.mp ?_).1
    simpa [abs_mul, hs] using d.bound (x+c*t)
end Data
theorem tendsto_of_slowDecrease
    (meas : Measurable f)
    (bound : ∀ t, |f t| ≤ B)
    (neg : ∀ t, t < 0 → f t = 0)
    (cts : ContinuousOn L {s | 0 ≤ s.re})
    (laplace : ∀ s : ℂ, 0 < s.re → L s = ∫ t : ℝ, Complex.exp (-s * t) * f t)
    (slow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → f x ≤ f y + ε) :
    Tendsto f atTop (𝓝 0) := by
  have d : Data f B L := ⟨meas, bound, neg, cts, laplace⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := slow _ (half_pos hε)
  have v := d.visits (half_pos hδ) (half_pos hε)
  filter_upwards [eventually_ge_atTop δ,
    (tendsto_atTop_add_const_right atTop (δ/2) tendsto_id).eventually (v 1 (by simp)),
    (tendsto_atTop_add_const_right atTop (-(δ/2)) tendsto_id).eventually (v (-1) (by simp))]
    with x hx h₁ h₂
  obtain ⟨y,hxy,hy⟩ := h₁
  obtain ⟨z,hxz,hz⟩ := h₂
  simp only [id_eq, abs_lt] at hxy hxz
  rw [Real.dist_0_eq_abs, abs_lt]
  constructor
  · linarith [h z x (by linarith) (by linarith) (by linarith)]
  · linarith [h x y (by linarith) (by linarith) (by linarith)]
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Filter MeasureTheory
open scoped Topology
open Real (log exp)
def primes (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (n+1)).subtype _
theorem mem_primes {p : Nat.Primes} {n} : p ∈ primes n ↔ p.val ≤ n := by
  rw [primes]
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)
def Boundary (m : Nat.Primes → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousOn F {s | 1 ≤ s.re} ∧
    ∀ s : ℂ, 1 < s.re → HasSum (fun p : Nat.Primes =>
      (m p * log p.val : ℝ) * Complex.exp (-s * log p.val)) (F s + 1 / (s - 1))
namespace Tauberian
theorem val_primes (n : ℕ) :
    (primes n).map (Function.Embedding.subtype _) = n.primesLE := by
  ext p
  erw [Nat.mem_primesLE, Finset.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨mem_primes.mp hq, q.prop⟩
  · rintro ⟨hp,hp'⟩
    exact ⟨⟨p,hp'⟩,mem_primes.mpr hp,rfl⟩
theorem cheb_eq (x : ℝ) : Chebyshev.theta x = ∑ p ∈ primes ⌊x⌋₊, log p.val := by
  erw [Chebyshev.theta_eq_sum_primesLE, ← val_primes, Finset.sum_map]
  rfl
theorem card_primes (n : ℕ) : (primes n).card = n.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← val_primes]
  exact (Finset.card_map _).symm
theorem log_nn (p : Nat.Primes) : 0 ≤ log p.val := Real.log_nonneg (by
  exact_mod_cast p.prop.pos)
def theta (m : Nat.Primes → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ primes ⌊x⌋₊, m p * log p.val
structure Weight (m : Nat.Primes → ℝ) (C : ℝ) : Prop where
  nn (p) : 0 ≤ m p
  bound (p) : m p ≤ C
  c : 0 ≤ C
namespace Weight
variable {m : Nat.Primes → ℝ} {C : ℝ} (w : Weight m C)
include w
theorem summand_nn (p) : 0 ≤ m p * log p.val := mul_nonneg (w.nn p) (log_nn p)
theorem theta_nn (x) : 0 ≤ theta m x := Finset.sum_nonneg fun _ _ => w.summand_nn _
theorem theta_mono : Monotone (theta m) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans (Nat.floor_mono hxy)))
    (fun _ _ _ => w.summand_nn _)
theorem theta_le {x} (hx : 0 ≤ x) : theta m x ≤ C * log 4 * x := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx) w.c)
  rw [cheb_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (w.bound _) (log_nn _)
def g (m : Nat.Primes → ℝ) (t : ℝ) := theta m (exp t) * exp (-t)
def error (m : Nat.Primes → ℝ) (t : ℝ) :=
  g m t - (Set.Ici (0:ℝ)).indicator (fun _ => 1) t
omit w in
theorem cutoff {p : Nat.Primes} {t} : p ∈ primes ⌊exp t⌋₊ ↔ log p.val ≤ t := by
  rw [mem_primes, Nat.le_floor_iff (Real.exp_pos t).le,
    Real.log_le_iff_le_exp (Nat.cast_pos.mpr p.prop.pos)]
omit w in
theorem negative {t} (ht : t < 0) : error m t = 0 := by
  have h : theta m (exp t) = 0 := Finset.sum_eq_zero fun p hp =>
    (not_le.mpr ht ((log_nn p).trans (cutoff.mp hp))).elim
  simp [error, g, h, ht.not_ge]
theorem g_nn (t) : 0 ≤ g m t := mul_nonneg (w.theta_nn _) (Real.exp_pos _).le
theorem g_le (t) : g m t ≤ C * log 4 := by
  rw [g, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact w.theta_le (Real.exp_pos _).le
theorem upper_nn : 0 ≤ C * log 4 := (w.g_nn 0).trans (w.g_le 0)
theorem error_bound (t) : |error m t| ≤ C * log 4 + 1 := by
  rw [error, Set.indicator, abs_le]
  split <;> constructor <;> linarith [w.g_nn t, w.g_le t]
theorem error_meas : Measurable (error m) :=
  ((w.theta_mono.measurable.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp measurable_id.neg)).sub
      (measurable_const.indicator measurableSet_Ici)
theorem slow (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ x + δ → error m x ≤ error m y + ε := by
  have : ContinuousWithinAt (fun δ => C * log 4 * (exp δ - 1)) (Set.Ioi 0) 0 := by fun_prop
  obtain ⟨δ,hδ,hh⟩ := ((eventually_mem_nhdsWithin).and (this.tendsto.eventually
    (gt_mem_nhds (show C * log 4 * (exp 0 - 1) < ε by simpa)))).exists
  change C * log 4 * (exp δ - 1) < ε at hh
  refine ⟨δ,hδ,fun x y hx hxy hyd => ?_⟩
  have hb : g m x ≤ g m y * exp δ := by
    rw [g, g, mul_assoc, ← Real.exp_add]
    exact mul_le_mul (w.theta_mono (Real.exp_le_exp.mpr hxy)) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (w.theta_nn _)
  simp [error, hx, hx.trans hxy]
  have h := mul_le_mul_of_nonneg_right (w.g_le y)
    (sub_nonneg.mpr (Real.one_le_exp (show 0 < δ from hδ).le))
  linarith
def cut (m : Nat.Primes → ℝ) (S : Finset Nat.Primes) := (S : Set Nat.Primes).indicator m
theorem cut_weight (S) : Weight (cut m S) C := by
  refine ⟨fun p => ?_, fun p => ?_, w.c⟩
  · rw [cut, Set.indicator]; split
    · exact w.nn p
    · exact le_rfl
  rw [cut, Set.indicator]; split
  · exact w.bound p
  · exact w.c
def ray (s : ℂ) (a : ℝ) : ℝ → ℂ :=
  (Set.Ici a).indicator (fun t => Complex.exp (-s * t))
omit w in
theorem ray_int {s : ℂ} (hs : 0 < s.re) (a) : Integrable (ray s a) :=
  IntegrableOn.integrable_indicator
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) a)) measurableSet_Ici
omit w in
theorem integral_ray {s : ℂ} (hs : 0 < s.re) (a) :
    ∫ t, ray s a t = Complex.exp (-s * a) / s := by
  rw [ray, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa), neg_div_neg_eq]
omit w in
theorem cut_theta (S) (t) :
    theta (cut m S) (exp t) =
    ∑ p ∈ S, if log p.val ≤ t then m p * log p.val else 0 := by
  simp only [theta, cut, Set.indicator, Finset.mem_coe, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext
  simp [cutoff, and_comm]
omit w in
theorem cut_error (S) (s : ℂ) (t : ℝ) :
    Complex.exp (-s * t) * error (cut m S) t =
    ∑ p ∈ S, (m p * log p.val : ℝ) * ray (s+1) (log p.val) t - ray s 0 t := by
  rw [error, g, cut_theta, Complex.ofReal_sub, mul_sub]
  congr 1
  · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : log p.val ≤ t
    · rw [if_pos h, ray, Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      rw [show -(s+1) * (t:ℂ) = -s*t + ↑(-t) by push_cast; ring, Complex.exp_add, Complex.ofReal_exp]
      ring
    · simp [h, ray]
  · by_cases h : 0 ≤ t <;> simp [ray,h]
omit w in
theorem cut_integral (S) {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t =
    (∑ p ∈ S, (m p * log p.val : ℝ) * Complex.exp (-(s+1) * log p.val)) / (s+1) - 1 / s := by
  have hp : 0 < (s+1).re := by simp; linarith
  simp_rw [cut_error]
  rw [integral_sub _ (ray_int hs _), integral_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)]
  · simp_rw [integral_const_mul, integral_ray hp, integral_ray hs, ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp
  · exact integrable_finsetSum _ (fun _ _ => (ray_int hp _).const_mul _)
theorem integral_limit {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun S => ∫ t : ℝ, Complex.exp (-s * t) * error (cut m S) t)
      atTop (𝓝 (∫ t : ℝ, Complex.exp (-s * t) * error m t)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖ray s 0 t‖ * (C * log 4 + 1))
  · filter_upwards with S
    apply Measurable.aestronglyMeasurable
    exact Measurable.mul (by fun_prop) (Complex.measurable_ofReal.comp (w.cut_weight S).error_meas)
  · filter_upwards with S
    filter_upwards with t
    by_cases h : 0 ≤ t
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ray,
        Set.indicator_of_mem (Set.mem_Ici.mpr h)]
      exact mul_le_mul_of_nonneg_left ((w.cut_weight S).error_bound _) (norm_nonneg _)
    · simp [negative (lt_of_not_ge h), ray, h]
  · exact (ray_int hs _).norm.mul_const _
  · filter_upwards with t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (primes ⌊exp t⌋₊)] with S hS
    have : theta (cut m S) (exp t) = theta m (exp t) :=
      Finset.sum_congr rfl fun p hp => by
        rw [cut, Set.indicator_of_mem (show p ∈ (S : Set Nat.Primes) from hS hp)]
    simp [error, g, this]
theorem error_tendsto (h : Boundary m) : Tendsto (error m) atTop (𝓝 0) := by
  obtain ⟨F,hF,hS⟩ := h
  have hr {s : ℂ} (hs : 0 ≤ s.re) : 1 ≤ (s+1).re := by simpa
  have hn {s : ℂ} (hs : 0 ≤ s.re) : s+1 ≠ 0 := by
    have := hr hs
    intro e
    norm_num [e] at this
  let L (s : ℂ) := (F (s+1) - 1) / (s+1)
  refine tendsto_of_slowDecrease (L := L) w.error_meas w.error_bound (fun _ => negative)
    ?_ ?_ w.slow
  · exact ((hF.comp' (continuousOn_id.add continuousOn_const)
      (fun _ hs => hr hs)).sub continuousOn_const).div
        (continuousOn_id.add continuousOn_const) (fun _ hs => hn hs)
  intro s hs
  have hl := w.integral_limit hs
  simp_rw [cut_integral _ hs] at hl
  refine tendsto_nhds_unique ?_ hl
  have nz := hn hs.le
  have sn : s ≠ 0 := by rintro rfl; simp at hs
  rw [show L s = (F (s+1) + 1/(s+1-1))/(s+1) - 1/s by
    unfold L; rw [add_sub_cancel_right]; field_simp; ring]
  exact (Tendsto.div_const (hS (s+1) (by simpa)) _).sub_const _
theorem theta_tendsto (h : Boundary m) :
    Tendsto (fun x => theta m x / x) atTop (𝓝 1) := by
  have hl := ((w.error_tendsto h).comp Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp [error, g, div_eq_mul_inv, Real.log_nonneg hx,
    Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hx)]
def diff (m : Nat.Primes → ℝ) (x : ℝ) :=
  (∑ p ∈ primes ⌊x⌋₊, m p) * log x - theta m x
omit w in
theorem diff_unit :
    Tendsto (fun x => diff (fun _ => 1) x / x) atTop (𝓝 0) := by
  apply Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hp : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  simp [diff, theta, card_primes, ← cheb_eq]
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  field_simp
  ring
theorem diff_tendsto :
    Tendsto (fun x => diff m x / x) atTop (𝓝 0) := by
  have he (m' : Nat.Primes → ℝ) x :
      diff m' x = ∑ p ∈ primes ⌊x⌋₊, m' p * (log x - log p.val) := by
    simp [diff, theta, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hp {x : ℝ} (hx : 0 ≤ x) {p} (hp : p ∈ primes ⌊x⌋₊) :
      0 ≤ log x - log p.val :=
    sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr p.prop.pos)
      ((Nat.le_floor_iff hx).mp (mem_primes.mp hp)))
  have h := diff_unit.const_mul C
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he]
    exact div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (w.nn _) (hp hx h)) hx
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [he, he, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hx
    apply Finset.sum_le_sum
    intro p h
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (w.bound _) (hp hx h)
end Tauberian.Weight
def HasMean (m : Nat.Primes → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => log n / n * ∑ p ∈ primes n, m p) atTop (𝓝 a)
theorem Boundary.hasMean {m : Nat.Primes → ℝ} {C : ℝ} (h : Boundary m)
    (nn : ∀ p, 0 ≤ m p) (bound : ∀ p, m p ≤ C) :
    HasMean m 1 := by
  have w : Tauberian.Weight m C := ⟨nn, bound, (nn ⟨2,Nat.prime_two⟩).trans (bound _)⟩
  have hl := ((w.theta_tendsto h).add w.diff_tendsto).comp tendsto_natCast_atTop_atTop
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards with n
  simp only [Function.comp_apply, Tauberian.Weight.diff, Nat.floor_natCast]
  ring
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.RingOfIntegers ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
instance {K L : Type*} [Field K] [Field L] [Algebra K L] :
    SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) where
  smul_comm g a x := by
    simp only [Algebra.smul_def]
    apply RingOfIntegers.coe_injective
    change g (algebraMap K L (a : K) * (x : L)) =
      algebraMap K L (a : K) * g (x : L)
    rw [map_mul, AlgEquiv.commutes]
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict ===
section
open Filter NumberField OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
variable (K) in
lemma eventually_unramified :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v ∈ pPlaces K p.val, v.e = 1 := by
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop (discr K).natAbs)] with p hp v hv
  have hnd : ¬ (p.val : ℤ) ∣ discr K := by
    rw [Int.natCast_dvd]
    exact fun he => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) he)
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp p.property)).mp hnd
  exact hun.ramificationIdx_eq_one ⟨by rw [v.under_int, mem_pPlaces_iff.mp hv]⟩
variable [IsGalois ℚ K] {v : FinPlace K} {g h : Gal(K/ℚ)}
lemma exists_isFrob (hv : v.e = 1) :
    ∃ g, IsFrob v g := by
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  exact ⟨g, hv, hg⟩
lemma IsFrob.unique (hg : IsFrob v g) (hh : IsFrob v h) :
    g = h := by
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := Ideal.ramificationIdx_eq_one_iff.mp hg.1
  have hg' : IsArithFrobAt ℤ g v.asIdeal := hg.2
  have hh' : IsArithFrobAt ℤ h v.asIdeal := hh.2
  have he := hg'.eq_of_isUnramifiedAt hh' (v.asIdeal.primeCompl_le_nonZeroDivisors)
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful ℤ
  exact FaithfulSMul.eq_of_smul_eq_smul fun x : 𝓞 K => DFunLike.congr_fun he x
lemma IsFrob.eq_relative [Algebra k K] [IsGalois k K] (hg : IsFrob v g)
    (hf : (v.comap (algebraMap k K)).f = 1)
    (x : Gal(K/k)) (hx : IsArithFrobAt (𝓞 k) x v.asIdeal) :
    g = x.restrictScalars ℚ := by
  have hc : Nat.card (𝓞 k ⧸ v.asIdeal.under (𝓞 k)) = v.resPrime.val := by
    change Ideal.absNorm (v.comap (algebraMap k K)).asIdeal = _
    rw [FinPlace.absNorm_eq, hf, FinPlace.resPrime_comap, pow_one]
  refine hg.unique ⟨hg.1, fun y => ?_⟩
  rw [← hc]
  exact hx y
lemma IsFrob.fixes_iff (hg : IsFrob v g) (i : k →+* K) :
    (∀ x, g (i x) = i x) ↔ (v.comap i).f = 1 := by
  constructor
  · intro h
    rw [← pow_fixed_iff]
    intro x
    rw [FinPlace.resPrime_comap, FinPlace.mem_comap_asIdeal, map_sub, map_pow]
    let y := RingOfIntegers.mapRingHom i x
    have he : g • y = y := Subtype.ext (h _)
    simpa only [he] using hg.2 y
  · intro hf
    let := i.toAlgebra
    have : IsGalois k K := IsGalois.tower_top_of_isGalois ℚ k K
    have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    obtain ⟨g', hg'⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 k) Gal(K/k) v.asIdeal
    rw [hg.eq_relative hf g' hg']
    exact fun x => g'.commutes x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Integration ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.RProd
open scoped RestrictedProduct ENNReal
variable {ι : Type*} {X : ι → Type*}
lemma eventually_outside {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ S : Finset ι in atTop, ∀ i ∉ S, P i := by
  have hf : {i | ¬ P i}.Finite := h
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hS i hi
  by_contra h'
  exact hi (hS (hf.mem_toFinset.mpr h'))
variable [∀ i, MeasurableSpace (X i)]
section Projective
variable {A : ∀ i, Set (X i)}
def block (S : Finset ι) (x : Πʳ i, [X i, A i]) : (i : S) → X i := fun i => x i
def slice (S : Finset ι) : Set (Πʳ i, [X i, A i]) := {x | ∀ i ∉ S, x i ∈ A i}
variable [MeasurableSpace (Πʳ i, [X i, A i])]
structure Projective (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop where
  slice (S : Finset ι) : MeasurableSet (slice (A := A) S)
  eventually : ∀ᶠ S in atTop,
    MeasurePreserving (block S) (μ.restrict (RProd.slice S)) (.pi (fun i => ν i))
variable {μ : Measure (Πʳ i, [X i, A i])} {ν : ∀ i, Measure (X i)}
  [∀ i, SigmaFinite (ν i)] {k : Type*} [RCLike k]
lemma Projective.integral [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k)
    (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hp : Multipliable (fun i => ∫ x, ‖f i x‖ ∂ν i)) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    HasProd (fun i => ∫ x, f i x ∂ν i) (∫ x, F x ∂μ) ∧
    HasProd (fun i => ∫ x, ‖f i x‖ ∂ν i) (∫ x, ‖F x‖ ∂μ) := by
  intro F
  have e : ∀ᶠ S in atTop,
      IntegrableOn F (RProd.slice S) μ ∧
      (∫ x in RProd.slice S, F x ∂μ) = (∏ i ∈ S, ∫ x, f i x ∂ν i) ∧
      (∫ x in RProd.slice S, ‖F x‖ ∂μ) = ∏ i ∈ S, ∫ x, ‖f i x‖ ∂ν i := by
    filter_upwards [h.eventually, eventually_outside he] with S hm he'
    let g (x : (i : S) → X i) := ∏ i : S, f i (x i)
    have hg : Integrable g (.pi fun i => ν i) :=
      .fintype_prod_dep fun i => hf i
    have eq : F =ᵐ[μ.restrict (RProd.slice S)] fun x => g (block S x) := by
      filter_upwards [ae_restrict_mem (h.slice S)] with x hx
      refine Eq.trans ?_ (S.prod_attach fun i => f i (x i)).symm
      refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
      by_contra hi'
      exact hi (he' i hi' _ (hx i hi'))
    refine ⟨((hm.integrable_comp hg.1).mpr hg).congr eq.symm, ?_, ?_⟩
    · rw [integral_congr_ae eq, ← integral_map hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.1), hm.map_eq]
      exact (integral_fintype_prod_eq_prod fun i : S => f i).trans
        (S.prod_attach fun i => ∫ x, f i x ∂ν i)
    · have eq' : (fun x => ‖F x‖) =ᵐ[μ.restrict (RProd.slice S)] fun x => ‖g (block S x)‖ :=
        eq.mono fun _ h' => congrArg norm h'
      rw [integral_congr_ae eq', ← integral_map (f := fun y => ‖g y‖) hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.norm.1), hm.map_eq]
      simp_rw [g, norm_prod]
      exact (integral_fintype_prod_eq_prod fun (i : S) x => ‖f i x‖).trans
        (S.prod_attach fun i => ∫ x, ‖f i x‖ ∂ν i)
  have hc : AECover μ atTop RProd.slice :=
    ⟨.of_forall fun x => eventually_outside x.2, h.slice⟩
  have hfi : Integrable F μ := by
    obtain ⟨I, hI⟩ := hp
    refine hc.integrable_of_integral_norm_tendsto I (fun S => ?_) ?_
    · obtain ⟨T, hT, hST⟩ := (e.and (eventually_ge_atTop S)).exists
      exact hT.1.mono_set fun _ hx i hi => hx i (mt (@hST i) hi)
    · exact hI.congr' (e.mono fun _ hS => hS.2.2.symm)
  exact ⟨hfi,
    (hc.integral_tendsto_of_countably_generated hfi).congr' (e.mono fun _ hS => hS.2.1),
    (hc.integral_tendsto_of_countably_generated hfi.norm).congr' (e.mono fun _ hS => hS.2.2)⟩
lemma Projective.integral_basic [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k) (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, MeasurableSet (A i) ∧ ν i (A i) = 1 ∧
        f i = (A i).indicator fun _ => 1) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    (∫ x, F x ∂μ) = (∏ᶠ i, ∫ x, f i x ∂ν i) ∧
    (∫ x, ‖F x‖ ∂μ) = ∏ᶠ i, ∫ x, ‖f i x‖ ∂ν i := by
  have hn : ∀ᶠ i in cofinite, (∫ x, ‖f i x‖ ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, norm_indicator_eq_indicator_norm, integral_indicator ha, Measure.real, hv]
  have hp : ∀ᶠ i in cofinite, (∫ x, f i x ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, integral_indicator ha, Measure.real, hv]
  obtain ⟨hi, h1, h2⟩ := h.integral f hf
    (he.mono fun i he x hx => by rw [he.2.2, indicator_of_mem hx])
    (multipliable_of_hasFiniteMulSupport hn)
  exact ⟨hi, h1.tprod_eq.symm.trans (tprod_eq_finprod hp),
    h2.tprod_eq.symm.trans (tprod_eq_finprod hn)⟩
end Projective
section Haar
lemma invariant_eq_haar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsHaarMeasure]
    (B : Set G) (hc : IsCompact B) (hn : B ∈ 𝓝 1) (he : μ B = ν B) : μ = ν := by
  have hi : (interior B).Nonempty := ⟨_, mem_interior_iff_mem_nhds.mpr hn⟩
  have := μ.isHaarMeasure_of_isCompact_nonempty_interior B hc hi
    (he.symm ▸ (ν.measure_pos_of_mem_nhds hn).ne')
    (he.symm ▸ hc.measure_lt_top (μ := ν) |>.ne)
  let k : TopologicalSpace.PositiveCompacts G := ⟨⟨B, hc⟩, hi⟩
  exact (μ.haarMeasure_unique k).trans
    ((congrArg (· • Measure.haarMeasure k) he).trans (ν.haarMeasure_unique k).symm)
variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, Group (X i)] [∀ i, IsTopologicalGroup (X i)]
  {A : ∀ i, Subgroup (X i)}
  [Fact (∀ i, IsOpen (A i : Set (X i)))]
  [MeasurableSpace (Πʳ i, [X i, A i])] [BorelSpace (Πʳ i, [X i, A i])]
def Normalized (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop :=
  ∃ B : ∀ i, Set (X i), (∀ i, IsCompact (B i)) ∧ (∀ i, B i ∈ 𝓝 1) ∧
    (∀ᶠ i in cofinite, B i = A i) ∧ μ (RProd.pi B) = ∏ᶠ i, ν i (B i)
omit [∀ i, BorelSpace (X i)] in
lemma exists_normalized_haar [∀ i, LocallyCompactSpace (X i)]
    (hc : ∀ᶠ i in cofinite, IsCompact (A i : Set (X i)))
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure] :
    ∃ μ : Measure (Πʳ i, [X i, A i]), μ.IsHaarMeasure ∧ Normalized μ ν := by
  have ho : ∀ i, IsOpen (A i : Set (X i)) := Fact.out
  have this (i) : ∃ B : Set (X i), IsCompact B ∧ B ∈ 𝓝 1 ∧
      (IsCompact (A i : Set (X i)) → B = A i) := by
    by_cases hi : IsCompact (A i : Set (X i))
    · exact ⟨_, hi, (ho i).mem_nhds (A i).one_mem, fun _ => rfl⟩
    obtain ⟨B, hB, hn⟩ := exists_compact_mem_nhds (1 : X i)
    exact ⟨_, hB, hn, fun h => (hi h).elim⟩
  choose B hcB hn he using this
  have he' : ∀ᶠ i in cofinite, B i = A i := hc.mono he
  have hg : RProd.pi B ∈ 𝓝 (1 : Πʳ i, [X i, A i]) :=
    RProd.mem_nhds_pi ho hn (he'.mono fun _ h => h.ge)
  let k : TopologicalSpace.PositiveCompacts (Πʳ i, [X i, A i]) :=
    ⟨⟨_, RProd.isCompact_pi ho hcB (he'.mono fun _ h => h.le)⟩,
      ⟨_, mem_interior_iff_mem_nhds.mpr hg⟩⟩
  let r := ∏ᶠ i, ν i (B i)
  refine ⟨r • Measure.haarMeasure k, Measure.IsHaarMeasure.smul _ ?_ ?_, B, hcB, hn, he', ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      (fun i => ((ν i).measure_pos_of_mem_nhds (hn i)).ne')
  · exact finprod_induction (· ≠ ⊤) ENNReal.one_ne_top (fun _ _ => ENNReal.mul_ne_top)
      (fun i => (hcB i).measure_lt_top.ne)
  · change r * Measure.haarMeasure k k = r
    rw [Measure.haarMeasure_self, mul_one]
lemma slice_mul_invariant (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (S : Finset ι) :
    ((μ.restrict (slice S)).map (block S)).IsMulLeftInvariant := by
  have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
    measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
  have hs : MeasurableSet (slice (A := fun i => (A i : Set (X i))) S) :=
    (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  refine ⟨fun x => ?_⟩
  let y : Πʳ i, [X i, A i] :=
    ⟨fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 1, by
      filter_upwards [show (S : Set ι)ᶜ ∈ cofinite by simp] with i hi
      rw [dif_neg (show i ∉ S from hi)]
      exact (A i).one_mem⟩
  have he : (y * ·) ⁻¹' slice S = slice S := by
    ext z
    apply forall₂_congr
    intro i hi
    change y i * z i ∈ _ ↔ _
    rw [show y i = 1 from dif_neg hi, one_mul]
  have he' : (x * ·) ∘ block S = block S ∘ (y * ·) := by
    have : x = block S y := Eq.symm (funext fun i => dif_pos i.property)
    rw [this]; rfl
  have h := (measurePreserving_mul_left μ y).restrict_preimage hs
  rw [he] at h
  rw [Measure.map_map (measurable_const_mul x) hm, he',
    ← Measure.map_map hm h.measurable, h.map_eq]
variable [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
  [∀ i, LocallyCompactSpace (X i)]
lemma projective_of_haar (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure]
    (hν : ∀ᶠ i in cofinite, ν i (A i) = 1) (h : Normalized μ ν) :
    Projective μ ν where
  slice _ := (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  eventually := by
    obtain ⟨B, hc, hn, he, hB⟩ := h
    filter_upwards [eventually_outside hν, eventually_outside he] with S hv hs
    have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
      measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
    have := slice_mul_invariant μ S
    have hC := isCompact_univ_pi (s := fun i : S => B i) (fun i => hc _)
    refine ⟨hm, invariant_eq_haar _ _ _ hC ?_ ?_⟩
    · rw [nhds_pi]
      exact pi_mem_pi (finite_univ) (fun i _ => hn _)
    have hpre : (block S) ⁻¹' (univ.pi fun i : S => B i) ∩ slice S =
        RProd.pi (A := fun i => (A i : Set (X i))) B := by
      ext x; constructor
      · rintro ⟨hx, hx'⟩ i
        by_cases hi : i ∈ S
        · exact hx ⟨i, hi⟩ trivial
        rw [hs i hi]; exact hx' i hi
      · intro hx
        refine ⟨fun i _ => hx _, fun i hi => ?_⟩
        exact (hs i hi).le (hx _)
    rw [Measure.map_apply hm hC.measurableSet,
      Measure.restrict_apply (hm hC.measurableSet), hpre, hB, Measure.pi_pi]
    refine Eq.trans ?_ (S.prod_attach fun i => ν i (B i)).symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
    by_contra h'
    exact hi (by dsimp only; rw [hs i h', hv i h'])
end Haar
section AddHaar
lemma invariant_eq_addHaar {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (μ ν : Measure G) [μ.IsAddLeftInvariant] [ν.IsAddHaarMeasure]
    (B : Set G) (hc : IsCompact B) (hn : B ∈ 𝓝 0) (he : μ B = ν B) : μ = ν := by
  have hi : (interior B).Nonempty := ⟨_, mem_interior_iff_mem_nhds.mpr hn⟩
  have := μ.isAddHaarMeasure_of_isCompact_nonempty_interior B hc hi
    (he.symm ▸ (ν.measure_pos_of_mem_nhds hn).ne')
    (he.symm ▸ hc.measure_lt_top (μ := ν) |>.ne)
  let k : TopologicalSpace.PositiveCompacts G := ⟨⟨B, hc⟩, hi⟩
  exact (μ.addHaarMeasure_unique k).trans
    ((congrArg (· • Measure.addHaarMeasure k) he).trans (ν.addHaarMeasure_unique k).symm)
variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, AddGroup (X i)] [∀ i, IsTopologicalAddGroup (X i)]
  {A : ∀ i, AddSubgroup (X i)}
  [Fact (∀ i, IsOpen (A i : Set (X i)))]
  [MeasurableSpace (Πʳ i, [X i, A i])] [BorelSpace (Πʳ i, [X i, A i])]
def AddNormalized (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop :=
  ∃ B : ∀ i, Set (X i), (∀ i, IsCompact (B i)) ∧ (∀ i, B i ∈ 𝓝 0) ∧
    (∀ᶠ i in cofinite, B i = A i) ∧ μ (RProd.pi B) = ∏ᶠ i, ν i (B i)
omit [∀ i, BorelSpace (X i)] in
lemma exists_normalized_addHaar [∀ i, LocallyCompactSpace (X i)]
    (hc : ∀ᶠ i in cofinite, IsCompact (A i : Set (X i)))
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsAddHaarMeasure] :
    ∃ μ : Measure (Πʳ i, [X i, A i]), μ.IsAddHaarMeasure ∧ AddNormalized μ ν := by
  have ho : ∀ i, IsOpen (A i : Set (X i)) := Fact.out
  have this (i) : ∃ B : Set (X i), IsCompact B ∧ B ∈ 𝓝 0 ∧
      (IsCompact (A i : Set (X i)) → B = A i) := by
    by_cases hi : IsCompact (A i : Set (X i))
    · exact ⟨_, hi, (ho i).mem_nhds (A i).zero_mem, fun _ => rfl⟩
    obtain ⟨B, hB, hn⟩ := exists_compact_mem_nhds (0 : X i)
    exact ⟨_, hB, hn, fun h => (hi h).elim⟩
  choose B hcB hn he using this
  have he' : ∀ᶠ i in cofinite, B i = A i := hc.mono he
  have hg : RProd.pi B ∈ 𝓝 (0 : Πʳ i, [X i, A i]) :=
    RProd.mem_nhds_pi ho hn (he'.mono fun _ h => h.ge)
  let k : TopologicalSpace.PositiveCompacts (Πʳ i, [X i, A i]) :=
    ⟨⟨_, RProd.isCompact_pi ho hcB (he'.mono fun _ h => h.le)⟩,
      ⟨_, mem_interior_iff_mem_nhds.mpr hg⟩⟩
  let r := ∏ᶠ i, ν i (B i)
  refine ⟨r • Measure.addHaarMeasure k, Measure.IsAddHaarMeasure.smul _ ?_ ?_, B, hcB, hn, he', ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      (fun i => ((ν i).measure_pos_of_mem_nhds (hn i)).ne')
  · exact finprod_induction (· ≠ ⊤) ENNReal.one_ne_top (fun _ _ => ENNReal.mul_ne_top)
      (fun i => (hcB i).measure_lt_top.ne)
  · change r * Measure.addHaarMeasure k k = r
    rw [Measure.addHaarMeasure_self, mul_one]
lemma slice_add_invariant (μ : Measure (Πʳ i, [X i, A i])) [μ.IsAddLeftInvariant]
    (S : Finset ι) :
    ((μ.restrict (slice S)).map (block S)).IsAddLeftInvariant := by
  have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
    measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
  have hs : MeasurableSet (slice (A := fun i => (A i : Set (X i))) S) :=
    (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  refine ⟨fun x => ?_⟩
  let y : Πʳ i, [X i, A i] :=
    ⟨fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 0, by
      filter_upwards [show (S : Set ι)ᶜ ∈ cofinite by simp] with i hi
      rw [dif_neg (show i ∉ S from hi)]
      exact (A i).zero_mem⟩
  have he : (y + ·) ⁻¹' slice S = slice S := by
    ext z
    apply forall₂_congr
    intro i hi
    change y i + z i ∈ _ ↔ _
    rw [show y i = 0 from dif_neg hi, zero_add]
  have he' : (x + ·) ∘ block S = block S ∘ (y + ·) := by
    have : x = block S y := Eq.symm (funext fun i => dif_pos i.property)
    rw [this]; rfl
  have h := (measurePreserving_add_left μ y).restrict_preimage hs
  rw [he] at h
  rw [Measure.map_map (measurable_const_add x) hm, he',
    ← Measure.map_map hm h.measurable, h.map_eq]
variable [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
  [∀ i, LocallyCompactSpace (X i)]
lemma projective_of_addHaar (μ : Measure (Πʳ i, [X i, A i])) [μ.IsAddLeftInvariant]
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsAddHaarMeasure]
    (hν : ∀ᶠ i in cofinite, ν i (A i) = 1) (h : AddNormalized μ ν) :
    Projective μ ν where
  slice _ := (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  eventually := by
    obtain ⟨B, hc, hn, he, hB⟩ := h
    filter_upwards [eventually_outside hν, eventually_outside he] with S hv hs
    have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
      measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
    have := slice_add_invariant μ S
    have hC := isCompact_univ_pi (s := fun i : S => B i) (fun i => hc _)
    refine ⟨hm, invariant_eq_addHaar _ _ _ hC ?_ ?_⟩
    · rw [nhds_pi]
      exact pi_mem_pi (finite_univ) (fun i _ => hn _)
    have hpre : (block S) ⁻¹' (univ.pi fun i : S => B i) ∩ slice S =
        RProd.pi (A := fun i => (A i : Set (X i))) B := by
      ext x; constructor
      · rintro ⟨hx, hx'⟩ i
        by_cases hi : i ∈ S
        · exact hx ⟨i, hi⟩ trivial
        rw [hs i hi]; exact hx' i hi
      · intro hx
        refine ⟨fun i _ => hx _, fun i hi => ?_⟩
        exact (hs i hi).le (hx _)
    rw [Measure.map_apply hm hC.measurableSet,
      Measure.restrict_apply (hm hC.measurableSet), hpre, hB, Measure.pi_pi]
    refine Eq.trans ?_ (S.prod_attach fun i => ν i (B i)).symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
    by_contra h'
    exact hi (by dsimp only; rw [hs i h', hv i h'])
end AddHaar
end OAI.NumberTheory.Transcendence.Arith.RProd
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Mero ===
section
section
open Filter Set
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {f g : ℂ → ℂ} {x : ℂ}
lemma mero_eq_on {U : Set ℂ} (hc : IsPreconnected U) (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hx : x ∈ U) (h : f =ᶠ[𝓝[≠] x] g)
    {y} (hy : y ∈ U) : f =ᶠ[𝓝[≠] y] g := by
  suffices e : meromorphicOrderAt (f-g) y = ⊤ by
    simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp e
  by_contra n
  exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hc hy hx n
    (meromorphicOrderAt_eq_top_iff.mpr (by simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using h))
lemma mero_eq (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) (y : ℂ) : f =ᶠ[𝓝[≠] y] g :=
  mero_eq_on isPreconnected_univ hf hg (mem_univ _) h (mem_univ _)
lemma mero_eval (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x)
    (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds
lemma meroNF_ext (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f = g := by
  funext y
  exact mero_eval (hf (mem_univ y)) (hg (mem_univ y))
    (mero_eq hf.meromorphicOn hg.meromorphicOn h y)
lemma mero_analytic (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x)
    (h : f =ᶠ[𝓝[≠] x] g) : AnalyticAt ℂ f x :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((meromorphicOrderAt_congr h).symm ▸ hg.meromorphicOrderAt_nonneg)
lemma codiscrete_iff (p : ℂ → Prop) :
    (∀ᶠ z in codiscrete ℂ, p z) ↔ ∀ x, ∀ᶠ z in 𝓝[≠] x, p z := by
  change {z | p z} ∈ codiscreteWithin univ ↔ ∀ x, {z | p z} ∈ 𝓝[≠] x
  simp [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
lemma mero_extend (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f =ᶠ[codiscrete ℂ] g :=
  (codiscrete_iff _).mpr (mero_eq hf hg h)
lemma mero_at (h : f =ᶠ[codiscrete ℂ] g) (x) : f =ᶠ[𝓝[≠] x] g :=
  (codiscrete_iff _).mp h x
lemma mero_nonzero (hf : MeromorphicOn f univ) (h : meromorphicOrderAt f x ≠ ⊤) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  (codiscrete_iff _).mpr fun y =>
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf _ (mem_univ y))).mp
      (hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (mem_univ x) (mem_univ y) h)
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Uniqueness ===
section
section
open Filter Topology NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace IsContinuation
variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg
theorem meromorphic_unique (hf : MeromorphicOn f Set.univ)
    (hf' : ∀ z : ℂ, 1 < z.re → f z = dedekindZeta K z) (s : ℂ) :
    meromorphicZeta g =ᶠ[𝓝[≠] s] f := by
  apply OAI.NumberTheory.Transcendence.Arith.Thesis.mero_eq hg.meromorphicOn hf (x := 2)
  refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.meromorphicZeta_eq hz, hf' z hz]
end IsContinuation
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Adic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Filter IsLocalRing
open scoped Topology
section Adic
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {I : Ideal (integers K)} {x : integers K}
theorem coe_span_eq_closedBall (x : integers K) :
    (Ideal.span {x} : Set (integers K)) = Metric.closedBall 0 ‖x‖ := by
  ext y
  rw [SetLike.mem_coe, mem_span_iff_norm_le, Metric.mem_closedBall, dist_zero_right]
theorem isOpen_ideal (hI : I ≠ ⊥) : IsOpen (I : Set (integers K)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine I.toAddSubgroup.isOpen_of_mem_nhds
    (mem_of_superset (Metric.closedBall_mem_nhds 0 (norm_pos_iff.mpr hx0)) ?_)
  rw [← coe_span_eq_closedBall]
  exact (Ideal.span_singleton_le_iff_mem ..).mpr hx
theorem isClosed_ideal (I : Ideal (integers K)) : IsClosed (I : Set (integers K)) := by
  obtain rfl | h := eq_or_ne I ⊥
  · exact isClosed_singleton
  · exact I.toAddSubgroup.isClosed_of_isOpen (isOpen_ideal h)
theorem isAdic_of_le_span (hI : I ≠ ⊥) (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdic I := by
  refine isAdic_iff.mpr ⟨fun n => isOpen_ideal (pow_ne_zero n hI), fun s hs => ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hx
  refine ⟨n, Set.Subset.trans (Ideal.pow_right_mono h n) ?_⟩
  rw [Ideal.span_singleton_pow, coe_span_eq_closedBall, norm_pow]
  exact (Metric.closedBall_subset_closedBall hn.le).trans hs
theorem isAdic_span (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    IsAdic (Ideal.span {x}) :=
  isAdic_of_le_span (by simpa using hx0) hx le_rfl
theorem isAdic_maximalIdeal [IsDiscreteValuationRing (integers K)] :
    IsAdic (maximalIdeal (integers K)) := by
  obtain ⟨x, hx⟩ := (inferInstance : (maximalIdeal (integers K)).IsPrincipal).principal
  exact isAdic_of_le_span (IsDiscreteValuationRing.not_a_field _)
    (mem_maximalIdeal_iff_norm.mp ((Ideal.span_singleton_le_iff_mem ..).mp hx.ge)) hx.le
variable [CompleteSpace K]
theorem isAdicComplete_of_le_span (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdicComplete I (integers K) := by
  obtain rfl | hI := eq_or_ne I ⊥
  · infer_instance
  · exact (isAdic_of_le_span hI hx h).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem isAdicComplete_span (hx : ‖x‖ < 1) :
    IsAdicComplete (Ideal.span {x}) (integers K) :=
  isAdicComplete_of_le_span hx le_rfl
instance [IsDiscreteValuationRing (integers K)] :
    IsAdicComplete (maximalIdeal (integers K)) (integers K) :=
  isAdic_maximalIdeal.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem henselianRing (hI : I ≠ ⊤) : HenselianRing (integers K) I := by
  have him := le_maximalIdeal hI
  have hj : I ≤ Ideal.jacobson ⊥ := him.trans (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  refine ⟨hj, fun f hf a ha hu => ?_⟩
  have : IsAdicComplete (Ideal.span {f.eval a}) (integers K) :=
    isAdicComplete_span (mem_maximalIdeal_iff_norm.mp (him ha))
  have hl := isLocalHom_of_le_jacobson_bot I hj
  obtain ⟨x, hx, hx'⟩ := HenselianRing.is_henselian f hf a
    (Ideal.mem_span_singleton_self _) ((IsUnit.of_map (Ideal.Quotient.mk I) _ hu).map _)
  exact ⟨x, hx, ((Ideal.span_singleton_le_iff_mem ..).mpr ha) hx'⟩
instance : HenselianLocalRing (integers K) where
  is_henselian f hf a ha hu :=
    have := henselianRing (I := maximalIdeal (integers K)) (maximalIdeal.isMaximal _).ne_top
    HenselianRing.is_henselian f hf a ha (hu.map _)
end Adic
variable (p : ℕ) [Fact p.Prime]
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem isAdic_p :
    IsAdic (Ideal.span {(p : integers K)}) :=
  have hp := (Fact.out : p.Prime).pos
  isAdic_span (norm_ne_zero_iff.mp (by rw [norm_p_integers]; positivity))
    (norm_p_integers_lt_one p K)
instance : IsHausdorff (Ideal.span {(p : integers K)}) (integers K) :=
  (isAdic_p p K).isHausdorff_iff.mpr inferInstance
instance : IsHausdorff (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsHausdorff.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
variable [CompleteSpace K]
instance : IsAdicComplete (Ideal.span {(p : integers K)}) (integers K) :=
  isAdicComplete_span (norm_p_integers_lt_one p K)
instance : IsAdicComplete (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsAdicComplete.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
instance : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) (integers K) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance
end Padic
section Integral
variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
open Polynomial
theorem isIntegral_iff_norm_le {x : L} (hx : IsAlgebraic K x) :
    IsIntegral (integers K) x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => valuation_integers.mem_of_integral (h.tower_top), fun h => ?_⟩
  have hm := minpoly.monic hx.isIntegral
  rw [norm_eq_spectralNorm hx, spectralNorm, spectralValue_le_one_iff hm] at h
  have hl : minpoly K x ∈ lifts (algebraMap (integers K) K) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨f, hfm, by rw [← aeval_def, ← aeval_map_algebraMap K, hf, minpoly.aeval]⟩
instance [Algebra.IsAlgebraic K L] :
    IsIntegralClosure (integers L) (integers K) L where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_iff_norm_le (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
scoped instance [Algebra.IsAlgebraic K L] :
    Algebra.IsIntegral (integers K) (integers L) :=
  IsIntegralClosure.isIntegral_algebra _ L
scoped instance [IsNoetherianRing (integers K)] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    Module.Finite (integers K) (integers L) :=
  IsIntegralClosure.finite _ K L _
end Integral
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
scoped instance [Algebra.IsAlgebraic ℚ_[p] K] :
    Algebra.IsIntegral ℤ_[p] (integers K) :=
  (inferInstance : Algebra.IsIntegral (integers ℚ_[p]) (integers K))
scoped instance [FiniteDimensional ℚ_[p] K] :
    Module.Finite ℤ_[p] (integers K) :=
  (inferInstance : Module.Finite (integers ℚ_[p]) (integers K))
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem isIntegral_zp_iff {x : K} (hx : IsAlgebraic ℚ_[p] x) :
    IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  rw [← isIntegral_iff_norm_le hx]
  unfold IsIntegral
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
  rfl
instance [Algebra.IsAlgebraic ℚ_[p] K] :
    IsIntegralClosure (integers K) ℤ_[p] K where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_zp_iff _ _ (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
end Padic
section Orthogonal
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))
include hx
theorem le_norm_sum_of_res (s : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • (x j : L)‖ := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => ‖a j‖) ⟨i, hi⟩
  apply (hmax i hi).trans
  by_contra! h
  have hpos := (norm_nonneg _).trans_lt h
  let b (j : ι) : integers K :=
    if h : j ∈ s then ⟨(a k)⁻¹ * a j, by
      rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax _ h⟩ else 0
  have hb j (hj : j ∈ s) : (b j : K) = (a k)⁻¹ * a j := by simp [b, hj]
  have hz : residue _ (∑ j ∈ s, b j • x j) = 0 := by
    have eq : algebraMap (integers L) L (∑ j ∈ s, b j • x j) =
        (a k)⁻¹ • (∑ j ∈ s, a j • (x j : L)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_smul, ← hb j hj]; rfl
    apply residue_eq_zero_iff_norm.mpr
    change ‖algebraMap (integers L) L _‖ < 1
    rwa [eq, norm_smul, norm_inv, inv_mul_lt_iff₀ hpos, mul_one]
  have hz' : (∑ j ∈ s, residue _ (b j) • residue _ (x j)) = 0 := by
    simp only [Algebra.smul_def, ResidueField.algebraMap_residue, ← map_mul, ← map_sum]
    simpa only [Algebra.smul_def] using hz
  have hb1 : b k = 1 := Subtype.ext <| (hb k hk).trans <| inv_mul_cancel₀ (norm_pos_iff.mp hpos)
  have := linearIndependent_iff'.mp hx s (fun j => residue _ (b j)) hz' k hk
  rw [hb1, map_one] at this
  exact one_ne_zero this
theorem linearIndependent_of_res :
    LinearIndependent K (fun i => (x i : L)) := by
  refine linearIndependent_iff'.mpr fun s a h i hi => ?_
  have := le_norm_sum_of_res hx s a i hi
  simpa [h] using this
variable [FiniteDimensional K L]
theorem exists_sum_int_of_res [Fintype ι] (he : Fintype.card ι = Module.finrank K L)
    (y : integers L) :
    ∃ c : ι → integers K, ∑ i, c i • x i = y ∧ ∀ i, ‖c i‖ ≤ ‖y‖ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (he.symm ▸ Module.finrank_pos)
  obtain ⟨a, ha⟩ : ∃ a : ι → K, ∑ i, a i • (x i : L) = (y : L) := by
    rw [← Submodule.mem_span_range_iff_exists_fun,
      (linearIndependent_of_res hx).span_eq_top_of_card_eq_finrank he]
    trivial
  have hn i : ‖a i‖ ≤ ‖y‖ :=
    (le_norm_sum_of_res hx _ a i (Finset.mem_univ i)).trans (by rw [ha]; exact le_rfl)
  refine ⟨fun i => ⟨a i, (hn i).trans (norm_le_one y)⟩, ?_, hn⟩
  apply Subtype.ext
  change algebraMap (integers L) L _ = _
  rw [map_sum]
  exact ha
omit hx
variable (K L)
omit [FiniteDimensional K L] in
private theorem exists_lifted_basis :
    ∃ x : Module.Free.ChooseBasisIndex (res K) (res L) → integers L,
      LinearIndependent (res K) (fun i => residue _ (x i)) := by
  choose x hx using fun i => residue_surjective (Module.Free.chooseBasis (res K) (res L) i)
  exact ⟨x, by simpa only [hx] using (Module.Free.chooseBasis (res K) (res L)).linearIndependent⟩
scoped instance : FiniteDimensional (res K) (res L) := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  have := (linearIndependent_of_res hx).finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis (res K) (res L))
theorem finrank_res_le : Module.finrank (res K) (res L) ≤ Module.finrank K L := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))]
  exact (linearIndependent_of_res hx).fintype_card_le_finrank
theorem map_maximalIdeal_of_finrank_res_eq
    (he : Module.finrank (res K) (res L) = Module.finrank K L) :
    (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L) := by
  apply le_antisymm
  · exact map_maximalIdeal_le _
  · obtain ⟨x, hx⟩ := exists_lifted_basis K L
    rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))] at he
    intro y hy
    obtain ⟨c, hc, hn⟩ := exists_sum_int_of_res hx he y
    rw [← hc]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_maximalIdeal_iff_norm.mpr
      ((hn i).trans_lt (mem_maximalIdeal_iff_norm.mp hy))))
end Orthogonal
section Residue
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]
open IntermediateField
scoped instance (priority := 100) [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (res K) (res L) := by
  constructor
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  let E := adjoin K {(x : L)}
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (x : L)).isIntegral
  let y : integers E := ⟨⟨x, mem_adjoin_simple_self K (x : L)⟩, x.prop⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := res K) (residue _ y)).algHom
    (IsScalarTower.toAlgHom _ _ (res L))
open Polynomial
theorem splits_of_monic [IsAlgClosed K] {f : Polynomial (integers K)} (hf : f.Monic) :
    f.Splits := by
  let σ := algebraMap (integers K) K
  refine Splits.of_splits_map_of_injective (i := σ) Subtype.val_injective
    (IsAlgClosed.splits _) (fun x hx => ?_)
  have hx' : IsIntegral (integers K) x :=
    ⟨f, hf, (eval_map _ _).symm.trans ((mem_roots (hf.map σ).ne_zero).mp hx)⟩
  exact ⟨⟨x, valuation_integers.mem_of_integral hx'⟩, rfl⟩
instance [IsAlgClosed K] : IsAlgClosed (res K) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  have hs : f.Splits := by
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ residue_surjective f) hf
    exact (splits_of_monic hg).map _
  exact hs.exists_eval_eq_zero hi.degree_pos.ne'
theorem exists_lift_of_monic [IsAlgClosed K] {f : Polynomial (integers K)}
    (hf : f.Monic) (x : integers K) (hx : f.eval x ∈ maximalIdeal _) :
    ∃ y, f.eval y = 0 ∧ y - x ∈ maximalIdeal _ := by
  have hr : residue _ x ∈ (f.map (residue _)).roots := by
    rwa [mem_roots (hf.map _).ne_zero, Polynomial.IsRoot, eval_map_apply,
      IsLocalRing.residue_eq_zero_iff]
  rw [(splits_of_monic hf).roots_map_of_ne_zero (hf.map _).ne_zero,
    Multiset.mem_map] at hr
  obtain ⟨y, hy, e⟩ := hr
  exact ⟨y, (mem_roots hf.ne_zero).mp hy,
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])⟩
instance (priority := 100) [IsAlgClosed K] : HenselianLocalRing (integers K) where
  is_henselian _ hf x hx _ := exists_lift_of_monic hf x hx
lemma approximation {f : K →+* L} (hf : Isometry f) (hd : DenseRange f)
    (x : integers L) {ε : ℝ} (hε : 0 < ε) : ∃ y, ‖x - mapInt f hf y‖ < ε := by
  obtain ⟨y, hy⟩ := hd.exists_dist_lt (x : L) (lt_min hε zero_lt_one)
  have hy' : y ∈ integers K := by
    rw [mem_integers, ← hf.norm_map_of_map_zero (map_zero f)]
    rw [← dist_zero_left]
    apply (IsUltrametricDist.dist_triangle_max _ (x : L) _).trans
    rw [dist_zero_left]
    exact max_le x.prop (lt_min_iff.mp hy).2.le
  exact ⟨⟨y, hy'⟩, (by rw [← dist_eq_norm]; exact (lt_min_iff.mp hy).1)⟩
lemma denseRange_mapInt {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    DenseRange (mapInt f hf) := by
  simpa only [Metric.denseRange_iff, dist_eq_norm] using approximation hf hd
lemma surjective_mapRes {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    Function.Surjective (mapRes f hf) := by
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨y, hy⟩ := approximation hf hd x zero_lt_one
  exact ⟨residue _ y, (residue_eq_iff_norm.mpr hy).symm⟩
variable [NormedAlgebra K L]
lemma surjective_algebraMap_res (hd : DenseRange (algebraMap K L)) :
    Function.Surjective (algebraMap (res K) (res L)) := by
  rw [← mapRes_algebraMap]
  exact surjective_mapRes _ hd
lemma denseRange_algebraMap_int (hd : DenseRange (algebraMap K L)) :
    DenseRange (algebraMap (integers K) (integers L)) :=
  denseRange_mapInt (algebraMap_isometry K L) hd
omit [IsUltrametricDist K] in
lemma exists_norm_eq (hd : DenseRange (algebraMap K L)) (x : L) :
    ∃ y : K, ‖y‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (norm_pos_iff.mpr hx)
  exact ⟨y, by
    rw [← dist_zero_left x] at hy ⊢
    rw [← norm_algebraMap' L, ← dist_zero_left,
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne', max_eq_left hy.le]⟩
end Residue
section Discrete
open IsDiscreteValuationRing
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
theorem dvr_of_maximalIdeal {π : integers K}
    (hπ : π ≠ 0) (hm : maximalIdeal (integers K) = Ideal.span {π}) :
    IsDiscreteValuationRing (integers K) := by
  refine ofHasUnitMulPowIrreducibleFactorization
    ⟨π, irreducible_of_span_eq_maximalIdeal _ hπ hm, fun {x} hx => ?_⟩
  have hlt : ‖π‖ < 1 := mem_maximalIdeal_iff_norm.mp (hm.symm ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
  have hf : FiniteMultiplicity π x := by
    refine ⟨n, fun h => ?_⟩
    have hd := dvd_trans (pow_dvd_pow π (Nat.le_succ n)) h
    rw [dvd_iff_norm_le, norm_pow] at hd
    exact hn.not_ge hd
  obtain ⟨c, hc, hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit c := by
    rwa [← notMem_maximalIdeal, hm, Ideal.mem_span_singleton]
  exact ⟨_, hu.unit, hc.symm⟩
theorem exists_norm_zpow [IsDiscreteValuationRing (integers K)] {π : integers K}
    (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hπ hx
  refine ⟨n, ?_⟩
  change ‖(↑(u : integers K) : K) * (π : K) ^ n‖ = _
  rw [norm_mul, norm_coe_unit, one_mul, norm_zpow]
  rfl
end Discrete
def UnramNorm (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n
section UnramNorm
variable {p} {K L : Type*} [NormedField K] [NormedField L]
omit [Fact p.Prime] in
theorem UnramNorm.of_extension [NormedAlgebra K L] (h : UnramNorm p L) :
    UnramNorm p K := by
  intro x hx
  rw [← norm_algebraMap' L]
  exact h _ ((map_ne_zero _).mpr hx)
omit [Fact p.Prime] in
theorem UnramNorm.of_dense [NormedAlgebra K L] [IsUltrametricDist L]
    (h : UnramNorm p K) (hd : DenseRange (algebraMap K L)) :
    UnramNorm p L := by
  intro x hx
  obtain ⟨y, hy⟩ := exists_norm_eq hd x
  rw [← hy]
  exact h y (norm_ne_zero_iff.mp (hy.trans_ne (norm_ne_zero_iff.mpr hx)))
variable [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (p K) in
theorem p_int_ne_zero : (p : integers K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_p_integers]
  have := (Fact.out : p.Prime).pos
  positivity
theorem unramNorm_iff_maximalIdeal :
    UnramNorm p K ↔ maximalIdeal (integers K) = Ideal.span {(p : integers K)} := by
  constructor
  · intro h
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem ..).mpr (p_mem_maximalIdeal p K))
    intro x hx
    rw [mem_span_iff_norm_le, norm_p_integers]
    by_cases hx' : (x : K) = 0
    · change ‖(x : K)‖ ≤ _
      rw [hx', norm_zero]
      positivity
    obtain ⟨n, hn : ‖x‖ = _⟩ := h x hx'
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [mem_maximalIdeal_iff_norm, hn, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at hx
    rw [hn, ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp]
    omega
  · intro hm x hx
    have := dvr_of_maximalIdeal (p_int_ne_zero p K) hm
    obtain ⟨n, hn⟩ := exists_norm_zpow
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ..).mpr hm) hx
    exact ⟨-n, by rw [hn, norm_p_integers, zpow_neg, inv_zpow]⟩
theorem UnramNorm.maximalIdeal_eq (h : UnramNorm p K) :
    maximalIdeal (integers K) = Ideal.span {(p : integers K)} :=
  unramNorm_iff_maximalIdeal.mp h
theorem UnramNorm.dvr (h : UnramNorm p K) :
    IsDiscreteValuationRing (integers K) :=
  dvr_of_maximalIdeal (p_int_ne_zero p K) h.maximalIdeal_eq
variable (p) in
theorem unramNorm_qp : UnramNorm p ℚ_[p] :=
  unramNorm_iff_maximalIdeal.mpr (PadicInt.maximalIdeal_eq_span_p ..)
theorem unramNorm_of_finrank_res [FiniteDimensional ℚ_[p] K]
    (he : Module.finrank (res ℚ_[p]) (res K) = Module.finrank ℚ_[p] K) :
    UnramNorm p K := by
  rw [unramNorm_iff_maximalIdeal, ← map_maximalIdeal_of_finrank_res_eq _ _ he,
    (unramNorm_qp p).maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]
end UnramNorm
section Hensel
variable {R : Type*} [CommRing R] [IsLocalRing R]
open Polynomial
lemma eq_of_simple {f : R[X]} {x y : R} (hx : f.eval x = 0) (hy : f.eval y = 0)
    (he : residue _ x = residue _ y) (hu : IsUnit (f.derivative.eval x)) : x = y :=
  eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
    ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, he, sub_self])) hu
lemma root_of_unity_ext {n : ℕ} (hn : IsUnit (n : R)) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (he : residue _ x = residue _ y) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  exact eq_of_simple (f := X ^ n - 1) (by simp [hx]) (by simp [hy]) he (by
    simpa [derivative_X_pow] using hn.mul (hu.pow (n - 1)))
end Hensel
section Lift
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
open Polynomial
lemma exists_simple_lift {f : R[X]} (hf : f.Monic) (x : ResidueField R)
    (hx : aeval x f = 0) (hu : aeval x f.derivative ≠ 0) :
    ∃ y : R, f.eval y = 0 ∧ residue _ y = x :=
  ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp
    (inferInstance : HenselianLocalRing R) f hf x hx hu
lemma exists_root_of_unity_lift {n : ℕ} (hn : IsUnit (n : R)) (x : ResidueField R)
    (hx : x ^ n = 1) :
    ∃ y : R, y ^ n = 1 ∧ residue _ y = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  have h := exists_simple_lift (R := R) (monic_X_pow_sub_C 1 hn0) x (by simp [hx])
    (by simpa [derivative_X_pow] using
      ((hn.map (residue R)).mul (hu.pow (n - 1))).ne_zero)
  simpa [sub_eq_zero] using h
end Lift
section Padic
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (K) in
lemma isUnit_natCast (n : ℕ) : IsUnit (n : integers K) ↔ ¬ p ∣ n := by
  have := charP_res p K
  rw [← notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p]
variable {p}
omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] in
lemma norm_one_of_pow_one {x : K} {n : ℕ} (hx : x ^ n = 1) (hn : n ≠ 0) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, hx, norm_one])
lemma eq_of_pow_eq_one {n : ℕ} (hn : ¬ p ∣ n) {x y : K}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (h : ‖x - y‖ < 1) : x = y := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  let a : integers K := ⟨x, (norm_one_of_pow_one hx n0).le⟩
  let b : integers K := ⟨y, (norm_one_of_pow_one hy n0).le⟩
  have : a = b := root_of_unity_ext ((isUnit_natCast p K n).mpr hn)
    (Subtype.ext hx) (Subtype.ext hy) (residue_eq_iff_norm.mpr h)
  exact congrArg Subtype.val this
variable (p)
lemma exists_pow_eq_one_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] {x : res K}
    (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1 := by
  let E := IntermediateField.adjoin (res ℚ_[p]) {x}
  have : FiniteDimensional (res ℚ_[p]) E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite (res ℚ_[p])
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hp : p ∣ Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  refine ⟨Nat.card E - 1, fun hd => ?_, ?_⟩
  · have := Nat.dvd_sub hp hd
    rw [Nat.sub_sub_self Nat.card_pos] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  · let := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)
lemma exists_teich_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] [HenselianLocalRing (integers K)]
    {x : res K} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : integers K), ¬ p ∣ n ∧ y ^ n = 1 ∧ residue _ y = x := by
  obtain ⟨n, hn, he⟩ := exists_pow_eq_one_res p hx
  obtain ⟨y, hy⟩ := exists_root_of_unity_lift ((isUnit_natCast p K n).mpr hn) x he
  exact ⟨n, y, hn, hy⟩
instance : Algebra.IsAlgebraic (res ℚ_[p]) (res ℂ_[p]) := by
  constructor
  intro x
  obtain ⟨y, rfl⟩ := surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
    UniformSpace.Completion.denseRange_coe x
  exact (Algebra.IsAlgebraic.isAlgebraic y).algHom
    (IsScalarTower.toAlgHom (res ℚ_[p]) (res (Qpbar p)) (res ℂ_[p]))
end Padic
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.CpEmb ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K]
lemma exists_qpbar_comp [CharZero K] [Algebra.IsAlgebraic ℚ K] (i : K →+* ℂ_[p]) :
    ∃ j : K →+* Qpbar p, (algebraMap (Qpbar p) ℂ_[p]).comp j = i := by
  obtain ⟨j,hj⟩ := (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits ℂ_[p] (Qpbar p)
    (fun _ => IsAlgClosed.splits _)).surjective i.toRatAlgHom
  exact ⟨j.toRingHom, RingHom.ext fun x => DFunLike.congr_fun hj x⟩
variable [NumberField K]
lemma ofHom_cp_comp (j : K →+* Qpbar p) :
    PPlace.ofHom p ((algebraMap (Qpbar p) ℂ_[p]).comp j) = PPlace.ofHom p j :=
  PPlace.ofHom_postcomp j (IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p])
lemma ofHom_cp_eq_iff (i i' : K →+* ℂ_[p]) :
    PPlace.ofHom p i = PPlace.ofHom p i' ↔ ∃ g : GQp p, ∀ x, g • i x = i' x := by
  obtain ⟨j,rfl⟩ := exists_qpbar_comp i
  obtain ⟨j',rfl⟩ := exists_qpbar_comp i'
  simp only [ofHom_cp_comp, PPlace.ofHom_eq_iff_exists_aut, RingHom.comp_apply,
    ← algebraMap_gqp_apply, (algebraMap (Qpbar p) ℂ_[p]).injective.eq_iff]
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Frob ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
theorem smul_res_algebraMap {F : Type*} [NormedField F]
    [IsUltrametricDist F] [NormedAlgebra F (Qpbar p)] (g : GQp p)
    (h : ∀ x : F, g (algebraMap F (Qpbar p) x) = algebraMap F (Qpbar p) x)
    (x : res F) :
    g • algebraMap (res F) (res (Qpbar p)) x =
      algebraMap (res F) (res (Qpbar p)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul]
  exact congrArg (residue _) (Subtype.ext (h x))
abbrev ResidueGal := Gal((res (Qpbar p))/(res ℚ_[p]))
def residueAction : GQp p →* ResidueGal p where
  toFun g :=
    { MulSemiringAction.toRingEquiv _ _ g with
      commutes' := smul_res_algebraMap p g (g.commutes) }
  map_one' := AlgEquiv.ext (fun x => one_smul (GQp p) x)
  map_mul' g h := AlgEquiv.ext (mul_smul g h)
theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x
theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl
scoped instance : T2Space (ResidueGal p) := krullTopology_t2
scoped instance : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩
scoped instance : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩
variable {p}
theorem residueAction_apply (g : GQp p) (x : res (Qpbar p)) :
    residueAction p g x = g • x := rfl
variable (F : IntermediateField ℚ_[p] (Qpbar p))
def residueImage : IntermediateField (res ℚ_[p]) (res (Qpbar p)) :=
  (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (Qpbar p))).fieldRange
theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl
def residueImageEquiv : res F ≃ₐ[res ℚ_[p]] residueImage F :=
  AlgHom.equivFieldRange _
theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩
theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm
theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq
variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos
variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩
theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]
theorem exists_geoFrob_mem_fixingSubgroup [Finite (res F)] :
    ∃ g ∈ F.fixingSubgroup, IsGeoFrob g (localResCard F) := by
  let := Fintype.ofFinite (res F)
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (res F) (res (Qpbar p))
  obtain ⟨g, hg, hφ⟩ : φ.symm.restrictScalars (res ℚ_[p]) ∈
      F.fixingSubgroup.map (residueAction p) := by
    rw [map_fixingSubgroup_residueAction, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    exact φ.symm.commutes y
  refine ⟨g, hg, isGeoFrob_iff_res.mpr fun x => ?_⟩
  rw [← residueAction_apply, hφ, localResCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x
variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)
theorem exists_geoFrobAt [NumberField K] : ∃ g, IsGeoFrobAt K ι g := by
  simpa only [IsGeoFrobAt, resCard, fixingSubgroup_localField] using exists_geoFrob_mem_fixingSubgroup (localField K ι)
theorem exists_geoFrobK [NumberField K] : ∃ σ, IsGeoFrobK K ι σ :=
  let ⟨g, hg⟩ := exists_geoFrobAt K ι
  ⟨resK K ι ⟨g, hg.1⟩, g, hg, rfl⟩
variable (p) in
theorem exists_geoFrob : ∃ g : GQp p, IsGeoFrob g p := by
  simpa only [isGeoFrobAt_bot] using exists_geoFrobAt ⊥ (p := p) (Classical.arbitrary _)
open Polynomial in
theorem pow_card_eq_iff {k L : Type*} [Field k] [Field L] [Finite k]
    (f : k →+* L) (x : L) : x ^ Nat.card k = x ↔ ∃ y, f y = x := by
  constructor
  · intro h
    exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero _ Finite.one_lt_card)
      (i := f) (by simp [IsRoot, h])
  · rintro ⟨y, rfl⟩
    let := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
theorem pow_card_eq_iff_mem_residueImage [Finite (res F)] (x : res (Qpbar p)) :
    x ^ localResCard F = x ↔ x ∈ residueImage F :=
  pow_card_eq_iff (algebraMap (res F) (res (Qpbar p))) x
variable {K ι}
theorem fixingSubgroup_le_of_geoFrob [Finite (res F)]
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : inertia p ⊓ F.fixingSubgroup ≤ H) {g : GQp p}
    (hg : IsGeoFrob g (localResCard F)) (hF : g ∈ F.fixingSubgroup) (h : g ∈ H) :
    F.fixingSubgroup ≤ H := by
  let J := (H ⊓ F.fixingSubgroup).map (residueAction p)
  have hJ : IsClosed (J : Set (ResidueGal p)) :=
    ((hH.inter (InfiniteGalois.fixingSubgroup_isClosed F)).isCompact.image
      (continuous_residueAction p)).isClosed
  have le : fixedField J ≤ residueImage F := by
    intro x hx
    have hx' : g • x = x :=
      (mem_fixedField_iff ..).mp hx _ ⟨g, ⟨h, hF⟩, rfl⟩
    apply (pow_card_eq_iff_mem_residueImage F _).mp
    simpa only [hx'] using hg.res_eq x
  have le' : F.fixingSubgroup.map (residueAction p) ≤ J := by
    rw [map_fixingSubgroup_residueAction]
    exact (fixingSubgroup_antitone le).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hJ⟩).le
  intro x hx
  obtain ⟨y, ⟨hy, hyF⟩, he⟩ := le' (Subgroup.mem_map_of_mem _ hx)
  rw [← mul_inv_cancel_left y x]
  refine H.mul_mem hy (hi ⟨?_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hyF) hx⟩)
  change y⁻¹ * x ∈ inertia p
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
theorem IsGeoFrobAt.localGal_le [NumberField K] {g : GQp p}
    (hg : IsGeoFrobAt K ι g)
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : localInertia K ι ≤ H) (h : g ∈ H) :
    localGal K ι ≤ H := by
  rw [← fixingSubgroup_localField]
  exact fixingSubgroup_le_of_geoFrob _ H hH (by rwa [fixingSubgroup_localField]) hg.2
    (by rw [fixingSubgroup_localField]; exact hg.1) h
theorem IsGeoFrobAt.factor [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    ∃ y ∈ closure (Set.range fun n : ℕ => g ^ n),
      ∃ i ∈ localInertia K ι, y * i = x := by
  let Z := (Subgroup.zpowers g).topologicalClosure
  let ρ := residueAction p
  have hZ : IsClosed (Z : Set (GQp p)) := Subgroup.isClosed_topologicalClosure _
  have le : localGal K ι ≤ (Z.map ρ).comap ρ := by
    refine hg.localGal_le _ ?_ ?_ ?_
    · exact (hZ.isCompact.image (continuous_residueAction p)).isClosed.preimage
        (continuous_residueAction p)
    · rw [Subgroup.comap_map_eq]
      simp only [ρ, ker_residueAction]
      exact inf_le_left.trans le_sup_right
    · rw [Subgroup.comap_map_eq]
      exact (show Z ≤ Z ⊔ ρ.ker from le_sup_left)
        ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers g))
  obtain ⟨y, hy, he⟩ := le hx
  have leZ : Z ≤ localGal K ι := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hg.1) (isClosed_localGal K ι)
  refine ⟨y, ?_, y⁻¹ * x, (mem_localInertia K ι).mpr ⟨?_, mul_mem (inv_mem (leZ hy)) hx⟩, by simp⟩
  · rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
    exact hy
  · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
theorem IsGeoFrobAt.mem_closure [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    x ∈ closure {h | ∃ n : ℕ, ∃ i ∈ localInertia K ι, g ^ n * i = h} := by
  obtain ⟨_, hy, i, hi, rfl⟩ := hg.factor hx
  refine Set.MapsTo.closure (f := (· * i)) ?_ (by fun_prop) hy
  rintro _ ⟨n, rfl⟩; exact ⟨n, i, hi, rfl⟩
theorem unram_factor_dense {g : GQp p} (hg : IsGeoFrob g p) :
    Dense {h | ∃ n : ℕ, ∃ i ∈ inertia p, g ^ n * i = h} := by
  intro x
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [localInertia, localGal_bot, inf_top_eq] using
    this.mem_closure (x := x) (by simp)
theorem dense_localGal {g : localGal K ι} [NumberField K]
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    Dense {h : localGal K ι | ∃ n : ℕ, ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ g ^ n * i = h} := by
  intro x
  rw [closure_subtype]
  have hg' : IsGeoFrobAt K ι g := ⟨g.prop, hg⟩
  refine closure_mono ?_ (hg'.mem_closure x.prop)
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨_, ⟨n, ⟨i, hi.2⟩, hi.1, rfl⟩, rfl⟩
theorem IsGeoFrobK.range_le [NumberField K] {σ : GK K}
    (hσ : IsGeoFrobK K ι σ)
    (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K)))
    (hi : ∀ i : localGal K ι, (i : GQp p) ∈ inertia p → resK K ι i ∈ H) (h : σ ∈ H) :
    (resK K ι).range ≤ H := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (hH.preimage (continuous_resK K ι)) (dense_localGal hg x)
  rintro _ ⟨n, i, hi', rfl⟩
  change resK K ι (_ * _) ∈ H
  rw [map_mul, map_pow]
  exact H.mul_mem (H.pow_mem h _) (hi i hi')
theorem IsGeoFrobAt.iff {g h : GQp p} (hg : IsGeoFrobAt K ι g) :
    IsGeoFrobAt K ι h ↔ g⁻¹ * h ∈ localInertia K ι := by
  rw [mem_localInertia]
  constructor
  · intro hh
    exact ⟨hg.2.inv_mul_mem_inertia hh.2, mul_mem (inv_mem hg.1) hh.1⟩
  · rintro ⟨hi, hh⟩
    rw [← mul_inv_cancel_left g h]
    exact ⟨mul_mem hg.1 hh, hg.2.mul_inertia hi⟩
theorem IsGeoFrobK.iff {σ τ : GK K} (hσ : IsGeoFrobK K ι σ) :
    IsGeoFrobK K ι τ ↔
      ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ σ * resK K ι i = τ := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rw [isGeoFrobK_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, hg.inv_mul_mem_inertia hh, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨g * i, hg.mul_inertia hi, map_mul ..⟩
variable {ι' : qbar →+* Qpbar p}
theorem samePlace_qbar_iff_post :
    SamePlace qbar ι ι' ↔ ∃ g : GQp p, g.toRingHom.comp ι = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    exact ⟨g, RingHom.ext fun x => hg x x.prop⟩
  · rintro ⟨g, rfl⟩; exact samePlace_post qbar ι g
theorem isGeoFrobK_iff_of_samePlace (h : SamePlace qbar ι ι') (σ : GK K) :
    IsGeoFrobK K ι σ ↔ IsGeoFrobK K ι' σ := by
  obtain ⟨_, rfl⟩ := samePlace_qbar_iff_post.mp h
  exact (isGeoFrobK_post ..).symm
theorem IsGeoFrob.dvd [Finite (res F)] {n : ℕ} {g : GQp p}
    (hg : IsGeoFrob g (p ^ n)) (h : g ∈ F.fixingSubgroup) :
    Module.finrank (res ℚ_[p]) (res F) ∣ n := by
  let := Fintype.ofFinite (res ℚ_[p])
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    orderOf_dvd_iff_pow_eq_one]
  refine AlgEquiv.ext fun x => ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Nat.card_eq_fintype_card, card_res_qp]
  apply (algebraMap (res F) (res (Qpbar p))).injective
  rw [map_pow]
  have hx := smul_res_algebraMap p g
    (fun z : F => (F.mem_fixingSubgroup_iff g).mp h z z.prop) x
  simpa only [AlgEquiv.one_apply, hx] using hg.res_eq (algebraMap (res F) (res (Qpbar p)) x)
section BaseChange
variable {L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {g : GQp p} {σ : GK K}
theorem IsGeoFrob.resDeg_dvd {n : ℕ} (hg : IsGeoFrob g (p ^ n))
    (h : g ∈ localGal K ι) :
    resDeg K ι ∣ n := by
  rw [resDeg_eq_finrank]; exact hg.dvd _ (by simpa)
theorem IsGeoFrobAt.resDeg_eq (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    resDeg L ι = resDeg K ι :=
  Nat.dvd_antisymm
    (IsGeoFrob.resDeg_dvd (by rw [← resCard_eq_pow]; exact hg.2) hL)
    (resDeg_dvd ι h)
theorem IsGeoFrobAt.baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    IsGeoFrobAt L ι g :=
  ⟨hL, by rw [resCard_eq_pow, hg.resDeg_eq h hL, ← resCard_eq_pow]; exact hg.2⟩
theorem IsGeoFrobK.resDeg_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resDeg L ι = resDeg K ι := by
  obtain ⟨g, hg, he⟩ := hσ
  exact hg.resDeg_eq h (by rw [mem_localGal, he]; exact hL)
theorem IsGeoFrobK.resCard_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resCard L ι = resCard K ι := by
  rw [resCard_eq_pow, hσ.resDeg_eq h hL, ← resCard_eq_pow]
theorem IsGeoFrobK.baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    IsGeoFrobK L ι ⟨σ, hL⟩ := by
  obtain ⟨g, hg, he⟩ := hσ
  exact ⟨g, hg.baseChange h (by rw [mem_localGal, he]; exact hL), he⟩
theorem IsGeoFrobAt.pow_baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    IsGeoFrobAt L ι (g ^ (resDeg L ι / resDeg K ι)) := by
  have he : IsGeoFrob (g ^ (resDeg L ι / resDeg K ι)) (resCard L ι) := by
    rw [resCard_eq_pow_div ι h]
    exact hg.2.pow _
  obtain ⟨f, hf⟩ := exists_geoFrobAt L ι
  refine hf.iff.mpr ?_
  rw [mem_localInertia]
  have hi := hf.2.inv_mul_mem_inertia he
  exact ⟨hi, hu ((mem_localInertia ..).mpr ⟨hi, mul_mem
    (inv_mem (localGal_antitone ι h hf.1)) (pow_mem hg.1 _)⟩)⟩
theorem IsGeoFrobK.pow_baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    ∃ τ, IsGeoFrobK L ι τ ∧
      (τ : GQ) = (σ : GQ) ^ (resDeg L ι / resDeg K ι) := by
  obtain ⟨g, hg, he⟩ := hσ
  have hg' := hg.pow_baseChange h hu
  exact ⟨⟨_, (mem_localGal ..).mp hg'.1⟩, ⟨_, hg', rfl⟩,
    by change resQ ι _ = _; rw [map_pow, he]⟩
theorem IsGeoFrob.pow_resDeg (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) :
    IsGeoFrobAt K ι (g ^ resDeg K ι) := by
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [resDeg_bot, Nat.div_one] using this.pow_baseChange bot_le (inf_le_left.trans hu)
theorem IsGeoFrob.pow_mem_iff (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) (n : ℕ) :
    g ^ n ∈ localGal K ι ↔ resDeg K ι ∣ n := by
  refine ⟨(hg.pow n).resDeg_dvd, ?_⟩
  rintro ⟨_, rfl⟩
  rw [pow_mul]
  exact pow_mem (hg.pow_resDeg hu).1 _
end BaseChange
theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz
theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]
section
variable (K) [NumberField K] (ι)
theorem relIndex_localGal_inertia :
    (localGal K ι).relIndex (inertia p) = (finPlace K ι).e := by
  refine Nat.eq_of_mul_eq_mul_right (resDeg_pos K ι) ?_
  rw [← finrank_localField_eq, ← fixingSubgroup_localField,
    resDeg_eq_finrank, relIndex_inertia_mul_finrank]
theorem relIndex_localInertia :
    (localInertia K ι).relIndex (inertia p) = (finPlace K ι).e := by
  rw [localInertia, Subgroup.inf_relIndex_left, relIndex_localGal_inertia]
theorem inertia_le_localGal_iff :
    inertia p ≤ localGal K ι ↔ (finPlace K ι).e = 1 := by
  rw [← relIndex_localGal_inertia, Subgroup.relIndex_eq_one]
theorem index_localGal_sup_inertia :
    (localGal K ι ⊔ inertia p).index = resDeg K ι := by
  rw [← fixingSubgroup_localField, index_fixingSubgroup_sup_inertia, resDeg_eq_finrank]
variable {K} {L : IntermediateField ℚ ℂ} [NumberField L]
theorem relIndex_localInertia_of_le (h : K ≤ L) :
    (localInertia L ι).relIndex (localInertia K ι) * (finPlace K ι).e = (finPlace L ι).e := by
  rw [← relIndex_localInertia, Subgroup.relIndex_mul_relIndex _ _ _ (localInertia_antitone ι h)
    inf_le_left, relIndex_localInertia]
theorem localInertia_le_localGal_iff (h : K ≤ L) :
    localInertia K ι ≤ localGal L ι ↔ (finPlace L ι).e = (finPlace K ι).e := by
  rw [← relIndex_localInertia_of_le ι h, mul_eq_right₀ (finPlace K ι).e_pos.ne',
    Subgroup.relIndex_eq_one]
  exact ⟨fun h => le_inf inf_le_left h, fun h => h.trans inf_le_right⟩
end
open NumberField
variable (p K) [NumberField K]
theorem not_dvd_discr_iff :
    ¬(p : ℤ) ∣ discr K ↔ ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  have hp := (Fact.out : p.Prime)
  rw [not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  simp only [inertia_le_localGal_iff]
  constructor
  · intro h ι
    apply h
    exact ⟨by rw [FinPlace.under_int, resPrime_finPlace]⟩
  · intro h P hP hlo
    have pne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simp [hp.ne_zero]
    let v : FinPlace K := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot pne P⟩
    have hv : v.resPrime.val = p := by
      change Ideal.absNorm (P.under ℤ) = p
      rw [← hlo.over, Ideal.absNorm_span_natCast]
      simp
    obtain ⟨ι, hi⟩ := pPlace_surjective K p ⟨v, hv⟩
    have he : finPlace K ι = v := congrArg Subtype.val hi
    change v.e = 1
    rw [← he, h]
theorem eventually_inertia_le :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  rw [eventually_cofinite]
  have h := (Set.finite_Iic (discr K).natAbs).preimage
    (f := fun p : Nat.Primes => p.val) (Subtype.val_injective.injOn)
  refine h.subset fun p hp => Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero _)) ?_
  rw [← Int.natCast_dvd]
  exact not_not.mp (mt (not_dvd_discr_iff p K).mp hp)
theorem eventually_localInertia_eq :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localInertia K ι = inertia p :=
  (eventually_inertia_le K).mono fun _ h ι => inf_eq_left.mpr (h ι)
theorem eventually_resQ_mem {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p), ∀ g ∈ inertia p, resQ ι g ∈ s := by
  obtain ⟨L, hL, _, _, h⟩ := exists_galois_GK_subset ⊥ hs
  exact (eventually_inertia_le L).mono fun _ hu ι _ hg => h (hu ι hg)
omit [NumberField K] in
theorem eventually_resK_mem {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : localGal K ι),
      (g : GQp p) ∈ inertia p → resK K ι g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, h⟩ := hs
  exact (eventually_resQ_mem ht).mono fun _ hu ι _ hg => h (hu ι _ hg)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.GlobalPlace ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem exists_emb_abv {w : AbsoluteValue qbar ℝ} (hw : IsNonarchimedean w)
    (hp : w p = (p : ℝ)⁻¹) :
    ∃ ι : qbar →+* Qpbar p, ∀ x, w x = ‖ι x‖ := by
  let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let s (x : qbar) : Set GQ := {σ | w x = ‖ι (σ x)‖}
  suffices (Set.univ ∩ ⋂ x, s x).Nonempty by
    obtain ⟨σ,-,hσ⟩ := this
    exact ⟨ι.comp σ.toRingHom, Set.mem_iInter.mp hσ⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x
    apply isClosed_eq continuous_const
    exact continuous_iff_continuousAt.mpr fun σ =>
      continuousAt_const (y := ‖ι (σ x)‖) |>.congr <| by
        filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ]
          with τ hτ using (congrArg (fun z => ‖ι z‖) hτ.symm)
  intro t
  let B := adjoin ℚ (t : Set qbar)
  have : FiniteDimensional ℚ B :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField B := NumberField.of_module_finite ℚ B
  let f := B.val.toRingHom
  let wB := w.comp f.injective
  have hwB : IsNonarchimedean wB := by
    intro x y
    change w (f (x+y)) ≤ max (w (f x)) (w (f y))
    rw [map_add]; apply hw
  have hpB : wB p = (p : ℝ)⁻¹ := by
    change w (f p) = (p : ℝ)⁻¹
    rw [map_natCast]; exact hp
  obtain ⟨v,hv⟩ := PPlace.exists_abv_eq hwB Fact.out hpB
  let := v.embedding.toAlgebra
  haveI : Module.IsTorsionFree B (Qpbar p) := DivisionSemiring.to_moduleIsTorsionFree
  let g : qbar →ₐ[B] Qpbar p := IsAlgClosed.lift
  obtain ⟨σ,hσ⟩ := exists_gq_comp ι g.toRingHom
  refine ⟨σ, Set.mem_univ _, Set.mem_iInter₂.mpr ?_⟩
  intro x hx
  let y : B := ⟨x, subset_adjoin _ _ hx⟩
  change wB y = ‖(ι.comp σ.toRingHom) x‖
  rw [← hv, hσ, ← v.norm_embedding]
  exact congrArg norm (g.commutes y).symm
variable (ι : qbar →+* Qpbar p)
theorem exists_abv_of_emb :
    ∃ w : AbsoluteValue qbar ℝ, IsNonarchimedean w ∧ w p = (p : ℝ)⁻¹ ∧ ∀ x, w x = ‖ι x‖ := by
  refine ⟨(NormedField.toAbsoluteValue _).comp ι.injective, ?_, ?_, fun _ => rfl⟩
  · intro x y; change ‖ι (x+y)‖ ≤ _; rw [map_add]; exact IsUltrametricDist.norm_add_le_max ..
  · change ‖ι p‖ = _; rw [map_natCast]; exact norm_p p _
theorem mem_inertia_iff_global (g : GQp p) :
    g ∈ inertia p ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι (resQ ι g x - x)‖ < 1 := by
  simp only [mem_inertia_iff_norm, map_sub, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        ((isometry_algHom g.toAlgHom).continuous.sub continuous_id)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Pointed ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local
variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)
def decompAt : Subgroup (GK K) := (resK K ι).range
def inertiaAt : Subgroup (GK K) :=
  ((inertia p).subgroupOf (localGal K ι)).map (resK K ι)
theorem inertiaAt_le_decompAt : inertiaAt K ι ≤ decompAt K ι := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨_,rfl⟩
def arithFrobAt : GK K :=
  resK K ι ((Classical.epsilon (fun g : localGal K ι =>
    IsGeoFrob (g : GQp p) (resCard K ι)))⁻¹)
theorem arithFrobAt_mem_decompAt : arithFrobAt K ι ∈ decompAt K ι := ⟨_,rfl⟩
theorem decompAt_le_normalizer : decompAt K ι ≤ Subgroup.normalizer (inertiaAt K ι) := by
  rw [inertiaAt]
  refine le_trans ?_ (Subgroup.le_normalizer_map _)
  rw [Subgroup.normalizer_eq_top]
  rintro _ ⟨g,rfl⟩
  exact ⟨_,trivial,rfl⟩
theorem isClosed_decompAt : IsClosed (decompAt K ι : Set (GK K)) :=
  (isCompact_range (continuous_resK K ι)).isClosed
instance : CompactSpace (decompAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_decompAt K ι).isCompact
theorem isClosed_inertiaAt : IsClosed (inertiaAt K ι : Set (GK K)) :=
  (((isClosed_inertia p).preimage continuous_subtype_val).isCompact.image
    (continuous_resK K ι)).isClosed
instance : CompactSpace (inertiaAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_inertiaAt K ι).isCompact
variable {K} [NumberField K] (v : FinPlace K)
def pointAt : qbar →+* Qpbar v.resPrime := (exists_finPlace K v).choose
@[simp] theorem finPlace_pointAt : finPlace K (pointAt v) = v :=
  (exists_finPlace K v).choose_spec
abbrev decompGroup : Subgroup (GK K) := decompAt K (pointAt v)
abbrev inertiaGroup : Subgroup (GK K) := inertiaAt K (pointAt v)
abbrev arithFrob : GK K := arithFrobAt K (pointAt v)
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.GalLocal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith.CFT.Char
open Classical
open scoped Local
variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K) (v : FinPlace K)
def IsUnramified : Prop :=
  inertiaGroup v ≤ χ.ker
def Split : Prop :=
  decompGroup v ≤ χ.ker
def atPrime : qbar :=
  if χ.IsUnramified v then χ (arithFrob v) else 0
@[simp] theorem atPrime_ne_zero_iff : χ.atPrime v ≠ 0 ↔ χ.IsUnramified v := by
  simp [atPrime]
variable {χ v}
theorem Split.isUnramified (h : χ.Split v) : χ.IsUnramified v :=
  (inertiaAt_le_decompAt K _).trans h
theorem Split.atPrime_eq_one (h : χ.Split v) : χ.atPrime v = 1 := by
  rw [atPrime, if_pos h.isUnramified]
  exact h (arithFrobAt_mem_decompAt K _)
end Arith.CFT.Char
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local
variable {K : IntermediateField ℚ ℂ}
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}
theorem arithFrobAt_spec (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹ := by
  obtain ⟨g,hg,h⟩ := exists_geoFrobAt K ι
  rw [arithFrobAt, map_inv, inv_inv, isGeoFrobK_iff]
  refine ⟨_, ?_, rfl⟩
  exact Classical.epsilon_spec (p := fun g : localGal K ι => IsGeoFrob (g : GQp p) (resCard K ι))
    ⟨⟨g,hg⟩, h⟩
namespace Local.IsGeoFrobK
variable {g : GK K} (h : IsGeoFrobK K ι g)
include h
lemma mem_decompAt : g ∈ decompAt K ι := by
  obtain ⟨t,-,rfl⟩ := (isGeoFrobK_iff ..).mp h
  exact ⟨_,rfl⟩
lemma iff_inv_mul_mem (t : GK K) :
    IsGeoFrobK K ι t ↔ g⁻¹ * t ∈ inertiaAt K ι := by
  rw [h.iff, inertiaAt, Subgroup.mem_map]
  simp_rw [← eq_inv_mul_iff_mul_eq]
  rfl
lemma inertiaAt_iff (t : GK K) : t ∈ inertiaAt K ι ↔ IsGeoFrobK K ι (g * t) := by
  rw [h.iff_inv_mul_mem, inv_mul_cancel_left]
lemma decompAt_le [NumberField K] {H : Subgroup (GK K)} (hH : IsClosed (H : Set (GK K)))
    (hi : inertiaAt K ι ≤ H) (hg : g ∈ H) : decompAt K ι ≤ H :=
  h.range_le H hH (fun _ ht => hi ⟨_,ht,rfl⟩) hg
end Local.IsGeoFrobK
def ConjFrob (ι : qbar →+* Qpbar p) (κ : qbar →+* Qpbar q) (σ : GK K) : Prop :=
  ∀ g, IsGeoFrobK K ι g ↔ IsGeoFrobK K κ (MulAut.conj σ g)
variable [NumberField K]
theorem exists_conjFrob (h : finPlace K ι = finPlace K κ) :
    ∃ σ : GK K, ConjFrob ι κ σ := by
  have : p = q := (resPrime_finPlace K ι).symm.trans (h ▸ resPrime_finPlace K κ)
  subst q
  exact ((finPlace_eq_iff ..).mp h.symm).isGeoFrobK
variable (K ι) in
theorem conjFrob_pointAt :
    ∃ σ : GK K, ConjFrob ι (pointAt (finPlace K ι)) σ :=
  exists_conjFrob (finPlace_pointAt _).symm
namespace ConjFrob
variable {σ : GK K} (h : ConjFrob ι κ σ)
include h
omit [NumberField K] in
lemma symm : ConjFrob κ ι σ⁻¹ := by
  intro g
  rw [h _, map_inv, MulAut.apply_inv_self]
omit [NumberField K] in
lemma arith (g : GK K) :
    IsGeoFrobK K ι g⁻¹ ↔ IsGeoFrobK K κ (MulAut.conj σ g)⁻¹ := by
  rw [h _, map_inv]
lemma inertia (t : GK K) :
    t ∈ inertiaAt K ι ↔ MulAut.conj σ t ∈ inertiaAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  rw [hg.inertiaAt_iff, h _, map_mul, ← ((h g).mp hg).inertiaAt_iff]
private lemma decomp_one_way {t : GK K} (ht : t ∈ decompAt K ι) :
    MulAut.conj σ t ∈ decompAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  refine hg.decompAt_le (H := (decompAt K κ).comap (MulAut.conj σ)) ?_ ?_ ?_ ht
  · exact (isClosed_decompAt ..).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · exact fun t ht => inertiaAt_le_decompAt K κ ((h.inertia t).mp ht)
  · exact ((h g).mp hg).mem_decompAt
lemma decomp (t : GK K) :
    t ∈ decompAt K ι ↔ MulAut.conj σ t ∈ decompAt K κ :=
  ⟨h.decomp_one_way, fun ht => by
    simpa only [map_inv, MulAut.inv_apply_self] using h.symm.decomp_one_way ht⟩
end ConjFrob
omit [NumberField K] in
private lemma normal_test (N : Subgroup (GK K)) [N.Normal]
    {A B : Subgroup (GK K)} {σ : GK K}
    (h : ∀ g, g ∈ A ↔ MulAut.conj σ g ∈ B) : A ≤ N ↔ B ≤ N := by
  have hn : ∀ g, g ∈ N ↔ MulAut.conj σ g ∈ N := by
    exact Subgroup.mem_normalizer_iff.mp (by simp [Subgroup.normalizer_eq_top])
  constructor
  · intro le g hg
    obtain ⟨t,rfl⟩ := (MulAut.conj σ).surjective g
    exact (hn _).mp (le ((h _).mpr hg))
  exact fun le g hg => (hn _).mpr (le ((h _).mp hg))
variable (ι)
lemma decompGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    decompGroup (finPlace K ι) ≤ N ↔ decompAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.decomp).symm
lemma inertiaGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    inertiaGroup (finPlace K ι) ≤ N ↔ inertiaAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.inertia).symm
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Unramified ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
namespace IsGeoFrob
variable {g : GQp p} {q : ℕ}
theorem inv_apply (hg : IsGeoFrob g q) (x : Qpbar p) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg (g⁻¹ x) (by simpa)
theorem root (hg : IsGeoFrob g q) {x : Qpbar p} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← map_pow, hx, map_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.inv_apply x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
theorem cp (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(g • x) ^ q - x‖ < 1 := by
  let ι := algebraMap (Qpbar p) ℂ_[p]
  have hd : DenseRange (algebraMap (integers (Qpbar p)) (integers ℂ_[p])) :=
    denseRange_algebraMap_int UniformSpace.Completion.denseRange_coe
  refine hd.induction_on (p := fun y => ‖(g • (y : ℂ_[p])) ^ q - y‖ < 1)
    ⟨x, hx⟩ ?_ ?_
  · simp only [← dist_zero_right]
    change IsClosed ((fun y : integers ℂ_[p] => (g • (y : ℂ_[p])) ^ q - y) ⁻¹' Metric.ball 0 1)
    exact (IsUltrametricDist.isClosed_ball ..).preimage (((continuous_subtype_val.const_smul g).pow q).sub continuous_subtype_val)
  · intro y
    change ‖(g • ι y) ^ q - ι y‖ < _
    rw [← algebraMap_gqp_apply, ← map_pow, ← map_sub, norm_algebraMap']
    exact hg _ y.prop
theorem cp_inv (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ • x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg.cp (g⁻¹ • x) (by simpa [norm_smul_cp])
theorem root_cp (hg : IsGeoFrob g q) {x : ℂ_[p]} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ • x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← smul_pow', hx, smul_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.cp_inv x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
end IsGeoFrob
theorem root_mem_unram {x : Qpbar p} {n : ℕ} (hn : ¬ p ∣ n) (hx : x ^ n = 1) :
    x ∈ unram p :=
  (mem_unram p).mpr fun g hg => by
    simpa using (isGeoFrob_one.mpr ((inertia p).inv_mem hg)).root hn hx
section Norm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem UnramNorm.dvd_of_lt_one (h : UnramNorm p K) {x : integers K} (hx : ‖x‖ < 1) :
    (p : integers K) ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← h.maximalIdeal_eq, mem_maximalIdeal_iff_norm]
variable [FiniteDimensional ℚ_[p] K]
theorem UnramNorm.exists_generator (h : UnramNorm p K) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ Algebra.adjoin ℤ_[p] {z} = ⊤ := by
  have := FiniteDimensional.proper ℚ_[p] K
  have : Finite (res K) := Module.finite_of_finite (res ℚ_[p])
  obtain ⟨a, ha⟩ := IsCyclic.exists_monoid_generator (α := (res K)ˣ)
  obtain ⟨n, z, hn, hz, he⟩ := exists_teich_res p a.ne_zero
  let S := Algebra.adjoin ℤ_[p] {z}
  refine ⟨n, z, hn, hz, top_unique ?_⟩
  change ⊤ ≤ S.toSubmodule
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) ?_
  intro x _
  obtain ⟨y, hy, he⟩ : ∃ y ∈ S, residue _ y = residue _ x := by
    by_cases hx : residue _ x = 0
    · exact ⟨0, S.zero_mem, by rw [hx, map_zero]⟩
    obtain ⟨k, hk⟩ := ha (Units.mk0 _ hx)
    refine ⟨z ^ k, S.pow_mem (Algebra.self_mem_adjoin_singleton ℤ_[p] _) _, ?_⟩
    rw [map_pow, he]
    exact congrArg Units.val hk
  refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, add_sub_cancel ..⟩
  obtain ⟨b, hb⟩ := h.dvd_of_lt_one (residue_eq_iff_norm.mp he.symm)
  rw [hb, ← map_natCast (algebraMap ℤ_[p] (integers K)), ← Algebra.smul_def]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _
end Norm
section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]
variable (p) in
theorem exists_finite_int_cover
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ F : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] F ∧
      S ⊆ Set.range (algebraMap (integers F) (integers K)) := by
  let T := Subtype.val '' S
  let F := adjoin ℚ_[p] T
  have : Finite T := hS.image _
  refine ⟨F, finiteDimensional_adjoin (fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral), ?_⟩
  intro x hx
  exact ⟨⟨⟨x, subset_adjoin ℚ_[p] T ⟨x, hx, rfl⟩⟩, x.prop⟩, rfl⟩
theorem UnramNorm.exists_adjoin_cover (h : UnramNorm p K)
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ S ⊆ Algebra.adjoin ℤ_[p] {z} := by
  obtain ⟨F, hF, hs⟩ := exists_finite_int_cover p S hS
  obtain ⟨n, z, hn, hz, he⟩ := (h.of_extension (K := F)).exists_generator
  let f := IsScalarTower.toAlgHom ℤ_[p] (integers F) (integers K)
  refine ⟨n, f z, hn, by rw [← map_pow, hz, map_one], ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hs hx
  have hl : ⊤ ≤ (Algebra.adjoin ℤ_[p] {f z}).comap f := by
    rw [← he]
    exact Algebra.adjoin_le <| Set.singleton_subset_iff.mpr
      (Algebra.self_mem_adjoin_singleton ℤ_[p] (f z))
  exact hl (show y ∈ (⊤ : Subalgebra ℤ_[p] (integers F)) by trivial)
end
variable {F : IntermediateField ℚ_[p] (Qpbar p)}
theorem UnramNorm.le_unram (h : UnramNorm p F) : F ≤ unram p := by
  let i := IsScalarTower.toAlgHom ℤ_[p] (integers F) (Qpbar p)
  let U := ((unram p).toSubalgebra.restrictScalars ℤ_[p]).comap i
  have hu (x : integers F) : i x ∈ unram p := by
    obtain ⟨n, z, hn, hz, hs⟩ := h.exists_adjoin_cover {x} (Set.finite_singleton x)
    have le : Algebra.adjoin ℤ_[p] {z} ≤ U := by
      refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
      change i z ∈ unram p
      exact root_mem_unram hn (by rw [← map_pow, hz, map_one])
    exact le (hs rfl)
  intro x hx
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective (integers F) (⟨x, hx⟩ : F)
  have he' : i a / i b = x := congrArg Subtype.val he
  rw [← he']
  exact (unram p).div_mem (hu a) (hu b)
theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..
theorem le_unram_iff_finrank_res [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F := by
  rw [le_unram_iff, ← Subgroup.relIndex_eq_one, ← relIndex_inertia_mul_finrank,
    eq_comm (b := _ * _), mul_eq_right₀ Module.finrank_pos.ne']
variable (p) in
theorem unramNorm_unram : UnramNorm p (unram p) := by
  intro x hx
  let F := ℚ_[p]⟮(x : Qpbar p)⟯
  have le : F ≤ unram p := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
  have : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have h := unramNorm_of_finrank_res (le_unram_iff_finrank_res.mp le)
  let y : F := ⟨x, mem_adjoin_simple_self ℚ_[p] (x : Qpbar p)⟩
  change ∃ n : ℤ, ‖y‖ = _
  exact h y (fun he => hx (Subtype.ext (congrArg (fun z : F => z.val) he)))
theorem unramNorm_iff : UnramNorm p F ↔ F ≤ unram p := by
  refine ⟨UnramNorm.le_unram, fun h => ?_⟩
  let := inclusionAlgebra h
  exact (unramNorm_unram p).of_extension
theorem localField_le_unram (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) :
    localField K ι ≤ unram p ↔ inertia p ≤ localGal K ι := by
  rw [le_unram_iff, fixingSubgroup_localField]
theorem eventually_localField_le_unram (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localField K ι ≤ unram p :=
  (eventually_inertia_le K).mono fun _ h ι => (localField_le_unram ..).mpr (h ι)
theorem eventually_mem_unram (x : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, ι x ∈ unram p := by
  let K := ℚ⟮(x : ℂ)⟯
  have : FiniteDimensional ℚ K :=
    adjoin.finiteDimensional (mem_algebraicClosure_iff.mp x.prop).isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ _
  exact (eventually_localField_le_unram K).mono fun _ h ι =>
    h ι (emb_mem_localField K ι x (mem_adjoin_simple_self ℚ (x : ℂ)))
omit [Fact p.Prime] in
theorem UnramNorm.le_zpow {K : Type*} [NormedField K] (h : UnramNorm p K)
    (hp : 1 < p) {x : K} (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n := by
  obtain rfl | h0 := eq_or_ne x 0
  · rw [norm_zero]
    positivity
  obtain ⟨m, hm⟩ := h x h0
  have hp : 1 < (p : ℝ) := by exact_mod_cast hp
  rw [hm, zpow_lt_zpow_iff_right₀ hp] at hx
  rw [hm, zpow_le_zpow_iff_right₀ hp]
  omega
theorem norm_le_zpow_of_mem_unram {x : Qpbar p} (h : x ∈ unram p)
    (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n :=
  (unramNorm_unram p).le_zpow (Fact.out : p.Prime).one_lt (x := ⟨x, h⟩) n hx
theorem residueAction_comm (g h : GQp p) :
    residueAction p g * residueAction p h = residueAction p h * residueAction p g := by
  obtain ⟨f, hf⟩ := exists_geoFrob p
  let ρ := residueAction p
  have hcomm : Commute (ρ f) (ρ h) := by
    have hh := hf.inv_mul_mem_inertia (hf.conj h)
    rw [← ker_residueAction, MonoidHom.mem_ker] at hh
    change ρ _ = 1 at hh
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv,
      inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at hh
  refine closure_minimal ?_ (isClosed_eq
    ((continuous_residueAction p).mul continuous_const)
    (continuous_const.mul (continuous_residueAction p))) (unram_factor_dense hf g)
  rintro _ ⟨n, i, hi, rfl⟩
  rw [← ker_residueAction, MonoidHom.mem_ker] at hi
  change residueAction p (_ * _) * _ = _ * residueAction p (_ * _)
  rw [map_mul, map_pow, hi, mul_one]
  exact hcomm.pow_left n
theorem isGalois_of_le_unram (h : F ≤ unram p) : IsGalois ℚ_[p] F := by
  refine (InfiniteGalois.normal_iff_isGalois _).mp ⟨fun g hg σ => ?_⟩
  have hm : g⁻¹ * (σ * g * σ⁻¹) ∈ inertia p := by
    rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv,
      map_inv, residueAction_comm σ g, mul_inv_cancel_right, inv_mul_cancel]
  rw [← mul_inv_cancel_left g (σ * _ * _)]
  exact mul_mem hg (le_unram_iff.mp h hm)
variable (p)
theorem surjective_res_unram :
    Function.Surjective (algebraMap (res (unram p)) (res (Qpbar p))) := by
  intro x
  apply (mem_residueImage _).mp
  rw [residueImage_eq_fixedField, fixingSubgroup_unram, mem_fixedField_iff]
  rintro _ ⟨g, hg, rfl⟩
  exact mem_inertia.mp hg x
instance : IsAlgClosed (res (unram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective _ ⟨(algebraMap _ _).injective, surjective_res_unram p⟩).symm
instance : IsAlgClosed (res (completedUnram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective (algebraMap (res (unram p)) (res (completedUnram p)))
      ⟨(algebraMap (res (unram p)) (res (completedUnram p))).injective,
      surjective_algebraMap_res (denseRange_completed (unram p))⟩)
theorem surjective_res_unram_cp :
    Function.Surjective (algebraMap (res (unram p)) (res ℂ_[p])) := by
  rw [IsScalarTower.algebraMap_eq _ (res (Qpbar p)), RingHom.coe_comp]
  exact Function.Surjective.comp
    (surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
      UniformSpace.Completion.denseRange_coe)
    (surjective_res_unram p)
theorem surjective_res_completedUnram :
    Function.Surjective (algebraMap (res (completedUnram p)) (res ℂ_[p])) := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_res_unram_cp p x
  exact ⟨_, (IsScalarTower.algebraMap_apply _ (res (completedUnram p)) _ y).symm⟩
instance : IsDiscreteValuationRing (integers (unram p)) :=
  (unramNorm_unram p).dvr
theorem unramNorm_completedUnram : UnramNorm p (completedUnram p) :=
  (unramNorm_unram p).of_dense (denseRange_completed _)
instance : IsDiscreteValuationRing (integers (completedUnram p)) :=
  (unramNorm_completedUnram p).dvr
variable {p} {q : ℕ} {g : GQp p}
theorem IsGeoFrob.dvd_unram (hg : IsGeoFrob g q) (x : integers (unram p)) :
    (p : integers (unram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_unram p).dvd_of_lt_one (hg.inv_apply x x.prop)
theorem IsGeoFrob.dvd_completedUnram (hg : IsGeoFrob g q) (x : integers (completedUnram p)) :
    (p : integers (completedUnram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_completedUnram p).dvd_of_lt_one (hg.cp_inv x x.prop)
theorem smul_unram_of_mem_inertia (hg : g ∈ inertia p) (x : unram p) :
    g • x = x := Subtype.ext ((mem_unram p).mp x.prop g hg)
theorem smul_completedUnram_of_mem_inertia (hg : g ∈ inertia p)
    (x : completedUnram p) : g • x = x := by
  refine (denseRange_completed (unram p)).induction_on x
    (isClosed_eq (continuous_const_smul g) continuous_id) fun y => ?_
  rw [← algebraMap_completed_smul, smul_unram_of_mem_inertia hg]
theorem smul_unram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (unram p)) : g • x = x :=
  Subtype.ext (smul_unram_of_mem_inertia hg x)
theorem smul_completedUnram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (completedUnram p)) : g • x = x :=
  Subtype.ext (smul_completedUnram_of_mem_inertia hg x)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.QBot ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
namespace FinPlace
variable {K : Type*} [Field K] [NumberField K]
lemma resPrime_surjective : Function.Surjective (resPrime (K := K)) := by
  intro p
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty K p.val
  exact ⟨v, Subtype.ext (mem_pPlaces.mp hv)⟩
lemma resPrime_injective (h : Module.finrank ℚ K = 1) :
    Function.Injective (resPrime (K := K)) := by
  intro v w e
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have h' : (pPlaces K v.resPrime.val).card ≤ 1 :=
    (card_pPlaces_le _ _).trans h.le
  exact Finset.card_le_one.mp h' v (mem_pPlaces.mpr rfl) w (mem_pPlaces.mpr (by rw [e]))
lemma deg_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) : v.deg = 1 :=
  Nat.le_antisymm (v.place.deg_le_finrank.trans h.le) v.deg_pos
lemma absNorm_of_rank_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) :
    v.asIdeal.absNorm = v.resPrime.val := by
  rw [v.absNorm_eq, (mul_eq_one.mp (v.deg_one h)).2, pow_one]
end FinPlace
lemma finrank_QBot : Module.finrank ℚ ((⊥ : IntermediateField ℚ ℂ)) = 1 := by simp
namespace FinPlace
def botEquiv : FinPlace ((⊥ : IntermediateField ℚ ℂ)) ≃ Nat.Primes :=
  Equiv.ofBijective resPrime ⟨resPrime_injective finrank_QBot, resPrime_surjective⟩
lemma botEquiv_apply (v : FinPlace ((⊥ : IntermediateField ℚ ℂ))) : botEquiv v = v.resPrime := rfl
lemma absNorm_bot (v : FinPlace ((⊥ : IntermediateField ℚ ℂ))) :
    v.asIdeal.absNorm = v.resPrime.val :=
  v.absNorm_of_rank_one finrank_QBot
end FinPlace
instance (p : ℕ) : Subsingleton (PPlace ((⊥ : IntermediateField ℚ ℂ)) p) :=
  ⟨fun v w => Subtype.ext (FinPlace.botEquiv.injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
lemma pPlaces_bot (p : ℕ) [h : Fact p.Prime] :
    pPlaces ((⊥ : IntermediateField ℚ ℂ)) p = {FinPlace.botEquiv.symm ⟨p, h.out⟩} := by
  ext v
  rw [mem_pPlaces, Finset.mem_singleton]
  constructor
  · intro hv
    have he : FinPlace.botEquiv v = (⟨p, h.out⟩ : Nat.Primes) := Subtype.ext hv
    exact FinPlace.botEquiv.injective (he.trans
      (FinPlace.botEquiv.apply_symm_apply (⟨p, h.out⟩ : Nat.Primes)).symm)
  · intro hv
    have he := (congrArg FinPlace.botEquiv hv).trans (FinPlace.botEquiv.apply_symm_apply _)
    exact congrArg Subtype.val he
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.CyclicTests ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Filter Topology Local
def CyclicChebotarev : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (q : GQ →* G)
    (_ : IsLocallyConstant q)
    (Q : GQ → Prop)
    (_ : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
    (_ : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
    (P : Nat.Primes → Prop),
    (∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GQp p),
      IsGeoFrob g p.val → (P p ↔ Q (resQ ι g))) →
    Tendsto (fun n : ℕ =>
      ({p : Nat.Primes | p.val ≤ n ∧ P p}.ncard : ℝ) /
      {p : Nat.Primes | p.val ≤ n}.ncard)
      atTop (𝓝 ((q '' {σ | Q σ}).ncard / ((Set.range q).ncard : ℝ)))
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Relative ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open IntermediateField Topology
variable {K L M : IntermediateField ℚ ℂ}
abbrev inc (h : K ≤ L) : K →+* L := (inclusion h).toRingHom
abbrev incAlg (h : K ≤ L) : Algebra K L := (inc h).toAlgebra
lemma inc_comp_inc (h : K ≤ L) (h' : L ≤ M) :
    (inc h').comp (inc h) = inc (h.trans h') := rfl
lemma tower_inc (h : K ≤ L) (h' : L ≤ M) :
    letI := incAlg h; letI := incAlg h'; letI := incAlg (h.trans h')
    IsScalarTower K L M := by
  let := incAlg h; let := incAlg h'; let := incAlg (h.trans h')
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl
abbrev GKrel (K L : IntermediateField ℚ ℂ) : Subgroup (GK K) :=
  (GK L).subgroupOf (GK K)
lemma mem_GKrel {g : GK K} : g ∈ GKrel K L ↔ (g : GQ) ∈ GK L := Iff.rfl
lemma isClosed_GKrel : IsClosed (GKrel K L : Set (GK K)) :=
  (isClosed_GK L).preimage continuous_subtype_val
lemma isOpen_GKrel [NumberField L] : IsOpen (GKrel K L : Set (GK K)) :=
  (isOpen_GK L).preimage continuous_subtype_val
lemma map_subtype_GKrel (h : K ≤ L) : (GKrel K L).map (GK K).subtype = GK L :=
  (Subgroup.subgroupOf_map_subtype _ _).trans (inf_eq_left.mpr (GK_antitone h))
lemma GKrel_sup [NumberField L] [NumberField M] :
    GKrel K (L ⊔ M) = GKrel K L ⊓ GKrel K M := by rw [GKrel, GK_sup]; rfl
@[simp] lemma GKrel_self : GKrel K K = ⊤ := by ext; simp
lemma exists_GKrel_eq [NumberField K] (U : Subgroup (GK K)) (hU : IsOpen (U : Set (GK K))) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ GKrel K L = U := by
  obtain ⟨L, hL, h⟩ := exists_GK_eq (U.map (GK K).subtype)
    ((isOpen_GK K).isOpenMap_subtype_val _ hU)
  refine ⟨L, hL, (GK_le_iff _ _).mp ?_, ?_⟩
  · rw [h]; rintro _ ⟨g, -, rfl⟩; exact g.prop
  · rw [GKrel, h]
    exact Subgroup.comap_map_eq_self_of_injective (GK K).subtype_injective _
section Algebraic
variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]
lemma alg_le_qbar : K ≤ qbar :=
  le_algebraicClosure' ℚ ℂ fun x => by
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    refine ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_def] at hp ⊢
    convert hp using 2
    exact Subsingleton.elim _ _
abbrev inclAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : K →+* qbar :=
  inc alg_le_qbar
@[simp] lemma coe_inclAlg (x : K) : (inclAlg K x : ℂ) = x := rfl
lemma mem_GK_iff_alg {g : GQ} : g ∈ GK K ↔ ∀ x, g (inclAlg K x) = inclAlg K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x,hx⟩⟩
@[simp] lemma GK_apply_inclAlg (g : GK K) (x : K) :
    (g : GQ) (inclAlg K x) = inclAlg K x := mem_GK_iff_alg.mp g.prop x
omit [Algebra.IsAlgebraic ℚ K] in
lemma GK_le_iff_alg : GK K ≤ GK L ↔ L ≤ K :=
  ⟨fun h x hx =>
    (forall_GK_apply_eq_iff K (x := inclAlg L ⟨x,hx⟩)).mp
      fun _ hg => mem_GK_iff_alg.mp (h hg) _, fun h => GK_antitone h⟩
abbrev qbAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : Algebra K qbar :=
  incAlg alg_le_qbar
local instance _inst_qbAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : Algebra K qbar := qbAlg K
local instance qbAlg_alg : Algebra.IsAlgebraic K qbar :=
  Algebra.IsAlgebraic.tower_top (K := ℚ) _
local instance qbAlg_galois : IsGalois K qbar :=
  IsGalois.tower_top_of_isGalois ℚ _ _
lemma tower_qb (h : K ≤ L) :
    letI := incAlg h
    IsScalarTower K L qbar := tower_inc h alg_le_qbar
def GKEquiv (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] :
    GK K ≃* Gal(qbar/K) where
  toFun g :=
    { (g : GQ) with
      commutes' := GK_apply_inclAlg g }
  invFun g := ⟨g.restrictScalars ℚ, mem_GK_iff_alg.mpr g.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
@[simp] lemma GKEquiv_apply (g : GK K) (x : qbar) :
    GKEquiv K g x = (g : GQ) x := rfl
lemma normal_GKrel_iff (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).Normal ↔ IsGalois K L := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let f := IsScalarTower.toAlgHom K L qbar
  let e : L ≃ₐ[K] f.fieldRange := AlgEquiv.ofInjectiveField f
  have heq : GKrel K L = f.fieldRange.fixingSubgroup.comap (GKEquiv K).toMonoidHom := by
    ext g
    rw [Subgroup.mem_comap, mem_GKrel, mem_GK_iff_alg, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h _ ⟨x,rfl⟩⟩
  rw [heq, Subgroup.normal_comap_iff_of_surjective (GKEquiv K).surjective,
    InfiniteGalois.normal_iff_isGalois]
  exact e.transfer_galois.symm
variable (h : K ≤ L) [(GKrel K L).Normal]
lemma galoisRel : letI := incAlg h; IsGalois K L :=
  (normal_GKrel_iff h).mp inferInstance
def restrictRel :
    letI := incAlg h
    GK K →* Gal(L/K) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  (AlgEquiv.restrictNormalHom L).comp (GKEquiv K).toMonoidHom
lemma restrictRel_surjective : Function.Surjective (restrictRel h) := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let : IsGalois K L := galoisRel h
  exact (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) qbar).comp (GKEquiv K).surjective
@[simp] lemma inclAlg_restrictRel (g : GK K) (x : L) :
    inclAlg L (restrictRel h g x) = (g : GQ) (inclAlg L x) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  AlgEquiv.restrictNormal_commutes (GKEquiv K g) L x
@[simp] lemma coe_restrictRel (g : GK K) (x : L) :
    (restrictRel h g x : ℂ) = ((g : GQ) (inclAlg L x) : ℂ) :=
  congrArg Subtype.val (inclAlg_restrictRel h g x)
@[simp] lemma ker_restrictRel : (restrictRel h).ker = GKrel K L := by
  let := incAlg h
  ext g
  rw [mem_GKrel, mem_GK_iff_alg, MonoidHom.mem_ker, AlgEquiv.ext_iff]
  simp_rw [← inclAlg_restrictRel h, (inclAlg L).injective.eq_iff]
  rfl
lemma continuous_restrictRel : Continuous (restrictRel h) := by
  let := incAlg h
  rw [continuous_krull_iff]
  intro x hx g
  have hx' : IsAlgebraic ℚ (inclAlg L x) := Algebra.IsAlgebraic.isAlgebraic _
  filter_upwards [(continuous_subtype_val.tendsto g).eventually
      (eventually_krull_apply_eq hx' (g : GQ))] with i hi
  apply (inclAlg L).injective
  rwa [inclAlg_restrictRel, inclAlg_restrictRel]
set_option synthInstance.maxHeartbeats 200000 in
def galRelEquiv :
    letI := incAlg h
    GK K ⧸ GKrel K L ≃ₜ* Gal(L/K) := by
  letI := incAlg h
  have : IsGalois K L := galoisRel h
  let f := QuotientGroup.lift (GKrel K L) (restrictRel h) (ker_restrictRel h).ge
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro x hx
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [← ker_restrictRel h]
      exact hx
    · intro g
      obtain ⟨x,rfl⟩ := restrictRel_surjective h g
      exact ⟨x,rfl⟩
  let e := MulEquiv.ofBijective f hb
  have he : Continuous e.toEquiv :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_restrictRel h)
  letI : Algebra.IsIntegral K L := ⟨IsGalois.integral K⟩
  letI : T2Space Gal(L/K) := krullTopology_t2
  exact ⟨e, he, he.homeoOfEquivCompactToT2.symm.continuous⟩
@[simp] lemma galRelEquiv_mk (g : GK K) : galRelEquiv h g = restrictRel h g := rfl
end Algebraic
lemma GKrel_antitone : Antitone (GKrel K) :=
  fun _ _ h => Subgroup.subgroupOf_mono _ (GK_antitone h)
lemma GKrel_le_iff [Algebra.IsAlgebraic ℚ M] (h : K ≤ L) :
    GKrel K L ≤ GKrel K M ↔ M ≤ L :=
  ⟨fun h' => GK_le_iff_alg.mp fun g hg =>
    @h' (⟨g, GK_antitone h hg⟩ : GK K) hg,
    fun h => GKrel_antitone h⟩
lemma index_GKrel [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).index = Module.finrank K L := by
  let := incAlg h
  haveI : Module.Free K L := Module.Free.of_divisionRing _ _
  apply mul_right_cancel₀ (Subgroup.FiniteIndex.index_ne_zero (H := GK K))
  rw [GKrel, ← Subgroup.relIndex, Subgroup.relIndex_mul_index (GK_antitone h),
    index_GK, index_GK, mul_comm, Module.finrank_mul_finrank ℚ]
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Field ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
namespace Char
variable {K L : IntermediateField ℚ ℂ} [NumberField K] (χ : Char (GK K))
def H : IntermediateField ℚ ℂ :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose
instance : NumberField χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.left
lemma le_H : K ≤ χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.left
lemma GKrel_H : GKrel K χ.H = χ.ker :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.right
instance : Algebra K χ.H := incAlg χ.le_H
instance : (GKrel K χ.H).Normal := by
  rw [χ.GKrel_H]
  infer_instance
instance : IsGalois K χ.H := galoisRel χ.le_H
lemma finrank_H : Module.finrank K χ.H = orderOf χ := by
  rw [χ.orderOf_eq χ.finiteIndex_ker, ← χ.GKrel_H]
  exact (index_GKrel χ.le_H).symm
lemma H_le_iff (h : K ≤ L) : χ.H ≤ L ↔ GKrel K L ≤ χ.ker := by
  rw [← χ.GKrel_H, GKrel_le_iff h]
lemma H_le_H_iff (ψ : Char (GK K)) : χ.H ≤ ψ.H ↔ ψ.ker ≤ χ.ker := by
  rw [χ.H_le_iff ψ.le_H, ψ.GKrel_H]
section
variable [Algebra.IsAlgebraic ℚ L] [(GKrel K L).Normal] (h : K ≤ L) (h' : χ.H ≤ L)
def onRel : letI := incAlg h; Gal(L/K) →* qbar :=
  letI := incAlg h
  (QuotientGroup.lift (GKrel K L) χ.toMonoidHom ((χ.H_le_iff h).mp h')).comp
    (galRelEquiv h).symm.toMulEquiv.toMonoidHom
@[simp] lemma onRel_restrictRel (g : GK K) : χ.onRel h h' (restrictRel h g) = χ g := by
  let := incAlg h
  change QuotientGroup.lift _ _ ((χ.H_le_iff h).mp h') ((galRelEquiv h).symm _) = _
  rw [← galRelEquiv_mk h, ContinuousMulEquiv.symm_apply_apply]
  rfl
end
def onH : Gal(χ.H/K) →* qbar :=
  χ.onRel χ.le_H le_rfl
@[simp] lemma onH_restrictRel (g : GK K) :
    χ.onH (restrictRel χ.le_H g) = χ g :=
  χ.onRel_restrictRel ..
lemma onH_injective : Function.Injective χ.onH := by
  refine (injective_iff_map_eq_one χ.onH).mpr fun s => ?_
  obtain ⟨g, rfl⟩ := restrictRel_surjective χ.le_H s
  rw [onH_restrictRel, ← MonoidHom.mem_ker, ker_restrictRel, GKrel_H]
  exact id
instance : IsCyclic Gal(χ.H/K) :=
  isCyclic_of_injective_ringHom χ.onH χ.onH_injective
lemma baseChange_H [NumberField L] (h : K ≤ L) :
    (GalChar.baseChange χ h).H = L ⊔ χ.H := by
  have hker : GKrel L (L ⊔ χ.H) = (GalChar.baseChange χ h).ker := by
    rw [GKrel_sup, GKrel_self, top_inf_eq]
    ext g
    change Subgroup.inclusion (GK_antitone h) g ∈ GKrel K χ.H ↔ _
    rw [GKrel_H]
    rfl
  exact le_antisymm (((GalChar.baseChange χ h).H_le_iff le_sup_left).mpr hker.le)
    ((GKrel_le_iff (GalChar.baseChange χ h).le_H).mp (by rw [hker, GKrel_H]))
end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.FieldLocal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Local
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
lemma Local.relIndex_localGal :
    (localGal L ι).relIndex (localGal K ι) = (finPlace L ι).place.relDeg (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).deg_pos.ne'
  have hind := Subgroup.relIndex_mul_index (localGal_antitone ι h)
  rw [index_localGal, index_localGal, finrank_localField, finrank_localField] at hind
  rw [hind, mul_comm]
  exact Place.deg_eq (FinPlace.over_ (comap_finPlace ι h))
lemma Local.relIndex_localInertia_eq :
    (localInertia L ι).relIndex (localInertia K ι) = (finPlace L ι).relE (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).e_pos.ne'
  rw [relIndex_localInertia_of_le ι h, mul_comm]
  exact FinPlace.e_eq (comap_finPlace ι h)
lemma relIndex_GKrel_decompAt :
    (GKrel K L).relIndex (decompAt K ι) = (finPlace L ι).place.relDeg (inc h) := by
  rw [decompAt, ← Subgroup.index_comap]
  exact relIndex_localGal h ι
lemma relIndex_GKrel_inertiaAt :
    (GKrel K L).relIndex (inertiaAt K ι) = (finPlace L ι).relE (inc h) := by
  rw [inertiaAt, ← Subgroup.relIndex_comap]
  change Subgroup.relIndex ((localGal L ι).comap (localGal K ι).subtype) _ = _
  rw [Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype, ← Subgroup.inf_relIndex_left]
  rw [inf_assoc, inf_eq_right.mpr (localGal_antitone ι h)]
  exact relIndex_localInertia_eq h ι
lemma decompAt_le_GKrel_iff :
    decompAt K ι ≤ GKrel K L ↔ (finPlace L ι).place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompAt h]
lemma inertiaAt_le_GKrel_iff :
    inertiaAt K ι ≤ GKrel K L ↔ (finPlace L ι).relE (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_inertiaAt h]
variable [(GKrel K L).Normal]
lemma card_map_restrictRel_decompAt :
    Nat.card ((decompAt K ι).map (restrictRel h)) = (finPlace L ι).place.relDeg (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_decompAt h]
lemma card_map_restrictRel_inertiaAt :
    Nat.card ((inertiaAt K ι).map (restrictRel h)) = (finPlace L ι).relE (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_inertiaAt h]
lemma map_restrictRel_decompAt :
    letI := incAlg h
    (decompAt K ι).map (restrictRel h) = MulAction.stabilizer Gal(L/K) (finPlace L ι).place := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Place.smul_eq_iff]
    apply Place.ext
    intro x
    rw [Place.abv_comap]
    change (finPlace L ι).abv (restrictRel h σ x) = (finPlace L ι).abv x
    rw [abv_finPlace, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x))‖ = _
    rw [inclAlg_restrictRel]
    exact (mem_range_resK ..).mp hσ _
  · rw [Place.card_stabilizer, card_map_restrictRel_decompAt]
    exact le_rfl
variable {v : FinPlace K} {w : FinPlace L}
lemma relIndex_GKrel_decompGroup (hw : w.comap (inc h) = v) :
    (GKrel K L).relIndex (decompGroup v) = w.place.relDeg (inc h) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  rw [decompGroup, relIndex_GKrel_decompAt h]
  exact Place.relDeg_eq (FinPlace.over_ (((comap_finPlace _ h).trans
    (finPlace_pointAt v)).trans hw.symm))
lemma relIndex_GKrel_inertiaGroup (hw : w.comap (inc h) = v) :
    (GKrel K L).relIndex (inertiaGroup v) = w.relE (inc h) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  rw [inertiaGroup, relIndex_GKrel_inertiaAt h]
  obtain ⟨σ, hσ⟩ := FinPlace.exists_smul (K := K)
    (((comap_finPlace _ h).trans (finPlace_pointAt v)).trans hw.symm)
  rw [← hσ]
  exact (FinPlace.relE_smul ..).symm
lemma decompGroup_le_GKrel_iff (hw : w.comap (inc h) = v) :
    decompGroup v ≤ GKrel K L ↔ w.place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompGroup h hw]
lemma inertiaGroup_le_GKrel_iff (hw : w.comap (inc h) = v) :
    inertiaGroup v ≤ GKrel K L ↔ w.relE (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_inertiaGroup h hw]
end OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Char
variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
    {v : FinPlace K} {w : FinPlace χ.H}
lemma split_iff_relDeg (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ w.place.relDeg (algebraMap K χ.H) = 1 := by
  rw [Split, ← χ.GKrel_H]
  exact decompGroup_le_GKrel_iff χ.le_H hw
lemma isUnramified_iff_relE (hw : w.comap (algebraMap K χ.H) = v) :
    χ.IsUnramified v ↔ w.relE (algebraMap K χ.H) = 1 := by
  rw [IsUnramified, ← χ.GKrel_H]
  exact inertiaGroup_le_GKrel_iff χ.le_H hw
lemma split_iff_stabilizer (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ MulAction.stabilizer Gal(χ.H/K) w.place = ⊥ := by
  rw [split_iff_relDeg χ hw, ← Place.card_stabilizer]
  exact Subgroup.card_eq_one
lemma split_iff_free (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ ∀ g : Gal(χ.H/K), g • w = w → g = 1 := by
  rw [split_iff_stabilizer χ hw, Subgroup.eq_bot_iff_forall]
  apply forall_congr'
  intro g
  rw [MulAction.mem_stabilizer_iff]
  change Place.fin (g • w) = Place.fin w → _ ↔ _
  rw [Place.fin.injEq]
variable {χ}
lemma IsUnramified.relE (h : χ.IsUnramified v) (hw : w.comap (algebraMap K χ.H) = v) :
    w.relE (algebraMap K χ.H) = 1 :=
  (χ.isUnramified_iff_relE hw).mp h
namespace Split
variable (h : χ.Split v) (hw : w.comap (algebraMap K χ.H) = v)
include h hw
lemma relDeg : w.place.relDeg (algebraMap K χ.H) = 1 :=
  (χ.split_iff_relDeg hw).mp h
lemma relE : w.relE (algebraMap K χ.H) = 1 :=
  h.isUnramified.relE hw
lemma relF : w.relF (algebraMap K χ.H) = 1 := by
  have hd := h.relDeg hw
  rw [FinPlace.relDeg_fin, h.relE hw, one_mul] at hd
  exact hd
lemma stabilizer : MulAction.stabilizer Gal(χ.H/K) w.place = ⊥ :=
  (χ.split_iff_stabilizer hw).mp h
lemma free {g : Gal(χ.H/K)} (hg : g • w = w) : g = 1 :=
  (χ.split_iff_free hw).mp h g hg
lemma mapUnits_normMap (x : w.place.Completionˣ) :
    Place.mapUnits (FinPlace.over_ hw) (Place.normMap (FinPlace.over_ hw) x) = x := by
  rw [Place.mapUnits_normMap, Finset.prod_eq_single 1]
  · exact Place.mapUnits_id ..
  · intro g _ hg
    exact (hg (Subtype.ext ((h.stabilizer hw).le g.property))).elim
  · simp
end Split
end OAI.NumberTheory.Transcendence.Arith.CFT.Char
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Coverage ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField
structure PlaceIdentification (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  place : (finPlace K ι).resPrime.val = p
  norm (x : K) : (finPlace K ι).abv x = ‖ι (inclQbar K x)‖
  equality (ι') : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι'
  orbit (ι') : SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι'
  completion : CompleteSpace (localField K ι) ∧ DenseRange (toLocal K ι) ∧
    ∀ x : K, (toLocal K ι x : Qpbar p) = ι (inclQbar K x)
  residue : resCard K ι = (finPlace K ι).asIdeal.absNorm ∧ resDeg K ι = (finPlace K ι).f
  degree : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).e * resDeg K ι
  degreeOne : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1
  unram : localField K ι ≤ Local.unram p ↔ (finPlace K ι).e = 1
  localGalois :
    IsAlgClosure (localField K ι) (Qpbar p) ∧
    ∃ e : localGal K ι ≃ₜ* Gal(Qpbar p/localField K ι), ∀ g x, e g x = (g : GQp p) x
  restriction : Topology.IsClosedEmbedding (resK K ι) ∧
    ∀ g x, ι ((resK K ι g : GQ) x) = (g : GQp p) (ι x)
  decomposition (σ : GK K) :
    σ ∈ decompAt K ι ↔ ∀ x, ‖ι ((σ : GQ) x)‖ = ‖ι x‖
  inertia (σ : GK K) :
    σ ∈ inertiaAt K ι ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x - x)‖ < 1
  frobenius (σ : GK K) :
    IsGeoFrobK K ι σ ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x ^ resCard K ι - x)‖ < 1
  exists_frobenius : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹
  frobenius_coset (σ : GK K) : IsGeoFrobK K ι σ →
    ∀ τ, IsGeoFrobK K ι τ ↔ σ⁻¹ * τ ∈ inertiaAt K ι
structure PlaceCoverageAt (p : ℕ) [Fact p.Prime] : Prop where
  closure (w : AbsoluteValue qbar ℝ) :
    (IsNonarchimedean w ∧ w p = (p : ℝ)⁻¹) ↔
    ∃ ι : qbar →+* Qpbar p, ∀ x, w x = ‖ι x‖
  cp (f : qbar →+* ℂ_[p]) :
    ∃ ι : qbar →+* Qpbar p, (algebraMap (Qpbar p) ℂ_[p]).comp ι = f
  extend (K : IntermediateField ℚ ℂ) [NumberField K] (i : K →+* Qpbar p) :
    ∃ ι : qbar →+* Qpbar p, ι.comp (inclQbar K).toRingHom = i
  finite (K : IntermediateField ℚ ℂ) [NumberField K] (v : FinPlace K) :
    v.resPrime.val = p → ∃ ι : qbar →+* Qpbar p, finPlace K ι = v
  abv (K : IntermediateField ℚ ℂ) [NumberField K] (w : AbsoluteValue K ℝ) :
    IsNonarchimedean w → w p = (p : ℝ)⁻¹ → ∃ v : PPlace K p, v.val.abv = w
  identify (K : IntermediateField ℚ ℂ) [NumberField K] (ι : qbar →+* Qpbar p) :
    PlaceIdentification K ι
  maxUnram (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F
structure PlaceCoverage : Prop where
  globalGalois (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] :
    letI := qbAlg K
    IsAlgClosure K qbar ∧
    ∃ e : GK K ≃ₜ* Gal(qbar/K), ∀ g x, e g x = (g : GQ) x
  place (p : ℕ) [Fact p.Prime] : PlaceCoverageAt p
variable (K : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
private theorem gal {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A C] [Algebra B C]
    [Algebra.IsAlgebraic A C] [Algebra.IsAlgebraic B C] [IsAlgClosed C]
    {H : Subgroup Gal(C/A)}
    (e : H ≃* Gal(C/B)) (he : ∀ g x, e g x = (g : Gal(C/A)) x) :
    IsAlgClosure B C ∧ ∃ e : H ≃ₜ* Gal(C/B), ∀ g x, e g x = (g : Gal(C/A)) x := by
  refine ⟨⟨inferInstance,inferInstance⟩, ⟨e, ?_, ?_⟩, he⟩
  · change Continuous e
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [he]
      exact continuous_krull_iff.mp continuous_subtype_val x
        (Algebra.IsAlgebraic.isAlgebraic x) σ
  · change Continuous e.symm
    apply continuous_induced_rng.mpr
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [Function.comp_apply, ← he, e.apply_symm_apply]
      exact eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ
private theorem frob_iff (g : GQp p) (q : ℕ) :
    IsGeoFrob g q ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((resQ ι g) x ^ q - x)‖ < 1 := by
  simp only [map_sub, map_pow, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        (((isometry_algHom g.toAlgHom).continuous.pow q).sub continuous_id)
theorem placeIdentification [NumberField K] : PlaceIdentification K ι where
  place := resPrime_finPlace ..
  norm := abv_finPlace K ι
  equality _ := finPlace_eq_iff ..
  orbit _ := samePlace_iff_orbit
  completion := ⟨inferInstance,denseRange_toLocal K ι,coe_toLocal K ι⟩
  residue := ⟨resCard_eq_absNorm ..,resDeg_eq_f ..⟩
  degree := finrank_localField_eq ..
  degreeOne := localField_eq_bot_iff ..
  unram := by rw [localField_le_unram, inertia_le_localGal_iff]
  localGalois := by
    rw [← fixingSubgroup_localField]
    exact gal (fixingSubgroupEquiv _) (fun _ _ => rfl)
  restriction := ⟨isClosedEmbedding_resK .., fun _ _ => resQ_apply ..⟩
  decomposition := mem_range_resK K ι
  inertia σ := by
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,(mem_inertia_iff_global ι g).mp hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,(mem_inertia_iff_global ι g).mpr h,rfl⟩
  frobenius σ := by
    rw [isGeoFrobK_iff]
    simp_rw [frob_iff ι]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,h,rfl⟩
  exists_frobenius := arithFrobAt_spec ..
  frobenius_coset _ h := h.iff_inv_mul_mem
theorem placeCoverage : PlaceCoverage where
  globalGalois K h := by
    let := qbAlg K
    have := qbAlg_alg (K := K)
    exact gal (GKEquiv K) fun _ _ => rfl
  place p hp := {
    closure w := by
      constructor
      · rintro ⟨hn,hw⟩; exact exists_emb_abv hn hw
      · rintro ⟨ι,h⟩
        obtain ⟨w',hna,hw,e⟩ := exists_abv_of_emb ι
        have : w = w' := DFunLike.ext _ _ fun x => (h x).trans (e x).symm
        exact this.symm ▸ And.intro hna hw
    cp := exists_qpbar_comp
    extend K _ := emb_surjective p K
    finite K _ v hv := by
      obtain ⟨ι,h⟩ := pPlace_surjective K p ⟨v,hv⟩
      exact ⟨ι,congrArg Subtype.val h⟩
    abv _ _ _ hw := PPlace.exists_abv_eq hw Fact.out
    identify K _ ι := placeIdentification K ι
    maxUnram _ _ := le_unram_iff_finrank_res
  }
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.FiniteLevelSpec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local NumberField
open scoped Pointwise
structure FiniteLevelAt {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) [(GKrel K L).Normal]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  decomp :
    letI := incAlg h
    (decompAt K ι).map (restrictRel h) =
      MulAction.stabilizer Gal(L/K) (finPlace L ι).asIdeal
  inertia :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K)
  frobenius :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    ∀ g : Gal(L/K), (∃ σ, IsGeoFrobK K ι σ⁻¹ ∧ restrictRel h σ = g) ↔
      IsArithFrobAt (𝓞 K) g (finPlace L ι).asIdeal
structure FiniteLevel : Prop where
  relative {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := incAlg h
    ((GKrel K L).Normal ↔ IsGalois K L) ∧
    (∀ [(GKrel K L).Normal], Function.Surjective (restrictRel h) ∧
      (∀ σ : GK K, ∀ x : L, inclAlg L (restrictRel h σ x) = (σ : GQ) (inclAlg L x)) ∧
      ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p), FiniteLevelAt h ι)
  rational (E : IntermediateField ℚ ℂ) [NumberField E] [IsGalois ℚ E]
      {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    (decompAt ⊥ ι).map ((restrictK E).comp (GK ⊥).subtype) =
      MulAction.stabilizer Gal(E/ℚ) (finPlace E ι).asIdeal
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.FiniteLevel ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local NumberField
open scoped Pointwise
section
variable (K : Type*) {L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] (w : FinPlace L)
omit [IsGalois K L] [NumberField K] in
private lemma stab_asIdeal :
    MulAction.stabilizer Gal(L/K) w.asIdeal =
      MulAction.stabilizer Gal(L/K) w.place := by
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← FinPlace.asIdeal_smul,
    FinPlace.place, Place.smul_fin, Place.fin.injEq]
  exact ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h, fun h => by rw [h]⟩
private lemma card_inertia :
    Nat.card (w.asIdeal.inertia Gal(L/K)) = w.relE (algebraMap K L) := by
  let v := w.comap (algebraMap K L)
  have hv : w.asIdeal.LiesOver v.asIdeal := FinPlace.liesOver_iff.mpr rfl
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]
  exact rfl
end
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) [(GKrel K L).Normal]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
private lemma incl_le (x : 𝓞 L) :
    ‖ι (inclAlg L (x:L))‖ ≤ 1 :=
  (PlaceIdentification.norm (placeIdentification L ι) (x:L)) ▸ (finPlace L ι).abv_le_one x
theorem map_restrictRel_inertiaAt :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ,hσ,rfl⟩ x
    change _ ∈ (finPlace L ι).asIdeal
    rw [← FinPlace.abv_lt_one_iff, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x - x))‖ < 1
    rw [map_sub (inclAlg L), inclAlg_restrictRel]
    exact (((placeIdentification K ι).inertia σ).mp hσ).2 _ (incl_le ι x)
  · rw [card_map_restrictRel_inertiaAt, card_inertia]; exact le_rfl
theorem isArithFrobAt_restrictRel (σ : GK K) (hσ : IsGeoFrobK K ι σ⁻¹) :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    IsArithFrobAt (𝓞 K) (restrictRel h σ) (finPlace L ι).asIdeal := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  intro x
  have id := placeIdentification K ι
  have e : resCard K ι = Nat.card (𝓞 K ⧸ (finPlace L ι).asIdeal.under (𝓞 K)) := by
    rw [id.residue.1, ← comap_finPlace ι h]; rfl
  rw [← e, ← FinPlace.abv_lt_one_iff, abv_finPlace]
  change ‖ι (inclAlg L (restrictRel h σ x - (x:L) ^ resCard K ι))‖ < 1
  have hx := ((id.frobenius _).mp hσ).2 _ (incl_le ι (restrictRel h σ • x))
  change ‖ι ((σ : GQ)⁻¹ (inclAlg L (restrictRel h σ x)) ^ _ -
    inclAlg L (restrictRel h σ x))‖ < 1 at hx
  rw [inclAlg_restrictRel, show ∀ x, (σ:GQ)⁻¹ ((σ:GQ) x) = x from (σ:GQ).symm_apply_apply] at hx
  rw [← neg_sub, map_neg, map_neg, norm_neg, map_sub (inclAlg L), map_pow, inclAlg_restrictRel]
  exact hx
theorem finiteLevelAt : FiniteLevelAt h ι := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  constructor
  · exact (map_restrictRel_decompAt h ι).trans (stab_asIdeal _ _).symm
  · exact map_restrictRel_inertiaAt h ι
  · intro g
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      exact isArithFrobAt_restrictRel h ι σ hσ
    · intro hg
      let σ := arithFrobAt K ι
      have id := placeIdentification K ι
      have hσ : IsGeoFrobK K ι σ⁻¹ := id.exists_frobenius
      have he := IsArithFrobAt.mul_inv_mem_inertia hg (isArithFrobAt_restrictRel h ι σ hσ)
      rw [← map_restrictRel_inertiaAt h ι] at he
      obtain ⟨τ,hτ,e⟩ := he
      refine ⟨τ * σ, (id.frobenius_coset _ hσ _).mpr ?_, ?_⟩
      · simpa using (inertiaAt K ι).inv_mem hτ
      · rw [map_mul, e, inv_mul_cancel_right]
theorem finiteLevel : FiniteLevel where
  relative h :=
    ⟨normal_GKrel_iff h, fun [_] =>
      ⟨restrictRel_surjective h, inclAlg_restrictRel h, finiteLevelAt h⟩⟩
  rational E _ _ _ _ ι := by
    have h : ⊥ ≤ E := bot_le
    let := incAlg h
    have : IsScalarTower ℚ (⊥ : IntermediateField ℚ ℂ) E :=
      IsScalarTower.of_algebraMap_eq fun q => by rw [eq_ratCast, eq_ratCast, map_ratCast]
    have : (GKrel ⊥ E).Normal :=
      (normal_GKrel_iff h).mpr (IsGalois.tower_top_of_isGalois ℚ _ _)
    have he (σ : GK ⊥) : restrictK E σ = (restrictRel h σ).restrictScalars ℚ := by
      ext x
      exact (coe_restrictK E σ x).trans (coe_restrictRel h σ x).symm
    ext g
    obtain ⟨σ,rfl⟩ := restrictK_surjective E g
    lift σ to GK ⊥ using (by rw [GK_bot]; trivial)
    rw [he σ]
    have e : restrictRel h σ ∈ (decompAt ⊥ ι).map (restrictRel h) ↔
        (restrictRel h σ).restrictScalars ℚ ∈
          MulAction.stabilizer Gal(E/ℚ) (finPlace E ι).asIdeal := by
      rw [(finiteLevelAt h ι).decomp]
      rfl
    rw [← e]
    simp only [Subgroup.mem_map, MonoidHom.comp_apply, Subgroup.coe_subtype, he,
      (AlgEquiv.restrictScalars_injective ℚ).eq_iff]
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Filter
open scoped Topology Classical
universe u
variable (K : Type u) [Field K] [NumberField K]
def ones (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (fun v => v.f = 1)
namespace Analytic
def L : ℂ → ℂ := (1 : CFT.Hecke K).L ∅
variable {K}
def normReal (v : FinPlace K) : ℝ := v.asIdeal.absNorm
theorem norm_eq (v : FinPlace K) :
    normReal v = (v.resPrime.val : ℝ) ^ v.f := by
  rw [normReal, v.absNorm_eq, Nat.cast_pow]
theorem norm_two (v : FinPlace K) : 2 ≤ normReal v := by
  unfold normReal
  exact_mod_cast (show 2 ≤ v.asIdeal.absNorm from NumberField.HeightOneSpectrum.one_lt_absNorm v)
theorem norm_pos (v : FinPlace K) : 0 < normReal v :=
  lt_of_lt_of_le (by norm_num) (norm_two v)
def x (v : FinPlace K) (s : ℂ) := Complex.exp (-s * Real.log (normReal v))
def d (v : FinPlace K) (s : ℂ) := 1 + -x v s
theorem d_eq (v : FinPlace K) (s : ℂ) :
    d v s = (1 : CFT.Hecke K).eulerDen v s := by
  rw [CFT.Hecke.eulerDen, CFT.Hecke.euler_one, ← Complex.ofReal_natCast]
  change _ = 1 - _ * (normReal v : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (norm_pos v).ne'),
    ← Complex.ofReal_log (norm_pos v).le, mul_comm _ (-s)]
  simp [d, x, sub_eq_add_neg]
theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x v s‖ ≤ normReal v ^ (-r) := by
  rw [x, Complex.norm_exp, Real.rpow_def_of_pos (norm_pos v), Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re]
  rw [mul_comm]
  gcongr
  exact Real.log_nonneg (by linarith [norm_two v])
theorem x_small (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖x v s‖ ≤ (normReal v)⁻¹ := by
  simpa [Real.rpow_neg (norm_pos v).le] using x_bound v hs
theorem d_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    1/2 ≤ ‖d v s‖ := by
  have hx := (x_small v hs).trans (inv_anti₀ (by norm_num) (norm_two v))
  have h := norm_add_le (d v s) (x v s)
  rw [show d v s + x v s = 1 by simp [d], norm_one] at h
  linarith
theorem d_ne (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    d v s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (d_bound v hs))
variable (K) in
theorem logDerivative [Thesis.LTheory.{u}] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => logDeriv (d v) s) (logDeriv (L K)⁻¹ s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : MultipliableLocallyUniformlyOn (d (K := K)) U :=
    Summable.multipliableLocallyUniformlyOn_one_add hU (FinPlace.summable_absNorm K hr)
      (Eventually.of_forall fun v z hz => by simpa [normReal] using x_bound v (le_of_lt hz))
      (fun _ => by unfold x; fun_prop)
  have hn (z : ℂ) (hz : z ∈ U) : L K z ≠ 0 :=
    CFT.Hecke.L_ne_zero _ _ (hr.trans hz)
  have h : HasProdLocallyUniformlyOn (d (K := K)) (L K)⁻¹ U := by
    apply TendstoLocallyUniformlyOn.congr_right hm.hasProdLocallyUniformlyOn
    intro z hz
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace K => (d v z)⁻¹) (L K z) := by
      simp_rw [d_eq]
      exact CFT.Hecke.L_empty_hasProd _ (hr.trans hz)
    refine (Tendsto.inv₀ h' (hn z hz)).congr fun t => ?_
    simp
  refine (Complex.logDeriv_tendsto hU hrs h
    (Eventually.of_forall fun t => by unfold d x; fun_prop)
    (inv_ne_zero (hn s hrs))).congr fun t => ?_
  exact logDeriv_prod (f := d (K := K)) (fun v _ => d_ne v hs.le)
    (fun _ _ => by unfold d x; fun_prop)
def main (v : FinPlace K) (s : ℂ) : ℂ :=
  if v.f = 1 then Real.log (normReal v) * x v s else 0
def error (v : FinPlace K) (s : ℂ) : ℂ :=
  Real.log (normReal v) * (x v s) ^ (if v.f = 1 then 2 else 1 : ℕ) / d v s
theorem diff (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (d v) s - error v s = main v s := by
  have hd : HasDerivAt (d v) (x v s * Real.log (normReal v)) s := by
    unfold d x
    simpa using (((((hasDerivAt_id' s).neg.mul_const
      (Real.log (normReal v) : ℂ)).cexp).neg).const_add 1)
  rw [logDeriv, Pi.div_apply, hd.deriv, error, main]
  split
  · field_simp [d_ne v hs]; unfold d; ring
  · ring
theorem error_cts (v : FinPlace K) :
    ContinuousOn (error v) {s | 1 ≤ s.re} := by
  unfold error
  exact .div (by unfold x; fun_prop) (by unfold d x; fun_prop) (fun _ => d_ne v)
def R (p : Nat.Primes) := 8 * (p.val : ℝ) ^ (-(3/2 : ℝ))
theorem R_sum : Summable R :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).subtype _).mul_left 8
theorem error_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖error v s‖ ≤ R v.resPrime := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have nh := norm_pos v
  have ph : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ (1/4 : ℝ) / (1/4) * ((normReal v) ^ (-1 : ℝ)) ^ j / (1/2) := by
      gcongr
      · exact Real.log_le_rpow_div nh.le (by norm_num)
      · exact x_bound v hs
      · exact d_bound v hs
    _ = 8 * normReal v ^ (1/4 + -1 * (j : ℝ)) := by
      rw [Real.rpow_add nh, Real.rpow_mul_natCast nh.le]; ring
    _ ≤ R v.resPrime := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity), R]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ph.le ?_) (by norm_num)
      unfold j
      split
      · next h => rw [h]; norm_num
      · have : 2 ≤ (v.f : ℝ) := by exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        linarith
def fiberEquiv (K : Type u) [Field K] [NumberField K] :
    ((p : Nat.Primes) × ↥(pPlaces K p.val)) ≃ FinPlace K :=
  (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
    mem_pPlaces.trans Subtype.ext_iff.symm).trans (Equiv.sigmaFiberEquiv FinPlace.resPrime)
theorem fiberSum {f : FinPlace K → ℂ} {z} (h : HasSum f z) :
    HasSum (fun p : Nat.Primes => ∑ v ∈ pPlaces K p.val, f v) z := by
  refine ((fiberEquiv K).hasSum_iff.mpr h).sigma fun p => ?_
  rw [← Finset.sum_attach]
  exact hasSum_fintype _
variable (K)
theorem card_bound (p : Nat.Primes) :
    ((pPlaces K p.val).card : ℝ) ≤ Module.finrank ℚ K := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  exact_mod_cast card_pPlaces_le K p.val
def term (p : Nat.Primes) (s : ℂ) := ∑ v ∈ pPlaces K p.val, error v s
theorem term_bound (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖term K p s‖ ≤ Module.finrank ℚ K * R p := by
  refine (norm_sum_le_of_le _ (n := fun _ => R p) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    exact he ▸ error_bound v hs
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold R; positivity)
def E (s : ℂ) := ∑' p, term K p s
theorem E_cts : ContinuousOn (E K) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun _ => continuousOn_finsetSum _ (fun _ _ => error_cts _))
    (R_sum.mul_left _) (term_bound K)
def F (s : ℂ) := logDeriv (L K)⁻¹ s - E K s
def w (p : Nat.Primes) : ℝ := (ones K p).card
def summand (p : Nat.Primes) (s : ℂ) :=
  (w K p * Real.log p.val : ℝ) * Complex.exp (-s * Real.log p.val)
variable [Thesis.LTheory.{u}]
theorem F_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => summand K p s) (F K s) := by
  have he : Summable (fun p => term K p s) :=
    (R_sum.mul_left _).of_norm_bounded (fun p => term_bound K p s hs.le)
  refine ((fiberSum (logDerivative K hs)).sub he.hasSum).congr_fun ?_
  intro p
  simp only [term, ← Finset.sum_sub_distrib, diff _ hs.le, main,
    ← Finset.sum_filter]
  rw [summand, w, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
    ones, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  rw [x, norm_eq, mem_pPlaces.mp h1, h2, pow_one]
omit [Thesis.LTheory.{u}] in
theorem expansion {f : ℂ → ℂ} {s : ℂ} (h : MeromorphicAt f s)
    {m : ℤ} (hm : meromorphicOrderAt f s = (m : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv f z = m / (z-s) + g z := by
  obtain ⟨a, ha, hn, he⟩ := (meromorphicOrderAt_eq_int_iff h).mp hm
  change f =ᶠ[𝓝[≠] s] (fun z => (z-s) ^ m * a z) at he
  refine ⟨logDeriv a, (ha.deriv.div ha hn).continuousAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 he,
    ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
    with z hz he hd hn
  have hz' : z - s ≠ 0 := sub_ne_zero.mpr hz
  have he' : f =ᶠ[𝓝 z] (fun t => (t-s)^m * a t) := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at he
  rw [logDeriv_apply, he'.deriv_eq, he'.self_of_nhds, ← logDeriv_apply,
    logDeriv_mul (f := fun t => (t-s)^m) z (zpow_ne_zero _ hz') hn _ hd.differentiableAt,
    logDeriv_fun_zpow (by fun_prop)]
  · simp [logDeriv_apply, div_eq_mul_inv]
  · fun_prop (disch := exact Or.inl hz')
theorem order_one : meromorphicOrderAt (L K) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  simpa [L] using (1 : CFT.Hecke K).L_order_one ∅
def res (s : ℂ) : ℤ := -(meromorphicOrderAt (L K) s).untop₀
theorem res_one : res K 1 = 1 := by simp [res, order_one]
theorem order_eq (s : ℂ) :
    meromorphicOrderAt (L K) s = ((-res K s : ℤ) : WithTop ℤ) := by
  rw [res, neg_neg, WithTop.coe_untop₀_of_ne_top]
  have hm : MeromorphicOn (L K) Set.univ := CFT.Hecke.L_meromorphicOn _ _
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) (by rw [order_one]; simp)
theorem res_nonpos {s} (h : s ≠ 1) : res K s ≤ 0 := by
  have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => h)
  have hp := ha.meromorphicOrderAt_nonneg
  rw [order_eq, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hp
  exact hp
theorem pole (s : ℂ) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv (L K)⁻¹ z = res K s / (z-s) + g z := by
  have hm : MeromorphicAt (L K) s := CFT.Hecke.L_meromorphicAt _ _ _
  refine expansion hm.inv ?_
  rw [meromorphicOrderAt_inv, order_eq]
  simp
theorem limit {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun r : ℝ => r * (F K (s+r)).re) (𝓝[>] 0) (𝓝 (res K s)) := by
  obtain ⟨g, hg, he⟩ := pole K s
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz := ht.const_add s
  rw [add_zero] at hz
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hz, show ∀ᶠ r : ℝ in 𝓝[>] 0, s + r ∈ ({s} : Set ℂ)ᶜ from by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'⟩
  have hE := (E_cts K s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact show 1 ≤ (s + r).re by simp; linarith⟩)
  have hl := (Complex.continuous_re.tendsto _).comp
    ((ht.mul ((hg.tendsto.comp hz).sub hE)).const_add (res K s : ℂ))
  rw [zero_mul, add_zero, Complex.intCast_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, self_mem_nhdsWithin] with r hr (hp : 0 < r)
  simp only [Function.comp_apply, F, hr, add_sub_cancel_left]
  rw [← Complex.re_ofReal_mul]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring
theorem combo {s : ℂ} (hs : s.re = 1) {r : ℝ} (hr : 0 < r) :
    0 ≤ 3 * (F K (1+r)).re + 4 * (F K (s+r)).re + (F K ((2*s-1)+r)).re := by
  let h (t : ℂ) (ht : t.re = 1) := Complex.hasSum_re (F_sum K
    (show 1 < (t+r).re by simpa [ht] using hr))
  refine HasSum.nonneg ?_ (((h 1 rfl).mul_left 3).add ((h s hs).mul_left 4) |>.add
    (h (2*s-1) (by simp [hs]; norm_num)))
  intro p
  have hw : 0 ≤ w K p := by unfold w; positivity
  have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  have hs' : 0 ≤ w K p * Real.log p.val * Real.exp (-((1+r)*Real.log p.val)) *
      (2 * (1 + Real.cos (s.im * Real.log p.val)) ^ 2) := by positivity
  simp only [summand]
  generalize Real.log (p.val : ℝ) = x at hs' ⊢
  simp [Complex.exp_re, hs]
  rw [mul_assoc 2, Real.cos_two_mul]
  refine hs'.trans_eq ?_
  ring_nf
theorem edge {s : ℂ} (hs : s.re = 1) (hn : s ≠ 1) :
    res K s = 0 := by
  have ht : 1 ≤ (2*s-1).re := by norm_num [hs]
  have hp : (0 : ℝ) ≤ 3 * res K 1 + 4 * res K s + res K (2*s-1) := by
    refine ge_of_tendsto (((limit K le_rfl).const_mul 3).add
      ((limit K hs.ge).const_mul 4) |>.add (limit K ht)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (mul_nonneg hr.le (combo K hs hr)).trans_eq ?_
    ring
  rw [res_one] at hp
  norm_cast at hp
  have ht' : 2*s-1 ≠ 1 := fun he => hn (by linear_combination he / 2)
  have := res_nonpos K hn
  have := res_nonpos K ht'
  omega
theorem nonvanishing {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    L K s ≠ 0 := by
  rcases hs.lt_or_eq with hs|hs
  · exact CFT.Hecke.L_ne_zero _ _ hs
  have hm : MeromorphicNFAt (L K) s := CFT.Hecke.L_meromorphicNFAt _ _ _
  apply hm.meromorphicOrderAt_eq_zero_iff.mp
  simp [order_eq, edge K hs.symm hn]
theorem boundary : Boundary (w K) := by
  obtain ⟨g, hg, he⟩ := pole K 1
  let f (s : ℂ) := logDeriv (L K)⁻¹ s - 1/(s-1)
  let G (s : ℂ) := if s = 1 then g s else f s
  have hc (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt G s := by
    by_cases hn : s = 1
    · subst s
      apply hg.congr
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz
      unfold G
      split
      · rfl
      · next h => simp [f, hz h, res_one]
    have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => hn)
    have h := nonvanishing K hs hn
    have hi := ha.inv h
    have hf : ContinuousAt f s :=
      ((hi.deriv.div hi (inv_ne_zero h)).continuousAt).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn))
    apply hf.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    simp [G, hz]
  refine ⟨fun s => G s - E K s, ContinuousOn.sub
    (fun _ hs => (hc _ hs).continuousWithinAt) (E_cts K), ?_⟩
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [show G s - E K s + 1/(s-1) = F K s by
    simp only [F, G, if_neg hn, f]; ring]
  exact F_sum K hs
end Analytic
theorem hasMean_ones [Thesis.LTheory.{u}] :
    HasMean (fun p => ((ones K p).card : ℝ)) 1 :=
  (Analytic.boundary K).hasMean (fun _ => Nat.cast_nonneg _)
    (fun p => le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Analytic.card_bound K p))
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Finset Filter Module OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open scoped Classical
variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
  [IsGalois ℚ K] [Fintype Gal(K/ℚ)]
lemma eventually_sum_ones (i : k →+* K)
    (C : Gal(K/ℚ) → ℂ) (W : FinPlace k → ℂ)
    (h : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ v ∈ pPlaces K p.val, ∀ g, IsFrob v g →
        C g = if (v.comap i).f = 1 then W (v.comap i) else 0) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∑ u ∈ ones k p, W u = finrank ℚ k * ∑ g, C g * mass g p := by
  filter_upwards [h, eventually_unramified K, eventually_unramified k] with p hp hK hk
  let F := fun u : FinPlace k => if u.f = 1 then W u else 0
  have hsum : ∑ g, C g * mass g p =
      ∑ v ∈ pPlaces K p.val, (v.place.weight : ℂ) * F (v.comap i) := by
    simp only [mass, frobPlaces, Complex.ofReal_sum, mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨g, hg⟩ := exists_isFrob (hK v hv)
    rw [sum_eq_single g, if_pos hg, mul_comm, hp v hv g hg]
    · intro g' _ hne
      have : ¬IsFrob v g' := fun hf => hne (hf.unique hg)
      simp [this]
    · simp
  rw [hsum, weight_push, mul_sum, ones, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  unfold F
  split
  · rename_i hf
    rw [← mul_assoc]
    have hd : (finrank ℚ k : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    simp [Place.weight, FinPlace.deg, hk u hu, hf, hd]
  · simp
theorem frobZeta (i : k →+* K)
    {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (finrank ℚ K)) :
    HasResidues (fun p => ((ones k p).card : ℂ) * dLog p)
      (fun s => finrank ℚ k * ∑ g, if ∀ x, g (i x) = i x then r g s else 0) := by
  let C (g : Gal(K/ℚ)) : ℂ := if ∀ x, g (i x) = i x then 1 else 0
  have hsum := eventually_sum_ones i C (fun _ => 1)
    (Eventually.of_forall fun _ v _ g hg => by simp only [C, hg.fixes_iff i])
  have h : HasResidues (fun p => finrank ℚ k * ∑ g, C g * primeWeight g p)
      (fun s => finrank ℚ k * ∑ g, C g * r g s) :=
    (HasResidues.sum fun g _ => (hr g).hasResidues.mul (C g)).mul _
  have he (g) (s) : C g * r g s = if ∀ x, g (i x) = i x then r g s else 0 := by
    simp [C]
  simp only [he] at h
  refine h.congr_cofinite ?_
  filter_upwards [hsum] with p hp
  simp only [sum_const, nsmul_eq_mul, mul_one] at hp
  simp only [primeWeight, Complex.ofReal_mul, hp, mul_assoc, sum_mul]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.CyclicDensity ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Local Filter
open scoped Topology Classical
namespace HasMean
theorem const_mul {m : Nat.Primes → ℝ} {z} (h : HasMean m z) (r : ℝ) :
    HasMean (fun p => r * m p) (r * z) :=
  (Tendsto.const_mul r h).congr fun n => by rw [← Finset.mul_sum, mul_left_comm]
theorem sum {I : Type} [Fintype I] {m : I → Nat.Primes → ℝ} {z : I → ℝ}
    (h : ∀ i, HasMean (m i) (z i)) :
    HasMean (fun p => ∑ i, m i p) (∑ i, z i) :=
  (tendsto_finsetSum _ (fun i _ => h i)).congr fun n => by
    rw [← Finset.mul_sum, Finset.sum_comm]
theorem congr {m m' : Nat.Primes → ℝ} {z} (h : HasMean m z)
    (he : m =ᶠ[cofinite] m') : HasMean m' z := by
  have hf : {p | m p ≠ m' p}.Finite := he
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h' := Tendsto.add h (hl.mul_const (∑ p ∈ hf.toFinset, (m' p - m p)))
  rw [zero_mul, add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (hf.toFinset.sup Subtype.val)] with n hn
  have hsub : hf.toFinset ⊆ primes n := fun _ hp =>
    mem_primes.mpr ((Finset.le_sup hp).trans hn)
  rw [Finset.sum_subset hsub, Finset.sum_sub_distrib]
  · ring
  · intro p _ hp
    simpa [sub_eq_zero, eq_comm] using hp
end HasMean
namespace Cyclic
theorem expand {S : Type} [PartialOrder S] [Fintype S] (w : S → ℝ) :
    ∃ c : S → ℝ, ∀ s, ∑ t, (if s ≤ t then c t else 0) = w s := by
  let U (s : S) := Finset.univ.filter (s ≤ ·)
  let f : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun c s => ∑ t ∈ U s, c t
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero f]
    intro c h
    ext s
    induction s using WellFoundedGT.induction with
    | ind s ih =>
      have he : ∑ t ∈ U s, c t = 0 := congrFun h s
      rwa [Finset.sum_eq_single_of_mem s (by simp) (fun t ht hts =>
        ih t (lt_of_le_of_ne (Finset.mem_filter.mp ht).2 (Ne.symm hts)))] at he
  obtain ⟨c,hc⟩ := f.surjective_of_injective hi w
  exact ⟨c, fun s => by rw [← Finset.sum_filter]; exact congrFun hc s⟩
variable {G : Type} [Group G]
def emb (p : Nat.Primes) := Classical.ofNonempty (α := (qbar →+* Qpbar p))
def g (p : Nat.Primes) := (exists_geoFrob p.val).choose
def F (p : Nat.Primes) := resQ (emb p) (g p)
def twist (q : GQ →* G) (p : Nat.Primes) (x : G) := x⁻¹ * q (F p) * x
section
variable (K : IntermediateField ℚ ℂ) [NumberField K]
def embAt (p : Nat.Primes) (σ : GQ) := (emb p).comp σ.toRingHom
def v (p : Nat.Primes) (σ : GQ) := finPlace K (embAt p σ)
lemma mem (p : Nat.Primes) (σ : GQ) :
    v K p σ ∈ ones K p ↔ (v K p σ).f = 1 := by
  simp [ones, v]
lemma onto (p : Nat.Primes) (w : FinPlace K) (hw : w ∈ ones K p) :
    ∃ σ, v K p σ = w := by
  obtain ⟨ι,h⟩ := pPlace_surjective K p.val ⟨w,mem_pPlaces.mp (Finset.mem_filter.mp hw).1⟩
  obtain ⟨σ,rfl⟩ := exists_gq_comp (emb p) ι
  exact ⟨σ,congrArg Subtype.val h⟩
variable {K} {q : GQ →* G} {H : Subgroup G} (hK : GK K = H.comap q)
  {p : Nat.Primes} (hu : ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal K ι)
include hK hu
lemma criterion (σ : GQ) :
    v K p σ ∈ ones K p ↔ twist q p (q σ) ∈ H := by
  have hg : IsGeoFrob (g p) p.val := (exists_geoFrob p.val).choose_spec
  have he := hg.pow_mem_iff (hu (embAt p σ)) 1
  rw [pow_one, Nat.dvd_one, resDeg_eq_f] at he
  rw [mem, v, ← he, mem_localGal, hK, Subgroup.mem_comap, embAt, resQ_pre,
    map_mul, map_mul, map_inv]
  rfl
lemma fiber (σ τ : GQ) (hs : v K p σ ∈ ones K p) :
    v K p σ = v K p τ ↔ (q σ)⁻¹ * q τ ∈ H := by
  have htop : localGal K (embAt p σ) = ⊤ := by
    rw [← localField_eq_bot, localField_eq_bot_iff, FinPlace.deg]
    rw [(inertia_le_localGal_iff ..).mp (hu _), one_mul]
    exact (mem ..).mp hs
  rw [← map_inv, ← map_mul, ← Subgroup.mem_comap, ← hK, mem_GK, v, v, finPlace_eq_iff]
  constructor
  · intro h x hx
    obtain ⟨g,hg⟩ := h.exists_post_eq
    have hg' : g ∈ localGal K (embAt p σ) := htop ▸ trivial
    have he := hg x hx
    rw [← resQ_apply, (mem_GK K).mp ((mem_localGal ..).mp hg') x hx] at he
    change σ.symm (τ x) = x
    rw [← show σ x = τ x from (emb p).injective he, σ.symm_apply_apply]
  · intro h x hx
    change ‖emb p (σ x)‖ = ‖emb p (τ x)‖
    rw [← σ.apply_symm_apply (τ x), show σ.symm (τ x) = x from h x hx]
lemma sym_membership [Fintype G] (sur : Function.Surjective q) (a : ℝ) :
    (∑ x, if twist q p x ∈ H then a else 0) =
      (∑ x : G, if x ∈ H then a else 0) * (ones K p).card := by
  choose f hf using sur
  have ht x :
      (if twist q p x ∈ H then a else 0) =
        ∑ w ∈ ones K p, if w = v K p (f x) then a else 0 := by
    have h := criterion hK hu (f x)
    rw [hf] at h
    simp [h]
  simp_rw [ht]
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨σ,rfl⟩ := onto K p w hw
  simp_rw [fun x => fiber hK hu σ (f x) hw, hf]
  exact Equiv.sum_comp (Equiv.mulLeft (q σ)⁻¹) (fun x => if x ∈ H then a else 0)
end
variable [Fintype G] (q : GQ →* G)
def Good (f : G → ℝ) :=
  HasMean (fun p => ∑ x, f (twist q p x)) (∑ x, f x)
lemma good_sum {I : Type} [Fintype I] (f : I → G → ℝ) (h : ∀ i, Good q (f i)) :
    Good q (fun x => ∑ i, f i x) := by
  unfold Good
  rw [Finset.sum_comm]
  exact (HasMean.sum h).congr (Eventually.of_forall fun _ => Finset.sum_comm)
variable [Thesis.LTheory.{0}] (sur : Function.Surjective q) (lc : IsLocallyConstant q)
include sur lc
theorem good_subgroup (H : Subgroup G) (a : ℝ) :
    Good q (fun x => if x ∈ H then a else 0) := by
  obtain ⟨K,_,hK⟩ := exists_GK_eq (H.comap q) (lc H)
  have h := (hasMean_ones K).const_mul (∑ x : G, if x ∈ H then a else 0)
  rw [mul_one] at h
  refine h.congr ?_
  filter_upwards [eventually_inertia_le K] with p hu
  exact (sym_membership hK hu sur a).symm
theorem good_generated (w : Subgroup G → ℝ) :
    Good q (fun x => w (Subgroup.zpowers x)) := by
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨c,hc⟩ := expand w
  simp_rw [← hc, Subgroup.zpowers_le]
  exact good_sum _ _ (fun H => good_subgroup q sur lc H _)
theorem total :
    HasMean (fun _ => Fintype.card G) (Fintype.card G) := by
  simpa [Good] using good_generated q sur lc (fun _ => 1)
variable (Q : GQ → Prop)
  (hc : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
  (hw : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
include hc hw
theorem passing :
    HasMean (fun p => if Q (F p) then Fintype.card G else 0)
      ((q '' {σ | Q σ}).ncard) := by
  let W (H : Subgroup G) := ∃ σ, Q σ ∧ Subgroup.zpowers (q σ) = H
  let w (H) : ℝ := if W H then 1 else 0
  let f (x : G) := w (Subgroup.zpowers x)
  have resp (σ τ) (he : Subgroup.zpowers (q σ) = Subgroup.zpowers (q τ)) : Q σ ↔ Q τ := by
    obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr (Subgroup.zpowers_le.mp he.le)
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (Subgroup.zpowers_le.mp he.ge)
    exact hw σ τ m n hm.symm hn.symm
  have mf σ : f (q σ) = if Q σ then 1 else 0 := by
    have : W (Subgroup.zpowers (q σ)) ↔ Q σ :=
      ⟨by rintro ⟨_,h,e⟩; exact (resp _ _ e).mp h,
       fun h => ⟨σ,h,rfl⟩⟩
    simp [f, w, this]
  have mx x : f x = if x ∈ q '' {σ | Q σ} then 1 else 0 := by
    obtain ⟨σ,rfl⟩ := sur x
    have : q σ ∈ q '' {σ | Q σ} ↔ Q σ :=
      ⟨by rintro ⟨τ,h,e⟩; exact (resp τ σ (by rw [e])).mp h,
       fun h => ⟨σ,h,rfl⟩⟩
    rw [mf, this]
  have eq : ∑ x, f x = (q '' {σ | Q σ}).ncard := by
    simp_rw [mx]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card]
    congr 2
    ext
    simp
  have mt (p x) : f (twist q p x) = if Q (F p) then 1 else 0 := by
    obtain ⟨τ,rfl⟩ := sur x
    rw [show twist q p (q τ) = q (τ⁻¹ * F p * τ⁻¹⁻¹) by simp [twist],
      mf, hc]
  rw [← eq]
  refine HasMean.congr (good_generated q sur lc w) (Eventually.of_forall fun p => ?_)
  change ∑ x, f (twist q p x) = _
  simp_rw [mt]
  split <;> simp
theorem equidistribution (P : Nat.Primes → Prop)
    (hp : ∀ᶠ p : Nat.Primes in cofinite, P p ↔ Q (F p)) :
    Tendsto (fun n : ℕ =>
      ({p : Nat.Primes | p.val ≤ n ∧ P p}.ncard : ℝ) /
      {p : Nat.Primes | p.val ≤ n}.ncard)
      atTop (𝓝 ((q '' {σ | Q σ}).ncard / (Fintype.card G : ℝ))) := by
  have hp' : HasMean (fun p => if P p then Fintype.card G else 0)
      ((q '' {σ | Q σ}).ncard) :=
    (passing q sur lc Q hc hw).congr (hp.mono (by intro p he; simp only [he]))
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  refine (Tendsto.div hp' (total q sur lc) hn).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn'
  have hp : (1 : ℝ) < n := by exact_mod_cast hn'
  have hl : Real.log n / n ≠ 0 :=
    div_ne_zero (Real.log_pos hp).ne' (zero_lt_one.trans hp).ne'
  rw [show {p : Nat.Primes | p.val ≤ n} = primes n by ext; simp [mem_primes],
    show {p : Nat.Primes | p.val ≤ n ∧ P p} = (primes n).filter P by ext; simp [mem_primes],
    Set.ncard_coe_finset, Set.ncard_coe_finset, Pi.div_apply, mul_div_mul_left _ _ hl,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_div_mul_right _ _ hn]
end Cyclic
theorem CyclicChebotarev.of_hypotheses : Thesis.LTheory.{0} → CyclicChebotarev := by
  intro _ G _ _ q lc Q hc hw P hp
  let := Fintype.ofFinite q.range
  have den : (Set.range q).ncard = Fintype.card q.range := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    rfl
  have num : (q '' {σ | Q σ}).ncard = (q.rangeRestrict '' {σ | Q σ}).ncard := by
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun x => x ∈ q.range)),
      Set.image_image]
    rfl
  rw [num, den]
  refine Cyclic.equidistribution q.rangeRestrict q.rangeRestrict_surjective ?_ Q hc ?_ P ?_
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro σ
    obtain ⟨U, ho, hσ, hf⟩ := (IsLocallyConstant.iff_exists_open _).mp lc σ
    exact ⟨U, ho, hσ, fun τ ht => Subtype.ext (hf τ ht)⟩
  · intro σ τ m n hm hn
    exact hw σ τ m n (congrArg Subtype.val hm) (congrArg Subtype.val hn)
  · exact hp.mono fun p h =>
      h (Cyclic.emb p) (Cyclic.g p) (exists_geoFrob p.val).choose_spec
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Rankin.Petersson ===
section
noncomputable section
open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane
namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin
open scoped ModularForm
open MeasureTheory
structure SiegelDomain (Γ : Subgroup SL(2, ℤ)) where
  carrier : Set ℍ
  measurableSet : MeasurableSet carrier
  unique : ∀ z : ℍ, ∃! g : Γ, (g : SL(2, ℤ)) • z ∈ carrier
  covered : ∃ S : Finset SL(2, ℤ),
    carrier ⊆ ⋃ g ∈ S, (fun z : ℍ => g • z) '' ModularGroup.fd
  finite : volume carrier < ⊤
  pos : 0 < volume.real carrier
class DomainSpec : Prop where
  nonempty (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {M : ℕ} (hM : 5 ≤ M)
    (h : Γ ≤ Gamma1 M) : Nonempty (SiegelDomain Γ)
structure BoundedAutomorphic (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  bounded : ∃ C : ℝ, ∀ z : ℍ, ‖f z‖ * z.im ≤ C
  invariant : ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧ ∀ g ∈ Γ, f ∣[(2:ℤ)] g = f
class BoundedSpec : Prop where
  zero : BoundedAutomorphic 0
  add {f g} : BoundedAutomorphic f → BoundedAutomorphic g → BoundedAutomorphic (f + g)
  smul {f} (c : ℂ) : BoundedAutomorphic f → BoundedAutomorphic (c • f)
  slash {f} (g : GL (Fin 2) ℚ) :
    BoundedAutomorphic f → BoundedAutomorphic (f ∣[(2:ℤ)] ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) g))
  cusp {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ 2) :
    BoundedAutomorphic f
def ExtendsMean (L : (ℍ → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (F : SiegelDomain Γ)
    (h : ℍ → ℂ), Continuous h → (∃ C, ∀ z, ‖h z‖ ≤ C) →
    (∀ g ∈ Γ, ∀ z, h (g • z) = h z) →
    L h = (∫ z in F.carrier, h z) / volume.real F.carrier
def complexMean : (ℍ → ℂ) →ₗ[ℂ] ℂ := Classical.epsilon ExtendsMean
def symmetricMean : (ℍ → ℂ) →ₗ[ℂ] ℂ where
  toFun h := (complexMean h + conj (complexMean (star h))) / 2
  map_add' f g := by simp; ring
  map_smul' c f := by simp; ring
lemma symmetricMean_star (h : ℍ → ℂ) : symmetricMean (star h) = conj (symmetricMean h) := by
  simp [symmetricMean, add_comm, map_ofNat]
def petr : (ℍ → ℂ) →ₗ⋆[ℂ] (ℍ → ℂ) →ₗ[ℂ] ℂ := by
  refine LinearMap.mk₂'ₛₗ _ _ (fun f g => symmetricMean (petersson 2 f g)) ?_ ?_ ?_ ?_
  all_goals
    intros
    first | rw [← map_add] | rw [← map_smul]
    apply congrArg
    ext z : 1
    simp [petersson]
    ring
lemma petr_apply (f g : ℍ → ℂ) : petr f g = symmetricMean (petersson 2 f g) := rfl
lemma conj_petr (f g : ℍ → ℂ) : conj (petr f g) = petr g f := by
  rw [petr_apply, ← symmetricMean_star, petr_apply]
  apply congrArg
  exact funext fun _ => (petersson_symm ..).symm
open scoped ComplexOrder in
class PetrSpec : Prop where
  extendsMean : ExtendsMean symmetricMean
  pos {f} : BoundedAutomorphic f → f ≠ 0 → 0 < petr f f
  nonneg {f} : BoundedAutomorphic f → 0 ≤ petr f f
  slash {f g} : BoundedAutomorphic f → BoundedAutomorphic g →
    ∀ A : GL (Fin 2) ℚ, petr (f ∣[(2:ℤ)] ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) A)) (g ∣[(2:ℤ)] ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) A)) =
      σ ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) A) (petr f g)
  cusp_eq {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex]
      (h : H ≤ Γ) (F : SiegelDomain H) (f g : CuspForm Γ 2) :
    IntegrableOn (petersson 2 f g) F.carrier ∧
    petr f g = (∫ z in F.carrier, petersson 2 f g z) / volume.real F.carrier
end OAI.NumberTheory.Transcendence.MixedTate.Rankin
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain ===
section
noncomputable section
open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane
namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin
open MeasureTheory Set
open scoped NNReal Pointwise
section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℍ}
private abbrev wt (z : ℍ) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2
private lemma wt_measurable : Measurable wt :=
  have h : Measurable (fun z : ℍ => NNReal.mk z.im z.im_pos.le) :=
    (continuous_im.subtype_mk _).measurable
  (measurable_const.div h).pow_const 2
private lemma wt_cancel (z : ℍ) (a : E) : wt z • z.im ^ 2 • a = a := by
  rw [NNReal.smul_def, smul_smul]
  simp [wt, z.im_ne_zero]
lemma coe_preserving (s : Set ℍ) : MeasurePreserving UpperHalfPlane.coe
    ((volume.comap UpperHalfPlane.coe).restrict s)
    (volume.restrict (UpperHalfPlane.coe '' s)) := by
  have h : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
  simpa only [Measure.restrict_restrict' measurableEmbedding_coe.measurableSet_range,
      inter_eq_self_of_subset_left (image_subset_range ..)] using
    h.restrict_image_emb measurableEmbedding_coe s
lemma coe_integrableOn_iff (hs : MeasurableSet s) (f : ℂ → E) :
    IntegrableOn (fun z : ℍ => z.im ^ 2 • f z) s ↔ IntegrableOn f (UpperHalfPlane.coe '' s) := by
  rw [IntegrableOn, volume_def, restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul wt_measurable]
  simp_rw [wt_cancel]
  exact (coe_preserving s).integrable_comp_emb measurableEmbedding_coe
lemma coe_setIntegral (hs : MeasurableSet s) (f : ℂ → E) :
    ∫ z : ℍ in s, z.im ^ 2 • f z = ∫ z in UpperHalfPlane.coe '' s, f z := by
  rw [volume_def, restrict_withDensity hs,
    integral_withDensity_eq_integral_smul wt_measurable]
  simp_rw [wt_cancel]
  exact (coe_preserving s).integral_comp measurableEmbedding_coe f
def xy (z : ℍ) : ℝ × ℝ := (z.re, z.im)
lemma xy_integrableOn_iff (hs : MeasurableSet s) (f : ℝ × ℝ → E) :
    IntegrableOn (fun z : ℍ => z.im ^ 2 • f (xy z)) s ↔ IntegrableOn f (xy '' s) := by
  refine (coe_integrableOn_iff hs (f ∘ Complex.measurableEquivRealProd)).trans ?_
  have h := Complex.measurableEquivRealProd.measurableEmbedding
  have mp := Complex.volume_preserving_equiv_real_prod.restrict_image_emb h (UpperHalfPlane.coe '' s)
  rw [image_image] at mp
  exact mp.integrable_comp_emb h
lemma xy_setIntegral (hs : MeasurableSet s) (f : ℝ × ℝ → E) :
    ∫ z : ℍ in s, z.im ^ 2 • f (xy z) = ∫ p in xy '' s, f p := by
  refine (coe_setIntegral hs (f ∘ Complex.measurableEquivRealProd)).trans ?_
  have h := Complex.measurableEquivRealProd.measurableEmbedding
  have mp := Complex.volume_preserving_equiv_real_prod.restrict_image_emb h (UpperHalfPlane.coe '' s)
  rw [image_image] at mp
  exact mp.integral_comp h f
end Coordinates
open ModularGroup
lemma volume_fd_lt_top : volume fd < ⊤ := by
  have sy : xy '' fd ⊆ Icc (-1/2) (1/2) ×ˢ Ioi (1/2) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,?_⟩
    · rw [neg_div]
      exact abs_le.mp hz.2
    · change 1/2 < z.im
      nlinarith [three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]
  have hy : IntegrableOn (fun y : ℝ => (y^2)⁻¹) (Ioi (1/2)) := by
    simpa only [Real.rpow_intCast, zpow_neg, zpow_ofNat] using
      integrableOn_Ioi_rpow_of_lt (a := ↑(-2:ℤ)) (c := 1/2) (by norm_num) (by norm_num)
  have h : IntegrableOn (fun p : ℝ × ℝ => (p.2^2)⁻¹) (Icc (-1/2) (1/2) ×ˢ Ioi (1/2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hy.comp_snd _
  have := (xy_integrableOn_iff isClosed_fd.measurableSet _).mpr (h.mono_set sy)
  simpa [xy, mul_inv_cancel₀, im_ne_zero, integrableOn_const] using this
scoped instance : (volume : Measure ℍ).IsOpenPosMeasure := by
  have : (volume.comap UpperHalfPlane.coe).IsOpenPosMeasure := by
    refine ⟨fun U hU hn => ?_⟩
    rw [measurableEmbedding_coe.comap_apply]
    exact ((isOpenEmbedding_coe.isOpenMap _ hU).measure_pos volume (hn.image _)).ne'
  have h : volume.comap UpperHalfPlane.coe ≪ volume := by
    refine withDensity_absolutelyContinuous' wt_measurable.coe_nnreal_ennreal.aemeasurable
      (.of_forall fun z => ?_)
    have t : NNReal.mk z.im z.im_pos.le ≠ 0 := NNReal.ne_iff.mp z.im_ne_zero
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero t))
  exact h.isOpenPosMeasure
scoped instance : SMulInvariantMeasure SL(2, ℤ) ℍ volume :=
  ⟨fun g _ hs =>
    SMulInvariantMeasure.measure_preimage_smul (g : GL (Fin 2) ℝ) hs⟩
scoped instance : ContinuousConstSMul SL(2, ℤ) ℍ :=
  ⟨fun g => continuous_const_smul (g : GL (Fin 2) ℝ)⟩
scoped instance : Countable SL(2, ℤ) := by
  unfold Matrix.SpecialLinearGroup Matrix
  infer_instance
lemma exact_tile (G X : Type*) [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] [T2Space X]
    [LocallyCompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] (free : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (s : Set X) (hs : MeasurableSet s) (meet : ∀ x : X, ∃ g : G, g • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x : X, ∃! g : G, g • x ∈ t := by
  classical
  choose U hU drop using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G (T := X)
  obtain ⟨a, cover⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let v n := s ∩ interior (U (a n))
  have mv (n) : MeasurableSet (v n) := hs.inter isOpen_interior.measurableSet
  refine ⟨⋃ n, v n \ (⋃ m < n, ⋃ g : G, (g • ·) ⁻¹' v m),
    iUnion_subset fun _ _ h => h.1.1, ?_, ?_⟩
  · exact .iUnion fun n => (mv n).diff (.iUnion fun m => .iUnion fun _ =>
      .iUnion fun g => (mv m).preimage (measurable_const_smul g))
  intro x
  have h : ∃ n, ∃ g : G, g • x ∈ v n := by
    obtain ⟨g,hg⟩ := meet x
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover (mem_univ (g • x)))
    exact ⟨n,g,hg,hn⟩
  obtain ⟨g,hg⟩ := Nat.find_spec h
  refine ⟨g, mem_iUnion.mpr ⟨_, hg, ?_⟩, ?_⟩
  · simp only [mem_iUnion, mem_preimage, not_exists]
    intro m hm k hk
    exact Nat.find_min h hm ⟨k*g, mul_smul k g x ▸ hk⟩
  · intro g' hg'
    obtain ⟨m,hm,hno⟩ := mem_iUnion.mp hg'
    have hle : Nat.find h ≤ m := Nat.find_min' h ⟨_, hm⟩
    rcases hle.eq_or_lt with rfl|hlt
    · have he := free (g' * g⁻¹) _ (drop (a (Nat.find h)) _
        ⟨_, ⟨_, interior_subset hg.2, by simp [mul_smul]⟩, interior_subset hm.2⟩)
      exact mul_inv_eq_one.mp he
    · refine (hno (mem_iUnion₂.mpr ⟨_, hlt, mem_iUnion.mpr ⟨g * g'⁻¹, ?_⟩⟩)).elim
      simpa only [mem_preimage, mul_smul, inv_smul_smul] using hg
lemma sl_mul_denom (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) * denom g z = g 0 0 * z + g 0 1 := by
  rw [← eq_div_iff (denom_ne_zero g z), denom_apply, coe_specialLinearGroup_apply]
  simp
lemma gamma1_free {M : ℕ} (hM : 5 ≤ M) {g : SL(2, ℤ)} (hg : g ∈ Gamma1 M)
    {z : ℍ} (hz : g • z = z) : g = 1 := by
  let j := denom g z
  have ji : j.im = g 1 0 * z.im := by simp [j, denom_apply]
  have jr : j.re = g 1 0 * z.re + g 1 1 := by simp [j, denom_apply]
  have jn : Complex.normSq j = 1 := by
    have := ModularGroup.im_smul_eq_div_normSq g z
    rw [hz, eq_div_iff (Complex.normSq_pos.mpr (denom_ne_zero g z)).ne'] at this
    exact mul_left_cancel₀ z.im_ne_zero (this.trans (mul_one _).symm)
  let t := g 0 0 + g 1 1
  have hf := sl_mul_denom g z
  rw [hz] at hf
  have ht : (t : ℝ) = 2*j.re := by
    have hi : z.re * j.im + z.im * j.re = g 0 0 * z.im := by
      simpa using congrArg Complex.im hf
    rw [ji,jr] at hi
    rw [jr, show t = g 0 0 + g 1 1 from rfl, Int.cast_add]
    apply mul_left_cancel₀ z.im_ne_zero
    linear_combination -hi
  rw [Complex.normSq_apply] at jn
  have ht2 : t = 2 := by
    have h1 : -2 ≤ t := by exact_mod_cast show (-2 : ℝ) ≤ t from by nlinarith only [jn,ht]
    have h2 : t ≤ 2 := by exact_mod_cast show (t : ℝ) ≤ 2 from by nlinarith only [jn,ht]
    have hd : (M : ℤ) ∣ 2 - t := by
      obtain ⟨ha,hb,-⟩ := (Gamma1_mem M g).mp hg
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      simp [t, ha, hb]; ring
    by_contra hne
    have := Int.le_of_dvd (show 0 < 2-t by omega) hd
    omega
  rw [ht2, Int.cast_ofNat] at ht
  have hc' : j.im = 0 := by rw [show j.re = 1 by linarith] at jn; nlinarith
  have c : g 1 0 = 0 := by simpa [ji,z.im_ne_zero] using hc'
  rw [jr,c] at ht
  have d : g 1 1 = 1 := by
    exact_mod_cast show (g 1 1 : ℝ) = 1 from by push_cast at ht; linarith
  have a : g 0 0 = 1 := by unfold t at ht2; omega
  have b : g 0 1 = 0 := by simpa [denom_apply, c,d,a] using hf.symm
  ext i k
  fin_cases i <;> fin_cases k <;> assumption
open Matrix
scoped instance : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  have h : ProperlyDiscontinuousSMul 𝒮ℒ ℍ := inferInstance
  rw [Subgroup.properlyDiscontinuousSMul_iff] at h
  constructor
  intro K L hK hL
  have hi := SpecialLinearGroup.mapGL_injective (n := Fin 2) (R := ℤ) (S := ℝ)
  exact ((h hK hL).preimage hi.injOn).subset fun g hg => ⟨⟨_,rfl⟩, hg⟩
scoped instance (Γ : Subgroup SL(2, ℤ)) : ContinuousConstSMul Γ ℍ :=
  ⟨fun g => continuous_const_smul (g : SL(2, ℤ))⟩
lemma SiegelDomain.fundamental {Γ : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ) :
    IsFundamentalDomain Γ F.carrier volume :=
  .mk' F.measurableSet.nullMeasurableSet F.unique
theorem exists_domain (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (free : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → g = 1) : Nonempty (SiegelDomain Γ) := by
  classical
  let S := Set.range (fun q : SL(2, ℤ) ⧸ Γ => q.out⁻¹)
  have hs : S.Finite := finite_range _
  let U := ⋃ g ∈ hs.toFinset, g • fd
  have meet (z : ℍ) : ∃ g : Γ, g • z ∈ U := by
    obtain ⟨g,hg⟩ := exists_smul_mem_fd z
    let q : SL(2, ℤ) ⧸ Γ := g
    refine ⟨⟨q.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq q)⟩, ?_⟩
    exact mem_iUnion₂.mpr ⟨_, hs.mem_toFinset.mpr ⟨q,rfl⟩, _, hg, (mul_smul ..).symm⟩
  have mU : MeasurableSet U :=
    .iUnion fun g => .iUnion fun _ => isClosed_fd.measurableSet.const_smul g
  obtain ⟨t,ht,mt,ut⟩ := exact_tile Γ ℍ
    (fun g z e => Subtype.ext (free g g.property z e)) U mU meet
  have fin : volume t < ⊤ := by
    apply (measure_mono ht).trans_lt
    exact measure_biUnion_lt_top hs.toFinset.finite_toSet
      fun g _ => (measure_smul volume g fd).trans_lt volume_fd_lt_top
  have fund : IsFundamentalDomain Γ t volume := .mk' mt.nullMeasurableSet ut
  exact ⟨t, mt, ut, ⟨_, ht⟩, fin,
    ENNReal.toReal_pos (fund.measure_ne_zero (NeZero.ne _)) fin.ne⟩
theorem domainSpec : DomainSpec where
  nonempty Γ _ _ hM h := exists_domain Γ fun _ hg _ hz => gamma1_free hM (h hg) hz
section Unfolding
theorem unfold_tile
    (H : Subgroup SL(2, ℤ)) {s t : Set ℍ} (hs : MeasurableSet s)
    (ht : IsFundamentalDomain H t volume)
    {ι : Type*} [Countable ι] (g : ι → SL(2, ℤ))
    (tile : ∀ z : ℍ, ∃! p : ι × H, (g p.1)⁻¹ • (p.2 • z) ∈ s)
    (f : ℍ → ℂ) (inv : ∀ h : H, ∀ z, f (h • z) = f z)
    (hi : ∀ i, IntegrableOn (fun z => f (g i • z)) s)
    (hsum : Summable (fun i => ∫ z in s, ‖f (g i • z)‖)) :
    IntegrableOn f t ∧ HasSum (fun i => ∫ z in s, f (g i • z)) (∫ z in t, f z) := by
  let S i := g i • s
  have em (i z) : z ∈ S i ↔ (g i)⁻¹ • z ∈ s := by
    unfold S
    rw [← mem_inv_smul_set_iff, inv_inv]
  have ms (i) : MeasurableSet (S i) := hs.const_smul _
  have dj : Pairwise (Function.onFun Disjoint S) := by
    refine fun i j hij => disjoint_left.mpr fun z hi hj => hij ?_
    have e : (i, (1:H)) = (j,1) := (tile z).unique
      (by simpa only [one_smul, ← em])
      (by simpa only [one_smul, ← em])
    exact congr_arg Prod.fst e
  have hf : IsFundamentalDomain H (⋃ i, S i) volume := by
    refine .mk' (MeasurableSet.iUnion ms).nullMeasurableSet (fun z => ?_)
    obtain ⟨⟨i,h⟩,he,hu⟩ := tile z
    refine ⟨h, mem_iUnion.mpr ⟨_, (em ..).mpr he⟩, fun h' hh => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact congr_arg Prod.snd (hu (j,h') ((em ..).mp hj))
  have mp (i) := (measurePreserving_smul (g i) volume).restrict_image_emb
    (measurableEmbedding_const_smul _) s
  have hfint : IntegrableOn f (⋃ i, S i) := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · exact fun i => ((mp i).integrable_comp_emb (measurableEmbedding_const_smul _)).mp (hi i)
    · exact hsum.congr fun i =>
        (mp i).integral_comp (measurableEmbedding_const_smul _) (fun z => ‖f z‖)
  refine ⟨(hf.integrableOn_iff ht inv).mp hfint, ?_⟩
  rw [ht.setIntegral_eq hf inv]
  exact (hasSum_integral_iUnion ms dj hfint).congr_fun fun i =>
    (mp i).integral_comp (measurableEmbedding_const_smul _) f
theorem tile_criterion {Γ H : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ)
    {ι : Type*} (g : ι → SL(2, ℤ)) (a : SL(2, ℤ))
    (close : ∀ i, ∀ h ∈ H, (g i)⁻¹ * h * a ∈ Γ)
    (cosets : ∀ b ∈ Γ, ∃! i, g i * b * a⁻¹ ∈ H)
    (z : ℍ) : ∃! p : ι × H, (g p.1)⁻¹ • (p.2 • z) ∈ F.carrier := by
  obtain ⟨⟨b,hb⟩,hbz,hub⟩ := F.unique (a⁻¹ • z)
  obtain ⟨i,hi,hui⟩ := cosets b hb
  refine ⟨(i, ⟨_, hi⟩), ?_, ?_⟩
  · change (g i)⁻¹ • ((g i * b * a⁻¹) • z) ∈ _
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact hbz
  · rintro ⟨j, h, hh⟩ hj
    have be : (g j)⁻¹ * h * a = b := by
      refine congr_arg Subtype.val (hub ⟨_, close j h hh⟩ ?_)
      change ((g j)⁻¹ * h * a) • _ ∈ _
      rw [mul_smul, smul_inv_smul, mul_smul]
      exact hj
    have he : g j * b * a⁻¹ = h := by rw [← be]; group
    have ji := hui j (show g j * b * a⁻¹ ∈ H from he.symm ▸ hh)
    subst j
    exact Prod.ext rfl (Subtype.ext he.symm)
end Unfolding
namespace SiegelDomain
variable {Γ H : Subgroup SL(2, ℤ)}
theorem integral_subgroup [H.FiniteIndex] (h : H ≤ Γ) (F : SiegelDomain Γ) (T : SiegelDomain H)
    (f : ℍ → ℂ) (inv : ∀ g ∈ Γ, ∀ z, f (g • z) = f z) (hint : IntegrableOn f F.carrier) :
    IntegrableOn f T.carrier ∧
    (∫ z in T.carrier, f z) = H.relIndex Γ * (∫ z in F.carrier, f z) := by
  let g (q : Γ ⧸ H.subgroupOf Γ) : SL(2, ℤ) := (q.out : Γ)⁻¹
  have hg (q) : g q ∈ Γ := q.out.property |> Γ.inv_mem
  have u := unfold_tile H F.measurableSet T.fundamental g
    (tile_criterion F g 1 (by
      intro q x hx; rw [mul_one]; exact Γ.mul_mem (Γ.inv_mem (hg q)) (h hx)) (by
      intro b hb; simp only [inv_one, mul_one]
      let q : Γ ⧸ H.subgroupOf Γ := (⟨b,hb⟩ : Γ)
      refine ⟨q, ?_, fun r hr => ?_⟩
      · exact show q.out⁻¹ * ⟨b,hb⟩ ∈ H.subgroupOf Γ from QuotientGroup.eq.mp (Quotient.out_eq q)
      exact (Quotient.out_eq r).symm.trans (QuotientGroup.eq.mpr hr)))
    f (fun x => inv x (h x.property))
  simp_rw [fun q => inv (g q) (hg q)] at u
  let := Fintype.ofFinite (Γ ⧸ H.subgroupOf Γ)
  obtain ⟨ht,sum⟩ := u (fun _ => hint) (hasSum_fintype _).summable
  exact ⟨ht, by simpa [tsum_const, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index]
    using sum.tsum_eq.symm⟩
instance (F : SiegelDomain Γ) : IsFiniteMeasure (volume.restrict F.carrier) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact F.finite⟩
theorem average_subgroup [H.FiniteIndex] (h : H ≤ Γ) (F : SiegelDomain Γ) (T : SiegelDomain H)
    (f : ℍ → ℂ) (inv : ∀ g ∈ Γ, ∀ z, f (g • z) = f z) (hint : IntegrableOn f F.carrier) :
    (∫ z in T.carrier, f z) / volume.real T.carrier =
      (∫ z in F.carrier, f z) / volume.real F.carrier := by
  have e := (F.integral_subgroup h T (fun _ => 1) (fun _ _ _ => rfl)
    (integrable_const _)).2
  simp only [setIntegral_const, Complex.real_smul, mul_one] at e
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr T.pos.ne')
      (Complex.ofReal_ne_zero.mpr F.pos.ne'),
    e, (F.integral_subgroup h T f inv hint).2]
  ring
end SiegelDomain
section Mean
theorem exists_refinement (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∃ H ≤ Γ, H.FiniteIndex ∧ Nonempty (SiegelDomain H) := by
  let := domainSpec
  exact ⟨Γ ⊓ Gamma1 5, inf_le_left, inferInstance, DomainSpec.nonempty _ le_rfl inf_le_right⟩
private def MeanGraph (f : ℍ → ℂ) (a : ℂ) : Prop :=
  ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧
    ∀ H : Subgroup SL(2, ℤ), ∀ [H.FiniteIndex], H ≤ Γ → ∀ T : SiegelDomain H,
      IntegrableOn f T.carrier ∧ (∫ z in T.carrier, f z) / volume.real T.carrier = a
private lemma MeanGraph.add {f g a b} (h : MeanGraph f a) (k : MeanGraph g b) :
    MeanGraph (f+g) (a+b) := by
  obtain ⟨Γ,i,h⟩ := h
  obtain ⟨Γ',i',k⟩ := k
  refine ⟨Γ ⊓ Γ', inferInstance, fun H _ l T => ?_⟩
  obtain ⟨hf,rfl⟩ := h H (l.trans inf_le_left) T
  obtain ⟨hg,rfl⟩ := k H (l.trans inf_le_right) T
  exact ⟨hf.add hg, by rw [integral_add' hf hg, add_div]⟩
private lemma MeanGraph.smul {f a} (c : ℂ) (h : MeanGraph f a) : MeanGraph (c • f) (c • a) := by
  obtain ⟨Γ,i,h⟩ := h
  refine ⟨Γ,i,fun H _ l T => ?_⟩
  obtain ⟨hf,rfl⟩ := h H l T
  exact ⟨hf.smul c, by simp [integral_const_mul, mul_div_assoc]⟩
private lemma MeanGraph.unique {f a b} (h : MeanGraph f a) (k : MeanGraph f b) : a = b := by
  obtain ⟨Γ,i,h⟩ := h
  obtain ⟨Γ',i',k⟩ := k
  obtain ⟨H,l,j,⟨T⟩⟩ := exists_refinement (Γ ⊓ Γ')
  exact (h H (l.trans inf_le_left) T).2.symm.trans (k H (l.trans inf_le_right) T).2
lemma complexMean_spec : ExtendsMean complexMean := by
  apply Classical.epsilon_spec
  let P : Submodule ℂ (ℍ → ℂ) := {
    carrier := {f | ∃ a, MeanGraph f a}
    zero_mem' := ⟨0, ⊤, inferInstance, fun _ _ _ _ => by simp [IntegrableOn]⟩
    add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, MeanGraph.add h k⟩
    smul_mem' := by rintro c _ ⟨_,h⟩; exact ⟨_, MeanGraph.smul c h⟩ }
  choose L h using (fun f : P => show ∃ a, MeanGraph f a from f.property)
  let l : P →ₗ[ℂ] ℂ := ⟨⟨L, fun f g => (h _).unique ((h f).add (h g))⟩,
    fun c f => (h _).unique ((h f).smul c)⟩
  obtain ⟨A,e⟩ := l.exists_extend
  refine ⟨A, ?_⟩
  rintro Γ _ F f hf ⟨C,hC⟩ hi
  have hint : IntegrableOn f F.carrier :=
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hv : MeanGraph f ((∫ z in F.carrier, f z) / volume.real F.carrier) :=
    ⟨Γ, inferInstance, fun _ _ le T =>
      ⟨(F.integral_subgroup le T f hi hint).1, F.average_subgroup le T f hi hint⟩⟩
  exact (LinearMap.congr_fun e ⟨f,_,hv⟩).trans ((h _).unique hv)
lemma symmetricMean_spec : ExtendsMean symmetricMean := by
  intro Γ _ F f hf hb hi
  have hc := complexMean_spec Γ F f hf hb hi
  have hc' := complexMean_spec Γ F (star f) hf.star (by simpa) (fun g hg z => congrArg star (hi g hg z))
  simp only [symmetricMean, LinearMap.coe_mk, AddHom.coe_mk, hc,hc', map_div₀,
    ← integral_conj, Pi.star_apply, Complex.conj_ofReal, Complex.star_def,
    starRingEnd_self_apply]
  ring
end Mean
section Conjugate
lemma index_conjGL (A : GL (Fin 2) ℚ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    (conjGL Γ ((GeneralLinearGroup.map (Rat.castHom ℝ)) A)).FiniteIndex := by
  have h := Subgroup.IsArithmetic.conj (Γ : Subgroup (GL (Fin 2) ℝ)) A⁻¹
  rw [map_inv] at h
  exact Subgroup.IsArithmetic.finiteIndex_comap _
private lemma conj_domain {A : (GL (Fin 2) ℝ)} {Γ Δ : Subgroup SL(2, ℤ)}
    (F : SiegelDomain (Γ ⊓ conjGL Δ A)) :
    IsFundamentalDomain (↥(Δ ⊓ conjGL Γ A⁻¹)) (A • F.carrier) volume := by
  refine .mk' (F.measurableSet.const_smul A).nullMeasurableSet (fun z => ?_)
  obtain ⟨⟨x,hx⟩,hxz,hu⟩ := F.unique (A⁻¹ • z)
  obtain ⟨y,hy,e⟩ := mem_conjGL.mp hx.2
  have hy' : y ∈ conjGL Γ A⁻¹ :=
    mem_conjGL.mpr ⟨x,hx.1,by rw [e]; group⟩
  refine ⟨⟨y,hy,hy'⟩, ⟨_,hxz, ?_⟩, ?_⟩
  · change A • ((x : (GL (Fin 2) ℝ)) • _) = (y : (GL (Fin 2) ℝ)) • z
    rw [e,mul_smul,mul_smul]
  rintro ⟨y',hy'⟩ ⟨w,hw,ew⟩
  change A • w = (y' : (GL (Fin 2) ℝ)) • z at ew
  obtain ⟨x',hx',e'⟩ := mem_conjGL.mp hy'.2
  have e'' : (y' : (GL (Fin 2) ℝ)) = A * x' * A⁻¹ := by rw [e']; group
  have xx : x' = x := by
    refine congr_arg Subtype.val (hu ⟨x',hx', mem_conjGL.mpr ⟨_,hy'.1,e''⟩⟩ ?_)
    change (x' : (GL (Fin 2) ℝ)) • (A⁻¹ • z) ∈ F.carrier
    rw [e', mul_smul, inv_smul_smul, mul_smul, ← ew, inv_smul_smul]
    exact hw
  apply Subtype.ext
  exact SpecialLinearGroup.mapGL_injective (S := ℝ) (e''.trans (xx.symm ▸ e.symm))
lemma symmetricMean_comp (a : GL (Fin 2) ℚ) (G : Subgroup SL(2, ℤ)) [G.FiniteIndex]
    (f : ℍ → ℂ) (hc : Continuous f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (inv : ∀ g ∈ G, ∀ z, f (g • z) = f z) :
    symmetricMean (fun z => f ((GeneralLinearGroup.map (Rat.castHom ℝ)) a • z)) = symmetricMean f := by
  let A := (GeneralLinearGroup.map (Rat.castHom ℝ)) a
  let Γ := Gamma1 5
  let Δ := Γ ⊓ G
  let H := Γ ⊓ conjGL Δ A
  let K := Δ ⊓ conjGL Γ A⁻¹
  have : (conjGL Δ A).FiniteIndex := index_conjGL a Δ
  have : (conjGL Γ A⁻¹).FiniteIndex := by
    simpa only [map_inv] using index_conjGL a⁻¹ Γ
  let := domainSpec
  obtain ⟨F⟩ := DomainSpec.nonempty H le_rfl inf_le_left
  obtain ⟨T⟩ := DomainSpec.nonempty K le_rfl (inf_le_left.trans inf_le_left)
  have invK : ∀ g ∈ K, ∀ z, f (g • z) = f z := fun _ hg => inv _ hg.1.2
  have invH : ∀ g ∈ H, ∀ z, f (A • (g • z)) = f (A • z) := by
    intro g hg z
    obtain ⟨y,hy,e⟩ := mem_conjGL.mp hg.2
    convert inv y hy.2 (A • z) using 2
    change A • ((g : (GL (Fin 2) ℝ)) • z) = (y : (GL (Fin 2) ℝ)) • (A • z)
    rw [e,mul_smul,inv_smul_smul,mul_smul]
  obtain ⟨C,hC⟩ := hb
  rw [symmetricMean_spec K T f hc ⟨_,hC⟩ invK,
      symmetricMean_spec H F (fun z => f (A • z)) (hc.comp (continuous_const_smul _))
        ⟨C,fun _ => hC _⟩ invH]
  have ht : IsFundamentalDomain K (A • F.carrier) volume := conj_domain F
  have mp := (measurePreserving_smul A volume).restrict_image_emb
    (measurableEmbedding_const_smul _) F.carrier
  rw [T.fundamental.setIntegral_eq ht (fun g => invK _ g.property)]
  unfold Measure.real
  rw [T.fundamental.measure_eq ht,measure_smul]
  exact congrArg (· / _) (mp.integral_comp (measurableEmbedding_const_smul _) f)
end Conjugate
open ModularForm
lemma petersson_two_norm (f g : ℍ → ℂ) (z : ℍ) :
    ‖petersson 2 f g z‖ = ‖f z‖ * z.im * (‖g z‖ * z.im) := by
  simp [petersson, zpow_ofNat, abs_of_pos z.im_pos]
  ring
lemma petersson_two_self (f : ℍ → ℂ) (z : ℍ) :
    petersson 2 f f z = (((‖f z‖ * z.im)^2 : ℝ) : ℂ) := by
  simp [petersson, zpow_ofNat, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, mul_pow]
lemma slash_two_norm (f : ℍ → ℂ) (a : (GL (Fin 2) ℝ)) (z : ℍ) :
    ‖(f ∣[(2:ℤ)] a) z‖ * z.im = ‖f (a • z)‖ * (a • z).im := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), sq, sq, ← petersson_two_norm, petersson_slash]
  simp [petersson_two_norm]
lemma slash_two_cont {f : ℍ → ℂ} (hf : Continuous f) (a : (GL (Fin 2) ℝ)) :
    Continuous (f ∣[(2:ℤ)] a) := by
  change Continuous (fun z => (f ∣[(2:ℤ)] a) z)
  simp_rw [slash_def]
  fun_prop (disch := simp [denom_ne_zero])
theorem boundedSpec : BoundedSpec where
  zero := ⟨continuous_zero, ⟨0, by simp⟩, ⊤, inferInstance, fun _ _ => SlashAction.zero_slash ..⟩
  add := by
    rintro f g ⟨cf,⟨C,hC⟩,Γ,i,hf⟩ ⟨cg,⟨D,hD⟩,Δ,j,hg⟩
    refine ⟨cf.add cg, ⟨C+D, fun z => ?_⟩, Γ ⊓ Δ, inferInstance, fun x hx => ?_⟩
    · exact (mul_le_mul_of_nonneg_right (norm_add_le ..) z.im_pos.le).trans
        ((add_mul ..).le.trans (add_le_add (hC z) (hD z)))
    · rw [SlashAction.add_slash, hf x hx.1, hg x hx.2]
  smul := by
    rintro f c ⟨cf,⟨C,hC⟩,Γ,i,hf⟩
    refine ⟨continuous_const.smul cf, ⟨‖c‖*C, fun z => ?_⟩, Γ,i,fun x hx => ?_⟩
    · rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)
    · rw [SL_smul_slash, hf x hx]
  slash := by
    rintro f a ⟨cf,⟨C,hC⟩,Γ,i,hf⟩
    refine ⟨slash_two_cont cf _, ⟨C, fun z => (slash_two_norm ..).trans_le (hC _)⟩,
      conjGL Γ ((GeneralLinearGroup.map (Rat.castHom ℝ)) a), index_conjGL .., fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := mem_conjGL.mp hx
    rw [SL_slash, ← SlashAction.slash_mul, ← eq_mul_inv_iff_mul_eq.mp e,
        SlashAction.slash_mul, ← SL_slash, hf y hy]
  cusp := by
    intro Γ _ f
    obtain ⟨C,hC⟩ := CuspFormClass.exists_bound f
    refine ⟨(ModularFormClass.holo f).continuous, ⟨C,fun z => ?_⟩,
      Γ.comap (SpecialLinearGroup.mapGL ℝ), inferInstance, fun x hx => ?_⟩
    · apply (le_div_iff₀ z.im_pos).mp
      simpa using hC z
    · exact SlashInvariantFormClass.slash_action_eq f x hx
lemma petersson_bound {f g} (hf : BoundedAutomorphic f) (hg : BoundedAutomorphic g) :
    ∃ C, ∀ z, ‖petersson 2 f g z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  refine ⟨C*D, fun z => ?_⟩
  rw [petersson_two_norm]
  exact mul_le_mul (hC z) (hD z) (by positivity) ((by positivity : 0 ≤ ‖f z‖ * z.im).trans (hC z))
lemma petr_eq_integral {f g} (hf : BoundedAutomorphic f) (hg : BoundedAutomorphic g)
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (F : SiegelDomain Γ)
    (inv : ∀ x ∈ Γ, ∀ z, petersson 2 f g (x • z) = petersson 2 f g z) :
    IntegrableOn (petersson 2 f g) F.carrier ∧
    petr f g = (∫ z in F.carrier, petersson 2 f g z) / volume.real F.carrier := by
  have c := petersson_continuous 2 hf.continuous hg.continuous
  obtain ⟨C,hC⟩ := petersson_bound hf hg
  exact ⟨Integrable.of_bound c.aestronglyMeasurable C (.of_forall hC),
    symmetricMean_spec Γ F _ c ⟨C,hC⟩ inv⟩
open scoped ComplexOrder
lemma petr_pos {f} (hf : BoundedAutomorphic f) (hn : f ≠ 0) : 0 < petr f f := by
  obtain ⟨G,i,iv⟩ := hf.invariant
  obtain ⟨Γ,l,j,⟨F⟩⟩ := exists_refinement G
  have inv : ∀ x ∈ Γ, ∀ z, petersson 2 f f (x • z) = petersson 2 f f z := by
    intro x hx z; rw [← petersson_slash_SL, iv x (l hx)]
  obtain ⟨hi,e⟩ := petr_eq_integral hf hf F inv
  let p z := (‖f z‖ * z.im)^2
  have eq : petersson 2 f f = (fun z => (p z : ℂ)) := funext (petersson_two_self f)
  rw [eq] at inv hi
  rw [e, eq, integral_complex_ofReal, ← Complex.ofReal_div]
  suffices h : 0 < ∫ z in F.carrier, p z from by exact_mod_cast div_pos h F.pos
  have hint : IntegrableOn p F.carrier := hi.re
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => sq_nonneg _) hint).mpr
  have cp : Continuous p := (hf.continuous.norm.mul continuous_im).pow 2
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  have zp : z ∈ Function.support p := pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.mpr hz) z.im_ne_zero)
  have pos := cp.isOpen_support.measure_pos volume ⟨z,zp⟩
  refine pos_iff_ne_zero.mpr (fun h => pos.ne' (F.fundamental.measure_zero_of_invariant _ ?_ h))
  intro g
  ext y
  rw [← inv_inv g, mem_inv_smul_set_iff, Function.mem_support, Function.mem_support,
      show p (g⁻¹ • y) = p y from Complex.ofReal_injective (inv _ (g⁻¹).property y)]
private lemma symmetricMean_sigma (A : (GL (Fin 2) ℝ)) (f : ℍ → ℂ) :
    symmetricMean (fun z => σ A (f z)) = σ A (symmetricMean f) := by
  unfold σ
  split
  · rfl
  · exact symmetricMean_star f
theorem petrSpec : PetrSpec where
  extendsMean := symmetricMean_spec
  pos := petr_pos
  nonneg := by
    intro f hf
    rcases eq_or_ne f 0 with rfl|hn
    · simp
    · exact (petr_pos hf hn).le
  slash := by
    intro f g hf hg a
    obtain ⟨Γ,i,if'⟩ := hf.invariant
    obtain ⟨Δ,j,ig⟩ := hg.invariant
    have h := symmetricMean_comp a (Γ ⊓ Δ) (petersson 2 f g)
      (petersson_continuous 2 hf.continuous hg.continuous) (petersson_bound hf hg) (by
        intro x hx z; rw [← petersson_slash_SL, if' _ hx.1, ig _ hx.2])
    rw [petr_apply, petr_apply, ← h, ← symmetricMean_sigma]
    exact congr_arg _ (funext fun z => by simp [petersson_slash])
  cusp_eq := by
    intro Γ H i j le F f g
    let := boundedSpec
    apply petr_eq_integral (BoundedSpec.cusp f) (BoundedSpec.cusp g) F
    intro x hx z
    rw [← petersson_slash_SL, SL_slash, SL_slash]
    have xG : (x : (GL (Fin 2) ℝ)) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)) := ⟨_,le hx,rfl⟩
    rw [SlashInvariantFormClass.slash_action_eq f x xG, SlashInvariantFormClass.slash_action_eq g x xG]
theorem PetrSpec.assemblyStep : PetrSpec := petrSpec
theorem DomainSpec.assemblyStep : DomainSpec := domainSpec
theorem BoundedSpec.assemblyStep : BoundedSpec := boundedSpec
end OAI.NumberTheory.Transcendence.MixedTate.Rankin
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Unfold ===
section
section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology Pointwise ENNReal
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
section
variable {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
lemma tile [Group G] [IsTopologicalGroup G] (H : Subgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h • x ∈ t := by
  have : ProperlyDiscontinuousSMul H G :=
    H.properlyDiscontinuousSMul_of_tendsto_cofinite (by
      rw [← cocompact_eq_cofinite]
      have : IsClosed (H : Set G) := inferInstance
      exact this.isClosedEmbedding_subtypeVal.tendsto_cocompact)
  have : Countable H := countable_of_Lindelof_of_discrete
  exact MixedTate.Rankin.exact_tile H G
    (fun h _ hx => Subtype.ext (mul_right_cancel (hx.trans (one_mul _).symm))) s hs hm
lemma tile_add [AddGroup G] [IsTopologicalAddGroup G] (H : AddSubgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h +ᵥ x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h +ᵥ x ∈ t := by
  let H' := H.toSubgroup
  have : DiscreteTopology H' := inferInstanceAs (DiscreteTopology H)
  exact @tile (Multiplicative G) _ ‹T2Space G› ‹SecondCountableTopology G›
    ‹LocallyCompactSpace G› (inferInstanceAs (MeasurableSpace G)) ‹BorelSpace G› _ _ H' _ s hs hm
end
lemma unfold_periodize {G X E Γ : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X]
    {μ : Measure X} [SMulInvariantMeasure G X μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsFundamentalDomain G s μ) (e : Γ ≃ G)
    {f : X → E} (hf : Integrable f μ) :
    let ν := μ.restrict s
    let F x := ∑' γ, f (e γ • x)
    Integrable F ν ∧
    ((∫ x, F x ∂ν) = ∫ x, f x ∂μ) ∧
    ((∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ) ∧
    (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ • x)‖)) := by
  intro ν F
  have : Countable Γ := Countable.of_equiv G e.symm
  have hm γ : AEStronglyMeasurable (fun x => f (e γ • x)) ν :=
    ((measurePreserving_smul (e γ) μ).integrable_comp_of_integrable hf).restrict.1
  have ha : ∑' γ, ∫⁻ x, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [hs.lintegral_eq_tsum'']
    exact e.tsum_eq (fun g => ∫⁻ x, ‖f (g • x)‖ₑ ∂ν)
  have hb : ∫⁻ x, ∑' γ, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_tsum (fun γ => (hm γ).enorm)).trans ha
  have hc : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans hb.le
  have hi : Integrable F ν := ⟨.tsum hm, hc.trans_lt hf.2⟩
  refine ⟨hi, (integral_tsum hm (ha.trans_lt hf.2).ne).trans ?_, ?_, ?_⟩
  · rw [hs.integral_eq_tsum'' f hf]
    exact e.tsum_eq (fun g => ∫ x, f (g • x) ∂ν)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm hi, ofReal_integral_norm_eq_lintegral_enorm hf]
  · filter_upwards [ae_lt_top' (.tsum fun γ => (hm γ).enorm) (hb.trans_lt hf.2).ne]
      with x hx
    simpa using ENNReal.summable_toReal hx.ne
lemma unfold_periodize_add {G X E Γ : Type*} [AddGroup G] [Countable G] [AddAction G X]
    [MeasurableSpace X] [MeasurableConstVAdd G X]
    {μ : Measure X} [VAddInvariantMeasure G X μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsAddFundamentalDomain G s μ) (e : Γ ≃ G)
    {f : X → E} (hf : Integrable f μ) :
    let ν := μ.restrict s
    let F x := ∑' γ, f (e γ +ᵥ x)
    Integrable F ν ∧
    ((∫ x, F x ∂ν) = ∫ x, f x ∂μ) ∧
    ((∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ) ∧
    (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ +ᵥ x)‖)) := by
  intro ν F
  have : Countable Γ := Countable.of_equiv G e.symm
  have hm γ : AEStronglyMeasurable (fun x => f (e γ +ᵥ x)) ν :=
    ((measurePreserving_vadd (e γ) μ).integrable_comp_of_integrable hf).restrict.1
  have ha : ∑' γ, ∫⁻ x, ‖f (e γ +ᵥ x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [hs.lintegral_eq_tsum'']
    exact e.tsum_eq (fun g => ∫⁻ x, ‖f (g +ᵥ x)‖ₑ ∂ν)
  have hb : ∫⁻ x, ∑' γ, ‖f (e γ +ᵥ x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_tsum (fun γ => (hm γ).enorm)).trans ha
  have hc : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans hb.le
  have hi : Integrable F ν := ⟨.tsum hm, hc.trans_lt hf.2⟩
  refine ⟨hi, (integral_tsum hm (ha.trans_lt hf.2).ne).trans ?_, ?_, ?_⟩
  · rw [hs.integral_eq_tsum'' f hf]
    exact e.tsum_eq (fun g => ∫ x, f (g +ᵥ x) ∂ν)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm hi, ofReal_integral_norm_eq_lintegral_enorm hf]
  · filter_upwards [ae_lt_top' (.tsum fun γ => (hm γ).enorm) (hb.trans_lt hf.2).ne]
      with x hx
    simpa using ENNReal.summable_toReal hx.ne
section
variable {G E : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]
  {H : Subgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma shift (hs : IsFundamentalDomain H s μ) (f : G → E)
    (hf : ∀ (h : H) x, f (h • x) = f x) (g : G) :
    (IntegrableOn (fun x => f (g * x)) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f (g * x) ∂μ) = ∫ x in s, f x ∂μ := by
  have e : MeasurableEmbedding (g * ·) := (MeasurableEquiv.mulLeft g).measurableEmbedding
  have m := (measurePreserving_mul_left μ g).restrict_image_emb e s
  have h : IsFundamentalDomain H ((g * ·) '' s) μ := hs.smul_of_comm g
  exact ⟨(m.integrable_comp_emb e).trans (h.integrableOn_iff hs hf),
    (m.integral_comp e f).trans (h.setIntegral_eq hs hf)⟩
lemma invert [MeasurableInv G] [μ.IsInvInvariant] (hs : IsFundamentalDomain H s μ)
    (f : G → E) (hf : ∀ (h : H) x, f (h • x) = f x) :
    (IntegrableOn (fun x => f x⁻¹) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f x⁻¹ ∂μ) = ∫ x in s, f x ∂μ := by
  have m := μ.measurePreserving_inv.restrict_image_emb measurableEmbedding_inv s
  have h : IsFundamentalDomain H (Inv.inv '' s) μ :=
    hs.image_of_equiv (Equiv.inv G)
      μ.measurePreserving_inv.quasiMeasurePreserving (Equiv.inv H) fun h x => by
        change ((h : G)⁻¹ * x)⁻¹ = h.val * x⁻¹
        simp [mul_comm]
  exact ⟨(m.integrable_comp_emb measurableEmbedding_inv).trans (h.integrableOn_iff hs hf),
    (m.integral_comp measurableEmbedding_inv f).trans (h.setIntegral_eq hs hf)⟩
end
section
variable {G E : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  {μ : Measure G} [μ.IsAddLeftInvariant]
  {H : AddSubgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma shift_add (hs : IsAddFundamentalDomain H s μ) (f : G → E)
    (hf : ∀ (h : H) x, f (h +ᵥ x) = f x) (g : G) :
    (IntegrableOn (fun x => f (g + x)) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f (g + x) ∂μ) = ∫ x in s, f x ∂μ := by
  have e : MeasurableEmbedding (g + ·) := (MeasurableEquiv.addLeft g).measurableEmbedding
  have m := (measurePreserving_add_left μ g).restrict_image_emb e s
  have h : IsAddFundamentalDomain H ((g + ·) '' s) μ := hs.vadd_of_comm g
  exact ⟨(m.integrable_comp_emb e).trans (h.integrableOn_iff hs hf),
    (m.integral_comp e f).trans (h.setIntegral_eq hs hf)⟩
end
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.FourierSeries ===
section
section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology Pointwise
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
section Series
variable {X Γ : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup Γ]
lemma span_dense (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y) :
    Dense (Submodule.span ℂ (range χ) : Set C(X, ℂ)) := by
  let M : Submonoid C(X, ℂ) :=
    { carrier := range χ
      one_mem' := ⟨_, h0⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨_, hadd i j⟩ }
  have hstar : star (range χ) ⊆ range χ := by
    intro f hf
    obtain ⟨i, hi⟩ := show star f ∈ range χ from hf
    rw [← star_star f, ← hi]
    refine ⟨-i, ContinuousMap.ext fun x => ?_⟩
    rw [ContinuousMap.star_apply, Complex.star_def, ← Complex.inv_eq_conj (hn i x)]
    exact eq_inv_of_mul_eq_one_left (by rw [← ContinuousMap.mul_apply,
      ← hadd, neg_add_cancel, h0, ContinuousMap.one_apply])
  let A := StarAlgebra.adjoin ℂ (range χ)
  have he : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range χ) := by
    rw [StarAlgebra.adjoin_toSubalgebra, union_eq_self_of_subset_right hstar, Algebra.adjoin_eq_span]
    rw [show range χ = M from rfl, Submonoid.closure_eq]
  rw [← he]
  intro f
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · trivial
  intro x y hxy
  obtain ⟨i, hi⟩ := not_forall.mp (mt (hs x y) hxy)
  exact ⟨_, ⟨χ i, StarAlgebra.subset_adjoin ℂ (range χ) ⟨_, rfl⟩, rfl⟩, hi⟩
variable [MeasurableSpace X] [BorelSpace X]
open scoped InnerProductSpace
lemma series (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y)
    (orth : ∀ i, i ≠ 0 → ∫ x, χ i x ∂μ = 0)
    (f : C(X, ℂ)) (c : Γ → ℂ) (hc : Summable c)
    (coeff : ∀ i, ∫ x, f x * χ (-i) x ∂μ = c i) :
    HasSum (fun i => c i • χ i) ((μ.real univ : ℂ) • f) := by
  have : Summable (fun i => c i • χ i) := by
    apply hc.norm.of_norm_bounded
    intro i
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (((χ i).norm_le zero_le_one).mpr
      (fun x => (hn i x).le))
  obtain ⟨g, hg⟩ := this
  let u : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let d := g - (μ.real univ : ℂ) • f
  suffices ⟪u d, u d⟫_ℂ = 0 by
    have hd : d = 0 :=
      ContinuousMap.toLp_injective μ ((inner_self_eq_zero.mp this).trans (map_zero u).symm)
    rw [← sub_eq_zero.mp hd]
    exact hg
  have key : ∀ i, ⟪u (χ i), u d⟫_ℂ = 0 := by
    intro i
    have hi x : starRingEnd ℂ (χ i x) = χ (-i) x := by
      rw [← Complex.inv_eq_conj (hn i x)]
      symm
      exact eq_inv_of_mul_eq_one_left (by
        rw [← ContinuousMap.mul_apply, ← hadd, neg_add_cancel, h0]
        rfl)
    have inner (v) : ⟪u (χ i), u v⟫_ℂ = ∫ x, v x * χ (-i) x ∂μ := by
      simpa only [hi] using ContinuousMap.inner_toLp μ (χ i) v
    have hχ (j) : ⟪u (χ i), u (χ j)⟫_ℂ = ∫ x, χ (j-i) x ∂μ := by
      rw [inner, sub_eq_add_neg, hadd]; rfl
    rw [show d = _ from rfl, map_sub, inner_sub_right, sub_eq_zero, map_smul,
      inner_smul_right, inner f, coeff]
    refine ((hg.mapL u).mapL (innerSL ℂ (u (χ i)))).unique ?_
    simp only [map_smul, innerSL_apply_apply, hχ, smul_eq_mul]
    rw [show (μ.real univ : ℂ) * c i = c i * ∫ x, χ (i-i) x ∂μ by simp [h0, mul_comm]]
    exact hasSum_single i (fun j h => by rw [orth _ (sub_ne_zero.mpr h), mul_zero])
  refine closure_minimal (t := {x | ⟪u x, u d⟫_ℂ = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) (span_dense χ h0 hadd hn hs d)
  intro x hx
  change ⟪u x, u d⟫_ℂ = 0
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact key i
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [map_smul, inner_smul_left, ha, mul_zero]
end Series
section Quotient
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] {H : AddSubgroup G}
private lemma lift_periodic (f : G → ℂ) (hf : Continuous f)
    (h : ∀ (g : H) x, f (g +ᵥ x) = f x) :
    ∃ F : C(G ⧸ H, ℂ), ∀ x : G, F x = f x := by
  let F : G ⧸ H → ℂ := Quotient.lift f (by
    intro a b hab
    rw [← h ⟨-a+b, QuotientAddGroup.eq.mp (Quotient.sound hab)⟩ a]
    change f (-a+b+a) = _
    congr 1; abel)
  exact ⟨⟨F, (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr hf⟩, fun _ => rfl⟩
variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [Countable H]
  {μ : Measure G} [μ.IsAddHaarMeasure] {s : Set G}
private lemma quotient_pos [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hs : IsAddFundamentalDomain H s μ) :
    ((μ.restrict s).map (QuotientAddGroup.mk' H)).IsOpenPosMeasure := by
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  refine ⟨fun U ho hn => ?_⟩
  have op := ho.preimage hq.continuous
  rw [Measure.map_apply hq.continuous.measurable ho.measurableSet,
    Measure.restrict_apply op.measurableSet]
  intro hz
  apply (op.measure_pos μ (hn.preimage hq.surjective)).ne'
  refine hs.measure_zero_of_invariant _ (fun g => ?_) hz
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  change q (-g.val + x) ∈ U ↔ q x ∈ U
  rw [map_add, map_neg, show q g.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr g.property,
    neg_zero, zero_add]
variable [CompactSpace (G ⧸ H)] {Γ : Type*} [AddCommGroup Γ]
lemma quotient_series (hs : IsAddFundamentalDomain H s μ) (hvol : μ s ≠ ⊤)
    (χ : Γ → AddChar G ℂ) (hc : ∀ i, Continuous (χ i))
    (h0 : ∀ x, χ 0 x = 1)
    (hadd : ∀ i j x, χ (i+j) x = χ i x * χ j x)
    (hn : ∀ i x, ‖χ i x‖ = 1)
    (hper : ∀ i (g : H), χ i g = 1)
    (hsep : ∀ x, (∀ i, χ i x = 1) → x ∈ H)
    (hne : ∀ i, i ≠ 0 → ∃ x, χ i x ≠ 1)
    (f : G → ℂ) (hf : Continuous f) (hp : ∀ (g : H) x, f (g +ᵥ x) = f x)
    (c : Γ → ℂ) (hsum : Summable c)
    (coeff : ∀ i, ∫ x in s, f x * χ (-i) x ∂μ = c i) :
    ∑' i, c i = (μ.real s : ℂ) * f 0 := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  let ν := (μ.restrict s).map q
  have hv : ν univ = μ s := by
    simp [ν, Measure.map_apply hq.continuous.measurable]
  have : IsFiniteMeasure ν := ⟨hv.trans_lt (lt_top_iff_ne_top.mpr hvol)⟩
  have : ν.IsOpenPosMeasure := quotient_pos hs
  have hi {u : G ⧸ H → ℂ} (hu : Continuous u) :
      ∫ x, u x ∂ν = ∫ x in s, u (x : G ⧸ H) ∂μ :=
    integral_map hq.continuous.measurable.aemeasurable hu.aestronglyMeasurable
  obtain ⟨F, hF⟩ := lift_periodic f hf hp
  have hp' (i) (g : H) (x) : χ i (g +ᵥ x) = χ i x := by
    change χ i (g.val + x) = _
    rw [AddChar.map_add_eq_mul, hper, one_mul]
  choose P hP using fun i => lift_periodic _ (hc i) (hp' i)
  have main : HasSum (fun i => c i • P i) ((ν.real univ : ℂ) • F) := by
    refine series ν P ?_ ?_ ?_ ?_ ?_ F c hsum ?_
    · ext ⟨x⟩; exact (hP 0 x).trans (h0 x)
    · intro i j; ext ⟨x⟩
      change P (i + j) (x : G ⧸ H) = P i (x : G ⧸ H) * P j (x : G ⧸ H)
      rw [hP, hP, hP, hadd]
    · rintro i ⟨x⟩
      exact (congrArg norm (hP i x)).trans (hn i x)
    · rintro ⟨x⟩ ⟨y⟩ hxy
      refine QuotientAddGroup.eq.mpr (hsep _ fun i => ?_)
      have eq := (hP i x).symm.trans ((hxy i).trans (hP i y))
      rw [AddChar.map_add_eq_mul, ← eq, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    · intro i hi0
      rw [hi (P i).continuous]
      simp_rw [hP]
      obtain ⟨x, hx⟩ := hne i hi0
      have he := (shift_add hs (χ i) (hp' i) x).2
      simp_rw [AddChar.map_add_eq_mul, integral_const_mul] at he
      by_contra h
      exact hx (mul_right_cancel₀ h (he.trans (one_mul _).symm))
    · intro i
      rw [hi (u := fun x => F x * P (-i) x) (F.continuous.mul (P _).continuous)]
      simp_rw [hF, hP]; apply coeff
  have eval := main.mapL (ContinuousMap.evalCLM ℂ ((0 : G) : G ⧸ H))
  change HasSum (fun i => c i * P i ↑(0 : G)) (↑(ν.real univ) * F ↑(0 : G)) at eval
  simpa only [hP, AddChar.map_zero_eq_one, mul_one, hF, Measure.real, hv] using eval.tsum_eq
end Quotient
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Measure ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Adele
variable (K)
lemma exists_dx : ∃ μ : Measure (Adele K), μ.IsAddHaarMeasure ∧ RProd.Projective μ Place.dx := by
  let A (v : Place K) := v.subring.toAddSubgroup
  obtain ⟨μ, hμ, h⟩ := RProd.exists_normalized_addHaar (A := A)
    (Place.eventually_not_isInf.mono fun v => v.isCompact_subring) Place.dx
  exact ⟨μ, hμ, RProd.projective_of_addHaar (A := A) μ _ Place.eventually_dx_subring h⟩
def dx : Measure (Adele K) := (exists_dx K).choose
instance : (dx K).IsAddHaarMeasure := (exists_dx K).choose_spec.1
lemma projective : RProd.Projective (dx K) Place.dx := (exists_dx K).choose_spec.2
def principalEquiv : K ≃ principal K :=
  Equiv.ofInjective _ (algebraMap K (Adele K)).injective
instance principal_countable : Countable (principal K) := countable_of_Lindelof_of_discrete
lemma exists_domain :
    ∃ s, IsAddFundamentalDomain (principal K) s (dx K) ∧ dx K s ≠ ⊤ := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  obtain ⟨s, hs, hm, hu⟩ := Thesis.tile_add (principal K) S hc.measurableSet fun x => by
    obtain ⟨a, ha⟩ := hS x
    exact ⟨-(principalEquiv K a), by
      change -(algebraMap _ _ a) + x ∈ S
      rwa [add_comm, ← sub_eq_add_neg]⟩
  exact ⟨s, .mk' hm.nullMeasurableSet hu, ((measure_mono hs).trans_lt hc.measure_lt_top).ne⟩
lemma compact_quotient : CompactSpace (Adele K ⧸ principal K) := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  let q := QuotientAddGroup.mk' (principal K)
  have he : q '' S = univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨a, ha⟩ := hS x
    have hq : q (algebraMap _ _ a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    exact ⟨_, ha, by rw [map_sub, hq, sub_zero]; rfl⟩
  exact ⟨he ▸ hc.image (show Continuous q from QuotientAddGroup.continuous_mk)⟩
end Adele
lemma Place.eventually_dmul_one :
    ∀ᶠ v : Place K in cofinite, v.dmul v.subgroup = 1 :=
  Place.eventually_iff_fin.mpr (.of_forall Place.dmul_units)
namespace Idele
variable (K)
lemma correct_volume : CorrectVolume (dmul K) := by
  unfold dmul
  split
  · next h => exact h.choose_spec.2
  · next h =>
    exact (h (RProd.exists_normalized_haar (A := Place.subgroup)
      (Place.eventually_not_isInf.mono fun v => v.isCompact_subgroup) Place.dmul)).elim
lemma projective : RProd.Projective (dmul K) Place.dmul :=
  RProd.projective_of_haar (A := Place.subgroup) _ _ Place.eventually_dmul_one (correct_volume K)
def principalEquiv : Kˣ ≃ (diag (K := K)).range :=
  Equiv.ofInjective _ diag_injective
instance principal_countable : Countable (diag (K := K)).range := countable_of_Lindelof_of_discrete
lemma domain : IsFundamentalDomain (diag (K := K)).range (fund K) (dmul K) := by
  obtain ⟨s, -, hm, hu⟩ := Thesis.tile (diag (K := K)).range univ MeasurableSet.univ
    (fun _ => ⟨1, trivial⟩)
  exact Classical.epsilon_spec (show ∃ t, IsFundamentalDomain (diag (K := K)).range t (dmul K)
    from ⟨s, .mk' hm.nullMeasurableSet hu⟩)
variable {K}
lemma periodize_unfold {f : Idele K → ℂ} (hf : Integrable f (dmul K)) :
    Integrable (periodize f) (classSlice K) ∧
    ((∫ t, periodize f t ∂classSlice K) = ∫ t, f t ∂dmul K) ∧
    (∫ t, ‖periodize f t‖ ∂classSlice K) ≤ ∫ t, ‖f t‖ ∂dmul K := by
  have he : periodize f = fun t => ∑' x, f (principalEquiv K x • t) := by
    funext t
    apply tsum_congr
    intro x
    rw [mul_comm]
    rfl
  rw [he]
  have h := Thesis.unfold_periodize (domain K) (principalEquiv K) hf
  exact ⟨h.1, h.2.1, h.2.2.1⟩
def Periodic {E : Type*} (F : Idele K → E) : Prop :=
  ∀ (t : Idele K) (x : Kˣ), F (t * diag x) = F t
lemma Periodic.smul {E : Type*} {F : Idele K → E} (h : Periodic F)
    (x : (diag (K := K)).range) (t : Idele K) : F (x • t) = F t := by
  obtain ⟨_, x, rfl⟩ := x
  change F (diag x * t) = _
  rw [mul_comm, h]
lemma Periodic.shift {F : Idele K → ℂ} (h : Periodic F) (a : Idele K) :
    (Integrable (fun t => F (a * t)) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F (a * t) ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.shift (domain K) F h.smul a
lemma Periodic.invert {F : Idele K → ℂ} (h : Periodic F) :
    (Integrable (fun t => F t⁻¹) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F t⁻¹ ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.invert (domain K) F h.smul
end Idele
namespace Thesis
lemma tensorMul_integrals (f : ∀ v : Place K, v.Completionˣ → ℂ)
    (hi : ∀ v, Integrable (f v) v.dmul)
    (he : ∀ᶠ v in cofinite,
      f v = (v.subgroup : Set _).indicator (fun _ => 1)) :
    Integrable (tensorMul f) (Idele.dmul K) ∧
    (∫ t, tensorMul f t ∂Idele.dmul K) = (∏ᶠ v, ∫ x, f v x ∂v.dmul) ∧
    (∫ t, ‖tensorMul f t‖ ∂Idele.dmul K) = ∏ᶠ v, ∫ x, ‖f v x‖ ∂v.dmul :=
  (Idele.projective K).integral_basic f hi (by
    filter_upwards [he, Place.eventually_dmul_one] with v hv hm
    exact ⟨v.isOpen_subgroup.measurableSet, hm, hv⟩)
end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Functional ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {K : Type*} [Field K] [NumberField K]
namespace Tate
open CFT Idele
def twist (f : Idele K → ℂ) (ψ : Hecke K) (s : ℂ) (t : Idele K) : ℂ :=
  f t * ψ.zetaTwist s t
def zeta (f : Idele K → ℂ) (ψ : Hecke K) (s : ℂ) : ℂ :=
  ∫ t, twist f ψ s t ∂classSlice K
structure Regular (f : Idele K → ℂ) : Prop where
  periodic : Periodic f
  int (ψ : Hecke K) {s : ℂ} : 1 < s.re → Integrable (twist f ψ s) (classSlice K)
def Pair (f g : Idele K → ℂ) (u v : ℂ) : Prop :=
  ∀ t, f t + u = (moduleCharacter t : ℂ)⁻¹ * (g t⁻¹ + v)
variable {f g : Idele K → ℂ} {u v : ℂ} (ψ : Hecke K)
lemma Regular.periodic_twist (hf : Regular f) (s) : Periodic (twist f ψ s) := by
  intro t x
  simp [twist, hf.periodic t x]
lemma mc_ne (t : Idele K) : (moduleCharacter t : ℂ) ≠ 0 := by
  exact_mod_cast (moduleCharacter_pos t).ne'
lemma Pair.symm (hp : Pair f g u v) : Pair g f v u := by
  intro t
  rw [hp, inv_inv, map_inv, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀ (mc_ne _)]
lemma twist_invert (s) (t) :
    ψ⁻¹.zetaTwist (1-s) t⁻¹ = (moduleCharacter t : ℂ)⁻¹ * ψ.zetaTwist s t := by
  rw [map_inv, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply, Hecke.inv_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one]
  simp [div_eq_mul_inv]
  ring
lemma Pair.center_twist (hp : Pair f g 0 0) (s) :
    twist f ψ s = fun t => twist g ψ⁻¹ (1-s) t⁻¹ := by
  funext t
  have h := hp t
  simp only [add_zero] at h
  rw [twist, twist, twist_invert, h]
  ring
lemma Pair.center_zeta (hp : Pair f g 0 0) (hg : Regular g) (s) :
    zeta f ψ s = zeta g ψ⁻¹ (1-s) := by
  rw [zeta, hp.center_twist]
  exact (hg.periodic_twist ψ⁻¹ _).invert.2
lemma Pair.center_integrable (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    Integrable (twist f ψ s) (classSlice K) := by
  obtain ⟨r, hr⟩ := exists_gt (max 1 |s.re|)
  have hr1 := (le_max_left ..).trans_lt hr
  have ⟨hm, hp'⟩ := abs_lt.mp ((le_max_right ..).trans_lt hr)
  have i₁ : Integrable (twist f ψ r) (classSlice K) := hf.int _ (by simpa)
  have i₂ : Integrable (twist f ψ (-r)) (classSlice K) := by
    rw [hp.center_twist, (hg.periodic_twist ψ⁻¹ _).invert.1]
    exact hg.int _ (by simp; linarith)
  refine (i₁.norm.add i₂.norm).mono' ?_ (.of_forall fun t => ?_)
  · have he : twist f ψ s =
        fun t => (twist f ψ r t * ψ.zetaTwist r t⁻¹) * ψ.zetaTwist s t := by
      funext t
      rw [twist, twist, mul_assoc (f t) _ (ψ.zetaTwist r t⁻¹),
        ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [he]
    exact (i₁.1.mul ((ψ.continuous_zetaTwist _).comp continuous_inv).aestronglyMeasurable).mul
      (ψ.continuous_zetaTwist _).aestronglyMeasurable
  simp only [twist, Pi.add_apply, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re,
    Complex.ofReal_re, ← mul_add]
  have ht := moduleCharacter_pos t
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 1 (moduleCharacter t) with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hp'.le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hm.le)
lemma Pair.center_analytic (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    AnalyticAt ℂ (zeta f ψ) s := by
  unfold zeta twist
  simp_rw [Hecke.zetaTwist_apply, ← mul_assoc]
  refine analyticAt_power_integral _ continuous_moduleCharacter.measurable moduleCharacter_pos
    (fun t => f t * (ψ t : ℂ)) (fun u => ?_) s
  simp_rw [mul_assoc]
  exact hp.center_integrable ψ hf hg u
def diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (t) := f t - k * f (a*t)
lemma Pair.diff (hp : Pair f g u v) (a : Idele K) (k : ℂ) :
    Pair (diff f a k) (diff g a⁻¹ (k / moduleCharacter a)) ((1-k)*u)
      ((1 - k/moduleCharacter a)*v) := by
  intro t
  have ha := hp (a*t)
  rw [map_mul, Complex.ofReal_mul, mul_inv, mul_inv] at ha
  unfold Tate.diff
  rw [div_eq_mul_inv]
  linear_combination hp t - k * ha
lemma twist_diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (s) :
    twist (diff f a k) ψ s =
      fun t => twist f ψ s t - (k * ψ.zetaTwist s a⁻¹) * twist f ψ s (a*t) := by
  funext t
  unfold twist diff
  rw [mul_mul_mul_comm k, ← map_mul, inv_mul_cancel_left]
  exact sub_mul ..
lemma Regular.diff (hf : Regular f) (a : Idele K) (k : ℂ) : Regular (diff f a k) where
  periodic t x := by
    unfold Tate.diff
    rw [← mul_assoc, hf.periodic, hf.periodic]
  int φ s hs := by
    rw [twist_diff]
    have hi := hf.int φ hs
    exact hi.sub ((((hf.periodic_twist φ s).shift a).1.mpr hi).const_mul _)
lemma Regular.zeta_diff (hf : Regular f) (a : Idele K) (k : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.diff f a k) ψ s = (1 - k * ψ.zetaTwist s a⁻¹) * zeta f ψ s := by
  have hp := (hf.periodic_twist ψ s).shift a
  have hi := hf.int ψ hs
  rw [zeta, twist_diff, integral_sub hi ((hp.1.mpr hi).const_mul _), integral_const_mul, hp.2,
    sub_mul, one_mul]
  rfl
def centered (f : Idele K → ℂ) (a : Idele K) :=
  diff (diff f a 1) a (moduleCharacter a)
lemma Regular.centered (hf : Regular f) (a : Idele K) : Regular (centered f a) :=
  (hf.diff _ _).diff _ _
lemma Pair.centered (hp : Pair f g u v) (a : Idele K) :
    Pair (centered f a) (centered g a⁻¹) 0 0 := by
  have h := (hp.diff a 1).diff a (moduleCharacter a)
  rw [div_self (mc_ne _), sub_self, zero_mul, zero_mul, mul_zero] at h
  convert! h using 1
  funext t
  unfold Tate.centered Tate.diff
  rw [map_inv, Complex.ofReal_inv, one_div]
  ring
lemma exists_exp (x : ℝ) :
    ∃ a, moduleCharacter a = Real.exp x ∧ ψ a = 1 := by
  let w : InfinitePlace K := Classical.ofNonempty
  let v := Place.inf w
  let y := Real.exp (x / v.deg / 2)
  let z : v.Completionˣ := Units.mk0 (algebraMap ℝ _ y) (by
    exact ((map_ne_zero _).mpr (Real.exp_pos _).ne'))
  refine ⟨single v (z ^ 2), ?_, ?_⟩
  · rw [moduleCharacter_single, Place.moduleCharacter_def, Units.val_pow_eq_pow_val, norm_pow]
    have : ‖z.val‖ = y :=
      (norm_algebraMap' _ _).trans (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    rw [this, show y = _ from rfl, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have : (v.deg : ℝ) ≠ 0 := by exact_mod_cast v.deg_pos.ne'
    congr 1
    push_cast
    field_simp
  · change ψ.component (Place.inf w) (z ^ 2) = _
    rw [Hecke.component_inf, if_pos (Place.Infinity.sign_sq w _)]
variable (K) in
lemma exists_mc_ne : ∃ a : Idele K, moduleCharacter a ≠ 1 := by
  obtain ⟨a, ha, -⟩ := exists_exp (1 : Hecke K) 1
  exact ⟨a, by simp [ha]⟩
def delta (a : Idele K) (s : ℂ) : ℂ :=
  1 - ψ.zetaTwist s a⁻¹
def denom (a : Idele K) (s : ℂ) : ℂ :=
  delta ψ a s * delta ψ a (s-1)
lemma exists_delta_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0) :
    ∃ a, moduleCharacter a ≠ 1 ∧ delta ψ a s ≠ 0 := by
  by_contra! h
  have hd a (ha : moduleCharacter a ≠ 1) : ψ.zetaTwist s a = 1 := by
    have he := h a ha
    rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    exact he
  have hall a : ψ.zetaTwist s a = 1 := by
    by_cases ha : moduleCharacter a = 1
    · obtain ⟨b, hb⟩ := exists_mc_ne K
      have e := hd (a*b) (by simpa [ha])
      simpa [hd b hb] using e
    exact hd a ha
  have eq : (fun x : ℝ => Complex.exp ((x : ℂ)*s)) = fun _ => 1 := by
    funext x
    obtain ⟨a, ha, he⟩ := exists_exp ψ x
    rw [← show Real.log (moduleCharacter a) = x by rw [ha, Real.log_exp]]
    simpa [Hecke.zetaTwist_apply, he, Complex.cpow_def_of_ne_zero (mc_ne a),
      ← Complex.ofReal_log (moduleCharacter_pos _).le] using hall a
  have der := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const s).cexp
  rw [eq] at der
  have : s = 0 := by simpa using der.unique (hasDerivAt_const _ _)
  subst s
  exact hs (Hecke.ext fun a => Subtype.ext (by
    simpa [Hecke.zetaTwist_apply] using hall a)) rfl
lemma delta_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s.re ≠ 0) : delta ψ a s ≠ 0 := by
  intro he
  rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
  have h := congrArg (fun z => Real.log ‖z‖) he
  rw [Hecke.norm_zetaTwist, Real.log_rpow (moduleCharacter_pos _), norm_one, Real.log_one] at h
  exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos _) ha) h
lemma denom_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) : denom ψ a s ≠ 0 :=
  mul_ne_zero (delta_ne ψ ha (by linarith))
    (delta_ne ψ ha (by rw [Complex.sub_re, Complex.one_re]; linarith))
lemma exists_denom_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a, moduleCharacter a ≠ 1 ∧ denom ψ a s ≠ 0 := by
  by_cases h : s.re = 0
  · obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ s (fun he => (hs he).1)
    exact ⟨a, ha, mul_ne_zero hsa (delta_ne ψ ha (by simp [h]))⟩
  obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ (s-1) (fun he => sub_ne_zero.mpr (hs he).2)
  exact ⟨a, ha, mul_ne_zero (delta_ne ψ ha h) hsa⟩
lemma delta_analytic (a : Idele K) (s) : AnalyticAt ℂ (delta ψ a) s := by
  unfold delta
  simp_rw [Hecke.zetaTwist_apply, Complex.cpow_def_of_ne_zero (mc_ne _)]
  fun_prop
lemma denom_analytic (a : Idele K) (s) : AnalyticAt ℂ (denom ψ a) s :=
  (delta_analytic ..).mul ((delta_analytic ..).comp (analyticAt_id.sub analyticAt_const))
lemma delta_order {a : Idele K} (ha : moduleCharacter a ≠ 1) :
    meromorphicOrderAt (delta 1 a) 0 = 1 := by
  let z : ℂ := Real.log (moduleCharacter a⁻¹)
  have he : delta 1 a = fun s => 1 - Complex.exp (z*s) := by
    funext s
    simp only [delta, Hecke.zetaTwist_apply, Hecke.one_apply,
      Complex.cpow_def_of_ne_zero (mc_ne _), ← Complex.ofReal_log (moduleCharacter_pos _).le]
    change 1 - (1 : ℂ) * _ = _
    rw [one_mul]
  have hd : deriv (delta 1 a) 0 ≠ 0 := by
    rw [he, ((((hasDerivAt_id' _).const_mul z).cexp).const_sub 1).deriv]
    have h := Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos a⁻¹) (by rwa [map_inv, Ne, inv_eq_one])
    have hz : z ≠ 0 := by unfold z; exact_mod_cast h
    simpa
  rw [(delta_analytic ..).meromorphicOrderAt_eq,
    (delta_analytic ..).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [he]) hd]
  simp
lemma denom_order {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s = 0 ∨ s = 1) : meromorphicOrderAt (denom 1 a) s = 1 := by
  let D := delta 1 a
  have hr : AnalyticAt ℂ (fun t => t-1) s := by fun_prop
  have hh t : AnalyticAt ℂ D t := delta_analytic ..
  have ho : meromorphicOrderAt D 0 = 1 := delta_order ha
  have hn {t : ℂ} (h : t.re ≠ 0) : meromorphicOrderAt D t = 0 :=
    (hh t).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (delta_ne _ ha h)
  change meromorphicOrderAt (D * (D ∘ (fun t => t-1))) _ = _
  rw [meromorphicOrderAt_mul (hh s).meromorphicAt ((hh _).comp hr).meromorphicAt,
    meromorphicOrderAt_comp_of_deriv_ne_zero hr (by simp)]
  rcases hs with rfl|rfl
  · rw [ho, hn (by simp), add_zero]
  · rw [sub_self, ho, hn (by simp), zero_add]
lemma delta_shift (a : Idele K) (s) :
    delta ψ a (s-1) = 1 - moduleCharacter a * ψ.zetaTwist s a⁻¹ := by
  rw [delta, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one,
    map_inv moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
  ring
lemma denom_dual (a : Idele K) (s) :
    denom ψ⁻¹ a⁻¹ (1-s) = denom ψ a s := by
  rw [denom, denom, delta_shift, delta_shift]
  simp only [delta]
  rw [show ψ⁻¹.zetaTwist (1-s) a⁻¹⁻¹ = _ from twist_invert ψ s a⁻¹, map_inv, Complex.ofReal_inv,
    inv_inv, inv_mul_cancel_left₀ (mc_ne _), mul_comm]
lemma Regular.zeta_centered (hf : Regular f) (a : Idele K) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.centered f a) ψ s = denom ψ a s * zeta f ψ s := by
  rw [Tate.centered, (hf.diff ..).zeta_diff _ _ _ hs, hf.zeta_diff _ _ _ hs, one_mul,
    denom, delta_shift, delta, ← mul_assoc, mul_comm (1 - (moduleCharacter a : ℂ) * _)]
def raw (f : Idele K → ℂ) (ψ : Hecke K) (a : Idele K) : ℂ → ℂ :=
  zeta (centered f a) ψ / denom ψ a
def completed (f : Idele K → ℂ) (ψ : Hecke K) : ℂ → ℂ :=
  toMeromorphicNFOn (raw f ψ (exists_mc_ne K).choose) univ
lemma completed_nf (f : Idele K → ℂ) (ψ : Hecke K) :
    MeromorphicNFOn (completed f ψ) univ :=
  meromorphicNFOn_toMeromorphicNFOn ..
lemma Regular.raw_eq (hf : Regular f) {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    raw f ψ a s = zeta f ψ s := by
  rw [raw, Pi.div_apply, hf.zeta_centered ψ a hs, mul_div_cancel_left₀ _ (denom_ne ψ ha hs)]
structure ZetaPair (f g : Idele K → ℂ) : Prop where
  left : Regular f
  right : Regular g
  pair : ∃ u v, Pair f g u v
namespace ZetaPair
lemma symm (h : ZetaPair f g) : ZetaPair g f := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact ⟨h.right, h.left, _, _, hp.symm⟩
lemma center_analytic (h : ZetaPair f g) (a : Idele K) (s) :
    AnalyticAt ℂ (zeta (centered f a) ψ) s := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact (hp.centered a).center_analytic ψ (h.left.centered _) (h.right.centered _) _
lemma raw_mero (h : ZetaPair f g) (a : Idele K) : MeromorphicOn (raw f ψ a) univ :=
  fun _ _ => (h.center_analytic ψ a _).meromorphicAt.div (denom_analytic ..).meromorphicAt
lemma completed_eq_raw (h : ZetaPair f g) {a : Idele K} (ha : moduleCharacter a ≠ 1) (s) :
    completed f ψ =ᶠ[𝓝[≠] s] raw f ψ a := by
  let b := (exists_mc_ne K).choose
  have hb : moduleCharacter b ≠ 1 := (exists_mc_ne K).choose_spec
  refine ((h.raw_mero ψ b).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)).trans
    (mero_eq (x := 2) (h.raw_mero ψ b) (h.raw_mero ψ a) ?_ s)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num)))] with t ht
  exact (h.left.raw_eq ψ hb ht).trans (h.left.raw_eq ψ ha ht).symm
lemma completed_eq (h : ZetaPair f g) {s : ℂ} (hs : 1 < s.re) :
    completed f ψ s = zeta f ψ s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hn : MeromorphicNFAt (raw f ψ a) s :=
    ((h.center_analytic ψ a s).div (denom_analytic ..) (denom_ne ψ ha hs)).meromorphicNFAt
  exact (mero_eval (completed_nf f ψ (mem_univ s)) hn
    (h.completed_eq_raw ψ ha s)).trans (h.left.raw_eq ψ ha hs)
lemma completed_analytic (h : ZetaPair f g) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (completed f ψ) s := by
  obtain ⟨a, ha, hn⟩ := exists_denom_ne ψ s hs
  exact mero_analytic (completed_nf f ψ (mem_univ _))
    ((h.center_analytic ψ a s).div (denom_analytic ..) hn) (h.completed_eq_raw ψ ha s)
lemma completed_order (h : ZetaPair f g) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (completed f 1) s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hc := h.center_analytic 1 a s
  rw [meromorphicOrderAt_congr (h.completed_eq_raw 1 ha s), raw,
    meromorphicOrderAt_div hc.meromorphicAt (denom_analytic ..).meromorphicAt,
    denom_order ha hs, sub_eq_add_neg]
  simpa using add_le_add_left hc.meromorphicOrderAt_nonneg (-1)
lemma completed_fe (h : ZetaPair f g) (s : ℂ) :
    completed f ψ s = completed g ψ⁻¹ (1-s) := by
  let j := fun t : ℂ => 1-t
  have hj : AnalyticAt ℂ j s := analyticAt_const.sub analyticAt_id
  have ht : Tendsto j (𝓝[≠] s) (𝓝[≠] (j s)) :=
    hj.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun t h => mt (sub_right_inj.mp) h)
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have ha' : moduleCharacter a⁻¹ ≠ 1 := by rwa [map_inv, Ne, inv_eq_one]
  refine mero_eval (completed_nf f ψ (mem_univ _))
    ((completed_nf g ψ⁻¹ (mem_univ _)).comp_analyticAt hj) ?_
  obtain ⟨_, _, hp⟩ := h.pair
  filter_upwards [h.completed_eq_raw ψ ha s,
    ht.eventually (h.symm.completed_eq_raw ψ⁻¹ ha' (j s))] with t h₁ h₂
  rw [h₁, Function.comp_apply, h₂]
  dsimp only [j, raw, Pi.div_apply]
  rw [denom_dual, (hp.centered a).center_zeta ψ (h.right.centered _)]
end ZetaPair
end Tate
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Growth ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
lemma Thesis.multipliable_of_bound (a : Place K → ℝ) {s : ℝ} (hs : 1 < s)
    (h : ∀ᶠ v : FinPlace K in cofinite, 1 ≤ a (.fin v) ∧
      a (.fin v) ≤ (1 - (v.asIdeal.absNorm : ℝ) ^ (-s))⁻¹) :
    Multipliable a := by
  have ha : Summable (fun v => a (.fin v) - 1) := by
    have hh := FinPlace.summable_absNorm K hs
    refine (hh.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [h, hh.tendsto_cofinite_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with v ⟨hv,hv'⟩ hx
    let x := (v.asIdeal.absNorm : ℝ) ^ (-s)
    have hx0 : 0 ≤ x := by unfold x; positivity
    change x ≤ 1/2 at hx
    have hi : (1-x)⁻¹ ≤ 1+2*x := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv)]
    exact sub_le_iff_le_add.mpr (hv'.trans (hi.trans (add_comm _ _).le))
  have hm : Multipliable (fun v => a (.fin v)) := by
    simpa only [add_sub_cancel, add_sub_cancel_right] using Real.multipliable_one_add_of_summable ha
  exact (Thesis.hasProd_places a hm.hasProd).multipliable
namespace Adele
open Place
def decay (x : Adele K) : ℝ := (x.height ^ 3)⁻¹
lemma decay_nonneg (x : Adele K) : 0 ≤ x.decay :=
  inv_nonneg.mpr (pow_nonneg x.height_pos.le _)
lemma tensor_invCube (x : Adele K) :
    ∏ᶠ v : Place K, v.invCube (x v) = x.decay := by
  simp_rw [invCube]
  rw [finprod_inv_distrib, ← finprod_pow x.finite_height]
  rfl
lemma integrable_decay : Integrable decay (dx K) := by
  rw [show decay = _ from funext (fun x : Adele K => (tensor_invCube x).symm)]
  refine ((projective K).integral _ integrable_invCube ?_ ?_).1
  · filter_upwards [eventually_not_isInf] with v hv x hx
    exact v.invCube_small _ ((v.mem_subring _).mp hx hv)
  have hm v x := Real.norm_of_nonneg (invCube_nonneg (K := K) v x)
  simp_rw [hm]
  refine Thesis.multipliable_of_bound _ (show (1:ℝ) < 2 by norm_num) ?_
  filter_upwards [eventually_iff_fin.mp eventually_dx_subring] with w hw
  refine ⟨?_, invCube_bound_fin w hw⟩
  let v := Place.fin w
  have hi : (∫ x in (v.subring : Set _), v.invCube x ∂v.dx) =
      ∫ _ in (v.subring : Set _), (1:ℝ) ∂v.dx :=
    setIntegral_congr_fun v.isOpen_subring.measurableSet (fun _ hx => v.invCube_small _ hx)
  rw [setIntegral_const, measureReal_def, hw, ENNReal.toReal_one, one_smul] at hi
  exact hi.ge.trans (setIntegral_le_integral v.integrable_invCube (.of_forall v.invCube_nonneg))
lemma height_mul (x y : Adele K) : (x*y).height ≤ x.height * y.height := by
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine finprod_le_finprod (x*y).finite_height (by intro; positivity)
    (x.finite_height.mul y.finite_height) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..)
  · change v.moduleCharacter (x v * y v) ≤ _
    rw [map_mul]
    exact mul_le_mul (le_max_right ..) (le_max_right ..) (v.moduleCharacter_nonneg _) (by positivity)
lemma height_neg (x : Adele K) : (-x).height = x.height := by
  simp [height, moduleCharacter_def]
variable (K) in
lemma height_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).height ≤ C * (x.height * y.height) := by
  let c (v : Place K) := if v.IsInf then (2:ℝ) else 1
  let d (v : Place K) := c v ^ v.deg
  have hc v : 1 ≤ c v := by unfold c; split <;> norm_num
  have hd v : 1 ≤ d v := one_le_pow₀ (hc v)
  have he : Function.HasFiniteMulSupport d := show ∀ᶠ v in cofinite, d v = 1 by
    filter_upwards [eventually_not_isInf] with v hv
    simp [d, c, hv]
  refine ⟨_, finprod_nonneg (fun v => zero_le_one.trans (hd v)), fun x y => ?_⟩
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine le_trans ?_ (finprod_mul_distrib he (x.finite_height.mul y.finite_height)).le
  refine finprod_le_finprod (x+y).finite_height (by intro; positivity)
    (he.mul (x.finite_height.mul y.finite_height)) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (hd v)
      (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
  have h : ‖x v + y v‖ ≤ c v * max ‖x v‖ ‖y v‖ := by
    unfold c
    split
    · rw [two_mul]
      exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
    · rename_i hv
      rw [one_mul]
      have := v.isUltrametricDist hv
      exact IsUltrametricDist.norm_add_le_max _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h v.deg).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hd v))
  rcases max_choice ‖x v‖ ‖y v‖ with h'|h' <;> rw [h']
  · exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  · exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
variable (K) in
lemma decay_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).decay ≤ (C * y.height)^3 * x.decay := by
  obtain ⟨C, hC, h⟩ := height_add_bound K
  refine ⟨C, hC, fun x y => ?_⟩
  have hh := h (-y) (x+y)
  rw [show -y+(x+y) = x by abel, height_neg, ← mul_assoc] at hh
  rw [decay, decay, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (pow_pos (x+y).height_pos _) (pow_pos x.height_pos _), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ x.height_pos.le hh _
variable (K) in
lemma summable_decay :
    Summable (fun x : K => decay (algebraMap K (Adele K) x)) := by
  obtain ⟨s, hs, -⟩ := exists_domain K
  have : NeZero ((dx K).restrict s) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    exact hs.measure_ne_zero (NeZero.ne _)⟩
  obtain ⟨y, hy⟩ := (Thesis.unfold_periodize_add hs (principalEquiv K) integrable_decay).2.2.2.exists
  obtain ⟨C, -, h⟩ := decay_add_bound K
  refine .of_nonneg_of_le (fun _ => decay_nonneg _) ?_
    (hy.of_norm.mul_left ((C * (-y).height)^3))
  intro x
  have hh := h (algebraMap K (Adele K) x + y) (-y)
  rw [add_neg_cancel_right] at hh
  exact hh
end Adele
namespace Thesis
variable {f : Tests K}
lemma Test.height_bound (hf : Test f) (n : ℕ) :
    ∃ C ≥ 0, ∀ x : Adele K, x.height^n * ‖tensor f x‖ ≤ C := by
  choose C hc hb using fun v => (hf.each v).decay n
  let D (v : Place K) := if f v = v.basic then 1 else C v
  have hd v : 0 ≤ D v := by unfold D; split; exact zero_le_one; exact (hc v).le
  have he : Function.HasFiniteMulSupport D :=
    show ∀ᶠ v in cofinite, D v = 1 from hf.basic.mono fun v hv => if_pos hv
  refine ⟨_, finprod_nonneg hd, fun x => ?_⟩
  have hn : Function.HasFiniteMulSupport (fun v => ‖f v (x v)‖) := by
    have hh : ∀ᶠ v in cofinite, f v (x v) = 1 := hf.finite x
    exact show ∀ᶠ v in cofinite, ‖f v (x v)‖ = 1 from hh.mono fun _ h => by rw [h, norm_one]
  rw [Adele.height, finprod_pow x.finite_height,
    show ‖tensor f x‖ = _ from map_finprod normHom (hf.finite x)]
  refine (finprod_mul_distrib (x.finite_height.pow n) hn).symm.le.trans ?_
  refine finprod_le_finprod ((x.finite_height.pow n).mul hn)
    (by intro; simp only [Pi.pow_apply]; positivity) he (fun v => ?_)
  simp only [Pi.pow_apply, D]
  split
  · next h => rw [h]; apply Place.basic_decay
  exact hb _ _
lemma Test.decay (hf : Test f) :
    ∃ C ≥ 0, ∀ x : Adele K, ‖tensor f x‖ ≤ C * x.decay := by
  obtain ⟨C, hc, h⟩ := hf.height_bound 3
  refine ⟨C, hc, fun x => ?_⟩
  rw [Adele.decay, ← div_eq_mul_inv, le_div_iff₀' (pow_pos x.height_pos _)]
  exact h x
lemma Test.summable (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x)) := by
  obtain ⟨C, -, h⟩ := hf.decay
  exact ((Adele.summable_decay K).mul_left C).of_norm_bounded fun x => h _
lemma Test.period_continuous (hf : Test f) :
    Continuous (fun y : Adele K => ∑' x : K, tensor f (algebraMap K (Adele K) x + y)) := by
  obtain ⟨C, hc, h⟩ := hf.decay
  obtain ⟨D, hd, ha⟩ := Adele.decay_add_bound K
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨M, hm⟩ := exists_gt y.height
  refine (continuousOn_tsum
    (fun x => (hf.continuous.comp (continuous_const.add continuous_id)).continuousOn)
    (((Adele.summable_decay K).mul_left ((D * M)^3)).mul_left C)
    ?_).continuousAt (Adele.continuous_height.continuousAt.preimage_mem_nhds (ge_mem_nhds hm))
  intro x z hz
  refine (h _).trans (mul_le_mul_of_nonneg_left ((ha _ _).trans ?_) hc)
  gcongr
  · exact Adele.decay_nonneg _
  · exact mul_nonneg hd z.height_pos.le
  · exact hz
end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Poisson ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Thesis
lemma global_fourier {f : Tests K} (hf : Test f) (x : Adele K) :
    Integrable (fun y => tensor f y * Adele.psi (-(x*y))) (Adele.dx K) ∧
    (∫ y, tensor f y * Adele.psi (-(x*y)) ∂Adele.dx K) = tensor (hat f) x := by
  let g : Tests K := fun v y => f v y * v.psi (-(x v * y))
  have he : (fun y => tensor f y * Adele.psi (-(x*y))) = tensor g := by
    funext y
    exact (finprod_mul_distrib (hf.finite y) (Adele.finite_psi (-(x*y)))).symm
  have hi v : Integrable (g v) v.dx := by
    refine (hf.each v).integrable.mono ?_ ?_
    · exact ((hf.each v).continuous.mul (v.continuous_psi.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
    · simp [g]
  obtain ⟨h,h',-⟩ := (Adele.projective K).integral_basic g hi (by
    filter_upwards [Place.eventually_dx_subring, hf.basic, x.eventually_mem,
      Place.eventually_not_isInf, Adele.eventually_psi] with v hv hb hx hv' hp
    refine ⟨v.isOpen_subring.measurableSet, hv, ?_⟩
    funext y
    by_cases hy : y ∈ v.subring
    · rw [indicator_of_mem hy]
      unfold g
      rw [hb, v.basic_eq_one _ ((v.mem_subring _).mp hy hv'),
        hp _ (neg_mem (mul_mem hx hy)), one_mul]
    have : ¬ ‖y‖ ≤ 1 := fun h => hy ((v.mem_subring _).mpr fun _ => h)
    simp [g, hb, Place.basic, this, indicator_of_notMem hy])
  rw [he]
  exact ⟨h, h'⟩
lemma psi_nondegenerate (a : K) (ha : a ≠ 0) :
    ∃ x, Adele.psi (algebraMap K (Adele K) a * x) ≠ 1 := by
  by_contra! h
  let v : InfinitePlace K := Classical.ofNonempty
  let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
  let x := Adele.single (.inf v) 1
  obtain ⟨z, hz⟩ := Adele.psi_separates x (by
    intro b
    simpa only [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul] using
      h (algebraMap K (Adele K) a⁻¹ * x * algebraMap K (Adele K) b))
  have hv := congrArg (fun y : Adele K => y (.inf v)) hz
  have hw := congrArg (fun y : Adele K => y (.fin w)) hz
  simp [x, Adele.single_ne] at hw
  simp [x, hw] at hv
def traceSum (f : Tests K) : ℂ := ∑' x : K, tensor f (algebraMap K (Adele K) x)
lemma traceSum_hat {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K))
    (hvol : Adele.dx K s ≠ ⊤) {f : Tests K} (hf : Test f) :
    traceSum (hat f) = ((Adele.dx K).real s : ℂ) * traceSum f := by
  let D := algebraMap K (Adele K)
  let χ (i : K) : AddChar (Adele K) ℂ :=
    { toFun := fun x => Adele.psi (D i * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  let P (y : Adele K) := ∑' x : K, tensor f (D x + y)
  have hp : P 0 = traceSum f := by simp [P, D, traceSum]
  rw [← hp]
  have := Adele.compact_quotient K
  have hχ (i : K) (x : Adele.principal K) : χ i x = 1 := by
    obtain ⟨_, a, rfl⟩ := x
    change Adele.psi (D i * D a) = _
    rw [← map_mul]
    exact Adele.psi_diag _
  refine quotient_series hs hvol χ (fun _ => Adele.continuous_psi.comp
    (continuous_const.mul continuous_id)) ?_ ?_ (fun _ _ => Adele.norm_psi _) hχ ?_
    psi_nondegenerate P hf.period_continuous ?_ _ hf.hat.summable ?_
  · intro x
    change Adele.psi (D 0 * x) = _
    simp
  · intro i j x
    change Adele.psi (D (i+j) * x) = _
    rw [map_add, add_mul, AddChar.map_add_eq_mul]; rfl
  · exact fun x hx => Adele.psi_separates x fun a => by rw [mul_comm]; exact hx a
  · rintro ⟨_, x, rfl⟩ y
    change P (D x + y) = _
    simp_rw [P, ← add_assoc, ← map_add]
    exact (Equiv.addRight x).tsum_eq (fun t => tensor f (D t + y))
  intro i
  let g (y) := tensor f y * χ (-i) y
  have he : g = (fun y => tensor f y * Adele.psi (-(D i * y))) := by
    funext y
    change _ * Adele.psi (D (-i) * y) = _
    rw [map_neg, neg_mul]
  have hi : Integrable g (Adele.dx K) := he.symm ▸ (global_fourier hf (D i)).1
  have eq : (fun y => P y * χ (-i) y) =
      fun y => ∑' x : K, g (Adele.principalEquiv K x +ᵥ y) := by
    funext y
    unfold P
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    change _ = tensor f (D x + y) * χ (-i) ((Adele.principalEquiv K x).val + y)
    rw [AddChar.map_add_eq_mul, hχ, one_mul]
  rw [eq, (unfold_periodize_add hs (Adele.principalEquiv K) hi).2.1, he]
  exact (global_fourier hf _).2
lemma traceSum_double_hat {f : Tests K} (hf : Test f) :
    traceSum (hat (hat f)) = traceSum f := by
  unfold traceSum
  simp_rw [tensor_hat_hat hf, ← map_neg]
  exact (Equiv.neg K).tsum_eq (fun x => tensor f (algebraMap _ _ x))
lemma poisson {f : Tests K} (hf : Test f) : traceSum f = traceSum (hat f) := by
  obtain ⟨s, hs, hv⟩ := Adele.exists_domain K
  have h2 := traceSum_hat hs hv hf.hat
  rw [traceSum_double_hat hf] at h2
  have r : 1 + ((Adele.dx K).real s : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + (Adele.dx K).real s by positivity).ne'
  apply mul_left_cancel₀ r
  rw [add_mul, add_mul, one_mul, one_mul, ← h2, ← traceSum_hat hs hv hf, add_comm]
lemma poisson_theta {f : Tests K} (hf : Test f) (t : Idele K) :
    theta f t = (Idele.moduleCharacter t : ℂ)⁻¹ * theta (hat f) t⁻¹ := by
  change traceSum (dilate f t) = _
  rw [poisson (hf.dilate t)]
  simp_rw [traceSum, tensor_hat_dilate hf, tsum_mul_left, theta]
end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Zeta ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {K : Type*} [Field K] [NumberField K]
open CFT Idele
def thetaStar (f : Tests K) : Idele K → ℂ :=
  periodize (fun t => tensor f (toAdele t))
lemma periodic_thetaStar (f : Tests K) : Periodic (thetaStar f) := by
  intro t x
  unfold thetaStar periodize
  simp_rw [mul_assoc, ← map_mul]
  exact (Equiv.mulLeft x).tsum_eq (fun y => tensor f (toAdele (t * diag y)))
variable {f : Tests K}
lemma Test.thetaStar_add (hf : Test f) (t : Idele K) :
    thetaStar f t + tensor f 0 = theta f t := by
  have hs : Summable (fun x : K => tensor f (toAdele t * algebraMap K (Adele K) x)) :=
    (hf.dilate t).summable
  rw [theta, hs.tsum_eq_add_tsum_ite 0, ← Units.val_injective.tsum_eq,
    map_zero, mul_zero, add_comm]
  · simp [thetaStar, periodize]
  intro x hx
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx (if_pos rfl)
  exact ⟨Units.mk0 x hx', rfl⟩
lemma Test.thetaStar_pair (hf : Test f) :
    Tate.Pair (thetaStar f) (thetaStar (Thesis.hat f)) (tensor f 0) (tensor (Thesis.hat f) 0) := by
  intro t
  rw [hf.thetaStar_add, hf.hat.thetaStar_add]
  exact poisson_theta hf t
variable (ψ : Hecke K)
lemma Test.unfolded (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Tate.twist (thetaStar f) ψ s) (classSlice K) ∧
    HasProd (fun v => ψ.localZeta v (f v) s) (Tate.zeta (thetaStar f) ψ s) := by
  let g (v : Place K) (x : v.Completionˣ) := f v x * ψ.localTwist v s x
  have he : Tate.twist (thetaStar f) ψ s = periodize (tensorMul g) := by
    have eq (t) : tensorMul g t = tensor f (toAdele t) * ψ.zetaTwist s t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (toAdele t)) (ψ.finite_localTwist ..)
    funext t
    unfold Tate.twist thetaStar periodize
    simp_rw [eq, map_mul (ψ.zetaTwist s), Hecke.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu x hx
    unfold g
    rw [hu x hx, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hs' := zero_lt_one.trans hs
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply multipliable_of_bound _ hs
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hs']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨(one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs')),
      sub_le_self _ (by positivity)⟩), le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (projective K).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hs') hc hm
  obtain ⟨hi', he', -⟩ := periodize_unfold (f := tensorMul g) hi
  rw [Tate.zeta, he, he']
  exact ⟨hi', hp⟩
lemma Test.regular (hf : Test f) : Tate.Regular (thetaStar f) :=
  ⟨periodic_thetaStar _, fun _ _ hs => (hf.unfolded _ hs).1⟩
lemma Test.zetaPair (hf : Test f) : Tate.ZetaPair (thetaStar f) (thetaStar (Thesis.hat f)) :=
  ⟨hf.regular, hf.hat.regular, _, _, hf.thetaStar_pair⟩
lemma thetaZeta_hasProd (hf : Test f) (h₀ : tensor f 0 = 0)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (ψ.thetaZeta f s) := by
  simp_rw [Hecke.thetaZeta, ← hf.thetaStar_add, h₀, add_zero]
  exact (hf.unfolded ψ hs).2
lemma thetaZeta_centered (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    Integrable (fun t => theta f t * ψ.zetaTwist s t) (Idele.classSlice K) ∧
    AnalyticAt ℂ (ψ.thetaZeta f) s := by
  have hp := hf.thetaStar_pair
  rw [h₀, h₁] at hp
  unfold Hecke.thetaZeta
  simp_rw [← hf.thetaStar_add, h₀, add_zero]
  exact ⟨hp.center_integrable ψ hf.regular hf.hat.regular s,
    hp.center_analytic ψ hf.regular hf.hat.regular s⟩
def Z (f : Tests K) (ψ : Hecke K) : ℂ → ℂ :=
  Tate.completed (thetaStar f) ψ
lemma Z_nf (f : Tests K) (ψ : Hecke K) : MeromorphicNFOn (Z f ψ) univ :=
  Tate.completed_nf ..
lemma Test.Z_analytic (hf : Test f) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (Z f ψ) s :=
  hf.zetaPair.completed_analytic ψ s hs
lemma Test.Z_order (hf : Test f) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f 1) s :=
  hf.zetaPair.completed_order hs
lemma Test.Z_hasProd (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (Z f ψ s) := by
  rw [Z, hf.zetaPair.completed_eq ψ hs]
  exact (hf.unfolded ψ hs).2
lemma Test.Z_fe (hf : Test f) (s : ℂ) :
    Z f ψ s = Z (Thesis.hat f) ψ⁻¹ (1-s) :=
  hf.zetaPair.completed_fe ψ s
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums
open Arith Filter
open Arith.Prime.PIT
open Arith.Prime.PIT.Analytic (normReal norm_eq norm_two norm_pos R R_sum card_bound
  fiberSum expansion)
open scoped Classical Topology
universe u
variable {K : Type u} [Field K] [NumberField K]
def weight (χ : CFT.Hecke K) (p : Nat.Primes) : ℂ :=
  ∑ v ∈ ones K p, (χ.euler v : ℂ)
def summand (w : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :=
  w p * Real.log p.val * Complex.exp (-s * Real.log p.val)
def BoundaryAt (w : Nat.Primes → ℂ) (a : ℂ) : Prop :=
  ∃ f, ContinuousOn f {s : ℂ | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re →
    HasSum (fun p => summand w p s) (f s + a / (s-1))
variable (χ : CFT.Hecke K)
def L := χ.L ∅
def x (v : FinPlace K) (s : ℂ) :=
  (χ.euler v : ℂ) * Complex.exp (-s * Real.log (normReal v))
def d (v : FinPlace K) (s : ℂ) := 1 + -x χ v s
theorem d_eq (v : FinPlace K) (s : ℂ) :
    d χ v s = χ.eulerDen v s := by
  rw [CFT.Hecke.eulerDen, ← Complex.ofReal_natCast]
  change _ = 1 - _ * (normReal v : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (norm_pos v).ne'),
    ← Complex.ofReal_log (norm_pos v).le, mul_comm _ (-s)]
  simp [d, x, sub_eq_add_neg]
theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x χ v s‖ ≤ normReal v ^ (-r) := by
  rw [x, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_euler_le v)).trans
    (Analytic.x_bound v h)
theorem x_small (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖x χ v s‖ ≤ (normReal v)⁻¹ := by
  simpa [Real.rpow_neg (norm_pos v).le] using x_bound χ v hs
theorem d_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    1/2 ≤ ‖d χ v s‖ := by
  have hx := (x_small χ v hs).trans (inv_anti₀ (by norm_num) (norm_two v))
  have h := norm_add_le (d χ v s) (x χ v s)
  rw [show d χ v s + x χ v s = 1 by simp [d], norm_one] at h
  linarith
theorem d_ne (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    d χ v s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (d_bound χ v hs))
theorem logDerivative [Thesis.LTheory.{u}] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => logDeriv (d χ v) s) (logDeriv (L χ)⁻¹ s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : MultipliableLocallyUniformlyOn (d χ) U :=
    Summable.multipliableLocallyUniformlyOn_one_add hU (FinPlace.summable_absNorm K hr)
      (Eventually.of_forall fun v z hz => by simpa [normReal] using x_bound χ v (le_of_lt hz))
      (fun _ => by unfold x; fun_prop)
  have hn (z : ℂ) (hz : z ∈ U) : L χ z ≠ 0 :=
    CFT.Hecke.L_ne_zero _ _ (hr.trans hz)
  have h : HasProdLocallyUniformlyOn (d χ) (L χ)⁻¹ U := by
    apply TendstoLocallyUniformlyOn.congr_right hm.hasProdLocallyUniformlyOn
    intro z hz
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace K => (d χ v z)⁻¹) (L χ z) := by
      simp_rw [d_eq]
      exact CFT.Hecke.L_empty_hasProd _ (hr.trans hz)
    refine (Tendsto.inv₀ h' (hn z hz)).congr fun t => ?_
    simp
  refine (Complex.logDeriv_tendsto hU hrs h
    (Eventually.of_forall fun t => by unfold d x; fun_prop)
    (inv_ne_zero (hn s hrs))).congr fun t => ?_
  exact logDeriv_prod (f := d χ) (fun v _ => d_ne χ v hs.le)
    (fun _ _ => by unfold d x; fun_prop)
def main (v : FinPlace K) (s : ℂ) : ℂ :=
  if v.f = 1 then Real.log (normReal v) * x χ v s else 0
def error (v : FinPlace K) (s : ℂ) : ℂ :=
  Real.log (normReal v) * (x χ v s) ^ (if v.f = 1 then 2 else 1 : ℕ) / d χ v s
theorem diff (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (d χ v) s - error χ v s = main χ v s := by
  have hd : HasDerivAt (d χ v) (x χ v s * Real.log (normReal v)) s := by
    unfold d x
    simpa [mul_assoc] using
      ((((((hasDerivAt_id' s).neg.mul_const (Real.log (normReal v) : ℂ)).cexp).const_mul
        (χ.euler v : ℂ)).neg).const_add 1)
  rw [logDeriv, Pi.div_apply, hd.deriv, error, main]
  split
  · field_simp [d_ne χ v hs]; unfold d; ring
  · ring
theorem error_cts (v : FinPlace K) :
    ContinuousOn (error χ v) {s | 1 ≤ s.re} := by
  unfold error
  exact .div (by unfold x; fun_prop) (by unfold d x; fun_prop) (fun _ => d_ne χ v)
theorem error_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖error χ v s‖ ≤ R v.resPrime := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have nh := norm_pos v
  have ph : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ (1/4 : ℝ) / (1/4) * ((normReal v) ^ (-1 : ℝ)) ^ j / (1/2) := by
      gcongr
      · exact Real.log_le_rpow_div nh.le (by norm_num)
      · exact x_bound χ v hs
      · exact d_bound χ v hs
    _ = 8 * normReal v ^ (1/4 + -1 * (j : ℝ)) := by
      rw [Real.rpow_add nh, Real.rpow_mul_natCast nh.le]; ring
    _ ≤ R v.resPrime := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity), R]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ph.le ?_) (by norm_num)
      unfold j
      split
      · next h => rw [h]; norm_num
      · have : 2 ≤ (v.f : ℝ) := by exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        linarith
def term (p : Nat.Primes) (s : ℂ) := ∑ v ∈ pPlaces K p.val, error χ v s
theorem term_bound (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖term χ p s‖ ≤ Module.finrank ℚ K * R p := by
  refine (norm_sum_le_of_le _ (n := fun _ => R p) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    exact he ▸ error_bound χ v hs
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold R; positivity)
def E (s : ℂ) := ∑' p, term χ p s
theorem E_cts : ContinuousOn (E χ) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun _ => continuousOn_finsetSum _ (fun _ _ => error_cts χ _))
    (R_sum.mul_left _) (term_bound χ)
def F (s : ℂ) := logDeriv (L χ)⁻¹ s - E χ s
variable [Thesis.LTheory.{u}]
theorem F_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => summand (weight χ) p s) (F χ s) := by
  have he : Summable (fun p => term χ p s) :=
    (R_sum.mul_left _).of_norm_bounded (fun p => term_bound χ p s hs.le)
  refine ((fiberSum (logDerivative χ hs)).sub he.hasSum).congr_fun ?_
  intro p
  simp only [term, ← Finset.sum_sub_distrib, diff χ _ hs.le, main,
    ← Finset.sum_filter]
  rw [summand, weight, ones, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  rw [x, norm_eq, mem_pPlaces.mp h1, h2, pow_one]
  ring
theorem order_one : meromorphicOrderAt (L χ) 1 =
    if χ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
  simpa [L] using χ.L_order_one ∅
def res (s : ℂ) : ℤ := -(meromorphicOrderAt (L χ) s).untop₀
theorem res_one : res χ 1 = if χ = 1 then 1 else 0 := by
  simp only [res, order_one]; split <;> simp
theorem order_eq (s : ℂ) :
    meromorphicOrderAt (L χ) s = ((-res χ s : ℤ) : WithTop ℤ) := by
  rw [res, neg_neg, WithTop.coe_untop₀_of_ne_top]
  have hm : MeromorphicOn (L χ) Set.univ := CFT.Hecke.L_meromorphicOn _ _
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) (by rw [order_one]; split <;> simp)
theorem res_nonpos {s} (h : s ≠ 1) : res χ s ≤ 0 := by
  have ha : AnalyticAt ℂ (L χ) s := CFT.Hecke.L_analyticAt _ _ (fun _ => h)
  have hp := ha.meromorphicOrderAt_nonneg
  rw [order_eq, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hp
  exact hp
theorem pole (s : ℂ) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv (L χ)⁻¹ z = res χ s / (z-s) + g z := by
  have hm : MeromorphicAt (L χ) s := CFT.Hecke.L_meromorphicAt _ _ _
  refine expansion hm.inv ?_
  rw [meromorphicOrderAt_inv, order_eq]
  simp
theorem limit {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun r : ℝ => r * (F χ (s+r)).re) (𝓝[>] 0) (𝓝 (res χ s)) := by
  obtain ⟨g, hg, he⟩ := pole χ s
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz := ht.const_add s
  rw [add_zero] at hz
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hz, show ∀ᶠ r : ℝ in 𝓝[>] 0, s + r ∈ ({s} : Set ℂ)ᶜ from by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'⟩
  have hE := (E_cts χ s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact show 1 ≤ (s + r).re by simp; linarith⟩)
  have hl := (Complex.continuous_re.tendsto _).comp
    ((ht.mul ((hg.tendsto.comp hz).sub hE)).const_add (res χ s : ℂ))
  rw [zero_mul, add_zero, Complex.intCast_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, self_mem_nhdsWithin] with r hr (hp : 0 < r)
  simp only [Function.comp_apply, F, hr, add_sub_cancel_left]
  rw [← Complex.re_ofReal_mul]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring
omit [Thesis.LTheory.{u}] in
theorem local_nonneg (v : FinPlace K) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * ((χ.euler v : ℂ) * z).re + (((χ ^ 2).euler v : ℂ) * z ^ 2).re := by
  by_cases h : χ.euler v = 0
  · rw [h]
    have t := (abs_le.mp (Complex.abs_re_le_norm (((χ ^ 2).euler v : ℂ) * z ^ 2))).1
    rw [norm_mul, norm_pow, hz, one_pow, mul_one] at t
    have u : ‖((χ ^ 2).euler v : ℂ)‖ ≤ 1 := (χ ^ 2).norm_euler_le v
    rw [show ((0 : qbar) : ℂ) = 0 from rfl, zero_mul, Complex.zero_re]
    linarith
  have hu : χ.Unramified v := CFT.Hecke.euler_ne_zero.mp h
  rw [hu.euler_pow, IntermediateField.coe_pow, ← mul_pow]
  have hw : ‖(χ.euler v : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, hz, mul_one]
    exact χ.norm_euler_le v
  generalize (χ.euler v : ℂ) * z = w at *
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
  rw [sq, Complex.mul_re]
  linarith [sq_nonneg (1 + w.re)]
omit [Thesis.LTheory.{u}] in
theorem summand_re (p : Nat.Primes) (t : ℂ) (r : ℝ) :
    (summand (weight χ) p (t+r)).re =
      Real.log p.val * Real.exp (-(1+r)*Real.log p.val) *
      ∑ v ∈ ones K p, ((χ.euler v : ℂ) * Complex.exp ((1-t)*Real.log p.val)).re := by
  rw [summand, show -(t + r)*↑(Real.log p.val) =
    ((-(1+r)*Real.log p.val : ℝ) : ℂ) + (1-t)*Real.log p.val by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Complex.re_sum,
    ← Complex.re_ofReal_mul, ← Finset.sum_mul]
  congr 1
  rw [Complex.ofReal_mul, weight]
  ring
theorem combo {s : ℂ} (hs : s.re = 1) {r : ℝ} (hr : 0 < r) :
    0 ≤ 3 * (F (1 : CFT.Hecke K) (1+r)).re + 4 * (F χ (s+r)).re +
      (F (χ ^ 2) ((2*s-1)+r)).re := by
  let h (χ : CFT.Hecke K) (t : ℂ) (ht : t.re = 1) := Complex.hasSum_re (F_sum χ
    (show 1 < (t+r).re by simpa [ht] using hr))
  refine HasSum.nonneg ?_ (((h 1 1 rfl).mul_left 3).add ((h _ s hs).mul_left 4) |>.add
    (h _ (2*s-1) (by simp [hs]; norm_num)))
  intro p
  rw [summand_re, summand_re, summand_re, show (1-(2*s-1)) * Real.log p.val =
    ((2 : ℕ) : ℂ) * ((1-s) * Real.log p.val) by push_cast; ring, Complex.exp_nat_mul]
  rw [mul_left_comm 3, mul_left_comm 4, ← mul_add, ← mul_add]
  have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  apply mul_nonneg (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro v _
  rw [CFT.Hecke.euler_one, sub_self, zero_mul, Complex.exp_zero, mul_one,
    IntermediateField.coe_one, Complex.one_re, mul_one]
  generalize Real.log (p.val : ℝ) = x
  exact local_nonneg χ v (by simp [Complex.norm_exp, hs])
theorem edge {s : ℂ} (hs : s.re = 1) (hn : s ≠ 1) :
    res χ s = 0 := by
  have ht : 1 ≤ (2*s-1).re := by norm_num [hs]
  have hp : (0 : ℝ) ≤ 3 * res (1 : CFT.Hecke K) 1 + 4 * res χ s + res (χ ^ 2) (2*s-1) := by
    refine ge_of_tendsto (((limit (1 : CFT.Hecke K) le_rfl).const_mul 3).add
      ((limit χ hs.ge).const_mul 4) |>.add (limit (χ ^ 2) ht)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (mul_nonneg hr.le (combo χ hs hr)).trans_eq ?_
    ring
  rw [res_one, if_pos rfl] at hp
  norm_cast at hp
  have ht' : 2*s-1 ≠ 1 := fun he => hn (by linear_combination he / 2)
  have := res_nonpos χ hn
  have := res_nonpos (χ ^ 2) ht'
  omega
theorem nonvanishing {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    L χ s ≠ 0 := by
  rcases hs.lt_or_eq with hs|hs
  · exact CFT.Hecke.L_ne_zero _ _ hs
  have hm : MeromorphicNFAt (L χ) s := CFT.Hecke.L_meromorphicNFAt _ _ _
  apply hm.meromorphicOrderAt_eq_zero_iff.mp
  simp [order_eq, edge χ hs.symm hn]
theorem boundary : BoundaryAt (weight χ) (res χ 1) := by
  obtain ⟨g, hg, he⟩ := pole χ 1
  let f (s : ℂ) := logDeriv (L χ)⁻¹ s - res χ 1 / (s-1)
  let G (s : ℂ) := if s = 1 then g s else f s
  have hc (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt G s := by
    by_cases hn : s = 1
    · subst s
      apply hg.congr
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz
      unfold G
      split
      · rfl
      · next h => simp [f, hz h]
    have ha : AnalyticAt ℂ (L χ) s := CFT.Hecke.L_analyticAt _ _ (fun _ => hn)
    have h := nonvanishing χ hs hn
    have hi := ha.inv h
    have hf : ContinuousAt f s :=
      ((hi.deriv.div hi (inv_ne_zero h)).continuousAt).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn))
    apply hf.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    simp [G, hz]
  refine ⟨fun s => G s - E χ s, ContinuousOn.sub
    (fun _ hs => (hc _ hs).continuousWithinAt) (E_cts χ), ?_⟩
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [show G s - E χ s + res χ 1 / (s-1) = F χ s by
    simp only [F, G, if_neg hn, f]; ring]
  exact F_sum χ hs
omit [Thesis.LTheory.{u}] in
lemma BoundaryAt.congr {w w' : Nat.Primes → ℂ} {a}
    (h : BoundaryAt w a) (e : w =ᶠ[cofinite] w') :
    BoundaryAt w' a := by
  obtain ⟨f, hc, hs⟩ := h
  have ht : {p | ¬w p = w' p}.Finite := e
  refine ⟨fun s => f s + ∑ p ∈ ht.toFinset, (summand w' p s - summand w p s),
    hc.add (continuousOn_finsetSum _ fun p _ => by unfold summand; fun_prop), ?_⟩
  intro s hs'
  rw [add_right_comm]
  refine ((hs s hs').add (hasSum_sum_of_ne_finset_zero
    (f := fun p => summand w' p s - summand w p s) (fun p hp => ?_))).congr_fun fun _ => ?_
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hp
    rw [summand, summand, hp, sub_self]
  · rw [add_sub_cancel]
omit [Thesis.LTheory.{u}] in
lemma BoundaryAt.linear {I : Type*} [Fintype I] {w : I → Nat.Primes → ℂ} {a : I → ℂ}
    (h : ∀ i, BoundaryAt (w i) (a i)) (c : I → ℂ) :
    BoundaryAt (fun p => ∑ i, c i * w i p) (∑ i, c i * a i) := by
  choose f hc hs using h
  refine ⟨_, continuousOn_finsetSum Finset.univ (fun i _ => (hc i).const_mul (c i)), ?_⟩
  intro s he
  simpa only [mul_add, mul_assoc, mul_div_assoc, summand, Finset.sum_add_distrib,
    Finset.sum_div, Finset.sum_mul] using
    hasSum_sum (s := Finset.univ) (fun i _ => (hs i s he).mul_left (c i))
theorem weight_boundary {I : Type*} [Fintype I] (ψ : I → CFT.Hecke K) (c : I → ℂ)
    (hc : (∑ i, if ψ i = 1 then c i else 0) = 1)
    (w : Nat.Primes → ℝ)
    (he : ∀ᶠ p in cofinite, (∑ i, c i * weight (ψ i) p) = w p) :
    Boundary w := by
  have h := BoundaryAt.linear (fun i => boundary (ψ i)) c
  have : (∑ i, c i * (res (ψ i) 1 : ℂ)) = 1 := by simpa [res_one] using hc
  rw [this] at h
  obtain ⟨f, hf, hf'⟩ := h.congr (w' := fun p => w p) he
  exact ⟨f, hf, fun s hs => by simpa only [Complex.ofReal_mul, summand] using hf' s hs⟩
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Density ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open Filter Topology Arith
structure Scale (α : Type*) where
  height : α → ℕ
  finite (n : ℕ) : {x | height x ≤ n}.Finite
  infinite : Infinite α
variable {α : Type*} (w : Scale α)
def Scale.ratio (S : Set α) (n : ℕ) : ℝ :=
  {x | w.height x ≤ n ∧ x ∈ S}.ncard / ({x | w.height x ≤ n}.ncard : ℝ)
def HasDensity (S : Set α) (d : ℝ) : Prop :=
  Tendsto (w.ratio S) atTop (𝓝 d)
namespace Scale
lemma total_atTop : Tendsto (fun n => ({x | w.height x ≤ n}.ncard : ℝ)) atTop atTop := by
  have := w.infinite
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun k => ?_)
  obtain ⟨s, -, hs, rfl⟩ := (Set.infinite_univ (α := α)).exists_subset_ncard_eq k
  obtain ⟨N, hN⟩ := (hs.image w.height).bddAbove
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Set.ncard_le_ncard (fun x hx => (hN (Set.mem_image_of_mem _ hx)).trans hn) (w.finite n)
lemma ratio_nonneg (S : Set α) (n) : 0 ≤ w.ratio S n := by
  unfold ratio
  positivity
lemma ratio_mono {S T : Set α} (h : S ⊆ T) (n) :
    w.ratio S n ≤ w.ratio T n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    (Set.inter_subset_inter_right _ h) ((w.finite n).inter_of_left _))) (by positivity)
lemma ratio_union_le (S T : Set α) (n) :
    w.ratio (S ∪ T) n ≤ w.ratio S n + w.ratio T n := by
  unfold ratio
  rw [← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact (congrArg Set.ncard (Set.inter_union_distrib_left _ S T)).le.trans
    (Set.ncard_union_le ..)
lemma ratio_union {S T : Set α} (h : Disjoint S T) (n) :
    w.ratio (S ∪ T) n = w.ratio S n + w.ratio T n := by
  unfold ratio
  rw [← add_div, ← Nat.cast_add]
  refine congrArg (fun k : ℕ => (k : ℝ) / _) ?_
  exact (congrArg Set.ncard (Set.inter_union_distrib_left _ S T)).trans
    (Set.ncard_union_eq (h.mono Set.inter_subset_right Set.inter_subset_right)
      ((w.finite n).inter_of_left _) ((w.finite n).inter_of_left _))
lemma hasDensity_finite {S : Set α} (hs : S.Finite) : HasDensity w S 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop w.total_atTop (a := S.ncard)) (w.ratio_nonneg S) ?_
  intro n
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    Set.inter_subset_right hs)) (by positivity)
lemma hasDensity_univ : HasDensity w Set.univ 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [w.total_atTop.eventually (eventually_gt_atTop 0)] with n hn
  simp [ratio, div_self hn.ne']
end Scale
namespace HasDensity
variable {w} {S T : Set α} {a b : ℝ}
lemma unique (hs : HasDensity w S a) (ht : HasDensity w S b) : a = b :=
  tendsto_nhds_unique hs ht
lemma le (hs : HasDensity w S a) (ht : HasDensity w T b) (h : S ⊆ T) :
    a ≤ b :=
  le_of_tendsto_of_tendsto' hs ht (w.ratio_mono h)
lemma infinite (hs : HasDensity w S a) (ha : a ≠ 0) : S.Infinite :=
  fun h => ha (hs.unique (w.hasDensity_finite h))
lemma squeeze {U : Set α} (hs : HasDensity w S a) (ht : HasDensity w T a)
    (hl : S ⊆ U) (hr : U ⊆ T) : HasDensity w U a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hs ht (w.ratio_mono hl) (w.ratio_mono hr)
lemma superset_one (hs : HasDensity w S 1) (h : S ⊆ T) : HasDensity w T 1 :=
  hs.squeeze w.hasDensity_univ h (Set.subset_univ _)
lemma subset_zero (hs : HasDensity w S 0) (h : T ⊆ S) : HasDensity w T 0 :=
  (w.hasDensity_finite Set.finite_empty).squeeze hs (Set.empty_subset _) h
lemma union (hs : HasDensity w S a) (ht : HasDensity w T b)
    (h : Disjoint S T) : HasDensity w (S ∪ T) (a + b) :=
  (Tendsto.add hs ht).congr (fun n => (w.ratio_union h n).symm)
lemma sdiff (hs : HasDensity w S a) (ht : HasDensity w T b)
    (h : T ⊆ S) : HasDensity w (S \ T) (a - b) := by
  refine (Tendsto.sub hs ht).congr ?_
  intro n
  rw [sub_eq_iff_eq_add, ← w.ratio_union Set.disjoint_sdiff_left, Set.sdiff_union_of_subset h]
lemma compl (hs : HasDensity w S a) : HasDensity w Sᶜ (1 - a) := by
  simpa [Set.sdiff_eq] using w.hasDensity_univ.sdiff hs (Set.subset_univ _)
lemma union_zero (hs : HasDensity w S a) (ht : HasDensity w T 0) :
    HasDensity w (S ∪ T) a := by
  simpa only [Set.union_sdiff_self, add_zero] using
    hs.union (ht.subset_zero (Set.sdiff_subset (t := S))) Set.disjoint_sdiff_right
lemma sdiff_zero (hs : HasDensity w S a) (ht : HasDensity w T 0) :
    HasDensity w (S \ T) a := by
  simpa [Set.sdiff_eq] using (hs.compl.union_zero ht).compl
lemma inter_one (hs : HasDensity w S a) (ht : HasDensity w T 1) :
    HasDensity w (S ∩ T) a := by
  simpa [Set.sdiff_eq] using hs.sdiff_zero (by simpa using ht.compl : HasDensity w Tᶜ 0)
end HasDensity
namespace Scale
def full : Filter α where
  sets := {S | HasDensity w S 1}
  univ_sets := w.hasDensity_univ
  sets_of_superset := fun h => HasDensity.superset_one h
  inter_sets := HasDensity.inter_one
lemma mem_full {S : Set α} : S ∈ w.full ↔ HasDensity w S 1 := Iff.rfl
lemma frequently_full {P : α → Prop} :
    (∃ᶠ x in w.full, P x) ↔ ¬ HasDensity w {x | P x} 0 := by
  apply not_congr
  change HasDensity w {x | P x}ᶜ 1 ↔ _
  constructor <;> intro h <;> simpa using h.compl
lemma full_le_cofinite : w.full ≤ cofinite := by
  intro S h
  rw [mem_full]
  change Sᶜ.Finite at h
  simpa using (w.hasDensity_finite h).compl
instance : w.full.NeBot :=
  neBot_iff.mpr (mt empty_mem_iff_bot.mpr (fun h =>
    one_ne_zero (((w.mem_full).mp h).unique (w.hasDensity_finite Set.finite_empty))))
end Scale
variable {w}
lemma HasDensity.frequently {S : Set α} {a : ℝ} (hs : HasDensity w S a) (ha : a ≠ 0) :
    ∃ᶠ x in w.full, x ∈ S :=
  w.frequently_full.mpr fun h => ha (hs.unique h)
lemma HasDensity.congr {S T : Set α} {a : ℝ} (hs : HasDensity w S a)
    (h : ∀ᶠ x in w.full, x ∈ S ↔ x ∈ T) : HasDensity w T a := by
  rw [Filter.eventually_iff, w.mem_full] at h
  have hn : HasDensity w {x | x ∈ S ↔ x ∈ T}ᶜ 0 := by simpa using h.compl
  refine (hs.inter_one h).squeeze (hs.union_zero hn) (fun x hx => hx.2.mp hx.1) ?_
  intro x hx
  exact or_iff_not_imp_left.mpr fun hr e => hr (e.mpr hx)
lemma density_preimage_bijective {β : Type*} {v : Scale β} (f : α → β)
    (hf : Function.Bijective f) (he : w.height = v.height ∘ f) (S : Set β) (a) :
    HasDensity w (f ⁻¹' S) a ↔ HasDensity v S a := by
  have E (T : Set β) : (f ⁻¹' T).ncard = T.ncard := by
    rw [← Set.ncard_image_of_injective _ hf.injective,
      Set.image_preimage_eq _ hf.surjective]
  have : w.ratio (f ⁻¹' S) = v.ratio S := by
    funext n
    simp only [Scale.ratio, he]
    conv => rhs; arg 1; rw [← E]
    conv => rhs; arg 2; rw [← E]
    rfl
  rw [HasDensity, this, HasDensity]
variable (K : Type*) [Field K] [NumberField K]
lemma infinite_places : Infinite (FinPlace K) :=
  Infinite.of_surjective _ FinPlace.resPrime_surjective
def placeScale : Scale (FinPlace K) where
  height v := Ideal.absNorm v.asIdeal
  finite n := (Ideal.finite_setOfPred_absNorm_le n).preimage
    (f := IsDedekindDomain.HeightOneSpectrum.asIdeal)
    (fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext)
  infinite := infinite_places K
def primeScale : Scale Nat.Primes where
  height p := p.val
  finite n := (Set.finite_Iic n).preimage (f := fun p : Nat.Primes => p.val)
    (fun _ _ _ _ => Subtype.ext)
  infinite := inferInstance
variable {K}
abbrev PlaceDensity (S : Set (FinPlace K)) (d : ℝ) : Prop :=
  HasDensity (placeScale K) S d
abbrev PrimeDensity (S : Set Nat.Primes) (d : ℝ) : Prop :=
  HasDensity primeScale S d
variable (K) in
abbrev fullPlaces : Filter (FinPlace K) := (placeScale K).full
abbrev fullPrimes : Filter Nat.Primes := primeScale.full
lemma placeDensity_iff {S : Set (FinPlace K)} {d : ℝ} :
    PlaceDensity S d ↔
      Tendsto (fun n =>
        {v : FinPlace K | Ideal.absNorm v.asIdeal ≤ n ∧ v ∈ S}.ncard /
        ({v : FinPlace K | Ideal.absNorm v.asIdeal ≤ n}.ncard : ℝ))
        atTop (𝓝 d) :=
  Iff.rfl
lemma primeDensity_iff {S : Set Nat.Primes} {d : ℝ} :
    PrimeDensity S d ↔
      Tendsto (fun n =>
        {p : Nat.Primes | p.val ≤ n ∧ p ∈ S}.ncard /
        ({p : Nat.Primes | p.val ≤ n}.ncard : ℝ)) atTop (𝓝 d) :=
  Iff.rfl
lemma placeDensity_rank_one (h : Module.finrank ℚ K = 1)
    {S : Set Nat.Primes} {d : ℝ} :
    PlaceDensity {v : FinPlace K | v.resPrime ∈ S} d ↔ PrimeDensity S d :=
  density_preimage_bijective FinPlace.resPrime
    ⟨FinPlace.resPrime_injective h, FinPlace.resPrime_surjective⟩
    (funext fun v => v.absNorm_of_rank_one h) S d
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open Arith Arith.Local Filter
variable {K : IntermediateField ℚ ℂ} [NumberField K]
def Frobs (v : FinPlace K) : Set (GK K) :=
  {σ | ∃ p : Nat.Primes, ∃ ι : qbar →+* Qpbar p, finPlace K ι = v ∧ IsGeoFrobK K ι σ}
lemma frobs_nonempty (v : FinPlace K) : (Frobs v).Nonempty :=
  let ⟨σ, hσ⟩ := exists_geoFrobK K (pointAt v)
  ⟨σ, v.resPrime, pointAt v, finPlace_pointAt _, hσ⟩
def ClassSet {G : Type*} [Group G] (s : Set G) :=
  ∀ (a : G) ⦃x⦄, x ∈ s → a * x * a⁻¹ ∈ s
section
variable {G : Type*} [Group G] {s : Set G}
lemma ClassSet.iff (h : ClassSet s) (a x) :
    a * x * a⁻¹ ∈ s ↔ x ∈ s := by
  constructor
  · intro hx; simpa [← mul_assoc] using h a⁻¹ hx
  · exact fun hx => h _ hx
lemma ClassSet.compl (h : ClassSet s) : ClassSet sᶜ :=
  fun a x hx => mt (h.iff a x).mp hx
end
lemma classSet_frobs (v : FinPlace K) : ClassSet (Frobs v) := by
  rintro a σ ⟨p, ι, he, hσ⟩
  refine ⟨p, ι.comp (a⁻¹).val.toRingHom,
    ((finPlace_eq_iff ..).mpr (samePlace_pre ι a⁻¹).symm).trans he, ?_⟩
  rw [isGeoFrobK_pre K ι a⁻¹]
  simpa [← mul_assoc] using hσ
class Chebot : Prop where
  exists_density {K : IntermediateField ℚ ℂ} [NumberField K]
      {G : Type} [Group G] [Finite G]
      (q : GK K →* G) (surj : Function.Surjective q)
      (ho : IsOpen (q.ker : Set (GK K))) {s : Set G} (hs : ClassSet s) :
    PlaceDensity {v | ∃ σ ∈ Frobs v, q σ ∈ s} (s.ncard / (Nat.card G : ℝ))
  degree (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ v in fullPlaces K, v.f = 1
  tendsto_resPrime (K : IntermediateField ℚ ℂ) [NumberField K] :
    Tendsto FinPlace.resPrime (fullPlaces K) fullPrimes
lemma one_sub_compl {G : Type*} [Nonempty G] [Finite G] (s : Set G) :
    (1 : ℝ) - sᶜ.ncard / Nat.card G = s.ncard / Nat.card G := by
  have hp : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, Set.ncard_add_ncard_compl, div_self hp]
namespace Chebot
variable [Chebot] {G : Type} [Group G] [Finite G]
variable (q : GK K →* G) (surj : Function.Surjective q)
  (ho : IsOpen (q.ker : Set (GK K))) {s : Set G}
include surj ho
lemma forall_density (hs : ClassSet s) :
    PlaceDensity {v | ∀ σ ∈ Frobs v, q σ ∈ s} (s.ncard / (Nat.card G : ℝ)) := by
  simpa [one_sub_compl, Set.compl_ofPred] using (exists_density q surj ho hs.compl).compl
lemma frequently_lift (g : G) :
    ∃ᶠ v in fullPlaces K, ∃ σ ∈ Frobs v, q σ = g := by
  let s := {x | ∃ a, a * x * a⁻¹ = g}
  have hs : ClassSet s := by
    rintro a x ⟨b, hb⟩
    exact ⟨b * a⁻¹, by simpa [← mul_assoc] using hb⟩
  have hn : 0 < s.ncard := (Set.ncard_pos s.toFinite).mpr ⟨g, 1, by simp⟩
  have : 0 < Nat.card G := Nat.card_pos
  refine ((exists_density q surj ho hs).frequently (by positivity)).mono ?_
  rintro v ⟨σ, hσ, a, ha⟩
  obtain ⟨τ, rfl⟩ := surj a
  exact ⟨_, classSet_frobs v τ hσ, by rwa [map_mul, map_mul, map_inv]⟩
end Chebot
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev.CyclicPreimages ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev
open Arith Arith.Local Arith.CFT Arith.Prime.PIT Filter
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {G : Type} [Group G]
lemma mem_ones (p : Nat.Primes) (v : FinPlace K) :
    v ∈ ones K p ↔ v.resPrime = p ∧ v.f = 1 := by
  erw [ones, Finset.mem_filter, mem_pPlaces, ← Subtype.ext_iff]
  rfl
namespace Abelian
variable (q : GK K →* G) (sur : Function.Surjective q)
    (ho : IsOpen (q.ker : Set (GK K)))
def hits (g : G) (p : Nat.Primes) :=
  (ones K p).filter fun v => ∃ σ ∈ Frobs v, q σ = g
def eval (χ : G →* (↥qbar)ˣ) : G →* ℂ :=
  (qbar.val.toMonoidHom.comp (Units.coeHom _)).comp χ
def gal (χ : G →* (↥qbar)ˣ) : GalChar K :=
  ⟨(Units.coeHom _).comp (χ.comp q), Subgroup.isOpen_mono
    (fun x hx => by
      change ((χ (q x)) : qbar) = 1
      rw [MonoidHom.mem_ker.mp hx, map_one, Units.val_one]) ho⟩
open scoped IsMulCommutative in
lemma orthog [IsMulCommutative G] [Finite G] [Fintype (G →* (↥qbar)ˣ)] (g : G) :
    ∑ χ, eval χ g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  split_ifs with h
  · rw [h, ← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G qbar]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G qbar h
  have ne : eval χ g ≠ 1 :=
    fun he => hχ (Units.ext (Subtype.ext he))
  by_contra hn
  apply ne
  apply mul_right_cancel₀ hn
  rw [Finset.mul_sum, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl
variable [Reciprocity]
def ψ (χ : G →* (↥qbar)ˣ) : Hecke K := (gal q ho χ).hecke
include sur in
lemma ψ_eq_one (χ : G →* (↥qbar)ˣ) :
    ψ q ho χ = 1 ↔ χ = 1 := by
  rw [ψ, ← GalChar.hecke_one, GalChar.injective_hecke.eq_iff]
  constructor
  · intro he
    refine MonoidHom.ext fun g => ?_
    obtain ⟨σ, rfl⟩ := sur g
    exact Units.ext (show gal q ho χ σ = 1 from he ▸ rfl)
  · rintro rfl; exact CFT.Char.ext fun _ => rfl
variable [Finite G] [IsMulCommutative G]
lemma local_sum [Fintype (G →* (↥qbar)ˣ)] (g : G) (v : FinPlace K)
    (hu : ∀ χ, (ψ q ho χ).Unramified v) (σ : GK K) (hσ : σ ∈ Frobs v) :
    ∑ χ, eval χ g * ((ψ q ho χ).euler v : ℂ) =
      if q σ = g then (Nat.card G : ℂ) else 0 := by
  obtain ⟨p, ι, rfl, hσ⟩ := hσ
  refine (Finset.sum_congr rfl (fun χ _ => show _ = eval χ (g * (q σ)⁻¹) by
    rw [ψ, (gal q ho χ).match_hecke.euler ι (hu χ)
      (g := σ⁻¹) (by rwa [inv_inv]), map_mul, ← map_inv q]
    rfl)).trans ?_
  rw [orthog, mul_inv_eq_one, eq_comm (a := g)]
lemma expansion [Fintype (G →* (↥qbar)ˣ)] (g : G) :
    ∀ᶠ p in cofinite, ∑ χ, eval χ g * CharacterSums.weight (ψ q ho χ) p =
      (↑(Nat.card G) * ↑(hits q g p).card : ℂ) := by
  have hu := eventually_all.mpr (fun χ => (ψ q ho χ).eventually_unramified)
  filter_upwards [((eventually_cofinite.mp hu).image FinPlace.resPrime).compl_mem_cofinite]
    with p hp
  simp_rw [CharacterSums.weight, Finset.mul_sum]
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, hits, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  have huv : ∀ χ, (ψ q ho χ).Unramified v :=
    by_contra fun hn => hp ⟨v, hn, ((mem_ones ..).mp hv).1⟩
  split_ifs with h
  · obtain ⟨σ, hσ, he⟩ := h
    rw [local_sum q ho g v huv σ hσ, if_pos he]
  · obtain ⟨σ, hσ⟩ := frobs_nonempty v
    rw [local_sum q ho g v huv σ hσ, if_neg fun he => h ⟨σ, hσ, he⟩]
include sur ho
open scoped IsMulCommutative in
lemma hasMean [Thesis.LTheory.{0}] (g : G) :
    HasMean (fun p => (Nat.card G : ℝ) * (hits q g p).card) 1 := by
  have : Finite (G →* (↥qbar)ˣ) := (Nat.card_pos_iff.mp
    (by rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos)).2
  let := Fintype.ofFinite (G →* (↥qbar)ˣ)
  apply Boundary.hasMean (C := (Nat.card G : ℝ) * Module.finrank ℚ K)
  · refine CharacterSums.weight_boundary (ψ q ho) (fun χ => eval χ g) ?_ _ ?_
    · simp [ψ_eq_one q sur ho, eval]
    · simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using expansion q ho g
  · intro; positivity
  · intro p
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
    exact (Finset.card_filter_le ..).trans ((Finset.card_filter_le ..).trans
      (card_pPlaces_le K p.val))
end Abelian
lemma fiber_agree (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    (σ τ : GQ) (hu : inertia p.val ≤ localGal K (ι.comp σ.toRingHom))
    (hf : (finPlace K (ι.comp σ.toRingHom)).f = 1)
    (he : finPlace K (ι.comp σ.toRingHom) = finPlace K (ι.comp τ.toRingHom)) :
    σ⁻¹ * τ ∈ GK K := by
  have htop : localGal K (ι.comp σ.toRingHom) = ⊤ := by
    rw [← localField_eq_bot, localField_eq_bot_iff, FinPlace.deg,
      (inertia_le_localGal_iff ..).mp hu, one_mul, hf]
  obtain ⟨g, hg⟩ := ((finPlace_eq_iff ..).mp he).exists_post_eq
  have hg' : g ∈ localGal K (ι.comp σ.toRingHom) := htop ▸ trivial
  rw [mem_GK]
  intro x hx
  have e := hg x hx
  rw [← resQ_apply, (mem_GK K).mp ((mem_localGal ..).mp hg') x hx] at e
  change σ.symm (τ x) = x
  rw [← show σ x = τ x from ι.injective e, σ.symm_apply_apply]
section
variable [Fintype G] (q : GK K →* G) (fr : FinPlace K → GK K)
def pairs (g : G) (p : Nat.Primes) :=
  ((ones K p) ×ˢ Finset.univ).filter fun (v, x) => x⁻¹ * q (fr v) * x = g
lemma mem_pairs (g : G) (p : Nat.Primes) (v : FinPlace K) (x : G) :
    (v, x) ∈ pairs q fr g p ↔ v ∈ ones K p ∧ x⁻¹ * q (fr v) * x = g := by
  simp [pairs]
variable {q fr} (sur : Function.Surjective q)
    (hfr : ∀ v, fr v ∈ Frobs v)
include sur hfr
lemma pair_bound {g : G} (H : Subgroup G) (hg : g ∈ H)
    {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L)
    (he : GKrel K L = H.comap q)
    (q' : GK L →* H) (hq' : ∀ σ, (q' σ).val = q (Subgroup.inclusion (GK_antitone h) σ))
    (p : Nat.Primes) (hu : ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal L ι) :
    (pairs q fr g p).card ≤ Nat.card H * (Abelian.hits q' ⟨g, hg⟩ p).card := by
  have ex : ∀ v ∈ ones K p, ∃ ι : qbar →+* Qpbar p,
      finPlace K ι = v ∧ IsGeoFrobK K ι (fr v) := by
    intro v hv
    obtain ⟨r, ι, rfl, hι⟩ := hfr v
    have rp : r = p := (Subtype.ext (by simp) : (finPlace K ι).resPrime = r).symm.trans
      ((mem_ones ..).mp hv).1
    subst r
    exact ⟨ι, rfl, hι⟩
  choose! i hi hf using ex
  choose τ hτ using sur
  let j v x := (i v).comp (τ x).val.toRingHom
  have mem σ : (σ : GK K).val ∈ GK L ↔ q σ ∈ H := by
    rw [← mem_GKrel, he, Subgroup.mem_comap]
  have hj v (hv : v ∈ ones K p) x : finPlace K (j v x) = v := by
    exact ((finPlace_eq_iff ..).mpr (samePlace_pre (i v) (τ x)).symm).trans (hi v hv)
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun a => finPlace L (j a.1 a.2))
    ?_ _ ?_
  · rintro ⟨v, x⟩ hx
    obtain ⟨hv, hx⟩ := (mem_pairs ..).mp hx
    let σ := (τ x)⁻¹ * fr v * τ x
    have qs : q σ = g := by simpa [σ, hτ] using hx
    have sl : σ.val ∈ GK L := (mem _).mpr (by rwa [qs])
    have sf : IsGeoFrobK K (j v x) σ := by
      rw [isGeoFrobK_pre K _ (τ x)]
      simpa [σ, ← mul_assoc] using hf v hv
    have hd := sf.resDeg_eq h sl
    rw [resDeg_eq_f, resDeg_eq_f, hj v hv, ((mem_ones ..).mp hv).2] at hd
    exact Finset.mem_filter.mpr ⟨(mem_ones ..).mpr ⟨Subtype.ext (by simp), hd⟩, ⟨_, sl⟩,
      ⟨p, _, rfl, sf.baseChange h sl⟩,
      Subtype.ext ((hq' _).trans qs)⟩
  · intro w hw
    let t := {a ∈ pairs q fr g p | finPlace L (j a.1 a.2) = w}
    change t.card ≤ _
    rcases t.eq_empty_or_nonempty with he | ⟨⟨v, x⟩, hx⟩
    · rw [he, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨hx0, hx⟩ := Finset.mem_filter.mp hx
    have hv := ((mem_pairs ..).mp hx0).1
    have hd : (finPlace L (j v x)).f = 1 :=
      hx ▸ ((mem_ones ..).mp (Finset.mem_filter.mp hw).1).2
    have rel {u y} (hy : (u, y) ∈ t) : v = u ∧ x⁻¹ * y ∈ H := by
      obtain ⟨hy0, hy⟩ := Finset.mem_filter.mp hy
      have e := hx.trans hy.symm
      have e' := ((finPlace_eq_iff ..).mp e).of_le h
      have : v = u := by
        simpa only [hj v hv, hj u ((mem_pairs ..).mp hy0).1] using (finPlace_eq_iff ..).mpr e'
      subst u
      have hm := fiber_agree p (i v) (τ x) (τ y) (hu _) hd e
      exact ⟨rfl, by simpa only [map_mul, map_inv, hτ] using (mem ((τ x)⁻¹ * τ y)).mp hm⟩
    rw [← Set.ncard_coe_finset t, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun a => ⟨x⁻¹ * a.val.2, (rel a.prop).2⟩)
      (fun a b hab => Subtype.ext (Prod.ext
        ((rel a.prop).1.symm.trans (rel b.prop).1)
        (mul_left_cancel (congrArg Subtype.val hab))))
variable [Reciprocity] [Thesis.LTheory.{0}]
lemma majorant (ho : IsOpen (q.ker : Set (GK K))) (g : G) :
    ∃ w, HasMean w 1 ∧ ∀ᶠ p in cofinite, ((pairs q fr g p).card : ℝ) ≤ w p := by
  let H := Subgroup.zpowers g
  obtain ⟨L, _, h, he⟩ := exists_GKrel_eq (H.comap q) (Subgroup.isOpen_mono
    (fun σ hσ => Subgroup.mem_comap.mpr (by rw [MonoidHom.mem_ker.mp hσ]; exact H.one_mem))
    ho)
  let i := Subgroup.inclusion (GK_antitone h)
  let q' : GK L →* H := (q.comp i).codRestrict _ (fun σ =>
    Subgroup.mem_comap.mp (he ▸ mem_GKrel.mpr σ.prop : i σ ∈ H.comap q))
  have sur' : Function.Surjective q' := by
    rintro ⟨x, hx⟩
    obtain ⟨σ, rfl⟩ := sur x
    have : σ.val ∈ GK L := mem_GKrel.mp (he.symm ▸ Subgroup.mem_comap.mpr hx)
    exact ⟨⟨σ, this⟩, Subtype.ext rfl⟩
  have ho' : IsOpen (q'.ker : Set (GK L)) := by
    rw [show (q'.ker : Set (GK L)) = i ⁻¹' (q.ker : Set (GK K)) from
      Set.ext fun σ => MonoidHom.mem_ker.trans Subtype.ext_iff]
    exact ho.preimage (continuous_subtype_val.subtype_mk _)
  refine ⟨_, Abelian.hasMean q' sur' ho' ⟨g, Subgroup.mem_zpowers _⟩, ?_⟩
  filter_upwards [eventually_inertia_le L] with p hp
  exact_mod_cast pair_bound sur hfr H (Subgroup.mem_zpowers g) h he q' (fun _ => rfl) p hp
end
lemma log_nn (n : ℕ) : 0 ≤ Real.log n / n := by
  rcases n with _|n
  · simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (by positivity)
lemma hasMean_zero : HasMean (fun _ => 0) 0 := by
  simp [HasMean]
lemma sub {f g : Nat.Primes → ℝ} {x y} (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun p => f p - g p) (x - y) :=
  (Tendsto.sub hf hg).congr fun n => by rw [Finset.sum_sub_distrib, mul_sub]
lemma squeeze {f g h : Nat.Primes → ℝ} {x} (hf : HasMean f x) (hh : HasMean h x)
    (l : ∀ p, f p ≤ g p) (r : ∀ p, g p ≤ h p) : HasMean g x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hf hh
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => l p) (log_nn n))
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => r p) (log_nn n))
lemma squeeze_of_sum {I : Type} [Fintype I] (f : I → Nat.Primes → ℝ) (a : I → ℝ)
    (hs : HasMean (fun p => ∑ i, f i p) (∑ i, a i))
    (hm : ∀ i, ∃ w, HasMean w (a i) ∧ ∀ᶠ p in cofinite, f i p ≤ w p)
    (i : I) : HasMean (f i) (a i) := by
  choose v hv hm using hm
  let w i p := max (v i p) (f i p)
  have hw i : HasMean (w i) (a i) :=
    (hv i).congr ((hm i).mono fun p hp => (max_eq_left hp).symm)
  have sum0 : HasMean (fun p => ∑ i, (w i p - f i p)) 0 := by
    simpa [Finset.sum_sub_distrib] using sub (HasMean.sum hw) hs
  have term_nn i p : 0 ≤ w i p - f i p := sub_nonneg.mpr (le_max_right ..)
  have term0 : HasMean (fun p => w i p - f i p) 0 :=
    squeeze hasMean_zero sum0 (term_nn i)
      (fun p => Finset.single_le_sum (fun j _ => term_nn j p) (Finset.mem_univ i))
  simpa using sub (hw i) term0
section
variable [Fintype G]
variable (q : GK K →* G) (sur : Function.Surjective q)
  (ho : IsOpen (q.ker : Set (GK K)))
  (fr : FinPlace K → GK K) (hfr : ∀ v, fr v ∈ Frobs v)
lemma sum_pairs {s : Finset G} (hs : ClassSet (s : Set G)) (p : Nat.Primes) :
    ∑ g ∈ s, ((pairs q fr g p).card : ℝ) =
      Fintype.card G * ((ones K p).filter fun v => q (fr v) ∈ s).card := by
  rw [← Nat.cast_sum, ← Nat.cast_mul, mul_comm, ← Finset.card_univ, ← Finset.card_product]
  let F (a : FinPlace K × G) := a.2⁻¹ * q (fr a.1) * a.2
  congr 1
  refine (Finset.sum_card_fiberwise_eq_card_filter ((ones K p) ×ˢ Finset.univ) s F).trans ?_
  congr 1
  ext ⟨v, x⟩
  have : F (v,x) ∈ s ↔ q (fr v) ∈ s := by simpa [F] using hs.iff x⁻¹ (q (fr v))
  simp [this]
variable [Reciprocity] [Thesis.LTheory.{0}]
include sur ho hfr
lemma hasMean_pairs (g : G) : HasMean (fun p => ((pairs q fr g p).card : ℝ)) 1 := by
  refine squeeze_of_sum _ (fun _ => 1) ?_ (majorant sur hfr ho) g
  have hs : ClassSet ((Finset.univ : Finset G) : Set G) := by
    intro _ _ _; simp
  simp_rw [sum_pairs q fr hs]
  simpa using (hasMean_ones K).const_mul (Fintype.card G)
lemma hasMean_classSet {s : Finset G} (hs : ClassSet (s : Set G)) :
    HasMean (fun p => (((ones K p).filter fun v => q (fr v) ∈ s).card : ℝ))
      (s.card / (Fintype.card G : ℝ)) := by
  have h : HasMean (fun p => ∑ g ∈ s, ((pairs q fr g p).card : ℝ)) s.card := by
    simp_rw [← Finset.sum_attach s]
    simpa using HasMean.sum (fun g : s => hasMean_pairs q sur ho fr hfr g)
  simp_rw [sum_pairs q fr hs] at h
  simpa [div_eq_inv_mul, ← mul_assoc] using h.const_mul (Fintype.card G : ℝ)⁻¹
end
open Topology
def count (S : Set (FinPlace K)) (n : ℕ) :=
  (((placeScale K).finite n).toFinset).filter fun v => v ∈ S
lemma mem_count {S : Set (FinPlace K)} {v : FinPlace K} {n} :
    v ∈ count S n ↔ Ideal.absNorm v.asIdeal ≤ n ∧ v ∈ S := by
  rw [count, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl
lemma resPrime_le (v : FinPlace K) : v.resPrime.val ≤ v.asIdeal.absNorm := by
  rw [v.absNorm_eq]
  exact le_self_pow₀ v.resPrime.property.one_lt.le v.f_pos.ne'
lemma card_le (s : Finset (FinPlace K)) (t : Finset Nat.Primes)
    (h : ∀ v ∈ s, v.resPrime ∈ t) :
    s.card ≤ Module.finrank ℚ K * t.card :=
  Finset.card_le_mul_card_image_of_maps_to h _ fun p _ =>
    (Finset.card_le_card (fun _ hv =>
      mem_pPlaces.mpr (congrArg (fun a : Nat.Primes => a.val) (Finset.mem_filter.mp hv).2))).trans
      (card_pPlaces_le K p.val)
def high (S : Set (FinPlace K)) (n : ℕ) := (count S n).filter fun v => ¬ v.f = 1
lemma card_primes_le (n : ℕ) : (primes n).card ≤ n := by
  conv => rhs; rw [← Nat.card_Ioc 0 n |>.trans (Nat.sub_zero _)]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun p hp => Finset.mem_Ioc.mpr ⟨p.property.pos, mem_primes.mp hp⟩)
    Subtype.val_injective.injOn
lemma high_le (S : Set (FinPlace K)) (n : ℕ) :
    (high S n).card ≤ Module.finrank ℚ K * n.sqrt := by
  refine (card_le _ (primes n.sqrt) ?_).trans (Nat.mul_le_mul_left _ (card_primes_le _))
  intro v hv
  obtain ⟨hv, hf⟩ := Finset.mem_filter.mp hv
  rw [mem_primes, Nat.le_sqrt, ← sq]
  refine le_trans ?_ (mem_count.mp hv).1
  rw [v.absNorm_eq]
  exact pow_le_pow_right₀ v.resPrime.property.one_lt.le (by have := v.f_pos; omega)
def onesIn (S : Set (FinPlace K)) (p : Nat.Primes) :=
  (ones K p).filter fun v => v ∈ S
lemma count_eq (S : Set (FinPlace K)) (n : ℕ) :
    (count S n).card = ∑ p ∈ primes n, (onesIn S p).card + (high S n).card := by
  rw [← Finset.card_filter_add_card_filter_not (p := fun v => v.f = 1)]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (t := primes n) (f := FinPlace.resPrime)]
  · refine Finset.sum_congr rfl fun p hp => congrArg Finset.card ?_
    ext v
    simp only [onesIn, Finset.mem_filter, mem_count, mem_ones]
    exact ⟨fun ⟨⟨⟨_, hv⟩, hf⟩, he⟩ => ⟨⟨he, hf⟩, hv⟩,
      fun ⟨⟨he,hf⟩,hv⟩ => ⟨⟨⟨by simpa [v.absNorm_eq,hf,he] using mem_primes.mp hp,hv⟩,hf⟩,he⟩⟩
  · exact fun v hv => mem_primes.mpr
      ((resPrime_le v).trans (mem_count.mp (Finset.mem_filter.mp hv).1).1)
lemma tendsto_high (S : Set (FinPlace K)) :
    Tendsto (fun n : ℕ => Real.log n / n * (high S n).card) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hm := h.const_mul (Module.finrank ℚ K : ℝ)
  rw [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun n => mul_nonneg (log_nn n) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hle : (n.sqrt : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
  calc
    _ ≤ Real.log n / n * (Module.finrank ℚ K * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast high_le S n)
        (mul_le_mul_of_nonneg_left hle (by positivity))) (log_nn n)
    _ = _ := by field_simp; rw [Real.sq_sqrt (by positivity)]; ring
lemma tendsto_count {S : Set (FinPlace K)} {a}
    (h : HasMean (fun p => ((onesIn S p).card : ℝ)) a) :
    Tendsto (fun n : ℕ => Real.log n / n * (count S n).card) atTop (𝓝 a) := by
  simpa only [count_eq, Nat.cast_add, Nat.cast_sum, mul_add, add_zero] using
    Tendsto.add h (tendsto_high S)
variable [Thesis.LTheory.{0}]
lemma density {S : Set (FinPlace K)} {a}
    (h : HasMean (fun p => ((onesIn S p).card : ℝ)) a) :
    PlaceDensity S a := by
  have hu : HasMean (fun p => ((onesIn (Set.univ : Set (FinPlace K)) p).card : ℝ)) 1 := by
    simpa [onesIn] using hasMean_ones K
  have ht := (tendsto_count h).div (tendsto_count hu) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.log n / n ≠ 0 := div_ne_zero (Real.log_pos hn').ne' (lt_trans zero_lt_one hn').ne'
  rw [Pi.div_apply, Scale.ratio, mul_div_mul_left _ _ hl]
  have e (T : Set (FinPlace K)) :
      (count T n : Set _) = {v | (placeScale K).height v ≤ n ∧ v ∈ T} :=
    Set.ext fun _ => mem_count
  simp_rw [← Set.ncard_coe_finset, e]
  simp
lemma prime_mean : HasMean (fun _ => 1) 1 := by
  simpa using Cyclic.total (1 : GQ →* Unit) (fun _ => ⟨1, rfl⟩) (.const _)
lemma prime_mean_ind {s : Set Nat.Primes} {a : ℝ} (hs : PrimeDensity s a) :
    HasMean (fun p => if p ∈ s then 1 else 0) a := by
  have h := Tendsto.mul prime_mean hs
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [primeScale.total_atTop.eventually (eventually_gt_atTop 0)] with n hn
  have e : {p | primeScale.height p ≤ n} = primes n := Set.ext fun _ => mem_primes.symm
  rw [e, Set.ncard_coe_finset] at hn
  rw [Scale.ratio, e, show {p | primeScale.height p ≤ n ∧ p ∈ s} =
    (primes n).filter (· ∈ s) by ext; simp [mem_primes, primeScale],
    Set.ncard_coe_finset, Set.ncard_coe_finset, ← Finset.sum_filter]
  simp [mul_assoc, mul_div_cancel₀ _ hn.ne']
variable (K) in
lemma density_pull {s : Set Nat.Primes} (hs : PrimeDensity s 0) :
    PlaceDensity {v : FinPlace K | v.resPrime ∈ s} 0 := by
  have h := (prime_mean_ind hs).const_mul (Module.finrank ℚ K)
  rw [mul_zero] at h
  refine density (squeeze hasMean_zero h (fun _ => Nat.cast_nonneg _) fun p => ?_)
  split_ifs with hp
  · rw [mul_one, Nat.cast_le]
    exact (Finset.card_filter_le ..).trans
      ((Finset.card_filter_le ..).trans (card_pPlaces_le K p.val))
  · rw [mul_zero, Nat.cast_nonpos, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hv, (hv' : v.resPrime ∈ s)⟩ := Finset.mem_filter.mp hv
    exact hp (((mem_ones ..).mp hv).1 ▸ hv')
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open Arith Chebotarev
theorem Chebot.of_hypotheses [CFT.Reciprocity] [Thesis.LTheory.{0}] : Chebot where
  degree K _ := by
    refine density ?_
    have e p : onesIn {v : FinPlace K | v.f = 1} p = Prime.PIT.ones K p := by
      ext v
      simp [onesIn, mem_ones]
    simp_rw [e]
    exact Prime.PIT.hasMean_ones K
  tendsto_resPrime K _ := by
    intro s (hs : PrimeDensity s 1)
    change PlaceDensity (FinPlace.resPrime ⁻¹' s) 1
    have hc : PrimeDensity sᶜ 0 := by simpa using hs.compl
    simpa [Set.preimage, Set.compl_ofPred] using (density_pull K hc).compl
  exists_density {K} _ {G} _ _ q sur ho {s} hs := by
    classical
    let := Fintype.ofFinite G
    have sel (v) : ∃ σ ∈ Frobs v, (q σ ∈ s ↔ ∃ τ ∈ Frobs v, q τ ∈ s) := by
      by_cases h : ∃ τ ∈ Frobs v, q τ ∈ s
      · obtain ⟨τ, hτ, ht⟩ := h
        exact ⟨τ, hτ, (iff_of_true ht ⟨τ,hτ,ht⟩)⟩
      · obtain ⟨τ, hτ⟩ := frobs_nonempty v
        exact ⟨τ, hτ, iff_of_false (fun ht => h ⟨τ,hτ,ht⟩) h⟩
    choose fr hfr he using sel
    refine density ?_
    rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
    simpa only [onesIn, Set.mem_ofPred_eq, Set.mem_toFinset, he] using
      hasMean_classSet q sur ho fr hfr (s := s.toFinset) (by simpa)
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobExpansion ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Finset Filter Module NumberField
open OAI.NumberTheory.Transcendence Arith Local PeriodRelations.Frobenius Chebotarev.Abelian
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [IsGalois ℚ K]
open IntermediateField in
omit [IsGalois ℚ K] in
lemma abelian_subextension (g : Gal(K/ℚ)) :
    ∃ L : IntermediateField ℚ ℂ, ∃ h : L ≤ K, NumberField L ∧
      letI := incAlg h
      IsMulCommutative Gal(K/L) ∧ ∃ x : Gal(K/L), x.restrictScalars ℚ = g := by
  let H := Subgroup.zpowers g
  let L := (fixedField H).map K.val
  have h : L ≤ K := by
    rintro _ ⟨x, -, rfl⟩
    exact x.prop
  let := incAlg h
  refine ⟨L, h, NumberField.of_tower ℚ K L, ?_, ?_⟩
  · have hmem (x : Gal(K/L)) : x.restrictScalars ℚ ∈ H := by
      rw [← fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      exact x.commutes ⟨a, a, ha, rfl⟩
    refine ⟨⟨fun x y => AlgEquiv.restrictScalars_injective ℚ ?_⟩⟩
    change x.restrictScalars ℚ * y.restrictScalars ℚ =
      y.restrictScalars ℚ * x.restrictScalars ℚ
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨j, hj⟩ := hmem y
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  · refine ⟨{ g with commutes' := ?_ }, rfl⟩
    rintro ⟨_, a, ha, rfl⟩
    exact (mem_fixedField_iff H a).mp ha g (Subgroup.mem_zpowers g)
section
variable [NumberField L] (h : L ≤ K) [(GKrel L K).Normal]
lemma IsFrob.lift {v : FinPlace K} {g} (hg : IsFrob v g)
    (hf : (v.comap (inc h)).f = 1) :
    letI := incAlg h
    ∃ σ ∈ Frobs (v.comap (inc h)), g = ((restrictRel h σ)⁻¹).restrictScalars ℚ := by
  let := incAlg h
  have : IsGalois L K := galoisRel h
  obtain ⟨ι, he⟩ := exists_finPlace K v
  obtain ⟨σ, hσ⟩ := exists_geoFrobK L ι
  refine ⟨σ, ⟨v.resPrime, ι, ?_, hσ⟩, ?_⟩
  · simpa only [he] using (comap_finPlace ι h).symm
  · apply hg.eq_relative hf
    simpa only [he, map_inv] using isArithFrobAt_restrictRel h ι σ⁻¹ (by rwa [inv_inv])
end
open scoped IsMulCommutative in
lemma finite_dual (G : Type) [Group G] [IsMulCommutative G] [Finite G] :
    Finite (G →* (↥qbar)ˣ) :=
  (Nat.card_pos_iff.mp
    (by rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos)).2
theorem frobExpansion [CFT.Reciprocity] (g : Gal(K/ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (I : Type) (_ : Fintype I) (χ : I → CFT.Hecke L) (c : I → ℂ),
      (∑ i, if χ i = 1 then c i else 0) = 1 ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, c i * CharacterSums.weight (χ i) p = finrank ℚ K * (mass g p : ℂ) := by
  obtain ⟨L, h, hL, hc, x, hx⟩ := abelian_subextension g
  let := incAlg h
  have : IsGalois L K := IsGalois.tower_top_of_isGalois ℚ _ _
  have : (GKrel L K).Normal := (normal_GKrel_iff h).mpr inferInstance
  have ho : IsOpen ((restrictRel h).ker : Set (GK L)) := by
    rw [ker_restrictRel]
    exact isOpen_GKrel
  have := finite_dual Gal(K/L)
  let := Fintype.ofFinite (Gal(K/L) →* (↥qbar)ˣ)
  let χ := ψ (restrictRel h) ho
  let c := (eval · x⁻¹)
  refine ⟨L, hL, _, inferInstance, χ, c, ?_, ?_⟩
  · simp [χ, c, ψ_eq_one _ (restrictRel_surjective h) ho, eval]
  let C (g' : Gal(K/ℚ)) : ℂ := if g' = g then (Nat.card Gal(K/L) : ℂ) else 0
  let W u := ∑ i, c i * ((χ i).euler u : ℂ)
  have hloc : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ v ∈ pPlaces K p.val, ∀ g', IsFrob v g' →
        C g' = if (v.comap (inc h)).f = 1 then W (v.comap (inc h)) else 0 := by
    have hu := eventually_all.mpr (fun i => (χ i).eventually_unramified)
    filter_upwards [((eventually_cofinite.mp hu).image FinPlace.resPrime).compl_mem_cofinite]
      with p hp v hv g' hg
    split
    · rename_i hf
      have huv : ∀ i, (χ i).Unramified (v.comap (inc h)) :=
        of_not_not fun hn => hp ⟨_, hn, by simp [mem_pPlaces_iff.mp hv]⟩
      obtain ⟨σ, hσ, rfl⟩ := hg.lift h hf
      dsimp only [W, χ, c, C]
      rw [local_sum _ ho _ _ huv σ hσ, ← hx,
        (AlgEquiv.restrictScalars_injective ℚ).eq_iff, inv_eq_iff_eq_inv]
    · rename_i hf
      refine if_neg ?_
      rintro rfl
      exact hf ((hg.fixes_iff _).mp (by rw [← hx]; exact x.commutes))
  let := Fintype.ofFinite Gal(K/ℚ)
  filter_upwards [eventually_sum_ones _ C W hloc] with p hp
  simp only [CharacterSums.weight, mul_sum]
  rw [sum_comm, hp, ← finrank_mul_finrank ℚ L K, ← IsGalois.card_aut_eq_finrank L K]
  simp [C, mul_assoc]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Continuation ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
variable {K : Type*} [Field K] [NumberField K]
open Thesis
variable (ψ : Hecke K)
private lemma euler_exists {s : ℂ} (hs : 1 < s.re) :
    ∃ l : ℂ, l ≠ 0 ∧ HasProd (fun w => (ψ.eulerDen w s)⁻¹) l := by
  let f (w : FinPlace K) := -((ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s))
  have hf : Summable (fun w => ‖f w‖) :=
    (FinPlace.summable_absNorm K hs).of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => by
      rw [show ‖f w‖ = _ from norm_neg _]
      apply norm_euler_term_le)
  have hm := multipliable_one_add_of_summable hf
  have hn := tprod_one_add_ne_zero_of_summable (fun w => ψ.den_ne w (by linarith : s.re ≠ 0)) hf
  refine ⟨_, inv_ne_zero hn, ?_⟩
  unfold HasProd
  simp_rw [Finset.prod_inv_distrib]
  exact Tendsto.inv₀ hm.hasProd hn
lemma IsL.canonical {ψ : Hecke K} {S} {f} (hf : ψ.IsL S f) : ψ.L S = f := by
  have he : ∃ g, ψ.IsL S g := ⟨f,hf⟩
  rw [L, dif_pos he]
  refine meroNF_ext (x := 2) he.choose_spec.nf hf.nf ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
    (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
  exact (he.choose_spec.euler s hs).unique (hf.euler s hs)
private lemma isL_empty_and_eq :
    ψ.IsL ∅ (ψ.L ∅) ∧
    ∀ s, ψ.L ∅ =ᶠ[𝓝[≠] s] ψ.invArch * Z ψ.standard ψ := by
  let f := ψ.invArch * Z ψ.standard ψ
  let g := toMeromorphicNFOn f univ
  have hf : MeromorphicOn f univ :=
    fun s hs => (ψ.analyticAt_invArch s).meromorphicAt.mul
      ((Z_nf ..) hs).meromorphicAt
  have hg : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn ..
  have he (s) : g =ᶠ[𝓝[≠] s] f :=
    hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)
  have hL : ψ.IsL ∅ g := by
    refine ⟨hg,fun s hs => ?_⟩
    have hs' := zero_lt_one.trans hs
    have hf' : MeromorphicNFAt f s := (meromorphicNFAt_mul_iff_right
      (ψ.analyticAt_invArch s) (ψ.invArch_ne hs')).mpr (Z_nf _ ψ (mem_univ s))
    obtain ⟨l,-,hl⟩ := ψ.euler_exists hs
    have e : f s = l := ψ.standard_product hs' hl (ψ.test_standard.Z_hasProd ψ hs)
    rw [mero_eval (hg (mem_univ s)) hf' (he s), e]
    simpa using hl
  rw [hL.canonical]
  exact ⟨hL,he⟩
lemma L_empty_order (s) :
    meromorphicOrderAt (ψ.L ∅) s =
      meromorphicOrderAt ψ.invArch s + meromorphicOrderAt (Z ψ.standard ψ) s :=
  (meromorphicOrderAt_congr (ψ.isL_empty_and_eq.2 s)).trans
    (meromorphicOrderAt_mul (ψ.analyticAt_invArch s).meromorphicAt
      (Z_nf _ ψ (mem_univ s)).meromorphicAt)
lemma L_eq_arch_mul_Z {s} (h : ψ.invArch s ≠ 0) :
    ψ.L ∅ s = ψ.invArch s * Z ψ.standard ψ s :=
  mero_eval (ψ.isL_empty_and_eq.1.nf (mem_univ s))
    ((meromorphicNFAt_mul_iff_right (ψ.analyticAt_invArch s) h).mpr
      (Z_nf _ ψ (mem_univ s))) (ψ.isL_empty_and_eq.2 s)
lemma wtInt_step {k : ℤ} {a : WithTop ℤ} (h : k < a) : ((k + 1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (Int.add_one_le_iff.mpr (WithTop.coe_lt_coe.mp h))
private lemma L_empty_analytic (s : ℂ) (h : ψ = 1 → s ≠ 1) :
    AnalyticAt ℂ (ψ.L ∅) s := by
  apply (ψ.isL_empty_and_eq.1.nf (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [L_empty_order]
  have ha := ψ.analyticAt_invArch s
  by_cases he : ψ = 1 ∧ s = 0
  · obtain ⟨rfl,rfl⟩ := he
    have hn := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr
      (not_not.mpr invArch_one_zero)
    have hpos := wtInt_step (k := 0) (ha.meromorphicOrderAt_nonneg.lt_of_ne (Ne.symm hn))
    exact le_trans (by norm_num) (add_le_add hpos ((1 : Hecke K).test_standard.Z_order (.inl rfl)))
  exact add_nonneg ha.meromorphicOrderAt_nonneg (ψ.test_standard.Z_analytic ψ s
    (by grind)).meromorphicOrderAt_nonneg
variable (S : Finset (FinPlace K))
private def cut : ℂ → ℂ :=
  fun s => ∏ v ∈ S, ψ.eulerDen v s
private lemma cut_analytic (s) : AnalyticAt ℂ (ψ.cut S) s :=
  Finset.analyticAt_fun_prod _ (fun v _ => ψ.analyticAt_eulerDen v s)
private lemma cut_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.cut S s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => ψ.den_ne v hs
private lemma isL_cut : ψ.IsL S (ψ.L ∅ * ψ.cut S) where
  nf := by
    intro s hs
    by_cases h : s = 1
    · exact (meromorphicNFAt_mul_iff_left (ψ.cut_analytic S s)
        (ψ.cut_ne S (by simp [h]))).mpr (ψ.isL_empty_and_eq.1.nf hs)
    exact ((ψ.L_empty_analytic s (fun _ => h)).mul (ψ.cut_analytic S s)).meromorphicNFAt
  euler s hs := by
    have hc : HasProd (fun v => if v ∈ S then ψ.eulerDen v s else 1) (ψ.cut S s) := by
      have e : ψ.cut S s = ∏ v ∈ S, if v ∈ S then ψ.eulerDen v s else 1 :=
        Finset.prod_congr rfl (fun v hv => (if_pos hv).symm)
      rw [e]
      exact hasProd_prod_of_ne_finset_one (fun v hv => if_neg hv)
    convert! (ψ.isL_empty_and_eq.1.euler s hs).mul hc using 1
    funext v
    simp only [Finset.notMem_empty, ↓reduceIte]
    split
    · exact (inv_mul_cancel₀ (ψ.den_ne v (by linarith))).symm
    · rw [mul_one]
lemma isL_proof : ψ.IsL S (ψ.L S) :=
  (ψ.isL_cut S).canonical.symm ▸ ψ.isL_cut S
lemma L_excise_proof (s : ℂ) :
    ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  congrFun (ψ.isL_cut S).canonical s
lemma L_analytic_proof (s : ℂ) (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s := by
  rw [(ψ.isL_cut S).canonical]
  exact (ψ.L_empty_analytic s h).mul (ψ.cut_analytic S s)
lemma L_ne_proof (s : ℂ) (hs : 1 < s.re) : ψ.L S s ≠ 0 := by
  obtain ⟨l,hn,hl⟩ := ψ.euler_exists hs
  have he := (ψ.isL_empty_and_eq.1.euler s hs).unique (by simpa using hl)
  rw [L_excise_proof, he]
  exact mul_ne_zero hn (ψ.cut_ne S (by linarith))
lemma L_ord_one_eq_empty :
    meromorphicOrderAt (ψ.L S) 1 = meromorphicOrderAt (ψ.L ∅) 1 := by
  have ha := ψ.cut_analytic S 1
  rw [(ψ.isL_cut S).canonical, meromorphicOrderAt_mul
    ((ψ.isL_proof ∅).nf (mem_univ 1)).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (ψ.cut_ne S (by simp)), add_zero]
lemma L_ord_one_lower :
    (if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0) ≤ meromorphicOrderAt (ψ.L S) 1 := by
  split
  · next h =>
    rw [L_ord_one_eq_empty,L_empty_order,h]
    exact le_add_of_nonneg_of_le ((1 : Hecke K).analyticAt_invArch 1).meromorphicOrderAt_nonneg
      ((1 : Hecke K).test_standard.Z_order (.inr rfl))
  · next h => exact (ψ.L_analytic_proof S 1 (by simp [h])).meromorphicOrderAt_nonneg
end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection ===
section
noncomputable section
open Filter MeasureTheory Set
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT OAI.NumberTheory.Transcendence.Arith.Thesis
open scoped Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)
private lemma analytic_localZeta {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (ψ.localZeta v f) s := by
  refine DifferentiableOn.analyticAt ?_
    (Complex.continuous_re.continuousAt (Ioi_mem_nhds hs))
  intro t (ht : 0 < t.re)
  obtain ⟨a, ha, hat⟩ := exists_between ht
  obtain ⟨b, htb⟩ := exists_gt t.re
  let F (s : ℂ) (x : v.Completionˣ) := f x * ψ.localTwist v s x
  have hi (s : ℂ) (hs : 0 < s.re) : Integrable (F s) v.dmul := ψ.localZeta_integrable hf hs
  refine (HolomorphicIntegral.differentiableAt_integral (Complex.continuous_re.continuousAt (Ioo_mem_nhds hat htb))
    (fun z hz => (hi z (ha.trans hz.1)).aestronglyMeasurable)
    ((hi a ha).norm.add (hi b (ht.trans htb)).norm)
    (.of_forall fun x z hz => ⟨?_, ?_⟩)).differentiableWithinAt
  · have mx : (v.moduleCharacter x : ℂ) ≠ 0 := by exact_mod_cast (v.moduleCharacter_pos x).ne'
    simp_rw [F, ψ.localTwist_apply, Complex.cpow_def_of_ne_zero mx]
    fun_prop
  · change ‖F z x‖ ≤ ‖F a x‖ + ‖F b x‖
    rcases le_total (v.moduleCharacter x) 1 with h | h
    · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
      simp only [F, norm_mul, ψ.norm_localTwist, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (v.moduleCharacter_pos x) h hz.1.le)
        (norm_nonneg _)
    · apply le_add_of_nonneg_of_le (norm_nonneg _)
      simp only [F, norm_mul, ψ.norm_localTwist, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hz.2.le) (norm_nonneg _)
private lemma standard_ne (v : Place K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta v (ψ.standard v) s ≠ 0 := by
  cases v with
  | fin w =>
    rw [ψ.localZeta_standard_fin w hs]
    exact inv_ne_zero (ψ.den_ne w hs.ne')
  | inf w =>
    rw [ψ.localZeta_standard_inf w hs]
    exact ψ.gammaFactor_ne w hs
private lemma zero_of_standard {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    (hz : Z ψ.standard ψ s = 0) {f : Tests K} (hf : Test f) : Z f ψ s = 0 := by
  have he : ∀ᶠ v in cofinite, f v = ψ.standard v := by
    filter_upwards [hf.basic, ψ.test_standard.basic] with _ hv hv'
    exact hv.trans hv'.symm
  obtain ⟨S, hS⟩ := outside_finset he
  let R (t : ℂ) (v : Place K) := ψ.localZeta v (f v) t / ψ.localZeta v (ψ.standard v) t
  let F (t : ℂ) := ∏ v ∈ S, R t v
  have ha (t : ℂ) (ht : 0 < t.re) : AnalyticAt ℂ F t :=
    Finset.analyticAt_fun_prod _ (fun v _ =>
      (analytic_localZeta ψ (hf.each v) ht).div
        (analytic_localZeta ψ (ψ.test_standard.each v) ht) (standard_ne ψ v ht))
  have eq : Z f ψ =ᶠ[𝓝[≠] 2] F * Z ψ.standard ψ := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2 : ℂ).re by norm_num)] with t ht
    have ht' := zero_lt_one.trans ht
    have hp : HasProd (R t) (F t) := by
      apply hasProd_prod_of_ne_finset_one
      intro v hv
      simp only [R, hS v hv, div_self (standard_ne ψ v ht')]
    apply (hf.Z_hasProd ψ ht).unique
    convert! hp.mul (ψ.test_standard.Z_hasProd ψ ht) using 1
    exact funext fun v => (div_mul_cancel₀ _ (standard_ne ψ v ht')).symm
  have hm (g : Tests K) : MeromorphicOn (Z g ψ) {t | 0 < t.re} :=
    fun t _ => (Z_nf g ψ (mem_univ t)).meromorphicAt
  have hmF : MeromorphicOn F {t | 0 < t.re} := fun t ht => (ha t ht).meromorphicAt
  have heq := mero_eq_on (convex_halfSpace_re_gt 0).isPreconnected
    (hm f) (hmF.mul (hm ψ.standard)) (show 0 < (2 : ℂ).re by norm_num) eq (y := s) hs
  have haz := ψ.test_standard.Z_analytic ψ s
    (fun _ => ⟨by rintro rfl; simp at hs, by rintro rfl; simp at hs1⟩)
  rw [mero_eval (Z_nf f ψ (mem_univ s)) ((ha s hs).mul haz).meromorphicNFAt heq,
    Pi.mul_apply, hz, mul_zero]
theorem hecke_reflect {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    (hz : ψ.L ∅ s = 0) : ψ⁻¹.L ∅ (1 - s) = 0 := by
  have hpos : 0 < (1 - s).re := by simpa using hs1
  rw [ψ.L_eq_arch_mul_Z (ψ.invArch_ne hs)] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (ψ.invArch_ne hs)
  rw [ψ⁻¹.L_eq_arch_mul_Z (ψ⁻¹.invArch_ne hpos), ψ⁻¹.test_standard.Z_fe,
    inv_inv, sub_sub_cancel, zero_of_standard ψ hs hs1 hz' ψ⁻¹.test_standard.hat, mul_zero]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial ===
section
section
open NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable [Thesis.LTheory.{0}] (K : Type) [Field K] [NumberField K]
open OAI.NumberTheory.Transcendence.Artin in
theorem trivialL_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    (1 : Hecke K).L ∅ s = dedekindZeta K s := by
  refine ((1 : Hecke K).L_empty_hasProd hs).unique ?_
  simpa [Hecke.eulerDen, Dedekind.weight] using Dedekind.euler K hs
theorem exists_of_trivialL : ∃ g, IsContinuation K g := by
  let ψ : Hecke K := 1
  let f := (· - 1) * ψ.L ∅
  let g := toMeromorphicNFOn f Set.univ
  have ha (s : ℂ) : AnalyticAt ℂ (· - 1) s := by fun_prop
  have hf : MeromorphicOn f Set.univ :=
    fun s _ => (ha s).meromorphicAt.mul (ψ.L_meromorphicAt ∅ s)
  have hf' (s : ℂ) (hs : s ≠ 1) : AnalyticAt ℂ f s :=
    (ha s).mul (ψ.L_analyticAt ∅ (fun _ => hs))
  have hg (s : ℂ) : MeromorphicNFAt g s :=
    meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ s)
  have ho : meromorphicOrderAt g 1 = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ 1),
      meromorphicOrderAt_mul (ha 1).meromorphicAt (ψ.L_meromorphicAt ∅ 1),
      meromorphicOrderAt_id_sub_const, ψ.L_order_one, if_pos (show ψ = 1 from rfl)]
    norm_num
  refine ⟨g, ?_, (hg 1).meromorphicOrderAt_eq_zero_iff.mp ho, ?_⟩
  · intro s
    refine ((hg s).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
    by_cases hs : s = 1
    · rw [hs, ho]
    · rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ s)]
      exact (hf' s hs).meromorphicOrderAt_nonneg
  · intro s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    rw [← trivialL_eq_dedekindZeta K hs]
    change toMeromorphicNFOn f Set.univ s = f s
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.mpr (hf' s ne).meromorphicNFAt]
variable {K}
theorem IsContinuation.meromorphicZeta_eq_L {g : ℂ → ℂ} (hg : IsContinuation K g) :
    meromorphicZeta g = (1 : Hecke K).L ∅ := by
  let ψ : Hecke K := 1
  funext s
  exact Thesis.mero_eval (hg.meromorphicNFAt s) (ψ.L_meromorphicNFAt ∅ s)
    (hg.meromorphic_unique (ψ.L_meromorphicOn ∅)
      (fun _ hs => trivialL_eq_dedekindZeta K hs) s)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke (parameterized on Thesis.LTheory) ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter OAI.NumberTheory.Transcendence Arith PeriodRelations.Frobenius.CharacterSums
open scoped Topology Classical
variable {K : Type} [Field K] [NumberField K] (χ : CFT.Hecke K)
variable [Thesis.LTheory.{0}]
namespace HeckePrimeAux
section Error
open Arith.Prime.PIT.Analytic (normReal norm_two norm_eq norm_pos card_bound)
private def lower : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))
private lemma lower_pos : 0 < lower :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
private lemma lower_le_d (v : FinPlace K) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    lower ≤ ‖d χ v s‖ := by
  have h := norm_add_le (d χ v s) (x χ v s)
  rw [show d χ v s + x χ v s = 1 by simp [d], norm_one] at h
  exact sub_le_iff_le_add.mpr (h.trans (by
    gcongr
    exact (x_bound χ v hs).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (norm_two v) (by norm_num))))
private lemma bound_error {ε : ℝ} (hε : 0 < ε) (v : FinPlace K) {s : ℂ}
    (hs : 1 / 2 + 2 * ε ≤ s.re) :
    ‖error χ v s‖ ≤ 1 / ε / lower * (v.resPrime.val : ℝ) ^ (-1 - 2 * ε) := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have hl := lower_pos
  have hv := norm_pos v
  have hp : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ ε / ε * (normReal v ^ (-(1 / 2 + 2 * ε))) ^ j / lower := by
      gcongr
      · exact Real.log_le_rpow_div hv.le hε
      · exact x_bound χ v hs
      · exact lower_le_d χ v (by linarith)
    _ = 1 / ε / lower * normReal v ^ (ε + -(1 / 2 + 2 * ε) * (j : ℝ)) := by
      rw [Real.rpow_add hv, Real.rpow_mul_natCast hv.le]; ring
    _ ≤ _ := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
        (by positivity)
      unfold j
      split
      · next h => rw [h]; push_cast; linarith
      · have : 2 ≤ (v.f : ℝ) := by
          exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        nlinarith
private lemma analyticAt_E {s : ℂ} (hs : 1 / 2 < s.re) : AnalyticAt ℂ (E χ) s := by
  obtain ⟨ε, hε, hsε⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 / 2 + 2 * ε < s.re :=
    ⟨(s.re - 1 / 2) / 4, by linarith, by linarith⟩
  have hU : IsOpen {z : ℂ | 1 / 2 + 2 * ε < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  let majorant (p : Nat.Primes) := 1 / ε / lower * (p.val : ℝ) ^ (-1 - 2 * ε)
  have hsum : Summable majorant :=
    ((Real.summable_nat_rpow.mpr (by linarith)).subtype Nat.Prime).mul_left _
  refine (Complex.differentiableOn_tsum_of_summable_norm (F := term χ)
    (hsum.mul_left (Module.finrank ℚ K : ℝ)) ?_ hU ?_).analyticAt (hU.mem_nhds hsε)
  · intro p
    refine DifferentiableOn.fun_sum fun v _ =>
      .div (by unfold x; fun_prop) (by unfold d x; fun_prop) ?_
    intro z (hz : 1 / 2 + 2 * ε < z.re)
    exact norm_pos_iff.mp (lower_pos.trans_le (lower_le_d χ v (by linarith)))
  · intro p z (hz : 1 / 2 + 2 * ε < z.re)
    refine (norm_sum_le_of_le _ (n := fun _ => majorant p) (fun v hv => ?_)).trans ?_
    · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
      exact he ▸ bound_error χ hε v hz.le
    rw [Finset.sum_const, nsmul_eq_mul]
    have := lower_pos
    exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold majorant; positivity)
end Error
section Log
private def regular (s : ℂ) :=
  limUnder (𝓝[≠] s) (fun z => logDeriv (L χ)⁻¹ z - res χ s / (z - s))
private lemma res_eq_zero {s : ℂ} (hne : L χ s ≠ 0) :
    res χ s = 0 := by
  have hnf : MeromorphicNFAt (L χ) s := χ.L_meromorphicNFAt ∅ s
  simp [res, hnf.meromorphicOrderAt_eq_zero_iff.mpr hne]
private lemma regular_eq {s : ℂ} (hne : L χ s ≠ 0) :
    regular χ s = logDeriv (L χ)⁻¹ s := by
  have hnf : MeromorphicNFAt (L χ) s := χ.L_meromorphicNFAt ∅ s
  have ha : AnalyticAt ℂ (L χ) s := hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (hnf.meromorphicOrderAt_eq_zero_iff.mpr hne).ge
  have hc : ContinuousAt (logDeriv (L χ)⁻¹) s :=
    ((ha.inv hne).deriv.div (ha.inv hne) (inv_ne_zero hne)).continuousAt
  simpa [regular, res_eq_zero χ hne] using
    (continuousAt_iff_punctured_nhds.mp hc).limUnder_eq
private lemma analytic_regular_sub (s : ℂ) :
    AnalyticAt ℂ (fun z => regular χ z - res χ s / (z - s)) s := by
  have hm : MeromorphicAt (L χ) s := χ.L_meromorphicAt ∅ s
  have hEq : logDeriv (L χ)⁻¹ =ᶠ[𝓝[≠] s] regular χ := by
    have ho : meromorphicOrderAt (L χ) s ≠ ⊤ := by rw [order_eq]; simp
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp ho]
      with z hz using (regular_eq χ hz).symm
  have hm' : MeromorphicAt (regular χ) s :=
    (hm.inv.deriv.div hm.inv).congr hEq
  refine MeromorphicAt.analyticAt (hm'.sub (by fun_prop)) ?_
  obtain ⟨g, hg, he⟩ := pole χ s
  have ht : Tendsto (fun z => logDeriv (L χ)⁻¹ z - res χ s / (z - s))
      (𝓝[≠] s) (𝓝 (g s)) := by
    apply (continuousAt_iff_punctured_nhds.mp hg).congr'
    filter_upwards [he] with z hz
    rw [hz]
    ring
  have hreg : regular χ s = g s := ht.limUnder_eq
  rw [continuousAt_iff_punctured_nhds, sub_self, div_zero, sub_zero, hreg]
  exact ht.congr' (hEq.sub (EventuallyEq.refl ..))
end Log
private def series (s : ℂ) : ℂ := regular χ s - E χ s
private theorem series_sub {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (fun z => series χ z - res χ s / (z - s)) s := by
  simp_rw [series, sub_right_comm _ (E χ _)]
  exact (analytic_regular_sub χ s).sub (analyticAt_E χ hs)
private theorem series_sum {s : ℂ} (hs : 1 < s.re) :
    res χ s = 0 ∧ HasSum (fun p => summand (weight χ) p s) (series χ s) := by
  have h : L χ s ≠ 0 := χ.L_ne_zero ∅ hs
  refine ⟨res_eq_zero χ h, ?_⟩
  rw [series, regular_eq χ h]
  exact F_sum χ hs
private theorem summand_diff (a : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :
    a p * dLog p * Complex.exp ((1 - s) * Real.log p.val) =
      summand a p s - summand a p (s + 1) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have he : Complex.exp (Real.log p.val) = (p.val : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp, Complex.ofReal_natCast]
  have hp' : (p.val : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [summand, summand, neg_add_rev, add_mul, neg_one_mul, Complex.exp_add, Complex.exp_neg, he,
    show 1 - s = 1 + -s from sub_eq_add_neg _ _, add_mul, one_mul, Complex.exp_add, he, dLog]
  push_cast
  field_simp
end HeckePrimeAux
open HeckePrimeAux
theorem hecke_hasResidues :
    HasResidues (fun p => weight χ p * dLog p)
      (fun s => -((meromorphicOrderAt (χ.L ∅) s).untop₀ : ℂ)) := by
  suffices HasResidues (fun p => weight χ p * dLog p) (fun s => (res χ s : ℂ)) by
    simpa only [res, L, Int.cast_neg] using this
  refine ⟨fun s => series χ s - series χ (s + 1), fun s hs => ?_, fun s hs => ?_⟩
  · simp_rw [sub_right_comm _ (series χ (_ + 1))]
    have h : 1 < (s + 1).re := by simp; linarith
    have ha : AnalyticAt ℂ (series χ) (s + 1) := by
      simpa [(series_sum χ h).1] using series_sub χ (lt_trans (by norm_num) h)
    exact (series_sub χ hs).sub (ha.comp (f := fun z => z + 1) (by fun_prop))
  · have h : 1 < (s + 1).re := by simp; linarith
    refine ⟨by simp [(series_sum χ hs).1], ?_⟩
    simp_rw [summand_diff]
    exact (series_sum χ hs).2.sub (series_sum χ h).2
theorem hecke_residue {s : ℂ} (hs : 1 ≤ s.re) :
    -((meromorphicOrderAt (χ.L ∅) s).untop₀ : ℂ) =
      if s = 1 ∧ χ = 1 then 1 else 0 := by
  rw [← Int.cast_neg]
  change (res χ s : ℂ) = _
  by_cases h : s = 1
  · subst s; simp [res_one]
  · simp [h, res_eq_zero χ (nonvanishing χ hs h)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end


section
namespace ERHNonvan
open Filter
open scoped Topology
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums

theorem nonvanishing_re_ge_one (hL : Thesis.LTheory.{0}) :
    ∀ (K : Type) [Field K] [NumberField K] (Φ : ℂ → ℂ),
      Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
      ∀ z : ℂ, 1 ≤ z.re → Φ z ≠ 0 := by
  letI := hL
  intro K _ _ Φ hΦ_diff hΦ_eq z hz
  obtain ⟨g, hg⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.exists_of_trivialL K
  have hEv : ∀ᶠ w : ℂ in 𝓝 (2 : ℂ), (1 : ℝ) < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hEq : Set.EqOn Φ g Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hΦ_diff.differentiableOn.analyticOnNhd isOpen_univ)
      (hg.entire.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) ?_
    filter_upwards [hEv] with w hw
    rw [hΦ_eq w hw, hg.eqOn w hw]
  rw [hEq (Set.mem_univ z)]
  by_cases h1 : z = 1
  · subst h1; exact hg.one_ne_zero
  · let ψ : Hecke K := 1
    let f := (· - 1) * ψ.L ∅
    have ha (w : ℂ) : AnalyticAt ℂ (· - 1) w := by fun_prop
    have hf : MeromorphicOn f Set.univ :=
      fun w _ => (ha w).meromorphicAt.mul (ψ.L_meromorphicAt ∅ w)
    have hf' (w : ℂ) (hw : w ≠ 1) : AnalyticAt ℂ f w :=
      (ha w).mul (ψ.L_analyticAt ∅ (fun _ => hw))
    have hg_eq_toNF : Set.EqOn g (toMeromorphicNFOn f Set.univ) Set.univ := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (hg.entire.differentiableOn.analyticOnNhd isOpen_univ)
        (by
          intro w _
          have hnf := meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ w)
          refine hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
          by_cases hw : w = 1
          · rw [hw, meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ 1),
              meromorphicOrderAt_mul (ha 1).meromorphicAt (ψ.L_meromorphicAt ∅ 1),
              meromorphicOrderAt_id_sub_const, ψ.L_order_one, if_pos (show ψ = 1 from rfl)]
            norm_num
          · rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ w)]
            exact (hf' w hw).meromorphicOrderAt_nonneg)
        isPreconnected_univ (Set.mem_univ (2 : ℂ)) ?_
      filter_upwards [hEv] with w hw
      have hwn : w ≠ 1 := by rintro rfl; simp at hw
      rw [hg.eqOn w hw, ← OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K hw]
      change f w = toMeromorphicNFOn f Set.univ w
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ w),
        toMeromorphicNFAt_eq_self.mpr (hf' w hwn).meromorphicNFAt]
    have hgz : g z = (z - 1) * ψ.L ∅ z := by
      change g z = f z
      rw [hg_eq_toNF (Set.mem_univ z), toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ z),
        toMeromorphicNFAt_eq_self.mpr (hf' z h1).meromorphicNFAt]
    rw [hgz]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (nonvanishing ψ hz h1)

end ERHNonvan
end


section
open Finset Filter Module
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R3_H1_R1_H1_R1.H3 := by
  intro hL hCFT
  letI : Thesis.LTheory.{0} := hL
  haveI : CFT.Full := hCFT
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ g
    obtain ⟨L, hL', I, hI, χ, c, hmain, hexp⟩ := frobExpansion g
    let a := (finrank ℚ K : ℂ)⁻¹
    have h := (HasResidues.sum (t := univ)
      (fun i _ => (hecke_hasResidues (χ i)).mul (c i))).mul a
    refine ⟨_, h.congr_cofinite ?_, ?_, primeWeight_nonneg g, primeWeight_le g⟩
    · filter_upwards [hexp] with p hp
      simp only [primeWeight, Complex.ofReal_mul, ← mul_assoc, ← sum_mul, hp]
      have hd : (finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
      rw [inv_mul_cancel₀ hd, one_mul]
    · intro s hs
      simp only [hecke_residue _ hs.ge]
      by_cases he : s = 1
      · simp [he, a, hmain]
      · simp [he]
  · intro K _ _
    obtain ⟨g, hg⟩ := exists_of_trivialL K
    refine ⟨g, hg, ?_⟩
    intro s hs hs' hz
    have h0 : s ≠ 0 := by rintro rfl; simp at hs
    have h1 : s ≠ 1 := by rintro rfl; simp at hs'
    have h1' : 1 - s ≠ 1 := by simpa using h0
    rw [← meromorphicZeta_zero_iff h1, hg.meromorphicZeta_eq_L] at hz
    rw [← meromorphicZeta_zero_iff h1', hg.meromorphicZeta_eq_L]
    simpa only [inv_one] using hecke_reflect (1 : CFT.Hecke K) hs hs' hz
  · intro K _ _ g hg
    rw [hg.meromorphicZeta_eq_L]
    simpa [OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.weight,
      OAI.NumberTheory.Transcendence.Arith.Prime.PIT.ones] using
      hecke_hasResidues (1 : CFT.Hecke K)
  · exact ERHNonvan.nonvanishing_re_ge_one hL
end
