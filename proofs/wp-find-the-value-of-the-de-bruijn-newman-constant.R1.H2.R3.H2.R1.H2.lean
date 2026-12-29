import OMAReductions.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R3_H2_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace WidthLE
section Semiring
variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}
lemma mono (hx : WidthLE x h) (h' : h ≤ k) : WidthLE x k :=
  fun σ => (hx σ).trans (Real.exp_le_exp.mpr h')
lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le
lemma one : WidthLE (1 : R) 0 := by
  intro σ; simp
lemma map {S : Type*} [Semiring S] (hx : WidthLE x h) (f : R →+* S) :
    WidthLE (f x) h :=
  fun σ => hx (σ.comp f)
lemma natCast {n : ℕ} (hn : n ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_natCast, Complex.norm_natCast]
lemma mul (hx : WidthLE x h) (hy : WidthLE y k) : WidthLE (x * y) (h + k) := by
  intro σ
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (Real.exp_pos _).le
lemma pow (hx : WidthLE x h) (n : ℕ) : WidthLE (x ^ n) (n * h) := by
  intro σ
  rw [map_pow, norm_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx σ) _
lemma add_of_le (hx : WidthLE x h) (hy : WidthLE y k) {u : ℝ}
    (hu : Real.exp h + Real.exp k ≤ Real.exp u) : WidthLE (x + y) u := by
  intro σ
  rw [map_add]
  exact (norm_add_le _ _).trans ((add_le_add (hx σ) (hy σ)).trans hu)
lemma add_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x + y) (h + Real.log 2) := by
  apply hx.add_of_le hy
  rw [Real.exp_add, Real.exp_log (by norm_num), mul_two]
lemma add (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x + y) (max h k + Real.log 2) :=
  (hx.mono (le_max_left h k)).add_same (hy.mono (le_max_right h k))
variable {ι : Type*} {s : Finset ι} {f : ι → R}
lemma sum_of_le {u : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (u i))
    (hs : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp h) : WidthLE (∑ i ∈ s, f i) h := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le_of_le _ (fun i hi => hf i hi σ)).trans hs
lemma sum_of_card (hf : ∀ i ∈ s, WidthLE (f i) h)
    (hs : s.card ≤ Real.exp k) : WidthLE (∑ i ∈ s, f i) (h + k) := by
  apply sum_of_le hf
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
lemma sum (hf : ∀ i ∈ s, WidthLE (f i) h) :
    WidthLE (∑ i ∈ s, f i) (h + Real.log s.card) := by
  apply sum_of_card hf
  rcases (Nat.cast_nonneg (α := ℝ) s.card).eq_or_lt with he | hp
  · exact he ▸ (Real.exp_pos _).le
  exact (Real.exp_log hp).ge
end Semiring
lemma prod {R : Type*} [CommSemiring R] {ι : Type*} {s : Finset ι} {f : ι → R}
    {h : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (h i)) :
    WidthLE (∏ i ∈ s, f i) (∑ i ∈ s, h i) := by
  intro σ
  rw [map_prod, norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => hf i hi σ)
section Ring
variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}
lemma intCast {n : ℤ} (hn : |(n : ℝ)| ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_intCast, Complex.norm_intCast]
lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ
lemma sub (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x - y) (max h k + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma sub_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x - y) (h + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add_same hy.neg
end Ring
end WidthLE
open NumberField
variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}
lemma exists_embedding_of_ringOfIntegers (σ : 𝓞 K →+* ℂ) :
    ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  have inj : Function.Injective σ := by
    let := σ.toAlgebra
    exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
      (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩
omit [NumberField K] in
lemma WidthLE.embedding (hx : WidthLE x h) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ Real.exp h :=
  hx (σ.comp (algebraMap _ _))
omit [NumberField K] in
lemma WidthLE.place (hx : WidthLE x h) (v : InfinitePlace K) :
    v x ≤ Real.exp h := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact hx.embedding _
lemma WidthLE.of_embedding (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp h) : WidthLE x h := by
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' x]
  exact hx σ'
lemma WidthLE.of_place (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp h) : WidthLE x h :=
  .of_embedding fun σ => hx (.mk σ)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Module
variable {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K} {h : ℝ}
lemma absNorm_span_eq_prod (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) =
      ∏ v : InfinitePlace K, v x ^ v.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Ideal.absNorm_span_singleton,
    Nat.cast_natAbs]
  norm_cast
lemma WidthLE.absNorm_span_le (hx : WidthLE x h) :
    Ideal.absNorm (Ideal.span {x}) ≤ Real.exp (finrank ℚ K * h) := by
  rw [absNorm_span_eq_prod, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun v _ => pow_nonneg (apply_nonneg v _) _)
    (fun v _ => pow_le_pow_left₀ (apply_nonneg v _) (hx.place v) _)
lemma WidthLE.eq_of_sub_mem (hx : WidthLE x h) (hy : WidthLE y h) {I : Ideal (𝓞 K)}
    (hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I) (he : x - y ∈ I) :
    x = y := by
  by_contra hne
  have hp : 0 < Ideal.absNorm (Ideal.span {x - y}) := by
    rwa [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot, sub_eq_zero]
  have hle := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem I).mpr he))
  exact not_le_of_gt hi ((Nat.cast_le.mpr hle).trans (hx.sub_same hy).absNorm_span_le)
lemma WidthLE.eq_of_map_eq (hx : WidthLE x h) (hy : WidthLE y h)
    {m : ℕ} (hm : 0 < m) (hl : finrank ℚ K * (h + Real.log 2) < Real.log m)
    (f : 𝓞 K →+* ZMod m) (he : f x = f y) : x = y := by
  apply hx.eq_of_sub_mem hy (I := RingHom.ker f) _ (by rw [RingHom.mem_ker, map_sub, he, sub_self])
  have e : Ideal.absNorm (RingHom.ker f) = m :=
    (Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)).toEquiv).trans
      (Nat.card_zmod _)
  rw [e]
  exact (Real.lt_log_iff_exp_lt (by positivity)).mp hl
abbrev WidthBox (K : Type*) [Field K] [NumberField K] (h : ℝ) :=
  {x : 𝓞 K // WidthLE x h}
private lemma box_bound (K : Type*) [Field K] [NumberField K] (h : ℝ) :
    Finite (WidthBox K h) ∧
    Nat.card (WidthBox K h) ≤ (2 * Real.exp h + 1) ^ finrank ℚ K := by
  let m := ⌊2 * Real.exp h⌋₊ + 1
  have hm : 2 * Real.exp h < m := by
    simpa [m] using Nat.lt_floor_add_one (2 * Real.exp h)
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have e : Ideal.absNorm I = m ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I := by
    rw [e, Nat.cast_pow, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num), mul_comm]
    exact pow_lt_pow_left₀ hm (by positivity) Module.finrank_pos.ne'
  have : Finite (𝓞 K ⧸ I) := Nat.card_pos_iff.mp (show 0 < Ideal.absNorm I from
    Nat.cast_pos.mp ((Real.exp_pos _).trans hi)) |>.2
  let f : WidthBox K h → 𝓞 K ⧸ I := fun x => Ideal.Quotient.mk I x.val
  have hinj : Function.Injective f := fun x y he =>
    Subtype.ext (x.prop.eq_of_sub_mem y.prop hi (Ideal.Quotient.eq.mp he))
  refine ⟨Finite.of_injective f hinj, ?_⟩
  have hc : Nat.card (WidthBox K h) ≤ Ideal.absNorm I :=
    show _ ≤ Nat.card (𝓞 K ⧸ I) from Nat.card_le_card_of_injective f hinj
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [e, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by simpa [m] using Nat.floor_le (by positivity : 0 ≤ 2 * Real.exp h)) _
instance : Finite (WidthBox K h) := (box_bound K h).1
instance : Nonempty (WidthBox K h) := ⟨0, WidthLE.zero⟩
lemma log_card_widthBox_le (K : Type*) [Field K] [NumberField K] {h : ℝ} (hh : 0 ≤ h) :
    Real.log (Nat.card (WidthBox K h)) ≤ finrank ℚ K * (h + Real.log 3) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos), Real.exp_nat_mul, Real.exp_add,
    Real.exp_log (by norm_num)]
  exact (box_bound K h).2.trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp h]) _)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Balance ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField NumberField.mixedEmbedding
variable (K : Type*) [Field K] [NumberField K]
private lemma cone_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ fundamentalCone K, mixedEmbedding.norm x = 1 →
      ∀ v, |Real.log (normAtPlace v x)| ≤ C := by
  classical
  obtain ⟨t, hsub, ht⟩ : ∃ t, fundamentalCone.normLeOne K ⊆ t ∧ IsCompact t := by
    obtain ⟨r, hr⟩ := (fundamentalCone.isBounded_normLeOne K).subset_closedBall (0 : mixedSpace K)
    exact ⟨_, hr, isCompact_closedBall _ _⟩
  let s := t ∩ {x | mixedEmbedding.norm x = 1}
  have hs : IsCompact s :=
    ht.inter_right (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  let f (x : mixedSpace K) (v) := Real.log (normAtPlace v x)
  have hf : ContinuousOn f s := by
    refine continuousOn_pi.mpr fun v => (continuous_normAtPlace v).continuousOn.log ?_
    intro x hx
    exact mixedEmbedding.norm_ne_zero_iff.mp
      (by rw [show mixedEmbedding.norm x = 1 from hx.2]; exact one_ne_zero) v
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf
  refine ⟨max C 1, by positivity, ?_⟩
  intro x hx hnorm v
  have hxs : x ∈ s :=
    ⟨hsub (fundamentalCone.mem_normLeOne.mpr ⟨hx, hnorm.le⟩), hnorm⟩
  exact (norm_le_pi_norm (f x) v).trans ((hC x hxs).trans (le_max_left _ _))
theorem exists_balanced_generator :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (𝓞 K)) (h : ℝ), I.IsPrincipal →
      I.absNorm = Real.exp (Module.finrank ℚ K * h) →
        ∃ y, Ideal.span {y} = I ∧ ∀ σ : 𝓞 K →+* ℂ,
          Real.exp (h - C) ≤ ‖σ y‖ ∧ ‖σ y‖ ≤ Real.exp (h + C) := by
  obtain ⟨C, hpos, hC⟩ := cone_bound K
  refine ⟨C, hpos, ?_⟩
  rintro I h ⟨x, hx⟩ hnorm
  change I = Ideal.span {x} at hx
  rw [hx, absNorm_span_eq_prod] at hnorm
  have hnx : mixedEmbedding.norm (mixedEmbedding K x) = Real.exp (Module.finrank ℚ K * h) := by
    simpa only [mixedEmbedding.norm_apply, normAtPlace_apply] using hnorm
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem
    (show mixedEmbedding.norm (mixedEmbedding K x) ≠ 0 by rw [hnx]; positivity)
  let y : 𝓞 K := u * x
  refine ⟨y, (Ideal.span_singleton_mul_left_unit u.isUnit x).trans hx.symm, ?_⟩
  have e : u • mixedEmbedding K x = mixedEmbedding K y :=
    unit_smul_eq_iff_mul_eq.mpr rfl
  rw [e] at hu
  let z := Real.exp (-h) • mixedEmbedding K y
  have hz : z ∈ fundamentalCone K :=
    fundamentalCone.smul_mem_of_mem hu (Real.exp_pos _).ne'
  have hnz : mixedEmbedding.norm z = 1 := by
    rw [mixedEmbedding.norm_smul, ← e, norm_unit_smul, hnx, abs_of_pos (Real.exp_pos _),
      ← Real.exp_nat_mul, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero]
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' y]
  let v := InfinitePlace.mk σ'
  change _ ≤ v y ∧ v y ≤ _
  have hy := fundamentalCone.normAtPlace_pos_of_mem hu v
  rw [normAtPlace_apply] at hy
  have hlog := hC _ hz hnz v
  rw [normAtPlace_smul, abs_of_pos (Real.exp_pos _), normAtPlace_apply,
    Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp, abs_le] at hlog
  rw [← Real.le_log_iff_exp_le hy, ← Real.log_le_iff_le_exp hy]
  constructor <;> linarith
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Coord ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
variable (K : Type*) [Field K] [NumberField K]
private def coords :
    ((K →+* ℂ) → ℂ) ≃L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :=
  (canonicalEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv
def widthCoordCost : ℝ :=
  max ‖(coords K).toContinuousLinearMap‖ ‖(coords K).symm.toContinuousLinearMap‖ + 1
lemma widthCoordCost_pos : 0 < widthCoordCost K := by
  unfold widthCoordCost
  positivity
variable {K}
private lemma coords_embedding (x : K) (i) :
    coords K (canonicalEmbedding K x) i = ((integralBasis K).repr x i : ℂ) :=
  canonicalEmbedding.integralBasis_repr_apply _ _ _
private lemma map_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E ≃L[ℂ] F)
    {x : E} {h C : ℝ} (hx : ‖x‖ ≤ Real.exp h) (hf : ‖f.toContinuousLinearMap‖ ≤ C) :
    ‖f x‖ ≤ Real.exp (h + C) := by
  rw [add_comm, Real.exp_add]
  refine (f.toContinuousLinearMap.le_opNorm x).trans ?_
  have hC : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  exact mul_le_mul (hf.trans hC) hx (norm_nonneg _) (Real.exp_pos _).le
variable {h : ℝ}
private lemma coordK {x : K} (hx : WidthLE x h) (i) :
    |((integralBasis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  rw [← Complex.norm_ratCast, ← coords_embedding]
  apply (norm_le_pi_norm _ _).trans
  refine map_bound _ ?_ ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hx
lemma widthLE_of_coordK {x : K}
    (hx : ∀ i, |((integralBasis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  suffices ‖canonicalEmbedding K x‖ ≤ Real.exp (h + widthCoordCost K) from
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mp this
  rw [← (coords K).symm_apply_apply (canonicalEmbedding K x)]
  refine map_bound _ ?_ ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [coords_embedding, Complex.norm_ratCast]
  exact hx i
variable {x : 𝓞 K}
lemma WidthLE.coord (hx : WidthLE x h) (i) :
    |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  simpa [integralBasis_repr_apply] using coordK (hx.map (algebraMap _ K)) i
lemma WidthLE.of_coord
    (hx : ∀ i, |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  apply WidthLE.of_embedding
  suffices WidthLE (algebraMap _ K x) (h + widthCoordCost K) from this
  apply widthLE_of_coordK
  simpa [integralBasis_repr_apply] using hx
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {K : Type} [Field K] [NumberField K]
private lemma exists_red (v : HeightOneSpectrum (𝓞 K))
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hp : v.asIdeal.absNorm.Prime)
    (j : ℕ) :
    ∃ f : 𝓞 K →+* ZMod (v.asIdeal.absNorm ^ j), RingHom.ker f = v.asIdeal ^ j := by
  let w := v.under ℤ
  have : v.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  let q := v.asIdeal.absNorm
  have hw : w.asIdeal = Ideal.span {(q : ℤ)} := (Ideal.span_singleton_absNorm hp).symm
  let I := v.asIdeal ^ j
  have : CharP (𝓞 K ⧸ I) (q ^ j) := by
    constructor
    intro n
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap ℤ (𝓞 K)), ← v.intValuation_le_pow_iff_mem,
      ← intValuation_liesOver w v, Ideal.ramificationIdx'_eq_ramificationIdx _ _ w.ne_bot,
      he, pow_one, w.intValuation_le_pow_iff_mem, hw, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_cast
  have hc : Nat.card (𝓞 K ⧸ I) = q ^ j := map_pow Ideal.absNorm _ j
  have : Finite (𝓞 K ⧸ I) := (Nat.card_pos_iff.mp (hc.symm ▸ pow_pos hp.pos j)).2
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  rw [Nat.card_eq_fintype_card] at hc
  let e := (ZMod.ringEquiv _ hc).symm
  exact ⟨e.toRingHom.comp (Ideal.Quotient.mk I),
    (RingHom.ker_comp_of_injective _ e.injective).trans Ideal.mk_ker⟩
private lemma approx_int (x : K) :
    ∃ y : 𝓞 K, WidthLE (x - y) (widthCoordCost K) := by
  let f i : ℝ := (integralBasis K).repr x i
  obtain ⟨y, hy⟩ := (RingOfIntegers.basis K).equivFun.surjective (round ∘ f)
  refine ⟨y, ?_⟩
  rw [← zero_add (widthCoordCost K)]
  apply widthLE_of_coordK
  intro i
  have he : (RingOfIntegers.basis K).repr y i = round (f i) := congrFun hy i
  rw [map_sub, Finsupp.sub_apply, RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply,
    he, algebraMap_int_eq, eq_intCast, Rat.cast_sub, Rat.cast_intCast, Real.exp_zero]
  exact (abs_sub_round (f i)).trans (by norm_num)
private lemma exists_rep {n : ℕ} (f : 𝓞 K →+* ZMod n)
    (β : 𝓞 K) (hb : β ≠ 0) (hfb : f β = 0) {h : ℝ} (hw : WidthLE β h)
    (x : ZMod n) :
    ∃ y, f y = x ∧ WidthLE y (h + widthCoordCost K) := by
  obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective f x
  obtain ⟨t, ht⟩ := approx_int ((x : K) / β)
  refine ⟨x - β * t, by rw [map_sub, map_mul, hfb, zero_mul, sub_zero], ?_⟩
  have e : ((x - β * t : 𝓞 K) : K) = (β : K) * ((x : K) / β - t) := by
    rw [mul_sub, mul_div_cancel₀ _ (show (β : K) ≠ 0 by simpa using hb)]
    rfl
  apply WidthLE.of_embedding
  rw [e]
  exact (hw.map (algebraMap _ K)).mul ht
theorem exists_digit_prime_uniform (_hPP : HasPrincipalPrimes) (K : Type) [Field K] [NumberField K] :
    ∃ C, ∀ n, ∃ P : DigitPrime K, n < P.q ∧ P.C = C := by
  obtain ⟨B, hBpos, hB⟩ := exists_balanced_generator K
  refine ⟨B + widthCoordCost K, ?_⟩
  intro n
  obtain ⟨v, hprin, he, hp, hn⟩ := _hPP K n
  let q := v.asIdeal.absNorm
  choose red hred using exists_red v he hp
  have generators (j : ℕ) :
      ∃ y, (j = 0 → y = 1) ∧ Ideal.span {y} = v.asIdeal ^ j ∧ ∀ σ : 𝓞 K →+* ℂ,
        Real.exp (j * digitCost K q - B) ≤ ‖σ y‖ ∧
        ‖σ y‖ ≤ Real.exp (j * digitCost K q + B) := by
    by_cases hz : j = 0
    · subst j
      exact ⟨1, by simp [hBpos.le]⟩
    simp only [hz, false_implies, true_and]
    apply hB
    · obtain ⟨x, hx⟩ := hprin
      change v.asIdeal = Ideal.span {x} at hx
      exact ⟨x ^ j, by rw [hx, Ideal.span_singleton_pow]⟩
    · rw [map_pow, Nat.cast_pow, mul_left_comm, digitCost,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
        Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos)]
  choose β h0 hspan hbal using generators
  have hb (j) : β j ≠ 0 := by
    rw [Ne, ← Ideal.span_singleton_eq_bot, hspan]
    exact pow_ne_zero _ v.ne_bot
  have hfb (j) : red j (β j) = 0 := by
    rw [← RingHom.mem_ker, hred, ← hspan, Ideal.mem_span_singleton]
  have hw (j) : WidthLE (β j) (j * digitCost K q + B) := fun σ => (hbal j σ).2
  choose rep hrep hwrep using fun j => exists_rep (red j) (β j) (hb j) (hfb j) (hw j)
  have hle : B ≤ B + widthCoordCost K := le_add_of_nonneg_right (widthCoordCost_pos K).le
  exact ⟨{
    q := q
    prime_q := hp
    p := v
    β := β
    β_zero := h0 0 rfl
    span_β := hspan
    red := red
    ker_red := hred
    rep := rep
    red_rep := hrep
    C := B + widthCoordCost K
    C_pos := hBpos.trans_le hle
    width_rep' j x := by rw [← add_assoc]; exact hwrep j x
    width_β' j := (hw j).mono (by gcongr)
    β_lower' j σ := le_trans (by gcongr) (hbal j σ).1
  }, hn, rfl⟩
theorem hasDigitPrimes_of (_hPP : HasPrincipalPrimes) : HasDigitPrimes := by
  intro K _ _ n
  obtain ⟨C, hC⟩ := exists_digit_prime_uniform _hPP K
  obtain ⟨P, h, -⟩ := hC n
  exact ⟨P, h⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis
end


theorem OMA.solution : OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R3_H2_R1.H2 :=
  fun hPP => OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes_of hPP
