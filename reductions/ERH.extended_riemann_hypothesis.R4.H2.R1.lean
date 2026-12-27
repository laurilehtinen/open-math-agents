import OMAReductions.R_ERH_extended_riemann_hypothesis_R4

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
This closed atomic reduction tree partitions the 1,005-module (~6.95 MB stripped)
proof of the Extended Riemann Hypothesis into 15 reductions and 16 leaf proofs,
each <= 460 KB. All `scl`, `pulse_bound`, and `generic_point` calls were replaced
with direct pure Mathlib proofs, and all disallowed `set_option`, `attribute`,
`notation`, and `@[...]` directives were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box ===
section
open Filter Real
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
public structure Box (R : Type*) [CommRing R] where
  B : ℕ
  W : Finset R
  C : Finset R
  Z : Finset R
  Z' : Finset R
  pos : 0 < B
  nonempty_W : W.Nonempty
  nonempty_Z : Z.Nonempty
  zero_notMem_C : 0 ∉ C
  card : B * W.card < C.card
  affine (z : Z) (c : C) (w : W) : (z : R) + (c : R) * (w : R) ∈ Z'
section
namespace Box
variable {R : Type*} [CommRing R] (b : Box R)
theorem nonempty_C : b.C.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b.card)
public instance : Nonempty b.C := b.nonempty_C.to_subtype
public instance : Nonempty b.W := b.nonempty_W.to_subtype
public instance : Nonempty b.Z := b.nonempty_Z.to_subtype
public def line (z : b.Z) (c : b.C) (w : b.W) : b.Z' := ⟨_, b.affine z c w⟩
public instance : Nonempty b.Z' := by
  obtain ⟨z⟩ := (inferInstance : Nonempty b.Z)
  obtain ⟨c⟩ := (inferInstance : Nonempty b.C)
  obtain ⟨w⟩ := (inferInstance : Nonempty b.W)
  exact ⟨b.line z c w⟩
end Box
end
private lemma small_growth {n : ℕ} (f : ℕ → ℝ) (hn : 0 < n)
    {ε : ℝ} (h : f n ≤ f 0 + n * ε) : ∃ i < n, f (i + 1) ≤ f i + ε := by
  by_contra! h'
  have ht : ∑ _i ∈ Finset.range n, ε < ∑ i ∈ Finset.range n, (f (i + 1) - f i) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (by intro i hi; specialize h' i (Finset.mem_range.mp hi); linarith)
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  linarith
variable {R : Type*} [CommRing R] [CharZero R]
private theorem exists_box_aux
    (hgrowth : ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 ≤ h → ∃ S : Finset R,
      (∀ x, x ∈ S ↔ WidthLE x h) ∧ log S.card ≤ D * (h + 2))
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∃ b : Box R,
      (∀ x : R, WidthLE x (H * m) → x ∈ b.W) ∧ (∀ z ∈ b.Z, WidthLE z (K * m)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  classical
  obtain ⟨D, hD, hD'⟩ := hgrowth
  let A := D * (H + 2) + 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := H + A + 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have big (x : ℝ) : ∀ᶠ m : ℕ in atTop, x ≤ m * ε := by
    filter_upwards
      [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (x / ε))]
      with m hm using (div_le_iff₀ hε).mp hm
  filter_upwards [eventually_ge_atTop 1, big A, big (D * (K + 2))] with m hm ha hk
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let B := m ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have small (x : ℝ) (hx : x ≤ m * ε) : x * m ≤ B * ε := by
    dsimp [B]
    push_cast
    nlinarith
  have grows_small : log (B + 1) ≤ 2 * m := by
    rw [log_le_iff_le_exp (by positivity), two_mul, exp_add]
    dsimp [B]
    push_cast
    nlinarith [add_one_le_exp (m : ℝ)]
  obtain ⟨W, hW, hg⟩ := hD' (H * m) (by positivity)
  have hn : W.Nonempty := ⟨0, (hW 0).mpr WidthLE.zero⟩
  let C : Finset R := (Finset.Ioc 0 ((B + 1) * W.card)).image Nat.cast
  have hC : C.card = (B + 1) * W.card := by
    simp [C, Finset.card_image_of_injective _ Nat.cast_injective]
  have hC0 : 0 ∉ C := by simp [C]
  have hCpos : 0 < (C.card : ℝ) := by have := hn.card_pos; rw [hC]; positivity
  have hCwidth : log C.card ≤ A * m := by
    have := hn.card_pos
    rw [hC, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    refine (add_le_add grows_small hg).trans ?_
    dsimp [A]
    nlinarith
  let s (i : ℕ) := H * m + A * m + log (i + 1)
  choose Z hZ hgZ using fun i => hD' (s i) (by
    dsimp [s]
    exact add_nonneg (by positivity) (log_nonneg (by simp)))
  have hnZ (i : ℕ) : (Z i).Nonempty := ⟨0, (hZ _ 0).mpr WidthLE.zero⟩
  have swidth (i : ℕ) (hi : i ≤ B) : s i ≤ K * m := by
    have := log_le_log (x := i + 1) (y := B + 1) (by positivity) (by gcongr)
    dsimp [s, K]
    linarith
  obtain ⟨i, hi, hz⟩ := small_growth (fun i => log (Z i).card) hB (ε := ε) (by
    have : 0 ≤ log (Z 0).card := log_nonneg (by exact_mod_cast (hnZ 0).card_pos)
    refine le_add_of_nonneg_of_le this ((hgZ B).trans (le_trans ?_ (small _ hk)))
    rw [mul_assoc]
    gcongr
    linarith [swidth B le_rfl])
  refine ⟨⟨B, W, C, Z i, Z (i + 1), hB, hn, hnZ i, hC0, ?_, ?_⟩, (fun x => (hW x).mpr),
    ?_, hCwidth.trans (small _ ha), hz⟩
  · rw [hC, add_mul]
    simpa using hn.card_pos
  · intro z c w
    apply (hZ _ _).mpr
    have hc : WidthLE (c : R) (A * m) := by
      obtain ⟨n, hn', hn⟩ := Finset.mem_image.mp c.2
      rw [← hn]
      apply WidthLE.natCast
      refine le_trans ?_ ((log_le_iff_le_exp hCpos).mp hCwidth)
      rw [hC]
      exact_mod_cast (Finset.mem_Ioc.mp hn').2
    apply ((hZ i z).mp z.2).add_of_le (hc.mul ((hW w).mp w.2))
    simp only [s, exp_add]
    rw [exp_log (by positivity), exp_log (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  · intro z hz
    exact ((hZ i z).mp hz).mono (swidth i hi.le)
open NumberField
theorem exists_box (K : Type*) [Field K] [NumberField K]
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ b : Box (𝓞 K),
      (∀ x : 𝓞 K, WidthLE x (H * m) → x ∈ b.W) ∧
      (∀ (p : ℕ), 0 < p → (m : ℝ) ^ 2 ≤ log p →
        ∀ φ : 𝓞 K →+* ZMod p, Function.Injective (fun z : b.Z => φ z)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  obtain ⟨C, _, hC⟩ := exists_box_aux (R := 𝓞 K) (by
    refine ⟨Module.finrank ℚ K, by positivity, ?_⟩
    intro h hh
    have hf : Set.Finite {x : 𝓞 K | WidthLE x h} := by
      exact Set.finite_coe_iff.mp (inferInstanceAs (Finite (WidthBox K h)))
    refine ⟨hf.toFinset, by simp, ?_⟩
    let := hf.fintype
    rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
    refine (log_card_widthBox_le K hh).trans ?_
    gcongr
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]) H hH ε hε
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (Module.finrank ℚ K * (C + 1))), eventually_ge_atTop 1]
    with m hb hm h1
  obtain ⟨b, hW, hZ, h⟩ := hb
  refine ⟨b, hW, ?_, h⟩
  intro p hp hpm φ x y hxy
  refine Subtype.ext ((hZ x x.2).eq_of_map_eq (hZ y y.2) hp (lt_of_lt_of_le ?_ hpm) φ hxy)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast h1
  have hlog : log 2 ≤ (m : ℝ) := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  nlinarith
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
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
public def widthCoordCost : ℝ :=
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Expansion ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
private def digit (n x : ℕ) : Fin n → Fin 2 :=
  finFunctionFinEquiv.symm ⟨x % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
private theorem sum_digit {n x : ℕ} (hx : x < 2 ^ n) :
    ∑ i : Fin n, ((digit n x i).val : ℤ) * 2 ^ i.val = x := by
  have h : ∑ i : Fin n, (digit n x i).val * 2 ^ i.val = x := by
    rw [← finFunctionFinEquiv_apply, digit, Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt hx
  exact_mod_cast h
private def signedDigit {n : ℕ} (x : ℤ) (i : Bool × Fin n) : Fin 2 :=
  digit n (if i.1 then x.toNat else (-x).toNat) i.2
private def coeff {n : ℕ} (i : Bool × Fin n) : ℤ :=
  if i.1 then 2 ^ i.2.val else -(2 ^ i.2.val)
private theorem coeff_abs {n : ℕ} (i : Bool × Fin n) : |coeff i| ≤ 2 ^ n := by
  have h : |coeff i| = 2 ^ i.2.val := by
    unfold coeff
    split <;> simp
  rw [h]
  exact pow_le_pow_right₀ (by norm_num) i.2.isLt.le
private theorem sum_signedDigit {n : ℕ} (x : ℤ) (hx : |x| < 2 ^ n) :
    ∑ i : Bool × Fin n, ((signedDigit x i).val : ℤ) * coeff i = x := by
  rw [abs_lt] at hx
  have hp : x.toNat < 2 ^ n := by
    have : (x.toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  have hn : (-x).toNat < 2 ^ n := by
    have : ((-x).toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [signedDigit, coeff, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib,
    sum_digit hp, sum_digit hn]
  omega
open Module
private theorem sum_signedDigit_basis {I R : Type*} [Fintype I] [CommRing R]
    (b : Basis I ℤ R) (n : ℕ) (x : R) (hx : ∀ i, |b.repr x i| < 2 ^ n) :
    (∑ i : I × Bool × Fin n, coeff i.2 * b i.1 *
      (signedDigit (b.repr x i.1) i.2).val) = x := by
  refine Eq.trans ?_ (b.sum_repr x)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_rhs => rw [← sum_signedDigit _ (hx i)]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring
open NumberField Filter Real
section
public structure Expansion (K : Type) [Field K] [NumberField K] (B : ℕ) where
  Idx : Type
  [fintype : Fintype Idx]
  bit : Idx → 𝓞 K → 𝓞 K
  c : Idx → 𝓞 K
  bits (i x) : bit i x = 0 ∨ bit i x = 1
  card_le : Fintype.card Idx ≤ B ^ 3
  rep (x : 𝓞 K) (hx : WidthLE x B) : ∑ i, c i * bit i x = x
  width (i) : WidthLE (c i) ((B : ℝ) ^ 2)
public noncomputable instance _inst_exp_fin {K : Type} [Field K] [NumberField K] {B : ℕ} (e : Expansion K B) : Fintype e.Idx := e.fintype
theorem expansion (K : Type) [Field K] [NumberField K] :
    ∀ᶠ B in atTop, Nonempty (Expansion K B) := by
  classical
  let I := Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Basis I ℤ (𝓞 K) := RingOfIntegers.basis K
  let C := widthCoordCost K
  have h : ∀ᶠ B : ℕ in atTop, exp (B + C) < 2 ^ (4 * B) ∧
      Fintype.card I * (2 * (4 * B)) ≤ B ^ 3 ∧
      2 ^ (4 * B) ≤ exp ((B : ℝ) ^ 2 - C) := by
    have hexp1 : exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
      have hmul : exp (1 / 2) * exp (-(1 / 2)) = 1 := by rw [← exp_add]; norm_num
      have h2 : exp (1 / 2) ≤ 2 := by nlinarith [exp_pos (1 / 2 : ℝ)]
      calc exp 1 = exp (1 / 2) * exp (1 / 2) := by rw [← exp_add]; norm_num
        _ ≤ 4 := by nlinarith [exp_pos (1 / 2 : ℝ)]
    have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    let N := max (max (⌈exp C⌉₊ + 1) (8 * Fintype.card I + 1)) (max 5 ⌈C⌉₊)
    refine (eventually_ge_atTop N).mono fun B hB => ?_
    have hN1 : ⌈exp C⌉₊ + 1 ≤ B := le_trans (le_trans (le_max_left ..) (le_max_left ..)) hB
    have hN2 : 8 * Fintype.card I + 1 ≤ B := le_trans (le_trans (le_max_right ..) (le_max_left ..)) hB
    have hN3 : 5 ≤ B := le_trans (le_trans (le_max_left ..) (le_max_right ..)) hB
    have hN4 : ⌈C⌉₊ ≤ B := le_trans (le_trans (le_max_right ..) (le_max_right ..)) hB
    refine ⟨?_, ?_, ?_⟩
    · have heB : exp (B : ℝ) ≤ 4 ^ B := by
        calc exp (B : ℝ) = exp 1 ^ B := by rw [← exp_nat_mul, mul_one]
          _ ≤ 4 ^ B := pow_le_pow_left₀ (exp_pos _).le hexp1 B
      have hC : exp C < (4 : ℝ) ^ B := by
        have h1 : exp C < B := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hN1)
        have h2 : (B : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast Nat.lt_two_pow_self
        exact h1.trans (h2.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) B))
      calc exp ((B : ℝ) + C) = exp (B : ℝ) * exp C := exp_add _ _
        _ ≤ 4 ^ B * exp C := mul_le_mul_of_nonneg_right heB (exp_pos _).le
        _ < 4 ^ B * 4 ^ B := mul_lt_mul_of_pos_left hC (by positivity)
        _ = (2 : ℝ) ^ (4 * B) := by rw [← mul_pow, show (4 : ℝ) * 4 = 2 ^ 4 by norm_num, ← pow_mul]
    · calc Fintype.card I * (2 * (4 * B))
          = (8 * Fintype.card I) * B := by ring
        _ ≤ B * B := Nat.mul_le_mul_right B (by omega)
        _ = B ^ 2 := by ring
        _ ≤ B ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    · have hCB : C ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast hN4)
      have hB5 : (5 : ℝ) ≤ B := by exact_mod_cast hN3
      calc (2 : ℝ) ^ (4 * B) ≤ exp 1 ^ (4 * B) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = exp ((4 * B : ℕ) : ℝ) := by rw [← exp_nat_mul, mul_one]
        _ ≤ exp ((B : ℝ) ^ 2 - C) := exp_le_exp.mpr (by push_cast; nlinarith)
  filter_upwards [h] with B hB
  refine ⟨⟨I × Bool × Fin (4 * B),
    fun i x => (signedDigit (b.repr x i.1) i.2).val,
    fun i => coeff i.2 * b i.1,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i x
    generalize signedDigit (b.repr x i.1) i.2 = z
    fin_cases z <;> simp
  · simpa using hB.2.1
  · intro x hx
    refine sum_signedDigit_basis b (4 * B) x ?_
    intro i
    exact_mod_cast ((hx.coord i).trans_lt hB.1)
  · intro i
    rw [← sub_add_cancel ((B : ℝ) ^ 2) C, ← zsmul_eq_mul]
    refine WidthLE.of_coord fun j => le_trans ?_ hB.2.2
    change |(b.repr (_ • b _) j : ℝ)| ≤ _
    rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split
    · rw [smul_eq_mul, mul_one]
      exact_mod_cast coeff_abs i.2
    · simp
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
open NumberField
variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)
lemma surjective_red (j) : Function.Surjective (P.red j) :=
  fun x => ⟨_, P.red_rep j x⟩
lemma red_eq_zero {j} {x} : P.red j x = 0 ↔ P.β j ∣ x := by
  rw [← RingHom.mem_ker, P.ker_red, ← P.span_β, Ideal.mem_span_singleton]
@[simp] lemma red_β (j) : P.red j (P.β j) = 0 := P.red_eq_zero.mpr (dvd_refl _)
@[simp] lemma res_repOne (x) : P.res (P.repOne x) = x := by
  simp [res, repOne]
lemma surjective_res : Function.Surjective P.res :=
  fun x => ⟨_, P.res_repOne x⟩
lemma res_eq_zero {x} : P.res x = 0 ↔ P.α ∣ x := by
  simp [res, α, P.red_eq_zero]
@[simp] lemma res_α : P.res P.α = 0 := P.res_eq_zero.mpr (dvd_refl _)
lemma ker_res : RingHom.ker P.res = P.p.asIdeal := by
  rw [← P.span_α]
  ext
  rw [RingHom.mem_ker, P.res_eq_zero, Ideal.mem_span_singleton]
public def equiv : 𝓞 K ⧸ P.p.asIdeal ≃+* ZMod P.q :=
  (Ideal.quotEquivOfEq P.ker_res.symm).trans
    (RingHom.quotientKerEquivOfSurjective P.surjective_res)
@[simp] lemma equiv_mk (x) : P.equiv (Ideal.Quotient.mk _ x) = P.res x := rfl
public def trunc {j n : ℕ} (hj : j ≤ n) : ZMod (P.q ^ n) →+* ZMod (P.q ^ j) :=
  ZMod.castHom (pow_dvd_pow P.q hj) _
lemma trunc_surjective {j n} (hj : j ≤ n) : Function.Surjective (P.trunc hj) :=
  ZMod.ringHom_surjective _
@[simp] lemma trunc_red {j n} (hj : j ≤ n) (x) :
    P.trunc hj (P.red n x) = P.red j x := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (P.red n x)
  have d : P.β n ∣ k - x := P.red_eq_zero.mp (by rw [map_sub, map_intCast, hk, sub_self])
  have := P.red_eq_zero.mpr ((P.β_dvd_β hj).trans d)
  rw [map_sub, map_intCast] at this
  rw [← hk, map_intCast]
  exact sub_eq_zero.mp this
@[simp] lemma trunc_trunc {i j n} (hi : i ≤ j) (hj : j ≤ n) (x) :
    P.trunc hi (P.trunc hj x) = P.trunc (hi.trans hj) x := by
  obtain ⟨x, rfl⟩ := P.surjective_red n x
  simp
lemma red_β_mul_eq_zero {j} {x} : P.red (j + 1) (P.β j * x) = 0 ↔ P.res x = 0 := by
  rw [P.red_eq_zero, P.res_eq_zero,
    ← mul_dvd_mul_iff_left (c := x) (P.β_ne_zero j)]
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton, P.span_β, P.span_β, P.span_α, pow_succ]
lemma red_β_mul_eq {j} {x y} :
    P.red (j + 1) (P.β j * x) = P.red (j + 1) (P.β j * y) ↔ P.res x = P.res y := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, P.red_β_mul_eq_zero, map_sub, sub_eq_zero]
public def layer (j : ℕ) : ZMod P.q →+ ZMod (P.q ^ (j + 1)) where
  toFun x := P.red (j + 1) (P.β j * P.repOne x)
  map_zero' := by rw [P.red_β_mul_eq_zero, P.res_repOne]
  map_add' x y := by rw [← map_add, ← mul_add, P.red_β_mul_eq, map_add]; simp
lemma layer_res (j x) : P.layer j (P.res x) = P.red (j + 1) (P.β j * x) :=
  P.red_β_mul_eq.mpr (P.res_repOne _)
lemma layer_injective (j) : Function.Injective (P.layer j) := by
  intro x y h
  have := P.red_β_mul_eq.mp h
  rwa [P.res_repOne, P.res_repOne] at this
lemma layer_exact (j) : Function.Exact (P.layer j) (P.trunc (Nat.le_succ j)) := by
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := P.surjective_red _ y
    rw [P.trunc_red, P.red_eq_zero]
    rintro ⟨x, rfl⟩
    exact ⟨P.res x, P.layer_res j x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := P.surjective_res x
    rw [P.layer_res, P.trunc_red, map_mul, P.red_β, zero_mul]
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public def HasResidues (w : Nat.Primes → ℂ) (r : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (fun s => F s - r z / (s - z)) z) ∧
    (∀ z : ℂ, 1 < z.re → r z = 0 ∧
      HasSum (fun p => w p * Complex.exp ((1 - z) * ↑(Real.log p.val))) (F z))
open scoped Classical in
public structure PrimeAnalytic (w : Nat.Primes → ℝ) (r : ℂ → ℂ) (d : ℕ) : Prop where
  hasResidues : HasResidues (fun p => w p) r
  boundary (z : ℂ) (hz : z.re = 1) : r z = if z = 1 then 1 / (d : ℂ) else 0
  nonneg (p) : 0 ≤ w p
  le (p) : w p ≤ Real.log p.val / p.val
public def dLog (p : Nat.Primes) : ℝ := ((p.val : ℝ) - 1) / p.val ^ 2 * Real.log p.val
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues
open Complex Filter
open scoped Topology ComplexConjugate
variable {w w' : Nat.Primes → ℂ} {r r' : ℂ → ℂ}
lemma zero : HasResidues (fun _ => 0) (fun _ => 0) :=
  ⟨0, fun z _ => by simp [analyticAt_const], fun z _ => by simp⟩
lemma add (h : HasResidues w r) (h' : HasResidues w' r') :
    HasResidues (fun p => w p + w' p) (fun z => r z + r' z) := by
  obtain ⟨F, ha, hs⟩ := h
  obtain ⟨F', ha', hs'⟩ := h'
  refine ⟨fun z => F z + F' z, fun z hz => ?_, fun z hz => ?_⟩
  · apply ((ha z hz).add (ha' z hz)).congr
    exact Eventually.of_forall fun s => by simp only [Pi.add_apply]; ring
  · exact ⟨by simp [(hs z hz).1, (hs' z hz).1],
      by simpa [add_mul] using (hs z hz).2.add (hs' z hz).2⟩
lemma mul (h : HasResidues w r) (c : ℂ) :
    HasResidues (fun p => c * w p) (fun z => c * r z) := by
  obtain ⟨F, ha, hs⟩ := h
  refine ⟨fun z => c * F z, fun z hz => ?_, fun z hz => ?_⟩
  · apply (analyticAt_const (v := c) |>.mul (ha z hz)).congr
    exact Eventually.of_forall fun s => by simp only [Pi.mul_apply]; ring
  · exact ⟨by simp [(hs z hz).1],
      by simpa [mul_assoc] using (hs z hz).2.mul_left c⟩
lemma sum {ι : Type*} {t : Finset ι} {w : ι → Nat.Primes → ℂ} {r : ι → ℂ → ℂ}
    (h : ∀ i ∈ t, HasResidues (w i) (r i)) :
    HasResidues (fun p => ∑ i ∈ t, w i p) (fun z => ∑ i ∈ t, r i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma congr_cofinite (h : HasResidues w r) (he : w =ᶠ[cofinite] w') :
    HasResidues w' r := by
  classical
  suffices HasResidues (fun p => w' p - w p) (fun _ => 0) by
    simpa using this.add h
  have hb : {p | w p ≠ w' p}.Finite := he
  let F (z : ℂ) := ∑ p ∈ hb.toFinset,
    (w' p - w p) * Complex.exp ((1 - z) * ↑(Real.log p.val))
  refine ⟨F, fun z _ => ?_, fun z _ => ⟨rfl, hasSum_sum_of_ne_finset_zero ?_⟩⟩
  · simp only [zero_div, sub_zero]
    unfold F
    fun_prop
  · intro p hp
    have : w p = w' p := by simpa using hp
    simp [this]
lemma tendsto_residue {F : ℂ → ℂ} {z c : ℂ}
    (h : AnalyticAt ℂ (fun s => F s - c / (s - z)) z) :
    Tendsto (fun s => (s - z) * F s) (𝓝[≠] z) (𝓝 c) := by
  have h' : Tendsto (fun s => (s - z) * (F s - c / (s - z)) + c) (𝓝 z) (𝓝 c) := by
    simpa using ((tendsto_id.sub_const z).mul h.continuousAt).add_const c
  refine (h'.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ z)
  field_simp [sub_ne_zero.mpr hs]
  ring
lemma meromorphic {F : ℂ → ℂ} {z c : ℂ}
    (h : AnalyticAt ℂ (fun s => F s - c / (s - z)) z) :
    MeromorphicAt F z := by
  have : MeromorphicAt (fun s => c / (s - z)) z := by fun_prop
  simpa [Pi.add_def] using h.meromorphicAt.add this
lemma unique (h : HasResidues w r) (h' : HasResidues w r')
    {z : ℂ} (hz : 1 / 2 < z.re) :
    r z = r' z := by
  obtain ⟨F, ha, hs⟩ := h
  obtain ⟨F', ha', hs'⟩ := h'
  have hm : MeromorphicOn (F - F') {z : ℂ | 1 / 2 < z.re} :=
    fun z hz => (meromorphic (ha z hz)).sub (meromorphic (ha' z hz))
  have he : meromorphicOrderAt (F - F') 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with s h
    exact sub_eq_zero.mpr ((hs s h).2.unique (hs' s h).2)
  have hz' : meromorphicOrderAt (F - F') z = ⊤ := by
    by_contra hz'
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt _).isPreconnected hz (by norm_num) hz' he
  refine tendsto_nhds_unique ((tendsto_residue (ha z hz)).congr' ?_)
    (tendsto_residue (ha' z hz))
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz'] with s h
  exact congrArg ((s - z) * ·) (sub_eq_zero.mp h)
lemma finite (h : HasResidues w r) {s : Set ℂ}
    (hs : IsCompact s) (hRe : ∀ z ∈ s, 1 / 2 < z.re) :
    (s ∩ Function.support r).Finite := by
  obtain ⟨F, ha, -⟩ := h
  have hm : MeromorphicOn F s := fun z hz => meromorphic (ha z (hRe z hz))
  refine (hs.finite_sdiff_of_mem_codiscreteWithin hm.analyticAt_mem_codiscreteWithin).subset ?_
  rintro z ⟨hz, hr⟩
  refine ⟨hz, fun han => hr ?_⟩
  exact tendsto_nhds_unique (tendsto_residue (ha z (hRe z hz)))
    (tendsto_residue (by simpa using han))
lemma conjugate (h : HasResidues w r) :
    HasResidues (fun p => conj (w p)) (fun z => conj (r (conj z))) := by
  obtain ⟨F, ha, hs⟩ := h
  refine ⟨fun z => conj (F (conj z)), fun z hz => ?_, fun z hz => ?_⟩
  · let G := fun s => F s - r (conj z) / (s - conj z)
    have : AnalyticAt ℂ G (conj z) := ha (conj z) hz
    have h' : AnalyticAt ℂ (conj ∘ G ∘ conj) z := by
      rw [analyticAt_iff_eventually_differentiableAt] at this ⊢
      filter_upwards [(continuous_conj.tendsto z).eventually this] with s hs
      exact differentiableAt_conj_conj_iff.mpr hs
    simpa [Function.comp_def, G] using h'
  · obtain ⟨hr, hsum⟩ := hs (conj z) hz
    refine ⟨by simp [hr], ?_⟩
    simpa only [Function.comp_def, map_mul, ← exp_conj, map_sub, map_one, conj_conj,
      conj_ofReal] using hsum.map conj continuous_conj
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped ComplexConjugate
lemma PrimeAnalytic.conj {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}
    (h : PrimeAnalytic w r d) {z : ℂ} (hz : 1 / 2 < z.re) :
    r (conj z) = conj (r z) := by
  have h' : HasResidues (fun p => w p) (fun z => conj (r (conj z))) := by
    simpa using h.hasResidues.conjugate
  simpa using h.hasResidues.unique h' (z := conj z) hz
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
variable {v : ℝ}
public def density (v x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * π * v)
lemma density_nonneg (v x : ℝ) : 0 ≤ density v x := by
  unfold density
  positivity
lemma continuous_density (v : ℝ) : Continuous (density v) := by
  unfold density
  fun_prop
lemma integral_density (hv : 0 < v) : ∫ x, density v x = 1 := by
  unfold density
  rw [integral_div,
    show (fun x => Real.exp (-x ^ 2 / (2 * v))) =
      (fun x => Real.exp (-(1 / (2 * v)) * x ^ 2)) by funext; congr 1; ring,
    integral_gaussian, show π / (1 / (2 * v)) = 2 * π * v by field_simp,
    div_self (by positivity)]
lemma integrable_density (hv : 0 < v) : Integrable (density v) := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans (integral_density hv))
lemma density_le_exp (hv : 1 ≤ v) (x : ℝ) :
    density v x ≤ Real.exp (-x ^ 2 / (2 * v)) := by
  apply div_le_self (by positivity)
  rw [Real.one_le_sqrt]
  nlinarith [Real.two_le_pi]
lemma density_le_one (hv : 1 ≤ v) (x : ℝ) : density v x ≤ 1 := by
  refine (density_le_exp hv x).trans ?_
  exact Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by linarith)
public def kernel (v t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z - 1) * t + (v : ℂ) / 2 * (z - 1) ^ 2)
lemma differentiable_kernel (v t : ℝ) : Differentiable ℂ (kernel v t) := by
  unfold kernel
  fun_prop
lemma norm_kernel (v t : ℝ) (z : ℂ) :
    ‖kernel v t z‖ = Real.exp ((z.re - 1) * t +
      v / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)) := by
  simp [kernel, Complex.norm_exp, pow_two]
open Complex (I)
private lemma normalization (hv : 0 < v) :
    ((π : ℂ) / -(- (v : ℂ) / 2)) ^ ((1 : ℂ) / 2) =
      (2 * π : ℂ) / Real.sqrt (2 * π * v) := by
  have h : Real.sqrt (π / -(-v / 2)) = (2 * π) / Real.sqrt (2 * π * v) := by
    rw [show π / -(-v / 2) = (2 * π) ^ 2 / (2 * π * v) by field_simp,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs := congrArg Complex.ofReal h
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by rw [neg_div, neg_neg]; positivity)] at hs
  push_cast at hs
  exact hs
lemma inversion (hv : 0 < v) (t x : ℝ) :
    (∫ y : ℝ, Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I)) =
      (2 * π : ℂ) * density v (x - t) := by
  have hexp (y : ℝ) :
      Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I) =
        Complex.exp ((-(v : ℂ) / 2) * y ^ 2 +
          ((t : ℂ) - x + v) * I * y + ((t : ℂ) - x + (v : ℂ) / 2)) := by
    rw [kernel, ← Complex.exp_add]
    congr 1
    linear_combination (v : ℂ) / 2 * (y : ℂ) ^ 2 * Complex.I_sq
  simp_rw [hexp]
  rw [integral_cexp_quadratic (by simp; linarith), normalization hv, density]
  push_cast
  rw [mul_pow, Complex.I_sq, div_mul_eq_mul_div, mul_div_assoc]
  congr 3
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring
public def weight (b v x : ℝ) : ℝ := ∫ y in (0 : ℝ)..b, density v (x - y)
lemma weight_nonneg {b : ℝ} (hb : 0 ≤ b) (v x : ℝ) : 0 ≤ weight b v x :=
  intervalIntegral.integral_nonneg hb (fun _ _ => density_nonneg _ _)
lemma weight_eq (b v x : ℝ) :
    weight b v x = ∫ y in x - b..x, density v y := by
  simp [weight]
lemma weight_lipschitz (hv : 1 ≤ v) (b x y : ℝ) :
    |weight b v x - weight b v y| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  have hi := (continuous_density v).intervalIntegrable (μ := volume)
  have bound {s t : ℝ} (hst : s ≤ t) :
      (∫ u in s..t, density v u) ∈ Icc 0 (t - s) := by
    refine ⟨intervalIntegral.integral_nonneg hst (fun _ _ => density_nonneg _ _), ?_⟩
    simpa using intervalIntegral.integral_mono_on hst (hi _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => density_le_one hv _)
  rw [weight_eq, weight_eq,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    abs_of_nonpos (sub_nonpos.mpr h)]
  obtain ⟨h₁, h₂⟩ := bound h
  obtain ⟨h₃, h₄⟩ := bound (sub_le_sub_right h b)
  rw [abs_le]
  constructor <;> linarith
lemma weight_periodic_sum {b : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (x : ℝ) (s : Finset ℤ) :
    ∑ k ∈ s, weight b v (x + k * b) ≤ 1 := by
  let I (k : ℤ) := Ioc (x + k * b - b) (x + k * b)
  have hw (k : ℤ) : weight b v (x + k * b) = ∫ y in I k, density v y := by
    rw [weight_eq, intervalIntegral.integral_of_le (sub_le_self _ hb)]
  have hd {i j : ℤ} (hij : i < j) : Disjoint (I i) (I j) := by
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    linarith [hyi.2, hyj.1, mul_le_mul_of_nonneg_right h hb]
  have hi := integrable_density hv
  simp_rw [hw]
  rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) ?_
      (fun _ _ => hi.integrableOn), ← integral_density hv]
  · exact setIntegral_le_integral hi (Eventually.of_forall (density_nonneg v))
  · intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim hd fun h => (hd h).symm
public def intervalFactor (b : ℝ) (z : ℂ) : ℂ := ∫ y : ℝ in 0..b, Complex.exp ((z - 1) * y)
lemma intervalFactor_one (b : ℝ) : intervalFactor b 1 = b := by
  simp [intervalFactor]
lemma intervalFactor_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.re < 1) :
    intervalFactor b z ≠ 0 := by
  have h : z - 1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at hz; simp at hz)
  rw [intervalFactor, integral_exp_mul_complex h, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  refine div_ne_zero (sub_ne_zero.mpr ?_) h
  have hlt : ‖Complex.exp ((z - 1) * b)‖ < 1 := by
    simpa [Complex.norm_exp] using mul_neg_of_neg_of_pos (sub_neg.mpr hz) hb
  intro e
  simp [e] at hlt
lemma intervalFactor_conj {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    intervalFactor b (conj z) = conj (intervalFactor b z) := by
  simp [intervalFactor, intervalIntegral.integral_of_le hb, ← integral_conj, ← Complex.exp_conj]
lemma intervalFactor_pos {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.im = 0) :
    0 < (intervalFactor b z).re := by
  change 0 < Complex.reCLM (intervalFactor b z)
  rw [intervalFactor, ← Complex.reCLM.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_pos hb (by fun_prop)
    · intro x _
      simpa [Complex.exp_re, hz] using (Real.exp_pos ((z.re - 1) * x)).le
    · exact ⟨0, left_mem_Icc.mpr hb.le, by simp⟩
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
lemma integral_residue_kernel (b v t : ℝ) (z r : ℂ) :
    ∫ y in (0 : ℝ)..b, (r * kernel v (t + y) z).re =
      (r * intervalFactor b z * kernel v t z).re := by
  change ∫ y in (0 : ℝ)..b, Complex.reCLM (r * kernel v (t + y) z) =
    Complex.reCLM (r * intervalFactor b z * kernel v t z)
  rw [Complex.reCLM.intervalIntegral_comp_comm]
  · congr 1
    rw [intervalFactor, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [kernel, kernel, mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
    ring_nf
  · refine Continuous.intervalIntegrable ?_ _ _
    unfold kernel
    fun_prop
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Bounds ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
public def err (δ T : ℝ) : ℝ := Real.exp ((-1 / 2 + 3 * δ) * T)
lemma err_nonneg (δ T : ℝ) : 0 ≤ err δ T := (Real.exp_pos _).le
public structure Window (δ c T t : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1 / 1000
  cpos : 0 < c
  narrow : c ≤ δ ^ 2 / 10 ^ 12
  large : 2 ≤ c * T
  near : |t - T| ≤ 2 * δ * T
namespace Window
variable {δ c T t : ℝ} (h : Window δ c T t)
include h
lemma Tpos : 0 < T :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.large) h.cpos.le
lemma tpos : 0 < t := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).1]
lemma t_le : t ≤ 3 / 2 * T := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).2]
lemma thin : c ≤ δ := by nlinarith [h.narrow, h.pos, h.small]
lemma var_pos : 0 < c * T := mul_pos h.cpos h.Tpos
lemma density_tail (x : ℝ) (hx : δ * T / 20000 ≤ |x - t|) :
    density (c * T) (x - t) ≤ Real.exp (-x) * err δ T := by
  have hd : 0 ≤ δ * T := mul_nonneg h.pos.le h.Tpos.le
  have ha : 32 * c * T ^ 2 ≤ (x - t) ^ 2 := calc
    _ ≤ (δ * T / 20000) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right h.narrow (sq_nonneg T),
        mul_nonneg h.cpos.le (sq_nonneg T)]
    _ ≤ _ := by simpa using pow_le_pow_left₀ (by positivity) hx 2
  refine (density_le_exp (by linarith [h.large]) _).trans ?_
  rw [err, ← Real.exp_add, Real.exp_le_exp,
    div_le_iff₀ (mul_pos (by norm_num) h.var_pos)]
  have hc : c ≤ 1 := by linarith [h.thin, h.small]
  linarith only [ha, sq_nonneg (x - t - 2 * c * T),
    mul_le_mul_of_nonneg_left h.t_le h.var_pos.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg h.cpos.le (sq_nonneg T)),
    mul_nonneg hd h.var_pos.le, mul_nonneg h.cpos.le (sq_nonneg T)]
lemma left {z : ℂ} (hz : z.re ∈ Icc (1 / 2) (1 / 2 + δ)) :
    ‖kernel (c * T) t z‖ ≤ err δ T := by
  have hs : (z.re - 1) ^ 2 - z.im ^ 2 ≤ 1 := by
    nlinarith [hz.1, hz.2, h.small, sq_nonneg z.im]
  rw [norm_kernel, err, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    mul_le_mul_of_nonneg_left h.t_le h.pos.le, (abs_le.mp h.near).1]
lemma high {z : ℂ} (hz : z.re ∈ Icc (1 / 2) 2) (hi : 32 ≤ c * z.im ^ 2) :
    ‖kernel (c * T) t z‖ ≤ err δ T * Real.exp (-(1 / 2) * z.im ^ 2) := by
  have hs : (z.re - 1) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  rw [norm_kernel, err, ← Real.exp_add, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    h.t_le,
    mul_le_mul_of_nonneg_right h.large (sq_nonneg z.im),
    mul_le_mul_of_nonneg_right hi h.Tpos.le,
    h.Tpos, mul_pos h.pos h.Tpos]
end Window
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Mellin ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
open Complex (I)
public def vertical (f : ℂ → ℂ) : ℂ := (∫ y : ℝ, f (2 + y * I)) / (2 * π)
lemma integrable_norm_kernel {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => ‖kernel v t (2 + y * I)‖) := by
  have he (y : ℝ) : ‖kernel v t (2 + y * I)‖ =
      Real.exp (t + v / 2) * Real.exp (-(v / 2) * y ^ 2) := by
    rw [norm_kernel, ← Real.exp_add]
    congr 1
    simp
    ring
  simp_rw [he]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
public def AtTwo (F : ℂ → ℂ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ z : ℂ, z.re = 2 →
    HasSum (fun p => w p * Complex.exp ((1 - z) * Real.log p.val)) (F z)
public def massTwo (w : Nat.Primes → ℝ) : ℝ :=
  ∑' p, |w p| * Real.exp (-Real.log p.val)
lemma massTwo_nonneg (w : Nat.Primes → ℝ) : 0 ≤ massTwo w :=
  tsum_nonneg (fun _ => by positivity)
variable {F : ℂ → ℂ} {w : Nat.Primes → ℝ}
private lemma norm_term (p : Nat.Primes) {z : ℂ} (hz : z.re = 2) :
    ‖(w p : ℂ) * Complex.exp ((1 - z) * Real.log p.val)‖ =
      |w p| * Real.exp (-Real.log p.val) := by
  generalize Real.log p.val = x
  norm_num [Complex.norm_exp, hz]
lemma AtTwo.mass (h : AtTwo F w) :
    HasSum (fun p => |w p| * Real.exp (-Real.log p.val)) (massTwo w) := by
  have hs := (h 2 (by norm_num)).summable.norm
  exact (hs.congr fun p => norm_term p (by norm_num)).hasSum
lemma AtTwo.bound (h : AtTwo F w) {z : ℂ} (hz : z.re = 2) :
    ‖F z‖ ≤ massTwo w :=
  (h z hz).norm_le_of_bounded h.mass fun p => (norm_term p hz).le
lemma AtTwo.hasSum_density (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasSum (fun p => w p * density v (Real.log p.val - t))
      (vertical (fun z => F z * kernel v t z)).re := by
  have rz (y : ℝ) : (2 + y * I).re = 2 := by simp
  have hs : HasSum
      (fun p : Nat.Primes => ∫ y : ℝ,
        (w p : ℂ) * Complex.exp ((1 - (2 + y * I)) * Real.log p.val) *
          kernel v t (2 + y * I))
      (∫ y : ℝ, F (2 + y * I) * kernel v t (2 + y * I)) := by
    apply hasSum_integral_of_dominated_convergence
      (fun p (y : ℝ) => |w p| * Real.exp (-Real.log p.val) * ‖kernel v t (2 + y * I)‖)
    · intro p
      unfold kernel
      fun_prop
    · intro p
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, norm_term _ (rz y)]
    · exact Eventually.of_forall fun _ => h.mass.summable.mul_right _
    · simp_rw [tsum_mul_right]
      exact (integrable_norm_kernel hv t).const_mul _
    · exact Eventually.of_forall fun y => (h _ (rz y)).mul_right _
  refine (Complex.hasSum_re (hs.div_const (2 * π))).congr_fun fun p => ?_
  simp_rw [mul_assoc, integral_const_mul, inversion hv]
  rw [mul_left_comm, mul_div_cancel_left₀ _
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
lemma AtTwo.integrable_vertical (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => F (2 + y * I) * kernel v t (2 + y * I)) := by
  have hc : Continuous (fun y : ℝ => F (2 + y * I)) := by
    have he (y : ℝ) := (h (2 + y * I) (by simp)).tsum_eq
    simp_rw [← he]
    exact continuous_tsum (fun _ => by fun_prop) h.mass.summable
      (fun p y => (norm_term p (by simp)).le)
  refine ((integrable_norm_kernel hv t).const_mul (massTwo w)).mono' ?_ ?_
  · unfold kernel
    exact (hc.mul (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.bound (by simp)) (norm_nonneg _)
lemma AtTwo.vertical_le (h : AtTwo F w) {v t E : ℝ}
    (hv : 0 < v) (hE : 0 ≤ E) (s : Finset Nat.Primes)
    (hout : ∀ p ∉ s, density v (Real.log p.val - t) ≤ Real.exp (-Real.log p.val) * E) :
    (vertical (fun z => F z * kernel v t z)).re ≤
      (∑ p ∈ s, w p * density v (Real.log p.val - t)) + massTwo w * E := by
  let f (p : Nat.Primes) := w p * density v (Real.log p.val - t)
  have hs : HasSum (fun p => if p ∈ s then f p else 0) (∑ p ∈ s, f p) := by
    rw [show ∑ p ∈ s, f p = ∑ p ∈ s, if p ∈ s then f p else 0 from
      Finset.sum_congr rfl (fun _ hp => (if_pos hp).symm)]
    exact hasSum_sum_of_ne_finset_zero (fun _ hp => if_neg hp)
  refine hasSum_le ?_ (h.hasSum_density hv t) (hs.add (h.mass.mul_right E))
  intro p
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i hp
    rw [zero_add, mul_assoc]
    exact mul_le_mul (le_abs_self _) (hout p hp) (density_nonneg _ _) (abs_nonneg _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Spec ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter
open scoped Topology ComplexConjugate
public def Explicit {G : Type} (w : G → Nat.Primes → ℝ) (r : G → ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 1000 →
    ∀ ρ : ℂ, 1 / 2 + 10 * δ < ρ.re → ρ.re < 1 → (∃ g, r g ρ ≠ 0) →
    ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ),
    ∃ S : Finset ℂ, ρ ∈ S ∧
      (∀ z ∈ S, conj z ∈ S) ∧
      (∀ z ∈ S, 1 / 2 < z.re ∧ z.re < 1) ∧
      (∀ z ∈ S, ∃ g, r g z ≠ 0) ∧
      ∀ b : ℝ, 0 < b →
      ∃ A : ℂ → ℂ, (∀ z ∈ S, A z ≠ 0) ∧
        (∀ z ∈ S, A (conj z) = conj (A z)) ∧
        (∀ z ∈ S, z.im = 0 → 0 < (A z).re) ∧
        ∀ᶠ T : ℝ in atTop, ∃ W : ℝ → ℝ,
          (∀ x, 0 ≤ W x) ∧
          (∀ x y, W x ≤ W y + |x - y|) ∧
          (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * b) ≤ 1) ∧
          ∀ g : G, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
            b * (r g 1).re +
                ∑ z ∈ S, (r g z * A z * Complex.exp
                  ((z - 1) * ((T : ℂ) - u) + (c : ℂ) * T / 2 * (z - 1) ^ 2)).re
              - Real.exp ((-1 / 2 + 5 * δ) * T) ≤
            ∑' p : Nat.Primes, w g p * (if |Real.log p.val - T + u| ≤ R then
              W (Real.log p.val - T + u) else 0)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Choice ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Finset Real
variable {ι κ τ : Type*}
private theorem potential_step (T : Finset τ) (u x : τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ t ∈ T, |x t| ≤ M) (h : ∑ t ∈ T, exp (u t) * x t ≤ 0) :
    ∑ t ∈ T, exp (x t + u t) ≤ (∑ t ∈ T, exp (u t)) * exp (M ^ 2) := by
  calc
    _ ≤ ∑ t ∈ T, exp (u t) * (exp (M ^ 2) + x t) := by
      apply sum_le_sum
      intro t ht
      rw [add_comm, exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have hs : x t ^ 2 ≤ M ^ 2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hx t ht) 2
      have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hx t ht).trans hM))).2
      linarith [add_one_le_exp (M ^ 2)]
    _ ≤ _ := by
      simp_rw [mul_add]
      rwa [sum_add_distrib, ← sum_mul, add_le_iff_nonpos_right]
private theorem potential (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (loss : ι → κ → τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ i, ∀ k ∈ K, ∀ t ∈ T, |loss i k t| ≤ M)
    (hresp : ∀ i (w : τ → ℝ), (∀ t, 0 ≤ w t) →
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0)
    (I : Finset ι) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧
      ∑ t ∈ T, exp (∑ i ∈ I, loss i (a i) t) ≤ T.card * exp (I.card * M ^ 2) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨k, hk⟩ := hK
    exact ⟨fun _ ↦ k, fun _ ↦ hk, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨a, ha, h⟩ := ih
    let u t := ∑ j ∈ I, loss j (a j) t
    obtain ⟨k, hk, hresp'⟩ := hresp i (fun t ↦ exp (u t)) (fun _ ↦ (exp_pos _).le)
    let a' j := if j = i then k else a j
    refine ⟨a', ?_, ?_⟩
    · intro j
      dsimp [a']
      split
      · exact hk
      · exact ha j
    · have hsum (t : τ) :
          ∑ j ∈ insert i I, loss j (a' j) t = loss i k t + u t := by
        rw [sum_insert hi, show a' i = k by simp [a'], add_right_inj]
        refine sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simp [a', hji]
      simp only [hsum, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, exp_add, ← mul_assoc]
      apply (potential_step T u (loss i k) hM (hx i k hk) hresp').trans
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le
private theorem average_le (K : Finset κ) {p f : κ → ℝ} {y : ℝ}
    (hp : ∀ k ∈ K, 0 ≤ p k) (hprob : ∑ k ∈ K, p k ≤ 1) (hy : 0 ≤ y)
    (hf : ∀ k ∈ K, f k ≤ y) :
    ∑ k ∈ K, p k * f k ≤ y :=
  calc
    _ ≤ ∑ k ∈ K, p k * y :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hf k hk) (hp k hk)
    _ ≤ y := by rw [← sum_mul]; exact mul_le_of_le_one_left hy hprob
theorem choose_options [Fintype ι] (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (score : ι → κ → τ → ℝ) (p : ι → κ → ℝ)
    (hp : ∀ i, ∀ k ∈ K, 0 ≤ p i k)
    (hprob : ∀ i, ∑ k ∈ K, p i k ≤ 1)
    {M θ ε : ℝ} (hM : 0 ≤ M)
    (hs : ∀ i, ∀ k ∈ K, ∀ t ∈ T, score i k t ∈ Set.Icc 0 M)
    (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : T.card ≤ exp (θ * ε - Fintype.card ι * (θ * M) ^ 2)) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧ ∀ t ∈ T,
      ∑ i, ∑ k ∈ K, p i k * score i k t ≤ (∑ i, score i (a i) t) + ε := by
  let base i t := ∑ k ∈ K, p i k * score i k t
  let loss i k t := θ * (base i t - score i k t)
  have hx (i : ι) (k : κ) (hk : k ∈ K) (t : τ) (ht : t ∈ T) :
      |loss i k t| ≤ θ * M := by
    have h0 : 0 ≤ base i t := sum_nonneg fun j hj ↦
      mul_nonneg (hp i j hj) (hs i j hj t ht).1
    have h1 : base i t ≤ M :=
      average_le K (hp i) (hprob i) hM (fun j hj ↦ (hs i j hj t ht).2)
    dsimp [loss]
    rw [abs_mul, abs_of_pos hθ]
    obtain ⟨h2, h3⟩ := hs i k hk t ht
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hθ.le <;> linarith
  have resp (i : ι) (w : τ → ℝ) (hw : ∀ t, 0 ≤ w t) :
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0 := by
    let total k := ∑ t ∈ T, w t * score i k t
    obtain ⟨k, hk, hk'⟩ := K.exists_max_image total hK
    have htotal : 0 ≤ total k := sum_nonneg fun t ht ↦
      mul_nonneg (hw t) (hs i k hk t ht).1
    refine ⟨k, hk, ?_⟩
    suffices ∑ t ∈ T, w t * base i t ≤ total k by
      calc
        _ = θ * ((∑ t ∈ T, w t * base i t) - total k) := by
          dsimp [loss, total]
          rw [← sum_sub_distrib, mul_sum]
          apply sum_congr rfl
          intros; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr this)
    calc
      _ = ∑ j ∈ K, p i j * total j := by
        simp only [base, total, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ mul_left_comm _ _ _
      _ ≤ total k := average_le K (hp i) (hprob i) htotal hk'
  obtain ⟨a, ha, H⟩ := potential T hK loss hsmall hx resp univ
  refine ⟨a, ha, fun t ht ↦ ?_⟩
  have h : ∑ i, loss i (a i) t ≤ θ * ε := by
    apply exp_le_exp.mp
    refine le_trans ?_ (H.trans ?_)
    · exact single_le_sum (fun t _ ↦ (exp_pos (∑ i, loss i (a i) t)).le) ht
    · rw [card_univ]
      rwa [← le_div_iff₀ (exp_pos _), ← exp_sub]
  rw [show ∑ i, loss i (a i) t = θ * ∑ i, (base i t - score i (a i) t)
        by rw [mul_sum], sum_sub_distrib] at h
  rw [add_comm _ ε, ← sub_le_iff_le_add]
  exact le_of_mul_le_mul_left h hθ
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Finset
noncomputable section
section
public structure Mesh (B : ℝ) (N : ℕ) where
  period_pos : 0 < B
  size_pos : 0 < N
  cut : ℕ → ℝ
  zero : cut 0 = 0
  last : cut N = B
  mono : Monotone cut
  width (i : Fin N) : cut (i.val + 1) - cut i.val ∈ Set.Icc (B / N / 2) (2 * (B / N))
namespace Mesh
variable {B : ℝ} {N : ℕ} (g : Mesh B N)
public def left (i : Fin N) (k : ℤ) : ℝ := g.cut i.val + k * B
public def right (i : Fin N) (k : ℤ) : ℝ := g.cut (i.val + 1) + k * B
theorem bounds (i : Fin N) (k : ℤ) :
    k * B ≤ g.left i k ∧ g.right i k ≤ k * B + B := by
  constructor
  · have : 0 ≤ g.cut i := g.zero ▸ g.mono (Nat.zero_le _)
    exact le_add_of_nonneg_left this
  · unfold right
    rw [add_comm _ B]
    exact add_le_add_left ((g.mono i.isLt).trans_eq g.last) _
theorem length (i : Fin N) (k : ℤ) :
    g.right i k - g.left i k ∈ Set.Icc (B / N / 2) (2 * (B / N)) := by
  simpa [left, right] using g.width i
private theorem ordered {k l : ℤ} (i j : Fin N) (h : k < l) :
    g.right i k ≤ g.left j l := by
  have : k * B + B ≤ l * B := by
    rw [← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ g.period_pos.le
    exact_mod_cast Int.add_one_le_iff.mpr h
  exact ((g.bounds i k).2.trans this).trans (g.bounds j l).1
theorem separated {i j : Fin N} (hne : i ≠ j) (k l : ℤ) :
    g.right i k ≤ g.left j l ∨ g.right j l ≤ g.left i k := by
  rcases lt_trichotomy k l with h | rfl | h
  · left; exact g.ordered _ _ h
  · rcases lt_or_gt_of_ne hne with h | h
    · left; exact add_le_add_left (g.mono h) _
    · right; exact add_le_add_left (g.mono h) _
  · right; exact g.ordered _ _ h
theorem right_eq_left (i : Fin N) (k : ℤ) :
    ∃ j l, (l = k ∨ l = k + 1) ∧ g.right i k = g.left j l := by
  rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
  · exact ⟨⟨_, h⟩, k, Or.inl rfl, rfl⟩
  · refine ⟨⟨0, g.size_pos⟩, k + 1, Or.inr rfl, ?_⟩
    simp [left, right, h, g.last, g.zero]
    ring
theorem cover (x : ℝ) : ∃ i k, g.left i k ≤ x ∧ x ≤ g.right i k := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico g.period_pos x 0
  rw [zero_add, zsmul_eq_mul] at hk
  have H : ∃ n, x - k * B < g.cut n := ⟨N, by rw [g.last]; exact hk.2⟩
  have hright := Nat.find_spec H
  have hle : Nat.find H ≤ N := Nat.find_min' H (show x - k * B < g.cut N by
    rw [g.last]; exact hk.2)
  rcases Nat.eq_zero_or_pos (Nat.find H) with h | h
  · rw [h, g.zero] at hright
    exact False.elim (not_lt_of_ge hk.1 hright)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hleft := Nat.find_min H (m := i) (by omega)
    rw [hi] at hright hle
    exact ⟨⟨i, hle⟩, k, le_sub_iff_add_le.mp (not_lt.mp hleft),
      sub_le_iff_le_add.mp hright.le⟩
end Mesh
end
private theorem avoid {ι : Type*} (I : Finset ι) (f : ι → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Set.Icc a (a + I.card * (3 * r)), ∀ i ∈ I, r < |x - f i| := by
  by_contra! h
  have h' (n : ℕ) : ∃ i ∈ I, n ≤ I.card → |a + n * (3 * r) - f i| ≤ r := by
    let j := min n I.card
    obtain ⟨i, hi, hij⟩ := h (a + j * (3 * r)) (by
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (min_le_right ..)) (by positivity)) _)
    refine ⟨i, hi, fun hn ↦ ?_⟩
    rwa [show j = n from min_eq_left hn] at hij
  choose k hk hk' using h'
  obtain ⟨n, hn, m, hm, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show I.card < (range (I.card + 1)).card by simp)
    (f := k) (fun j _ ↦ hk j)
  wlog hnm : n < m generalizing n m
  · exact this m hm n hn hne.symm he.symm ((not_lt.mp hnm).lt_of_ne hne.symm)
  have hu : n + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
  have hnk := (abs_le.mp (hk' n (Nat.le_of_lt_succ (mem_range.mp hn)))).1
  have hmk := (abs_le.mp (hk' m (Nat.le_of_lt_succ (mem_range.mp hm)))).2
  rw [he] at hnk
  linarith [mul_le_mul_of_nonneg_right hu hr.le]
variable {B : ℝ} {N : ℕ}
private theorem fixedWidthMesh (hB : 0 < B) (hN : 0 < N) (d : ℝ)
    (hd : B / N / 2 ≤ d) (hdef : B - B / N ≤ N * d) (hd' : d ≤ B / N) :
    ∃ g : Mesh B N, ∀ i : Fin N, g.cut i = i.val * d := by
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ B / N / 2).trans hd
  have hNd : N * d ≤ B := (le_div_iff₀' (by positivity : 0 < (N : ℝ))).mp hd'
  let cut : ℕ → ℝ := fun i ↦ if i < N then i * d else B
  refine ⟨⟨hB, hN, cut, by simp [cut, hN], by simp [cut], ?_, ?_⟩,
    fun i ↦ if_pos i.isLt⟩
  · intro i j hij
    unfold cut
    split_ifs with hi hj hj
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd0
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hd0).trans hNd
    · omega
    · exact le_rfl
  · intro i
    have : cut i = i.val * d := if_pos i.isLt
    rw [this]
    rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
    · have : cut (i.val + 1) = (i.val + 1) * d := by simp [cut, h]
      rw [this]; constructor <;> linarith
    · rw [h, show cut N = B by simp [cut]]
      have he : (i.val : ℝ) = N - 1 := eq_sub_of_add_eq (by exact_mod_cast h)
      rw [he]
      constructor <;> linarith
public def Mesh.Disperses {ι : Type*} (g : Mesh B N)
    (P : Finset ι) (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), ∀ p ∈ P, ∀ q ∈ P, ∀ i j,
    |x p + t - g.left i k| ≤ 3 * δ → |x q + t - g.left j k| ≤ 3 * δ → p = q
theorem exists_dispersing_mesh {ι : Type*} (hB : 0 < B) (hN : 0 < N)
    (P : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 6 * δ < |x p - x q|)
    (hroom : (N * (P.card * P.card) : ℝ) * (18 * δ) ≤ (B / N / 2) / N) :
    ∃ g : Mesh B N, g.Disperses P x δ := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨d, ⟨hlo, hhi⟩, hd⟩ := avoid ((range N) ×ˢ (P ×ˢ P))
    (fun j ↦ (x j.2.1 - x j.2.2) / j.1)
    (B / N - B / N / 2 / N) (by positivity : 0 < 6 * δ)
  have hn0 : 0 < (N : ℝ) := by positivity
  have hlo' : B / N / 2 ≤ d := by
    linarith only [hlo, div_le_self (by positivity : 0 ≤ B / N / 2) hn]
  have hdef : B - B / N ≤ N * d := by
    have : (N : ℝ) * (B / N - B / N / 2 / N) = B - B / N / 2 := by field_simp
    linarith only [this, mul_le_mul_of_nonneg_left hlo hn0.le,
      show 0 ≤ B / N by positivity]
  have hhi' : d ≤ B / N := by
    simp only [card_product, card_range, Nat.cast_mul] at hhi
    linarith only [hhi, hroom]
  obtain ⟨g, hg⟩ := fixedWidthMesh hB hN d hlo' hdef hhi'
  refine ⟨g, ?_⟩
  intro t k p hp q hq i j hpi hqj
  obtain rfl | hne := eq_or_ne i j
  · by_contra h
    apply not_le.mpr (hspace p hp q hq h)
    rw [abs_le]
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp hpi
    obtain ⟨hq₁, hq₂⟩ := abs_le.mp hqj
    constructor <;> linarith
  wlog hji : j < i generalizing p q i j
  · exact (this q hq p hp j i hqj hpi hne.symm ((not_lt.mp hji).lt_of_ne hne)).symm
  let n := i.val - j.val
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have he : (n : ℝ) = i.val - (j.val : ℝ) := Nat.cast_sub (show j.val ≤ i.val from hji.le)
  have hnear : |(n : ℝ) * d - (x p - x q)| ≤ 6 * δ := by
    rw [he, abs_le]
    simp only [Mesh.left, hg, abs_le] at hpi hqj
    constructor <;> linarith only [hpi.1, hpi.2, hqj.1, hqj.2]
  have havoid : 6 * δ < |d - (x p - x q) / n| :=
    hd (n, p, q) (mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_product.mpr ⟨hp, hq⟩⟩)
  exfalso
  apply not_le.mpr havoid
  rw [← mul_div_cancel_left₀ d hn'.ne', ← sub_div, abs_div, abs_of_pos hn']
  exact (div_le_self (abs_nonneg _) hn1).trans hnear
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Finset Real
variable {ι : Type*} {B R : ℝ} {N : ℕ}
theorem sum_ite_le_unique {I : Finset ι} {p : ι → Prop} [DecidablePred p]
    {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ I, p i → f i ≤ M)
    (hu : ∀ i ∈ I, p i → ∀ j ∈ I, p j → i = j) :
    (∑ i ∈ I, if p i then f i else 0) ≤ M := by
  by_cases h : ∃ i ∈ I, p i
  · obtain ⟨i, hi, hpi⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simpa [hpi] using hf i hi hpi
    · intro j hj hne
      exact if_neg (fun hpj ↦ hne (hu _ hj hpj _ hi hpi))
  · push Not at h
    rw [sum_eq_zero (fun i hi ↦ if_neg (h i hi))]
    exact hM
private def periods (B R : ℝ) : Finset ℤ :=
  Icc ⌈-R / B⌉ ⌊(R - B) / B⌋
private theorem mem_periods (hB : 0 < B) (k : ℤ) :
    k ∈ periods B R ↔ -R ≤ k * B ∧ k * B + B ≤ R := by
  rw [periods, mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hB, le_div_iff₀ hB,
    le_sub_iff_add_le]
private theorem zero_mem_periods (hB : 0 < B) (hR : 4 * B ≤ R) : 0 ∈ periods B R := by
  rw [mem_periods hB]
  push_cast
  constructor <;> linarith
private theorem card_periods (hB : 0 < B) (hR : 4 * B ≤ R) :
    ((periods B R).card : ℝ) ≤ 2 * R / B := by
  have hlo := (mem_Icc.mp (zero_mem_periods hB hR))
  have h := congrArg (fun v : ℤ ↦ (v : ℝ)) (Int.card_Icc_of_le _ _ (show
    ⌈-R / B⌉ ≤ ⌊(R - B) / B⌋ + 1 by omega))
  push_cast at h
  rw [periods, h]
  have : (R - B) / B = R / B - 1 := by rw [sub_div, div_self hB.ne']
  calc
    _ ≤ (R - B) / B + 1 - -R / B :=
      sub_le_sub (add_le_add_left (Int.floor_le _) _) (Int.le_ceil _)
    _ = _ := by rw [this]; ring
namespace Mesh
public def score (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ) (r : ℝ)
    (i : Fin N) (k : ℤ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, if g.left i k + r ≤ x p + t ∧ x p + t ≤ g.right i k - r then w p else 0
private def inclusion (g : Mesh B N) (W : ℝ → ℝ) (R r y : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ periods B R,
    if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0
private def boundaryCharge (g : Mesh B N) (R r y : ℝ) : ℝ :=
  ∑ k ∈ periods B R, if ∃ i, |y - g.left i k| ≤ r then 1 else 0
variable {P : Finset ι} {x w : ι → ℝ} {W : ℝ → ℝ} {δ M : ℝ}
private theorem inclusion_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|) (r y : ℝ) :
    (if |y| ≤ R / 2 then W y else 0) ≤
      g.inclusion W R r y + (g.boundaryCharge R r y + 2 * (B / N)) := by
  have hB := g.period_pos
  have hw : 0 ≤ 2 * (B / N) := by positivity
  have hrow (i : Fin N) :
      0 ≤ ∑ k ∈ periods B R,
        if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0 :=
    sum_nonneg fun _ _ ↦ by split <;> [apply hW; exact le_rfl]
  have hi : 0 ≤ g.inclusion W R r y := sum_nonneg fun i _ ↦ hrow i
  have hc : 0 ≤ g.boundaryCharge R r y := sum_nonneg fun _ _ ↦ by split <;> norm_num
  by_cases hy : |y| ≤ R / 2
  swap
  · rw [if_neg hy]
    exact add_nonneg hi (add_nonneg hc hw)
  rw [if_pos hy]
  obtain ⟨i, k, hl, hr⟩ := g.cover y
  have hk : k ∈ periods B R := by
    rw [mem_periods hB]
    obtain ⟨hu, hv⟩ := abs_le.mp hy
    obtain ⟨hl', hr'⟩ := g.bounds i k
    constructor <;> linarith
  by_cases h : g.left i k + r ≤ y ∧ y ≤ g.right i k - r
  · have hcost : W (g.left i k) ≤ g.inclusion W R r y := by
      apply le_trans _ (single_le_sum (fun i _ ↦ hrow i) (mem_univ i))
      rw [← if_pos h (t := W (g.left i k)) (e := 0)]
      exact single_le_sum (f := fun l : ℤ ↦
        if g.left i l + r ≤ y ∧ y ≤ g.right i l - r then W (g.left i l) else 0)
        (fun _ _ ↦ by split <;> [apply hW; exact le_rfl]) hk
    have hvalue := hlip y (g.left i k)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hvalue
    linarith [(g.length i k).2]
  · obtain ⟨l, hlk, hl'⟩ : ∃ l ∈ periods B R, ∃ j, |y - g.left j l| ≤ r := by
      by_cases h' : g.left i k + r ≤ y
      · have : g.right i k - r < y := not_le.mp fun hn ↦ h ⟨h', hn⟩
        obtain ⟨j, l, hl', he⟩ := g.right_eq_left i k
        refine ⟨l, ?_, j, by rw [← he, abs_le]; constructor <;> linarith⟩
        rcases hl' with rfl | rfl
        · exact hk
        · rw [mem_periods hB]
          push_cast
          obtain ⟨hu, hv⟩ := abs_le.mp hy
          obtain ⟨hl'', hr''⟩ := g.bounds i k
          constructor <;> linarith
      · exact ⟨k, hk, i, by rw [abs_le]; constructor <;> linarith⟩
    have : 1 ≤ g.boundaryCharge R r y := by
      have := single_le_sum
        (f := fun l : ℤ ↦ if ∃ j, |y - g.left j l| ≤ r then (1 : ℝ) else 0)
        (fun _ _ ↦ by split <;> norm_num) hlk
      rwa [if_pos hl'] at this
    linarith [hW' y]
private theorem expected_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hdisp : g.Disperses P x δ) (t : ℝ) :
    (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t)
        + (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  have hexp : (∑ p ∈ P, w p * g.inclusion W R (3 * δ) (x p + t)) =
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t) := by
    simp only [inclusion, score, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun p _ ↦ ?_
    split <;> ring
  have hbdry : (∑ p ∈ P, w p * g.boundaryCharge R (3 * δ) (x p + t)) ≤ 2 * R / B * M := by
    simp only [boundaryCharge, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_periods hB hR) hM)
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro k _
    refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
    rintro p hp ⟨i, hi⟩ q hq ⟨j, hj⟩
    exact hdisp t k p hp q hq i j hi hj
  calc
    _ ≤ ∑ p ∈ P, w p * (g.inclusion W R (3 * δ) (x p + t) +
        (g.boundaryCharge R (3 * δ) (x p + t) + 2 * (B / N))) :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
        (g.inclusion_bound hR hW hW' hlip _ _) (hw p hp).1
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, hexp]
      refine add_le_add le_rfl (add_le_add hbdry ?_)
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p hp ↦
        mul_le_mul_of_nonneg_right (hw p hp).2 (by positivity)
private theorem bounded_score (g : Mesh B N)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (k : ℤ) (t : ℝ) :
    g.score P x w r i k t ∈ Set.Icc 0 M := by
  constructor
  · exact sum_nonneg fun p hp ↦ by split <;> [exact (hw p hp).1; exact le_rfl]
  refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
  rintro p hp ⟨hp₁, hp₂⟩ q hq ⟨hq₁, hq₂⟩
  by_contra h
  apply (hspace p hp q hq h).not_ge
  rw [abs_le]
  constructor <;> linarith [(g.length i k).2]
private theorem score_mono (g : Mesh B N) (hw : ∀ p ∈ P, 0 ≤ w p) (i : Fin N) (k : ℤ)
    {r r' t t' : ℝ} (h : |t - t'| ≤ r - r') :
    g.score P x w r i k t ≤ g.score P x w r' i k t' := by
  obtain ⟨ht, ht'⟩ := abs_le.mp h
  apply sum_le_sum
  intro p hp
  split
  · rename_i hh
    rw [if_pos (by constructor <;> linarith [hh.1, hh.2])]
  · split <;> [exact hw p hp; exact le_rfl]
private theorem exists_net (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset ℝ, T.card ≤ 2 * R / δ + 1 ∧
      ∀ t : ℝ, |t| ≤ R → ∃ y ∈ T, |t - y| ≤ δ := by
  refine ⟨(range (⌊2 * R / δ⌋₊ + 1)).image (fun i : ℕ ↦ i * δ - R), ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro t ht
    obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
    refine ⟨⌊(t + R) / δ⌋₊ * δ - R, ?_, ?_⟩
    · apply mem_image_of_mem
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
    · have h₀ := Nat.floor_le (div_nonneg (show 0 ≤ t + R by linarith) hδ.le)
      have h₁ := Nat.lt_floor_add_one ((t + R) / δ)
      rw [le_div_iff₀ hδ] at h₀
      rw [div_lt_iff₀ hδ] at h₁
      rw [abs_le]
      constructor <;> linarith
theorem sample (g : Mesh B N) (hdisp : g.Disperses P x δ)
    (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z + k * B) ≤ 1)
    (hR : 4 * B ≤ R) (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {θ ε : ℝ} (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : 2 * R / δ + 1 ≤ exp (θ * ε - N * (θ * M) ^ 2)) :
    ∃ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) ∧
      ∀ t : ℝ, |t| ≤ R →
        (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
          ((∑ i, g.score P x w δ i (a i) t) + ε) +
          (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  have hw' : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ (hw p hp).1
  have hW' : ∀ z, W z ≤ 1 := fun z ↦ by simpa using hprob z {0}
  obtain ⟨T, hcard, hnet⟩ := exists_net (show 0 ≤ R by linarith) hδ
  obtain ⟨a, ha, hround⟩ := choose_options (ε := ε) T ⟨0, zero_mem_periods hB hR⟩
    (g.score P x w (2 * δ)) (fun i k ↦ W (g.left i k))
    (fun _ _ _ ↦ hW _) (fun _ ↦ hprob _ _) hM
    (fun _ _ _ _ _ ↦ g.bounded_score hspace hM hw (by positivity) _ _ _)
    hθ hsmall (by simpa using hcard.trans hunion)
  refine ⟨a, ?_, ?_⟩
  · intro i
    have ⟨h₀, h₁⟩ := (mem_periods hB _).mp (ha i)
    have ⟨h₀', h₁'⟩ := g.bounds i (a i)
    exact ⟨h₀.trans h₀', h₁'.trans h₁⟩
  · intro t ht
    obtain ⟨y, hy, hty⟩ := hnet t ht
    apply (g.expected_bound hR hW hW' hlip hM hw hdisp t).trans
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ ((hround y hy).trans ?_)
    ·
      refine sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (g.score_mono hw' i k (by linarith)) (hW _)
    ·
      refine add_le_add ?_ le_rfl
      apply sum_le_sum
      intro i _
      exact g.score_mono hw' i (a i) (by rw [abs_sub_comm]; linarith)
end Mesh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale ===
section
noncomputable section
open Filter Real Set
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public def Xval (b m : ℕ) : ℝ := (m : ℝ)^2 * (b : ℝ)^100
public structure RegularL (b m q : ℕ) (L core : Band) : Prop where
  subset : L.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  card_le : L.card ≤ m^100
  fundamental : L.Fundamental q
  core_subset : core.carrier ⊆ L.carrier
  buffer : ∀ x ∈ core.carrier, ∀ y : ℝ, |y - x| ≤ 1 / (m : ℝ)^100 → y ∈ interior L.carrier
  core_length : log q - 1 / (m : ℝ)^3 ≤ core.logLength
public structure RegularH (b m : ℕ) (c : ℝ) (H : Band) : Prop where
  subset : H.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  le_card : c * log m ≤ H.card
  card_le : (H.card : ℝ) ≤ c⁻¹ * log m
  length : ∀ i ∈ H.intervals, c ≤ log i.2 - log i.1
public def BandExcess (b m q : ℕ) (H core : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ s ∈ H.carrier, log q / d + (b : ℝ) / m ≤ core.weight (s / Xval b m) w
public structure ScaleParams where
  J : ℕ
  J_large : 100000 ≤ J
  c : ℝ
  c_pos : 0 < c
public structure Scale (q : ℕ) (P : ScaleParams) where
  b : ℕ
  m : ℕ
  u : ℕ
  b_ge : 2 ≤ b
  m_eq : m = b ^ P.J
  m_pow : m = q ^ u
  L : Band
  core : Band
  H : Band
  regL : RegularL b m q L core
  regH : RegularH b m P.c H
namespace Scale
public def large (q : ℕ) (P : ScaleParams) : Filter (Scale q P) :=
  comap b atTop
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
public def X : ℝ := Xval s.b s.m
lemma X_eq : s.X = (s.m : ℝ)^2 * (s.b : ℝ)^100 := rfl
lemma b_pos : 0 < s.b := lt_of_lt_of_le (by decide) s.b_ge
lemma b_le_m : s.b ≤ s.m := by
  rw [s.m_eq]
  simpa using Nat.pow_le_pow_right s.b_pos (show 1 ≤ P.J from le_trans (by decide) P.J_large)
lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m
lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m
lemma u_pos : 0 < s.u := by
  by_contra! h
  exact absurd s.m_ge (by rw [s.m_pow, Nat.eq_zero_of_le_zero h]; simp)
lemma X_pos : 0 < s.X := by
  rw [s.X_eq]
  have := s.b_pos
  have := s.m_pos
  positivity
lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap
lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b
lemma tendsto_b_real : Tendsto (fun s ↦ (s.b : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_b
lemma tendsto_m_real : Tendsto (fun s ↦ (s.m : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_m
lemma tendsto_X : Tendsto X (large q P) atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_m_real).atTop_mul_atTop₀
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_b_real)
end Scale
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Parameters ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams}
public def budget (s : Scale q P) : ℝ := (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60
public def height (s : Scale q P) (d : ℕ) (C : ℝ) : ℝ :=
  s.m * (log q / d) + C * √(log s.m)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Schedule ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams}
public def radius (P : ScaleParams) : Radius where
  outer := min (1 / 4) (P.c / 4)
  outer_pos := lt_min (by norm_num) (by have := P.c_pos; positivity)
  outer_small := min_le_left ..
public def Density (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ (B : Band) (c : ℝ), c < B.logLength / d →
    ∀ᶠ x in 𝓝[>] (0 : ℝ), c ≤ B.weight x w
public structure Surplus (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ)
    (hist : Hist) (block : Block) (boost : Band) (gain lo hi : ℝ) : Prop where
  gain_ge : 2 ≤ gain
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  bounds : ∀ b ∈ block, b.scale ∈ Set.Icc lo hi
  disjoint : Disjoint s.core.carrier boost.carrier
  backing : ∀ b ∈ block, ∀ t ∈ boost.carrier, backed (radius P) hist b.stage t
  cutoff : ∀ b ∈ block, ∀ x ∈ b.window (radius P), ∀ p,
    p ∈ s.core.primes x ∨ p ∈ boost.primes x → s.m < p.val
  enough : ∀ b ∈ block, ∀ x ∈ b.window (radius P),
    h + gain ≤ s.m * s.core.weight x wa + boost.weight x wb
public def Step (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ) (cost : Hist → ℝ) : Prop :=
  ∀ hist, ∃ U : ℝ, (hist = [] → U ≤ budget s) ∧
    ∀ {block boost gain lo hi}, Surplus s wa wb h hist block boost gain lo hi →
      cost (block :: hist) ≤ cost hist + hi * U +
        8 * exp (-gain / 2) * block.length * (hi / lo)
public def Schedules (s : Scale q P) (d : ℕ) (C : ℝ) : Prop :=
  ∀ {wa wb : Nat.Primes → ℝ}, Density d wa → Density d wb →
    BandExcess s.b s.m q s.H s.core d wa →
    ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
      ∀ {ell : ℝ}, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
        ∃ hist, Covers (radius P) hist ell ∧ cost hist ≤ cost [] + 3
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {r : Radius} {cap : ℝ} {stage stage' : Stage} {hist : Hist} {centers : Finset ℝ}
variable {q : ℕ} {P : ScaleParams}
private def halfPair (r : Radius) (z : ℝ) : ℝ × ℝ :=
  (exp (z - r.inner / 2), exp (z + r.inner / 2))
private lemma halfPair_injective (r : Radius) : Function.Injective (halfPair r) := by
  intro x y he
  exact sub_left_inj.mp (exp_injective (congrArg Prod.fst he))
private def boostBand (hp : Pool r cap stage hist centers) : Band where
  intervals := centers.image (halfPair r)
  pos i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_pos _
  lt i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_lt_exp.mpr (by linarith [r.inner_pos])
  separated i hi j hj hne := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have hap := hp.apart hz hy (fun e => hne (congrArg _ e))
    rcases le_abs.mp hap with h | h
    · exact Or.inr (exp_le_exp.mpr (by linarith [r.inner_pos]))
    · exact Or.inl (exp_le_exp.mpr (by linarith [r.inner_pos]))
private lemma Pool.boost (hp : Pool r cap stage hist centers) (hnext : stage.CanBack stage') :
    ∃ B : Band, B.logLength = r.inner * centers.card ∧
      ∀ t ∈ B.carrier, t ≤ exp cap ∧ backed r hist stage' t := by
  refine ⟨boostBand hp, ?_, ?_⟩
  · simp only [Band.logLength, boostBand, Finset.sum_image (halfPair_injective r).injOn]
    simp only [halfPair, log_exp, show ∀ z : ℝ, z + r.inner / 2 - (z - r.inner / 2) = r.inner
      by intros; ring]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro t ht
    obtain ⟨i, hi, ht⟩ := (boostBand hp).mem_carrier.mp ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨ht.2.trans ?_, _, hp.used z hz, hnext, ht⟩
    exact exp_le_exp.mpr (by linarith [hp.bound z hz, r.inner_pos])
private lemma cutoff_small (B : Band) (m : ℕ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ p ∈ B.primes x, m < p.val := by
  rcases Set.eq_empty_or_nonempty B.carrier with he | hne
  · simp [Band.mem_primes, he]
  obtain ⟨a, ha, hmin⟩ := B.isCompact.exists_isLeast hne
  have ev : ∀ᶠ x : ℝ in 𝓝 0, x * m < a :=
    (continuous_id'.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using B.pos_of_mem ha))
  filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds] with x hx hx' p hp
  exact_mod_cast (mul_lt_mul_iff_right₀ (show 0 < x from hx)).mp
    (hx'.trans_le (hmin (B.mem_primes.mp hp)))
private lemma eventually_window {M : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, M x)
    (r : Radius) (stage : Stage) :
    ∀ᶠ z in atBot, ∀ x ∈ (Batch.mk stage z).window r, M x := by
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [eventually_lt_atBot (log a - r.outer)] with z hz x hx
  refine hsub ⟨(Batch.mem_window.mp hx).1, hx.2.trans_lt ?_⟩
  exact (lt_log_iff_exp_lt ha).mp (lt_sub_iff_add_lt.mp hz)
variable {d : ℕ} {C gain : ℝ} {wa wb : Nat.Primes → ℝ}
private lemma enough_small (s : Scale q P) (B : Band)
    (hd : 0 < d) (ha : Density d wa) (hb : Density d wb)
    (hh : C * √(log s.m) + gain + 2 ≤ B.logLength / d) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), height s d C + gain ≤
      s.m * s.core.weight x wa + B.weight x wb := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (by exact_mod_cast s.m_ge)
  have hd0 := one_pos.trans_le hd'
  have hm0 := one_pos.trans hm
  have hcore : log q / d - 1 / s.m < s.core.logLength / d := calc
    _ < (log q - 1 / (s.m : ℝ) ^ 3) / d := by
      rw [sub_div, sub_lt_sub_iff_left, div_div]
      exact one_div_lt_one_div_of_lt hm0 ((lt_self_pow₀ hm (by decide)).trans_le
        (le_mul_of_one_le_right (by positivity) hd'))
    _ ≤ _ := div_le_div_of_nonneg_right s.regL.core_length hd0.le
  filter_upwards [ha _ _ hcore, hb B (B.logLength / d - 1) (by linarith)] with x hxa hxb
  have hxa' := mul_le_mul_of_nonneg_left hxa hm0.le
  rw [mul_sub, mul_one_div_cancel hm0.ne'] at hxa'
  unfold height
  linarith
lemma Pool.propagate (s : Scale q P)
    (hp : Pool (radius P) cap stage hist centers) (hcap : exp cap < 1 / s.b)
    (hd : 0 < d) (ha : Density d wa) (hb : Density d wb)
    {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hnext : stage.CanBack stage') (hg : 2 ≤ gain)
    (hh : C * √(log s.m) + gain + 2 ≤ (radius P).inner * centers.card / d) :
    Grow cost hist stage' (9 * exp (-gain / 2)) := by
  intro hist' hsub
  obtain ⟨U, _, hcost⟩ := hstep hist'
  have hp' : Pool (radius P) cap stage hist' centers :=
    ⟨hp.apart, hp.bound, fun z hz => hsub (hp.used z hz)⟩
  obtain ⟨B, hlen, hB⟩ := hp'.boost hnext
  have dis : Disjoint s.core.carrier B.carrier :=
    Set.disjoint_left.mpr fun t ht ht' =>
      ((hB t ht').1.trans_lt hcap).not_ge (s.regL.subset (s.regL.core_subset ht)).1
  have good := (enough_small s B hd ha hb (by rw [hlen]; exact hh)).and
    ((cutoff_small s.core s.m).and (cutoff_small B s.m))
  have cheap : ∀ᶠ z in atBot, exp z * U ≤ exp (-gain / 2) :=
    (tendsto_exp_atBot.mul_const U).eventually
      (ge_mem_nhds (by rw [zero_mul]; exact exp_pos _))
  filter_upwards [eventually_window good (radius P) stage', cheap] with z hz hcheap
  have hsur : Surplus s wa wb (height s d C) hist' [⟨stage', z⟩] B gain (exp z) (exp z) := by
    refine ⟨hg, exp_pos _, exp_pos _, ?_, dis, ?_, ?_, ?_⟩ <;>
      simp only [List.mem_singleton, forall_eq]
    · exact ⟨le_rfl, le_rfl⟩
    · exact fun t ht => (hB t ht).2
    · intro x hx p hp
      exact hp.elim ((hz x hx).2.1 p) ((hz x hx).2.2 p)
    · exact fun x hx => (hz x hx).1
  refine (hcost hsur).trans ?_
  rw [List.length_singleton, Nat.cast_one, div_self (exp_pos _).ne', mul_one, mul_one]
  linarith only [hcheap]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
private def hi : ℝ := s.b / s.X
private def lo : ℝ := (1 / s.b) / s.X
private lemma b_pos : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
private lemma m_ge : 2 ≤ (s.m : ℝ) := by exact_mod_cast s.m_ge
private lemma m_pos : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
private lemma b_ge : 2 ≤ (s.b : ℝ) := by exact_mod_cast s.b_ge
private lemma hi_pos : 0 < hi s := div_pos (b_pos s) s.X_pos
private lemma lo_pos : 0 < lo s := div_pos (one_div_pos.mpr (b_pos s)) s.X_pos
private lemma ratio : hi s / lo s = (s.b : ℝ) ^ 2 := by
  rw [hi, lo, div_div_div_cancel_right₀ s.X_pos.ne']
  field_simp
private lemma small : hi s * s.m < 1 / s.b := by
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (m_ge s)
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_lt_div_iff₀ s.X_pos (b_pos s), one_mul]
  calc
    _ = (s.m : ℝ) * (s.b : ℝ) ^ 2 := by ring
    _ < (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 100 :=
      mul_lt_mul_of_pos_of_nonneg' (lt_self_pow₀ hm (by decide))
        (pow_le_pow_right₀ hb (by decide)) (pow_pos (b_pos s) _) (sq_nonneg _)
    _ = _ := s.X_eq.symm
private lemma old_cost : hi s * budget s ≤ 1 / 2 := by
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_le_div_iff₀ s.X_pos (by norm_num), one_mul, s.X_eq, budget]
  calc
    _ ≤ (s.b : ℝ) * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60) * s.b :=
      mul_le_mul_of_nonneg_left (b_ge s) (by positivity)
    _ = (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 62 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (sq_nonneg _)
private lemma radius_gap : (radius P).outer ≤ P.c / 4 := min_le_right ..
private lemma core_gap : (radius P).inner ≤ (radius P).outer := by
  unfold Radius.inner
  linarith [(radius P).outer_pos]
private def mid (i : ℝ × ℝ) :=
  (log i.1 + log i.2) / 2 - log s.X
private lemma mid_apart {i j : ℝ × ℝ} (hi : i ∈ s.H.intervals) (hj : j ∈ s.H.intervals)
    (hne : i ≠ j) : 2 * (radius P).inner ≤ |mid s i - mid s j| := by
  have h : (radius P).inner ≤ P.c / 4 := core_gap.trans radius_gap
  have h₁ := s.regH.length i hi
  have h₂ := s.regH.length j hj
  unfold mid
  rcases s.H.separated i hi j hj hne with hij | hji
  · exact le_abs.mpr (Or.inr (by
      linarith [P.c_pos, log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) hij]))
  · exact le_abs.mpr (Or.inl (by
      linarith [P.c_pos, log_le_log ((s.H.pos j hj).trans (s.H.lt j hj)) hji]))
private def centers := s.H.intervals.image (mid s)
private lemma count : (centers s).card = s.H.card := by
  refine Finset.card_image_iff.mpr ?_
  intro i hi j hj he
  by_contra hne
  have h := mid_apart s hi hj hne
  rw [he, sub_self, abs_zero] at h
  linarith [(radius P).inner_pos]
private lemma covered {z x : ℝ} (hz : z ∈ centers s)
    (hx : 0 < x) (h : |log x - z| ≤ (radius P).outer) :
    x * s.X ∈ s.H.carrier := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  have hmid := abs_le.mp (h.trans radius_gap)
  unfold mid at hmid
  apply s.H.interval_subset hi
  have hlen := s.regH.length i hi
  have hi₁ := s.H.pos i hi
  have hi₂ := hi₁.trans (s.H.lt i hi)
  have hx' := mul_pos hx s.X_pos
  rw [Set.mem_Icc, ← log_le_log_iff hi₁ hx', ← log_le_log_iff hx' hi₂, log_mul hx.ne' s.X_pos.ne']
  constructor <;> linarith [P.c_pos]
private lemma bounds {x : ℝ} (h : x * s.X ∈ s.H.carrier) :
    x ∈ Set.Icc (lo s) (hi s) :=
  ⟨(div_le_iff₀ s.X_pos).mpr (s.regH.subset h).1,
    (le_div_iff₀ s.X_pos).mpr (s.regH.subset h).2⟩
private def seedBlock : Block :=
  (centers s).toList.map (Batch.mk .first)
private lemma mem_centers {b : Batch} (hb : b ∈ seedBlock s) : b.center ∈ centers s := by
  obtain ⟨_, hz, rfl⟩ := List.mem_map.mp hb
  exact Finset.mem_toList.mp hz
private lemma window_covered {b : Batch} (hb : b ∈ seedBlock s)
    {x : ℝ} (hx : x ∈ b.window (radius P)) : x * s.X ∈ s.H.carrier :=
  covered s (mem_centers s hb) (Batch.mem_window.mp hx).1 (Batch.mem_window.mp hx).2
private lemma seed_pool :
    Pool (radius P) (log (hi s)) .first [seedBlock s] (centers s) where
  apart := by
    intro z hz y hy hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact mid_apart s hi hj (fun h => hne (congrArg _ h))
  bound z hz := by
    rw [le_log_iff_exp_le (hi_pos s)]
    refine (bounds s (covered s hz (exp_pos _) ?_)).2
    rw [log_exp, add_sub_cancel_left, abs_of_pos (radius P).inner_pos]
    exact core_gap
  used z hz := by
    rw [List.flatten_singleton]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr hz)
private def empty : Band := ⟨∅, by simp, by simp, by simp⟩
private lemma carrier_empty : empty.carrier = ∅ := by simp [Band.carrier, empty]
private lemma primes_empty (x : ℝ) : empty.primes x = ∅ := by
  ext
  simp [Band.mem_primes, carrier_empty]
variable {wa wb : Nat.Primes → ℝ} {d : ℕ} {C gain : ℝ}
private lemma seed_surplus (hex : BandExcess s.b s.m q s.H s.core d wa)
    (hg : 2 ≤ gain) (hh : C * √(log s.m) + gain ≤ s.b) :
    Surplus s wa wb (height s d C) [] (seedBlock s) empty gain (lo s) (hi s) where
  gain_ge := hg
  lo_pos := lo_pos s
  hi_pos := hi_pos s
  bounds b hb :=
    bounds s (window_covered s hb ⟨(b.left_lt_scale _).le, (b.scale_lt_right _).le⟩)
  disjoint := by simp [carrier_empty]
  backing := by simp [carrier_empty]
  cutoff b hb x hx p hp := by
    simp only [primes_empty, Finset.notMem_empty, or_false, Band.mem_primes] at hp
    have hxpos := (Batch.mem_window.mp hx).1
    have hxhi := (bounds s (window_covered s hb hx)).2
    have : x * s.m < x * p.val :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxhi (m_pos s).le)
        ((small s).trans_le (s.regL.subset (s.regL.core_subset hp)).1)
    exact_mod_cast (mul_lt_mul_iff_right₀ hxpos).mp this
  enough b hb x hx := by
    have he : log q / d + (s.b : ℝ) / s.m ≤ s.core.weight (x * s.X / s.X) wa :=
      hex _ (window_covered s hb hx)
    rw [mul_div_cancel_right₀ _ s.X_pos.ne'] at he
    rw [height, add_assoc, show empty.weight x wb = 0 by simp [Band.weight, primes_empty], add_zero]
    calc
      _ ≤ (s.m : ℝ) * (log q / d) + s.b := add_le_add_right hh _
      _ = s.m * (log q / d + (s.b : ℝ) / s.m) := by rw [mul_add, mul_div_cancel₀ _ (m_pos s).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left he (m_pos s).le
lemma seed {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hex : BandExcess s.b s.m q s.H s.core d wa)
    (hg : 2 ≤ gain) (hh : C * √(log s.m) + gain ≤ s.b)
    (hnew : 8 * exp (-gain / 2) * s.H.card * (s.b : ℝ) ^ 2 ≤ 1 / 2) :
    ∃ cap hist centers, exp cap < 1 / s.b ∧
      Pool (radius P) cap .first hist centers ∧
      P.c * log s.m ≤ centers.card ∧ cost hist ≤ cost [] + 1 := by
  refine ⟨_, _, _, ?_, seed_pool s, by rw [count]; exact s.regH.le_card, ?_⟩
  · rw [exp_log (hi_pos s)]
    exact lt_of_le_of_lt
      (le_mul_of_one_le_right (hi_pos s).le (one_le_two.trans (m_ge s))) (small s)
  obtain ⟨U, hU, hcost⟩ := hstep []
  refine (hcost (seed_surplus s hex hg hh)).trans ?_
  have hold :=
    (mul_le_mul_of_nonneg_left (hU rfl) (hi_pos s).le).trans (old_cost s)
  rw [ratio, show (seedBlock s).length = s.H.card by simp [seedBlock, count], add_assoc]
  exact add_le_add_right ((add_le_add hold hnew).trans (by norm_num)) _
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.ScheduleProof ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams}
private lemma eventually_log (D : ℝ) :
    ∀ᶠ s in Scale.large q P, D * log s.m ≤ s.b := by
  have ev := (isLittleO_log_id_atTop.const_mul_left (D * P.J)).bound one_pos
  filter_upwards [Scale.tendsto_b_real.eventually ev] with s hs
  rw [s.m_eq, Nat.cast_pow, log_pow, ← mul_assoc]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hs
private lemma eventually_height_error (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, C * √z + 2 ≤ ε * z := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_sqrt_atTop.const_mul_atTop hε).eventually
    (eventually_ge_atTop (C + 2))] with z hz he
  calc
    _ ≤ (C + 2) * √z := by linarith [one_le_sqrt.mpr hz]
    _ ≤ ε * √z * √z := mul_le_mul_of_nonneg_right he (sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, mul_self_sqrt (zero_le_one.trans hz)]
private lemma decay {m : ℝ} (hm : 16 ≤ m) :
    m ^ 3 * exp (-(8 * log m) / 2) ≤ 1 / 16 := by
  have hp : 0 < m := by linarith
  rw [show -(8 * log m) / 2 = -(↑(4 : ℕ) * log m) by push_cast; ring]
  rw [exp_neg, exp_nat_mul, exp_log hp]
  field_simp
  exact hm
private lemma eventually_middle_cost {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, (⌈A * z⌉₊ : ℝ) * (9 * exp (-(ε * z) / 2)) ≤ 1 := by
  have ev : Tendsto (fun x => 18 * (A + 1) / ε * (x * exp (-x))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (18 * (A + 1) / ε)
  have tg : Tendsto (fun z => ε * z / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop hε).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1, (ev.comp tg).eventually (ge_mem_nhds one_pos)] with z hz h
  have hzpos := one_pos.trans_le hz
  calc
    _ ≤ ((A + 1) * z) * (9 * exp (-(ε * z) / 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Nat.ceil_lt_add_one (mul_pos hA hzpos).le]
    _ = 18 * (A + 1) / ε * ((ε * z / 2) * exp (-(ε * z / 2))) := by rw [neg_div]; field_simp; ring
    _ ≤ _ := h
private lemma tendsto_log : Tendsto (fun s => log s.m) (Scale.large q P) atTop :=
  tendsto_log_atTop.comp Scale.tendsto_m_real
private lemma eventually_first (C : ℝ) :
    ∀ᶠ s in Scale.large q P,
      2 ≤ 8 * log s.m ∧
      C * √(log s.m) + 8 * log s.m ≤ s.b ∧
      8 * exp (-(8 * log s.m) / 2) * s.H.card * (s.b : ℝ) ^ 2 ≤ 1 / 2 := by
  filter_upwards [tendsto_log.eventually (eventually_ge_atTop 1),
    tendsto_log.eventually (eventually_height_error C one_pos), eventually_log 9,
    eventually_log (P.c⁻¹), Scale.tendsto_m_real.eventually (eventually_ge_atTop 16)]
    with s hl he h9 hc hm
  refine ⟨by linarith, by linarith, ?_⟩
  have hb : (s.b : ℝ) ≤ s.m := by exact_mod_cast s.b_le_m
  have hcard := s.regH.card_le.trans (hc.trans hb)
  calc
    _ ≤ 8 * exp (-(8 * log s.m) / 2) * s.m * (s.m : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by linarith only [decay hm]
private lemma eventually_middle (C : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, ∃ (gain : ℝ) (n : ℕ),
      2 ≤ gain ∧
      C * √(log s.m) + gain + 2 ≤ (radius P).inner * (P.c * log s.m) / d ∧
      (n : ℝ) * (9 * exp (-gain / 2)) ≤ 1 ∧
      C * √(log s.m) + 8 * log s.m + 2 ≤ (radius P).inner * n / d := by
  let ε := (radius P).inner * P.c / d / 2
  let A := 9 * d / (radius P).inner
  have hr := (radius P).inner_pos
  have hc := P.c_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hε : 0 < ε := by unfold ε; positivity
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [tendsto_log.eventually (eventually_height_error C hε),
    tendsto_log.eventually (eventually_height_error C one_pos),
    (tendsto_log.const_mul_atTop hε).eventually (eventually_ge_atTop 2),
    tendsto_log.eventually (eventually_middle_cost hA hε)] with s he he' hg hm
  refine ⟨_, _, hg, ?_, hm, ?_⟩
  · calc
      _ ≤ 2 * (ε * log s.m) := by linarith only [he]
      _ = _ := by unfold ε; ring
  · calc
      _ ≤ 9 * log s.m := by linarith only [he']
      _ = (radius P).inner * (A * log s.m) / d := by unfold A; field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
private lemma eventually_last :
    ∀ᶠ s in Scale.large q P,
      (s.m : ℝ) ^ 3 * (9 * exp (-(8 * log s.m) / 2)) ≤ 1 ∧
      2 * (s.m : ℝ) ^ 2 / (s.m : ℝ) ^ 3 ≤ (radius P).inner := by
  filter_upwards [Scale.tendsto_m_real.eventually (eventually_ge_atTop 16),
    (Scale.tendsto_m_real.const_mul_atTop (radius P).inner_pos).eventually
      (eventually_ge_atTop 2)] with s hm hr
  constructor
  · linarith only [decay hm]
  · have hm' : 0 < (s.m : ℝ) := by linarith
    field_simp
    linarith only [hr]
theorem eventually_schedules (C : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, Schedules s d C := by
  filter_upwards [eventually_first C, eventually_middle C hd, eventually_last]
    with s h1 h2 h3
  intro wa wb ha hb hex cost hstep ell hell hlog
  obtain ⟨cap, hist1, pool1, hcap, hp1, hn1, hc1⟩ :=
    seed s hstep hex h1.1 h1.2.1 h1.2.2
  obtain ⟨gain, n, hg, he1, cheap, he2⟩ := h2
  have hr := (radius P).inner_pos
  have expand2 := hp1.propagate s hcap hd ha hb hstep Stage.first_canBack hg
    (he1.trans (by gcongr))
  obtain ⟨hist2, pool2, hp2, hn2, hc2⟩ := expand2.pool (radius P) cap n
  have hc2' := hc2.trans (add_le_add hc1 cheap)
  have expand3 := hp2.propagate s hcap hd ha hb hstep Stage.second_canBack h1.1
    (by rwa [hn2])
  have mesh : log ell / ↑(s.m ^ 3) ≤ (radius P).inner := by
    rw [Nat.cast_pow]
    exact le_trans (by gcongr) h3.2
  obtain ⟨hist3, cov, hc3⟩ :=
    expand3.covers (radius P) hell (pow_pos s.m_pos 3) mesh
  rw [Nat.cast_pow] at hc3
  refine ⟨hist3, cov, hc3.trans ?_⟩
  exact (add_le_add hc2' h3.1).trans (by linarith only)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitIndex ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes
variable {q : ℕ} {sa : ScaleParams}
public def Primes.Scale.N (s : Scale q sa) : ℕ := s.m * s.b ^ 2
lemma Primes.Scale.m_le_N (s : Scale q sa) : s.m ≤ s.N :=
  Nat.le_mul_of_pos_right _ (pow_pos s.b_pos _)
lemma Primes.Scale.N_le (s : Scale q sa) : (s.N : ℝ) ≤ (s.m : ℝ) ^ 3 := by
  rw [Scale.N, Nat.cast_mul, Nat.cast_pow, pow_succ' _ 2]
  gcongr
  exact s.b_le_m
public structure Digit (s : Scale q sa) where
  j : ℕ
  ge : s.m ≤ j
  lt : j < s.N
  deriving DecidableEq
namespace Digit
variable {s : Scale q sa}
theorem ext {a b : Digit s} (h : a.j = b.j) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl
public def low (d : Digit s) : Prop := 2 * d.j < s.N
public instance (d : Digit s) : Decidable d.low := inferInstanceAs (Decidable (_ < _))
public def r (d : Digit s) : ℝ :=
  if d.low then (s.m : ℝ) ^ 5 else s.N - (d.j : ℝ) + Real.log s.m
public def R (d : Digit s) : ℝ := d.r ^ 20
public def τ (d : Digit s) : ℝ := (d.r ^ 10)⁻¹
variable (d : Digit s)
public instance : Finite (Digit s) := by
  let f (d : Digit s) : Fin s.N := ⟨d.j, d.lt⟩
  apply Finite.of_injective f
  intro i j hij
  exact Digit.ext (congrArg Fin.val hij)
public instance : Fintype (Digit s) := Fintype.ofFinite _
lemma r_low (h : d.low) : d.r = (s.m : ℝ) ^ 5 :=
  if_pos h
lemma R_low (h : d.low) : d.R = (s.m : ℝ) ^ 100 := by
  rw [R, d.r_low h, ← pow_mul]
lemma r_high (h : ¬ d.low) : d.r = s.N - (d.j : ℝ) + Real.log s.m :=
  if_neg h
lemma r_lower : 1 + Real.log s.m ≤ d.r := by
  by_cases h : d.low
  · rw [d.r_low h]
    have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
    calc
      _ ≤ (s.m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
      _ ≤ _ := le_self_pow₀ hm (by decide)
  · rw [d.r_high h]
    exact add_le_add_left
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast d.lt))
      _
lemma r_upper : d.r ≤ (s.m : ℝ) ^ 5 := by
  by_cases h : d.low
  · exact (d.r_low h).le
  rw [d.r_high h]
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  calc
    _ ≤ (s.N : ℝ) := by
      have : (s.m : ℝ) ≤ d.j := by exact_mod_cast d.ge
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
    _ ≤ (s.m : ℝ) ^ 3 := s.N_le
    _ ≤ _ := pow_le_pow_right₀ hm (by decide)
lemma one_le_r : 1 ≤ d.r := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact (le_add_of_nonneg_right (Real.log_nonneg hm)).trans d.r_lower
lemma r_pos : 0 < d.r := zero_lt_one.trans_le d.one_le_r
lemma R_lower : (1 + Real.log s.m) ^ 20 ≤ d.R := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hm)) d.r_lower _
lemma R_upper : d.R ≤ (s.m : ℝ) ^ 100 := by
  rw [R, show (100 : ℕ) = 5 * 20 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.r_pos.le d.r_upper _
lemma one_le_R : 1 ≤ d.R := one_le_pow₀ d.one_le_r
lemma R_pos : 0 < d.R := zero_lt_one.trans_le d.one_le_R
lemma one_le_log_R : 1 ≤ Real.log d.R := by
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have hlo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hr : (3 : ℝ) / 2 ≤ d.r := by
    linarith [Real.log_le_log (by norm_num) hm, d.r_lower]
  have hr' := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3/2 by norm_num)
  rw [R, Real.log_pow]
  norm_num
  linarith [Real.log_le_log (by norm_num) hr]
lemma τ_pos : 0 < d.τ := inv_pos.mpr (pow_pos d.r_pos _)
lemma τ_le_one : d.τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ d.one_le_r)
lemma τ_sq : d.τ ^ 2 = d.R⁻¹ := by
  rw [τ, inv_pow, ← pow_mul, R]
open Filter in
lemma eventually_R_ge (x : ℝ) : ∀ᶠ s in Scale.large q sa, ∀ d : Digit s, x ≤ d.R := by
  filter_upwards [(Real.tendsto_log_atTop.comp Scale.tendsto_m_real).eventually
    (eventually_ge_atTop x)] with s hs d
  calc
    _ ≤ Real.log s.m := hs
    _ ≤ d.r := (le_add_of_nonneg_left zero_le_one).trans d.r_lower
    _ ≤ d.R := le_self_pow₀ d.one_le_r (by decide : (20 : ℕ) ≠ 0)
end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Estimates ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Real Filter
public def extra (m : ℕ) : ℕ := ⌊√(log m)⌋₊
public def slack (m : ℕ) : ℝ := √(√(log m))
lemma slack_nonneg (m : ℕ) : 0 ≤ slack m :=
  sqrt_nonneg _
public def credit (N j : ℕ) : ℝ := 2 / ((N : ℝ) - j + 1)
lemma credit_nonneg {N j : ℕ} (h : j ≤ N) : 0 ≤ credit N j :=
  div_nonneg (by norm_num) (add_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num))
lemma credit_end (N : ℕ) : credit N N = 2 := by simp [credit]
private lemma credit_step {N j : ℕ} (h : j < N) :
    credit N j + 1 / ((N : ℝ) - j) ^ 2 ≤ credit N (j + 1) := by
  have h' : (j : ℝ) + 1 ≤ N := by exact_mod_cast h
  unfold credit
  push_cast
  rw [← sub_sub, sub_add_cancel]
  have hpos : 0 < (N : ℝ) - j := by linarith
  field_simp
  linarith
private lemma add_exp_le {N j : ℕ} (h : j < N) {w z : ℝ}
    (hz : z + log (((N : ℝ) - j) ^ 2) ≤ w) :
    exp (w + credit N j) + exp z ≤ exp (w + credit N (j + 1)) := by
  have ht : 0 < ((N : ℝ) - j) ^ 2 :=
    pow_pos (sub_pos.mpr (by exact_mod_cast h)) _
  let t := 1 / ((N : ℝ) - j) ^ 2
  have hz' : exp z ≤ exp (w + credit N j) * t := by
    dsimp [t]
    rw [← mul_div_assoc, mul_one, le_div_iff₀ ht]
    nth_rw 1 [← exp_log ht]
    rw [← Real.exp_add, exp_le_exp]
    exact hz.trans (le_add_of_nonneg_right (credit_nonneg h.le))
  calc
    _ ≤ exp (w + credit N j) + exp (w + credit N j) * t := by gcongr
    _ ≤ exp (w + credit N j) * exp t := by
      rw [← mul_one_add]
      gcongr
      linarith [Real.add_one_le_exp t]
    _ ≤ _ := by
      rw [← Real.exp_add, exp_le_exp, add_assoc]
      exact add_le_add le_rfl (credit_step h)
variable {sa : ScaleParams}
lemma credit_step_τ {q : ℕ} {s : Scale q sa} (d : Digit s) :
    credit s.N d.j + d.τ ≤ credit s.N (d.j + 1) := by
  apply le_trans _ (credit_step d.lt)
  rw [Digit.τ, ← one_div]
  have hk : 0 < (s.N : ℝ) - d.j := sub_pos.mpr (by exact_mod_cast d.lt)
  have hm : 1 ≤ (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hr : (s.N : ℝ) - d.j ≤ d.r := by
    by_cases hd : d.low
    · rw [d.r_low hd]
      exact (sub_le_self _ (by positivity)).trans <|
        s.N_le.trans (pow_le_pow_right₀ hm (by decide))
    · rw [d.r_high hd]
      exact le_add_of_nonneg_right (Real.log_nonneg hm)
  refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
  exact (pow_le_pow_left₀ hk.le hr 2).trans (pow_le_pow_right₀ d.one_le_r (by decide))
variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)
public def outputWidth (m : ℕ) : ℝ :=
  ((m : ℝ) + extra m) * Q.c + 2 * Q.C + log 2
public def accWidth (s : Scale Q.q sa) (j : ℕ) : ℝ :=
  s.N * Q.c + slack s.m + credit s.N j
public structure Fits (D : ℕ) (s : Scale Q.q sa) : Prop where
  initial : outputWidth Q s.m ≤ accWidth Q s s.m
  step (d : Digit s) :
    exp (accWidth Q s d.j) +
      exp (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * (log d.R) ^ D) ≤
    exp (accWidth Q s (d.j + 1))
private lemma log_pow_le_mul {x A : ℝ} (n : ℕ) (hx : 1 ≤ x)
    (h : A * ((n + 1).factorial : ℝ) ≤ log x) :
    A * (log x) ^ n ≤ x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hlog : 0 ≤ log x := log_nonneg hx
  have hfact_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hexp : (log x) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ x := calc
    (log x) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ exp (log x) :=
      (Finset.single_le_sum (f := fun k => (log x) ^ k / k.factorial)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))).trans
        (sum_le_exp_of_nonneg hlog (n + 2))
    _ = x := exp_log hxpos
  refine le_of_mul_le_mul_right ?_ hfact_pos
  calc A * (log x) ^ n * ((n + 1).factorial : ℝ)
      = (A * ((n + 1).factorial : ℝ)) * (log x) ^ n := by ring
    _ ≤ log x * (log x) ^ n := mul_le_mul_of_nonneg_right h (pow_nonneg hlog n)
    _ = (log x) ^ (n + 1) := (pow_succ' _ _).symm
    _ ≤ x * ((n + 1).factorial : ℝ) := (div_le_iff₀ hfact_pos).mp hexp
private lemma initial_estimate {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ m : ℕ, b ≤ m →
      ((m : ℝ) + extra m) * c + C ≤ (m : ℝ) * b ^ 2 * c := by
  refine (eventually_ge_atTop (max 2 (|C| / c))).mono fun b hb m hm => ?_
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hbC : |C| / c ≤ b := (le_max_right _ _).trans hb
  have hm2 : (2 : ℝ) ≤ m := hb2.trans hm
  have hextra : (extra m : ℝ) ≤ (m : ℝ) := by
    refine (Nat.floor_le (sqrt_nonneg _)).trans ?_
    rw [sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [log_le_sub_one_of_pos (show (0 : ℝ) < m by linarith)]⟩
  have hC : C ≤ (m : ℝ) * c := by
    have h1 : |C| ≤ b * c := (div_le_iff₀ hc).mp hbC
    have h2 : b * c ≤ (m : ℝ) * c := mul_le_mul_of_nonneg_right hm hc.le
    linarith [le_abs_self C]
  have h3 : 3 * ((m : ℝ) * c) ≤ (m : ℝ) * b ^ 2 * c := by
    have hb4 : 4 ≤ b ^ 2 := by nlinarith
    have hmc : 0 ≤ (m : ℝ) * c := by positivity
    nlinarith
  have h4 : ((m : ℝ) + extra m) * c ≤ 2 * ((m : ℝ) * c) := by nlinarith
  linarith
private lemma high_polylog (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℝ, 1 ≤ k →
      (log ((k + log m) ^ 20)) ^ D + log (k ^ 2) ≤ c * k + slack m := by
  let L1 : ℝ := max 1 (((100 : ℝ) ^ D + 8) * ((D + 2).factorial : ℝ))
  let L2 : ℝ := max 1 ((((40 : ℝ) ^ D + 2) / c) * ((D + 2).factorial : ℝ))
  let M : ℝ := max ((exp L1) ^ 4) (exp L2)
  refine (eventually_ge_atTop ⌈exp M⌉₊).mono fun m hm k hk => ?_
  have hexpM : exp M ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hlogm : M ≤ log m := by
    rw [← log_exp M]
    exact log_le_log (exp_pos _) hexpM
  have hL1_1 : 1 ≤ L1 := le_max_left _ _
  have hL2_1 : 1 ≤ L2 := le_max_left _ _
  have hlogm_pos : 0 < log m := lt_of_lt_of_le (exp_pos L2) ((le_max_right _ _).trans hlogm)
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  by_cases hkm : k ≤ log m
  · have hy_ge : exp L1 ≤ slack m := by
      have h4 : (exp L1) ^ 4 ≤ log m := (le_max_left _ _).trans hlogm
      have h2 : (exp L1) ^ 2 ≤ √(log m) := by
        rw [← sqrt_sq (pow_nonneg (exp_pos L1).le 2)]
        exact sqrt_le_sqrt (by linarith [show ((exp L1) ^ 2) ^ 2 = (exp L1) ^ 4 by ring])
      rw [slack, ← sqrt_sq (exp_pos L1).le]
      exact sqrt_le_sqrt h2
    have hlogy : L1 ≤ log (slack m) := by
      rw [← log_exp L1]
      exact log_le_log (exp_pos _) hy_ge
    have hlogy1 : 1 ≤ log (slack m) := hL1_1.trans hlogy
    have hy1 : 1 ≤ slack m := (one_le_exp (by linarith)).trans hy_ge
    have hypos : 0 < slack m := zero_lt_one.trans_le hy1
    have hlogm_eq : log m = (slack m) ^ 4 := by
      have h1 : (slack m) ^ 2 = √(log m) := sq_sqrt (sqrt_nonneg _)
      calc log m = (√(log m)) ^ 2 := (sq_sqrt hlogm_pos.le).symm
        _ = ((slack m) ^ 2) ^ 2 := by rw [h1]
        _ = (slack m) ^ 4 := by ring
    have harg : log ((k + log m) ^ 20) ≤ 100 * log (slack m) := by
      rw [log_pow]
      push_cast
      have h1 : log (k + log m) ≤ log (2 * (slack m) ^ 4) :=
        log_le_log (by linarith) (by rw [← hlogm_eq]; linarith)
      have h2 : log (2 * (slack m) ^ 4) = log 2 + 4 * log (slack m) := by
        rw [log_mul (by norm_num) (pow_ne_zero 4 hypos.ne'), log_pow]
        norm_num
      linarith
    have hlogk : log (k ^ 2) ≤ 8 * log (slack m) := by
      rw [log_pow]
      push_cast
      have h1 : log k ≤ log ((slack m) ^ 4) := log_le_log (by linarith) (by rw [← hlogm_eq]; exact hkm)
      rw [log_pow] at h1
      push_cast at h1
      linarith
    have hterm1 : (log ((k + log m) ^ 20)) ^ D ≤ (100 : ℝ) ^ D * (log (slack m)) ^ (D + 1) := by
      have h0 : 0 ≤ log ((k + log m) ^ 20) := log_nonneg (one_le_pow₀ (by linarith))
      calc (log ((k + log m) ^ 20)) ^ D ≤ (100 * log (slack m)) ^ D := pow_le_pow_left₀ h0 harg D
        _ = (100 : ℝ) ^ D * (log (slack m)) ^ D := mul_pow _ _ _
        _ ≤ (100 : ℝ) ^ D * (log (slack m)) ^ (D + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogy1 (Nat.le_succ D)) (by positivity)
    have hterm2 : log (k ^ 2) ≤ 8 * (log (slack m)) ^ (D + 1) :=
      hlogk.trans (mul_le_mul_of_nonneg_left
        (le_self_pow₀ hlogy1 (Nat.succ_ne_zero D)) (by norm_num))
    have hbound : ((100 : ℝ) ^ D + 8) * (log (slack m)) ^ (D + 1) ≤ slack m :=
      log_pow_le_mul (D + 1) hy1 ((le_max_right _ _).trans hlogy)
    have hck : 0 ≤ c * k := by positivity
    linarith
  · have hkm : log m < k := lt_of_not_ge hkm
    have hk_ge : exp L2 ≤ k := ((le_max_right _ _).trans hlogm).trans hkm.le
    have hlogk : L2 ≤ log k := by
      rw [← log_exp L2]
      exact log_le_log (exp_pos _) hk_ge
    have hlogk1 : 1 ≤ log k := hL2_1.trans hlogk
    have harg : log ((k + log m) ^ 20) ≤ 40 * log k := by
      rw [log_pow]
      push_cast
      have h1 : log (k + log m) ≤ log (2 * k) := log_le_log (by linarith) (by linarith)
      rw [log_mul (by norm_num) (by linarith)] at h1
      linarith
    have hterm1 : (log ((k + log m) ^ 20)) ^ D ≤ (40 : ℝ) ^ D * (log k) ^ (D + 1) := by
      have h0 : 0 ≤ log ((k + log m) ^ 20) := log_nonneg (one_le_pow₀ (by linarith))
      calc (log ((k + log m) ^ 20)) ^ D ≤ (40 * log k) ^ D := pow_le_pow_left₀ h0 harg D
        _ = (40 : ℝ) ^ D * (log k) ^ D := mul_pow _ _ _
        _ ≤ (40 : ℝ) ^ D * (log k) ^ (D + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogk1 (Nat.le_succ D)) (by positivity)
    have hterm2 : log (k ^ 2) ≤ 2 * (log k) ^ (D + 1) := by
      rw [log_pow]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hlogk1 (Nat.succ_ne_zero D)) (by norm_num)
    have hbound : (((40 : ℝ) ^ D + 2) / c) * (log k) ^ (D + 1) ≤ k :=
      log_pow_le_mul (D + 1) hk ((le_max_right _ _).trans hlogk)
    have hbound' : ((40 : ℝ) ^ D + 2) * (log k) ^ (D + 1) ≤ c * k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hbound
      linarith
    have hsl : 0 ≤ slack m := slack_nonneg m
    linarith
private lemma low_polylog (D J : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ m k : ℝ, m = b ^ J → m * b ^ 2 ≤ 2 * k →
      m * (log (m ^ 100)) ^ D + log (k ^ 2) ≤ c * k := by
  let A1 : ℝ := 4 * ((100 * (J : ℝ)) ^ D) / c
  let L : ℝ := max 1 (max (A1 * ((D + 1).factorial : ℝ)) (8 / c))
  refine (eventually_ge_atTop (exp L)).mono fun b hb m k hm hmk => ?_
  have hlogb : L ≤ log b := by
    rw [← log_exp L]
    exact log_le_log (exp_pos _) hb
  have hL1 : 1 ≤ L := le_max_left _ _
  have hb2 : 2 ≤ b := by
    have : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    exact this.trans ((exp_le_exp.mpr hL1).trans hb)
  have hb1 : 1 ≤ b := by linarith
  have hm1 : 1 ≤ m := by rw [hm]; exact one_le_pow₀ hb1
  have hk_ge_b : b ≤ k := by
    have : 2 * b ≤ m * b ^ 2 := by nlinarith
    linarith
  have hk1 : 1 ≤ k := hb1.trans hk_ge_b
  have hlogk : 8 / c ≤ log k := by
    have h1 : 8 / c ≤ log b := (le_max_right _ _).trans ((le_max_right _ _).trans hlogb)
    exact h1.trans (log_le_log (by linarith) hk_ge_b)
  have hterm1 : m * (log (m ^ 100)) ^ D ≤ (c / 2) * k := by
    have hlog1 : A1 * ((D + 1).factorial : ℝ) ≤ log b :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogb)
    have h1 : A1 * (log b) ^ D ≤ b := log_pow_le_mul D hb1 hlog1
    have h2 : (100 * (J : ℝ)) ^ D * (log b) ^ D ≤ (c / 4) * b := by
      dsimp [A1] at h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h1
      linarith
    have hlogm : log (m ^ 100) = 100 * (J : ℝ) * log b := by
      rw [hm, ← pow_mul, log_pow]
      push_cast
      ring
    rw [hlogm, mul_pow]
    calc m * ((100 * (J : ℝ)) ^ D * (log b) ^ D) ≤ m * ((c / 4) * b) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ m * ((c / 4) * b ^ 2) := by
          have hb_sq : b ≤ b ^ 2 := by nlinarith
          have hmc : 0 ≤ m * (c / 4) := by positivity
          nlinarith
      _ = (c / 4) * (m * b ^ 2) := by ring
      _ ≤ (c / 4) * (2 * k) := mul_le_mul_of_nonneg_left hmk (by positivity)
      _ = (c / 2) * k := by ring
  have hterm2 : log (k ^ 2) ≤ (c / 2) * k := by
    have h2 : (4 / c) * (log k) ^ 1 ≤ k := by
      apply log_pow_le_mul 1 hk1
      have hf : ((1 + 1).factorial : ℝ) = 2 := by norm_num
      rw [hf, show 4 / c * 2 = 8 / c by ring]
      exact hlogk
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc] at h2
    rw [log_pow]
    push_cast
    linarith
  linarith
lemma eventually_fits (D : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, Fits Q D s := by
  filter_upwards [
    Scale.tendsto_b_real.eventually (initial_estimate Q.c_pos (2 * Q.C + log 2)),
    Scale.tendsto_b_real.eventually (low_polylog D sa.J Q.c_pos),
    Scale.tendsto_m.eventually (high_polylog D Q.c_pos)] with s hi hl hh
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (credit_nonneg s.m_le_N))
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    rw [outputWidth, add_assoc, Scale.N]
    push_cast
    exact hi _ (by exact_mod_cast s.b_le_m)
  intro d
  apply add_exp_le d.lt
  rw [add_assoc, ← le_sub_iff_add_le', add_sub_right_comm, ← sub_mul, mul_comm _ Q.c]
  by_cases hd : d.low
  · rw [if_pos hd, d.R_low hd]
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    apply hl _ _ (by exact_mod_cast s.m_eq)
    have : 2 * (d.j : ℝ) < s.N := by exact_mod_cast hd
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Scale.N]
    linarith
  · rw [if_neg hd, one_mul, Digit.R, d.r_high hd]
    exact hh _ (by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast d.lt)
lemma eventually_outputWidth_le {C : ℝ} (h : Q.c < C) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ m * Q.c + C * √(log m) := by
  simp only [outputWidth, add_mul, add_assoc, add_le_add_iff_left]
  let L : ℝ := max 0 ((2 * Q.C + log 2) / (C - Q.c))
  refine (eventually_ge_atTop ⌈exp (L ^ 2)⌉₊).mono fun m hm => ?_
  have hexp : exp (L ^ 2) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hlog : L ^ 2 ≤ log m := by
    rw [← log_exp (L ^ 2)]
    exact log_le_log (exp_pos _) hexp
  have hL0 : 0 ≤ L := le_max_left 0 _
  have hsqrt : L ≤ √(log m) := by
    rw [← sqrt_sq hL0]
    exact sqrt_le_sqrt hlog
  have hdiff : 0 < C - Q.c := sub_pos.mpr h
  have h2 : 2 * Q.C + log 2 ≤ (C - Q.c) * √(log m) := by
    have := (div_le_iff₀ hdiff).mp ((le_max_right _ _).trans hsqrt)
    linarith
  have hex : (extra m : ℝ) ≤ √(log m) := Nat.floor_le (sqrt_nonneg _)
  have hQc : 0 < Q.c := Q.c_pos
  nlinarith
lemma eventually_extra_dominates (r t : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, r + t * slack m ≤ v * extra m := by
  let L : ℝ := max 1 ((|r + v| + |t|) / v)
  refine (eventually_ge_atTop ⌈exp (L ^ 4)⌉₊).mono fun m hm => ?_
  have hexp : exp (L ^ 4) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hlog : L ^ 4 ≤ log m := by
    rw [← log_exp (L ^ 4)]
    exact log_le_log (exp_pos _) hexp
  have hL1 : 1 ≤ L := le_max_left _ _
  have hy_ge : L ≤ slack m := by
    have h2 : L ^ 2 ≤ √(log m) := by
      rw [← sqrt_sq (pow_nonneg (by linarith) 2)]
      exact sqrt_le_sqrt (by linarith [show (L ^ 2) ^ 2 = L ^ 4 by ring])
    rw [slack, ← sqrt_sq (by linarith : 0 ≤ L)]
    exact sqrt_le_sqrt h2
  have hy1 : 1 ≤ slack m := hL1.trans hy_ge
  have hsq : (slack m) ^ 2 = √(log m) := sq_sqrt (sqrt_nonneg _)
  have hex : (slack m) ^ 2 - 1 ≤ (extra m : ℝ) := by
    rw [hsq]
    exact (Nat.sub_one_lt_floor _).le
  have hA : |r + v| + |t| ≤ slack m * v :=
    (div_le_iff₀ hv).mp ((le_max_right _ _).trans hy_ge)
  have h1 : (r + v) + t * slack m ≤ (|r + v| + |t|) * slack m := by
    have hr : r + v ≤ |r + v| * slack m :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy1)
    have ht : t * slack m ≤ |t| * slack m :=
      mul_le_mul_of_nonneg_right (le_abs_self t) (by linarith)
    linarith
  have h2 : (|r + v| + |t|) * slack m ≤ v * (slack m) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ slack m by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hex hv.le]
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.BandLift ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
open Finset Real
variable {B : ℝ} {N : ℕ}
private def Encodes (g : Mesh B N) (a : Fin N → ℤ) (r : ℝ) (L : Band) : Prop :=
  ∀ x, x ∈ L.carrier ↔ ∃ i,
    exp (g.left i (a i) + r) ≤ x ∧ x ≤ exp (g.right i (a i) - r)
private theorem exists_band (g : Mesh B N) (a : Fin N → ℤ) {r : ℝ} (hr : 0 ≤ r)
    (hsmall : 2 * r < B / N / 2) :
    ∃ L, g.Encodes a r L ∧ L.card ≤ N ∧ L.logLength = B - N * (2 * r) := by
  let I (i : Fin N) := (exp (g.left i (a i) + r), exp (g.right i (a i) - r))
  have hlt (i : Fin N) : (I i).1 < (I i).2 := by
    apply exp_lt_exp.mpr
    linarith [(g.length i (a i)).1]
  have hsep (i j) (hne : i ≠ j) :
      (I i).2 ≤ (I j).1 ∨ (I j).2 ≤ (I i).1 := by
    rcases g.separated hne (a i) (a j) with h | h
    · left; apply exp_le_exp.mpr; linarith
    · right; apply exp_le_exp.mpr; linarith
  let L : Band := {
    intervals := univ.image I
    pos := by
      intro J hJ
      obtain ⟨_, -, rfl⟩ := mem_image.mp hJ
      exact exp_pos _
    lt := by
      intro J hJ
      obtain ⟨_, -, rfl⟩ := mem_image.mp hJ
      apply hlt
    separated := by
      intro J hJ K hK hne
      obtain ⟨i, -, rfl⟩ := mem_image.mp hJ
      obtain ⟨j, -, rfl⟩ := mem_image.mp hK
      exact hsep _ _ (fun he ↦ hne (congrArg I he))
  }
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x; simp [L.mem_carrier, L, I]
  · exact card_image_le.trans (by simp)
  · have hinj : Function.Injective I := by
      intro i j he
      by_contra h
      rcases hsep _ _ h with hj | hj <;> rw [he] at hj <;>
        exact (hlt j).not_ge hj
    change ∑ J ∈ univ.image I, (log J.2 - log J.1) = _
    rw [sum_image hinj.injOn]
    calc
      _ = ∑ i : Fin N, ((g.cut (i.val + 1) - g.cut i.val) - 2 * r) := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [I, log_exp, left, right]
        ring
      _ = _ := by
        rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun n ↦ g.cut (n + 1) - g.cut n),
          sum_range_sub, g.last, g.zero]
        simp
private theorem covers {q : ℝ} (hq : 0 < q) {g : Mesh (log q) N} {a : Fin N → ℤ} {L : Band}
    (h : g.Encodes a 0 L) : L.Covers q := by
  intro x hx
  obtain ⟨i, k, hl, hr⟩ := g.cover (log x)
  refine ⟨a i - k, (h _).mpr ⟨i, ?_, ?_⟩⟩
  · rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold left at hl ⊢
    linarith
  · rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold right at hr ⊢
    linarith
private theorem exp_gap {r : ℝ} (hr : 0 ≤ r) {c s : ℝ} (hs : c ≤ exp s) :
    r * c ≤ exp (s + r) - exp s := by
  rw [exp_add]
  calc
    _ ≤ r * exp s := mul_le_mul_of_nonneg_left hs hr
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp r) (exp_pos s).le]
private theorem buffer {g : Mesh B N} {a : Fin N → ℤ} {L core : Band} {δ c : ℝ}
    (hδ : 0 ≤ δ) (hL : g.Encodes a 0 L) (hcore : g.Encodes a δ core)
    (hleft : ∀ i, c ≤ exp (g.left i (a i)))
    {x y : ℝ} (hx : x ∈ core.carrier) (hy : |y - x| < δ * c) :
    y ∈ interior L.carrier := by
  obtain ⟨i, hl, hr⟩ := (hcore x).mp hx
  have hright : c ≤ exp (g.right i (a i) - δ) := by
    apply (hleft i).trans
    exact le_trans (exp_le_exp.mpr (le_add_of_nonneg_right hδ)) (hl.trans hr)
  have hgap := exp_gap hδ hright
  rw [sub_add_cancel] at hgap
  have hint : Set.Icc (exp (g.left i (a i))) (exp (g.right i (a i))) ⊆ L.carrier := by
    intro z hz
    exact (hL z).mpr ⟨i, by rw [add_zero, sub_zero]; exact hz⟩
  apply interior_mono hint
  rw [interior_Icc]
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
  constructor <;> linarith [exp_gap hδ (hleft i)]
private theorem score_le_weight {g : Mesh B N} {a : Fin N → ℤ}
    {core : Band} {δ : ℝ} (hδ : 0 < δ) (hcore : g.Encodes a δ core)
    (P : Finset Nat.Primes) {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    {s X : ℝ} (hs : 0 < s) (hX : 0 < X) :
    (∑ i, g.score P (fun p ↦ log p.val - log X) w δ i (a i) (log s)) ≤
      core.weight (s / X) w := by
  unfold score
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, if p ∈ core.primes (s / X) then w p else 0 := by
      apply sum_le_sum
      intro p _
      refine sum_ite_le_unique ?_ ?_ ?_
      · split <;> [apply hw; exact le_rfl]
      · rintro i _ ⟨hl, hr⟩
        have he : (s / X) * p.val = exp (log p.val - log X + log s) := by
          rw [exp_add, exp_sub, exp_log (by exact_mod_cast p.property.pos), exp_log hX, exp_log hs]
          ring
        have : p ∈ core.primes (s / X) := by
          rw [core.mem_primes, he]
          exact (hcore _).mpr ⟨i, exp_le_exp.mpr hl, exp_le_exp.mpr hr⟩
        rw [if_pos this]
      · rintro i _ ⟨hil, hir⟩ j _ ⟨hjl, hjr⟩
        by_contra h
        rcases g.separated h (a i) (a j) with h | h <;> linarith
    _ ≤ _ := by
      rw [← sum_filter]
      unfold Band.weight
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p _ _ ↦ hw p)
theorem realize {b m q : ℕ} (hb : 0 < (b : ℝ)) (hq : 0 < (q : ℝ))
    (g : Mesh (log q) N) {a : Fin N → ℤ}
    (ha : ∀ i, -log b ≤ g.left i (a i) ∧ g.right i (a i) ≤ log b)
    (hN : N ≤ m ^ 100) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : 2 * δ < log q / N / 2)
    (hbuffer : 1 / (m : ℝ) ^ 100 < δ * (1 / (b : ℝ)))
    (hloss : N * (2 * δ) ≤ 1 / (m : ℝ) ^ 3) :
    ∃ L core, RegularL b m q L core ∧
      ∀ (P : Finset Nat.Primes) {w : Nat.Primes → ℝ}, (∀ p, 0 ≤ w p) →
        ∀ {s X : ℝ}, 0 < s → 0 < X →
          (∑ i, g.score P (fun p ↦ log p.val - log X) w δ i (a i) (log s)) ≤
            core.weight (s / X) w := by
  obtain ⟨L, hL, hc, hl⟩ := g.exists_band a (show 0 ≤ (0 : ℝ) from le_rfl) (by linarith)
  obtain ⟨core, hcore, -, hcl⟩ := g.exists_band a hδ.le hsmall
  have hleft (i) : 1 / (b : ℝ) ≤ exp (g.left i (a i)) := by
    simpa [exp_neg, exp_log hb] using exp_le_exp.mpr (ha i).1
  refine ⟨L, core, ?_, ?_⟩
  · refine {
      subset := ?_
      card_le := hc.trans hN
      fundamental := ⟨covers hq hL, by simpa using hl⟩
      core_subset := ?_
      buffer := fun _ hx _ hy ↦ buffer hδ.le hL hcore hleft hx (hy.trans_lt hbuffer)
      core_length := by rw [hcl]; exact sub_le_sub_left hloss _
    }
    · intro x hx
      obtain ⟨i, hx₀, hx₁⟩ := (hL x).mp hx
      rw [add_zero] at hx₀
      rw [sub_zero] at hx₁
      exact ⟨(hleft i).trans hx₀,
        hx₁.trans ((exp_le_exp.mpr (ha i).2).trans_eq (exp_log hb))⟩
    · intro x hx
      apply interior_subset
      refine buffer hδ.le hL hcore hleft hx ?_
      rw [sub_self, abs_zero]
      positivity
  · intro P w hw s X hs hX
    exact score_le_weight hδ hcore P hw hs hX
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Numerics ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Real Filter
public structure Fits (B b m U M n δ : ℝ) : Prop where
  one_lt : 1 < b
  m_pos : 0 < m
  n_pos : 0 < n
  trim_pos : 0 < δ
  log_bound : log U ≤ b
  window : 4 * B ≤ log b
  width : 2 * (B / n) < 1 / U
  spaced : 6 * δ < 1 / U
  room : n * (U * U) * (18 * δ) ≤ (B / n / 2) / n
  tilt : m * M ≤ 1
  union_bd : 2 * log b / δ + 1 ≤ exp (m * (b / m / 2) - n * (m * M) ^ 2)
  errors : 2 * log b / B * M + U * (M * (2 * (B / n))) ≤ b / m / 2
  count : n ≤ m ^ 100
  small : 2 * δ < B / n / 2
  buffer : 1 / m ^ 100 < δ * (1 / b)
  loss : n * (2 * δ) ≤ 1 / m ^ 3
private theorem fit {B b m U M n δ : ℝ}
    (hB : 0 < B) (hb : 1 < b) (hm : 0 < m) (hU : 0 < U) (hM : 0 < M) (hn : 0 < n) (hδ : 0 < δ)
    (hwindow : 4 * B ≤ log b)
    (hBlo : -log b ≤ log B)
    (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m)
    (hmhi : 1000 * log m ≤ b)
    (hUlog : log U = 2 * log m + 102 * log b)
    (hMlog : log M = -(2 * log m + 97 * log b))
    (hnlog : log n = 2 * log m + 104 * log b)
    (hδlog : log δ = -(32 * log m)) :
    Fits B b m U M n δ := by
  have hb' : 0 < b := zero_lt_one.trans hb
  have hlog : 0 < log b := log_pos hb
  have hb2 := log_le_self hlog.le
  have hBhi := log_le_self hB.le
  have h2 := log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  have h6 := log_le_self (by norm_num : (0 : ℝ) ≤ 6)
  have h18 := log_le_self (by norm_num : (0 : ℝ) ≤ 18)
  refine {
    one_lt := hb
    m_pos := hm
    n_pos := hn
    trim_pos := hδ
    log_bound := by linarith
    window := hwindow
    width := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    spaced := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    room := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    tilt := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    union_bd := ?_
    errors := ?_
    count := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    small := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    buffer := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    loss := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
  }
  · have hv : n * (m * M) ^ 2 ≤ 1 := by ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    rw [show m * (b / m / 2) = b / 2 by field_simp]
    apply le_trans _ (exp_le_exp.mpr (show b / 2 - 1 ≤ _ from sub_le_sub_left hv _))
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    · ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
  · refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
    · ((first | rw [← log_lt_log_iff (by positivity) (by positivity)] | rw [← log_le_log_iff (by positivity) (by positivity)]) <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one] <;> push_cast <;> linarith)
private theorem instantiate {B b m : ℝ} (hB : 0 < B) (hb : 1 < b) (hm : 0 < m)
    (hwindow : 4 * B ≤ log b) (hBlo : -log b ≤ log B) (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m) (hmhi : 1000 * log m ≤ b) :
    let X := m ^ 2 * b ^ 100
    Fits B b m (X * b ^ 2) (b ^ 3 / X) (m ^ 2 * b ^ 104) (1 / m ^ 32) := by
  have hb' : 0 < b := zero_lt_one.trans hb
  dsimp
  refine fit hB hb hm (by positivity) (by positivity) (by positivity) (by positivity)
    hwindow hBlo hlarge hmlo hmhi ?_ ?_ ?_ ?_
  all_goals
    simp (disch := positivity) only [log_pow, log_div, log_mul, log_one]
    push_cast
    ring
private theorem eventually_log_mul_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, c * log b ≤ b := by
  filter_upwards [eventually_gt_atTop 1,
    isLittleO_log_id_atTop.bound (one_div_pos.mpr hc)] with b hb h
  have hb' : 0 < b := zero_lt_one.trans hb
  rw [norm_of_nonneg (log_pos hb).le, id_eq, norm_of_nonneg hb'.le, one_div, ← div_eq_inv_mul] at h
  exact (le_div_iff₀' hc).mp h
theorem eventually_fits {B : ℝ} (hB : 0 < B) {J : ℕ} (hJ : 100000 ≤ J) :
    ∀ᶠ b : ℕ in atTop,
      let m := b ^ J
      ∃ (N : ℕ) (δ : ℝ), Fits B b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ := by
  have hb : Tendsto (fun b : ℕ ↦ (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun b : ℕ ↦ log b) atTop atTop := tendsto_log_atTop.comp hb
  have hj : (1000 : ℝ) ≤ J := by exact_mod_cast (by omega : 1000 ≤ J)
  filter_upwards [hb.eventually (eventually_gt_atTop 1),
    hl.eventually (eventually_ge_atTop (4 * B)),
    hl.eventually (eventually_ge_atTop (-log B)),
    hl.eventually (eventually_ge_atTop 100),
    hb.eventually (eventually_log_mul_le (1000 * J) (by positivity))]
    with b hb hwindow hBlo hlarge hmhi
  have hb' : 0 < (b : ℝ) := zero_lt_one.trans hb
  refine ⟨(b ^ J) ^ 2 * b ^ 104, 1 / ((b : ℝ) ^ J) ^ 32, ?_⟩
  unfold Xval
  push_cast
  refine instantiate hB hb (by positivity) hwindow (by linarith) hlarge ?_ ?_
  · rw [log_pow]; exact mul_le_mul_of_nonneg_right hj (log_pos hb).le
  · rw [log_pow, ← mul_assoc]; exact hmhi
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter Real
public def Smoothed (b m q : ℕ) (H : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∃ W : ℝ → ℝ,
    (∀ x, 0 ≤ W x) ∧
    (∀ x y, W x ≤ W y + |x - y|) ∧
    (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * log q) ≤ 1) ∧
    ∀ s ∈ H.carrier,
      log q / d + 2 * ((b : ℝ) / m) ≤ ∑' p, w p *
        (if |log p.val - log (Xval b m) + log s| ≤ log b / 2 then
          W (log p.val - log (Xval b m) + log s)
        else 0)
public def RoundStatement : Prop :=
  ∀ q J : ℕ, 1 < q → 100000 ≤ J →
    ∀ᶠ b : ℕ in atTop,
      let m := b ^ J
      ∀ (H : Band) (d : ℕ) (w : Nat.Primes → ℝ),
        H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b →
        (∀ p, 0 ≤ w p) →
        (∀ p, w p ≤ log p.val / p.val) →
        Smoothed b m q H d w →
        ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter Real
namespace Round
open Finset
private theorem primeWindow {b X : ℝ} (hb : 0 < b) (hX : 0 < X) :
    ∃ P : Finset Nat.Primes, P.card ≤ X * b ^ 2 ∧
      ∀ p : Nat.Primes, p ∈ P ↔ X / b ^ 2 ≤ p.val ∧ p.val ≤ X * b ^ 2 := by
  let s := Icc 1 ⌊X * b ^ 2⌋₊
  refine ⟨(s.preimage (fun p : Nat.Primes ↦ p.val) Nat.Primes.coe_nat_injective.injOn).filter
    (fun p ↦ X / b ^ 2 ≤ p.val), ?_, ?_⟩
  · apply le_trans _ (Nat.floor_le (by positivity))
    rw [Nat.cast_le]
    have hc : s.card = ⌊X * b ^ 2⌋₊ := by simp [s]
    refine le_trans ?_ hc.le
    exact card_le_card_of_injOn (fun p : Nat.Primes ↦ p.val)
      (fun _ hp ↦ mem_preimage.mp (mem_filter.mp hp).1) Nat.Primes.coe_nat_injective.injOn
  · intro p
    have hp : 1 ≤ p.val := p.property.pos
    erw [mem_filter, mem_preimage]
    simp [s, hp, Nat.le_floor_iff (by positivity : 0 ≤ X * b ^ 2), and_comm]
private theorem log_separation {U : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpu : p ≤ U) (hqu : q ≤ U) (hne : p ≠ q) :
    1 / U ≤ |log p - log q| := by
  wlog h : q < p
  · rw [abs_sub_comm]
    exact this hq hp hqu hpu hne.symm ((not_lt.mp h).lt_of_ne hne)
  have hp' : 0 < (p : ℝ) := by positivity
  calc
    _ ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp' hpu
    _ ≤ 1 - (p / (q : ℝ))⁻¹ := by
      rw [inv_div, one_sub_div hp'.ne']
      exact div_le_div_of_nonneg_right (le_sub_iff_add_le'.mpr (by exact_mod_cast h)) hp'.le
    _ ≤ log (p / (q : ℝ)) := one_sub_inv_le_log_of_pos (by positivity)
    _ ≤ _ := by rw [log_div hp'.ne' (by positivity)]; exact le_abs_self _
private theorem smooth_support {b X t v : ℝ} (hb : 1 < b) (hX : 0 < X) (ht : |t| ≤ log b)
    (hv : 0 < v) (hs : |log v - log X + t| ≤ log b / 2) :
    X / b ^ 2 ≤ v ∧ v ≤ X * b ^ 2 := by
  have hb' : 0 < b := zero_lt_one.trans hb
  obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
  obtain ⟨hs₀, hs₁⟩ := abs_le.mp hs
  constructor
  · rw [← log_le_log_iff (by positivity) hv, log_div hX.ne' (by positivity), log_pow]
    push_cast; linarith
  · rw [← log_le_log_iff hv (by positivity), log_mul hX.ne' (by positivity), log_pow]
    push_cast; linarith
private theorem weight_bound {b X v : ℝ} (hb : 0 < b) (hX : 0 < X)
    (hlog : log (X * b ^ 2) ≤ b) (h : X / b ^ 2 ≤ v ∧ v ≤ X * b ^ 2) :
    log v / v ≤ b ^ 3 / X := by
  have hv : 0 < v := (show 0 < X / b ^ 2 by positivity).trans_le h.1
  calc
    _ ≤ b / (X / b ^ 2) := div_le_div₀ hb.le ((log_le_log hv h.2).trans hlog)
      (by positivity) h.1
    _ = _ := by field_simp
private theorem roundScale {b m q N : ℕ} {δ : ℝ} (hq : 1 < (q : ℝ))
    (hf : Fits (log q) b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ)
    (H : Band) (d : ℕ) (w : Nat.Primes → ℝ)
    (hH : H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b)
    (hw : ∀ p, 0 ≤ w p)
    (hw' : ∀ p, w p ≤ log p.val / p.val)
    (h : Smoothed b m q H d w) :
    ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w := by
  obtain ⟨W, hW, hlip, hprob, hsmooth⟩ := h
  let X := Xval b m
  let U := X * (b : ℝ) ^ 2
  let M := (b : ℝ) ^ 3 / X
  let x (p : Nat.Primes) := log p.val - log X
  have hb : 0 < (b : ℝ) := zero_lt_one.trans hf.one_lt
  have hX : 0 < X := mul_pos (pow_pos hf.m_pos _) (pow_pos hb _)
  have hU : 0 < U := by unfold U; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 < N := by exact_mod_cast hf.n_pos
  have hB : 0 < log q := log_pos hq
  have hδ := hf.trim_pos
  obtain ⟨P, hcard, hP⟩ := primeWindow hb hX
  have hspace : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 / U ≤ |x p - x p'| := by
    intro p hp p' hp' hne
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact log_separation p.property.pos p'.property.pos ((hP _).mp hp).2 ((hP _).mp hp').2
      (fun he ↦ hne (Nat.Primes.coe_nat_injective he))
  have hbound : ∀ p ∈ P, w p ∈ Set.Icc 0 M := fun p hp ↦ ⟨hw p,
    (hw' p).trans (weight_bound hb hX hf.log_bound ((hP _).mp hp))⟩
  have hmcard : N ≤ m ^ 100 := by exact_mod_cast hf.count
  have room : ((N : ℝ) * (P.card * P.card)) * (18 * δ) ≤ (log q / N / 2) / N := by
    refine le_trans ?_ hf.room
    gcongr
  obtain ⟨g, hdisp⟩ := exists_dispersing_mesh hB hN P x hδ
    (fun p hp p' hp' hne ↦ hf.spaced.trans_le (hspace p hp p' hp' hne)) room
  obtain ⟨a, ha, hsample⟩ := g.sample hdisp hW hlip hprob hf.window hδ
    (fun p hp p' hp' hne ↦ hf.width.trans_le (hspace p hp p' hp' hne))
    hM hbound hf.m_pos hf.tilt hf.union_bd
  obtain ⟨L, core, hreg, hscore⟩ := g.realize hb (zero_lt_one.trans hq) ha hmcard hδ
    hf.small hf.buffer hf.loss
  refine ⟨L, core, hreg, ?_⟩
  intro s hs
  have hs0 := H.pos_of_mem hs
  have ht : |log s| ≤ log b := by
    obtain ⟨hs₀, hs₁⟩ := hH hs
    refine abs_le.mpr ⟨?_, log_le_log hs0 hs₁⟩
    simpa using log_le_log (by positivity) hs₀
  have hsm := hsmooth s hs
  rw [tsum_eq_sum (s := P)] at hsm
  swap
  · intro p hp
    rw [if_neg, mul_zero]
    intro hv
    exact hp ((hP p).mpr (smooth_support hf.one_lt hX ht (by exact_mod_cast p.property.pos) hv))
  have herr : 2 * log b / log q * M + P.card * (M * (2 * (log q / N))) ≤
      (b : ℝ) / m / 2 := by
    refine le_trans ?_ hf.errors
    gcongr
  have Hfin := hsm.trans ((hsample _ ht).trans
    (add_le_add (add_le_add_left (hscore P hw hs0 hX) _) herr))
  change _ ≤ core.weight (s / X) w
  linarith only [Hfin]
end Round
theorem round_statement : RoundStatement := by
  intro q J hq hJ
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  filter_upwards [Round.eventually_fits (log_pos hq') hJ] with b h
  obtain ⟨_, _, hf⟩ := h
  exact Round.roundScale hq' hf
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Dominance ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection
noncomputable section
open Filter Real Set Topology
open scoped ComplexConjugate
public def phase (c T u : ℝ) (z : ℂ) : ℂ :=
  (z - 1) * (T - u) + c * T / 2 * (z - 1) ^ 2
public def score (c : ℝ) (z : ℂ) (v : ℝ) : ℝ :=
  (z.re - 1) * (1 - v) + c / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)
variable {c : ℝ} {S : Finset ℂ}
lemma re_phase (c T u : ℝ) (z : ℂ) (hT : T ≠ 0) :
    (phase c T u z).re = score c z (u / T) * T := by
  simp [phase, score, pow_two]
  field_simp
lemma score_cont (c : ℝ) (z : ℂ) : Continuous (score c z) := by
  unfold score
  fun_prop
lemma scores_tie (hc : 0 < c) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ z ∈ S, ∀ w ∈ S,
      score c z v = score c w v → z = w ∨ z = conj w := by
  rw [S.eventually_all]
  intro z _
  rw [S.eventually_all]
  intro w _
  by_cases h : score c z 0 = score c w 0
  · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v) using by
      intro hv'
      unfold score at h hv'
      have hreal : z.re = w.re := mul_right_cancel₀ hv.ne' (by linarith)
      rw [hreal] at h
      have him : z.im ^ 2 = w.im ^ 2 := mul_left_cancel₀ hc.ne' (by linarith)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with hi | hi
      · left; exact Complex.ext hreal hi
      · right; exact Complex.ext hreal hi
  · have h' := ((score_cont c z).sub (score_cont c w)).continuousAt.eventually_ne
      (show (score c z 0 - score c w 0) ≠ 0 from sub_ne_zero.mpr h)
    filter_upwards [h'.filter_mono nhdsWithin_le_nhds] using fun v hv e =>
      (sub_ne_zero.mp hv e).elim
lemma leading_score (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0) :
    ∃ z ∈ S, ∃ a b gap, 0 < a ∧ a < b ∧ b < radius ∧ 0 < gap ∧
      ∀ v ∈ Icc a b, B + gap ≤ score c z v ∧
        ∀ w ∈ S, w ≠ z → w ≠ conj z → score c w v + gap ≤ score c z v := by
  have hy : ∀ᶠ y in 𝓝[>] (0 : ℝ), B < score c ρ y :=
    ((score_cont c ρ).continuousAt.eventually (lt_mem_nhds hB)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy, ⟨hy₀, hyr⟩, hsep⟩ :=
    (hy.and ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and (scores_tie (S := S) hc))).exists
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image (fun z => score c z y) ⟨ρ, hρ⟩
  have htop : ∀ᶠ v in 𝓝 y, B + (v - y) < score c z v :=
    (continuousAt_const.add (continuousAt_id.sub continuousAt_const)).eventually_lt
      (score_cont c z).continuousAt (by simpa using hy.trans_le (hmax _ hρ))
  have hrest : ∀ᶠ v in 𝓝 y, ∀ w ∈ S, w ≠ z → w ≠ conj z →
      score c w v + (v - y) < score c z v := by
    rw [S.eventually_all]
    intro w hw
    rw [eventually_all]
    intro hwz
    rw [eventually_all]
    intro hwz'
    apply ((score_cont c w).continuousAt.add
      (continuousAt_id.sub continuousAt_const)).eventually_lt (score_cont c z).continuousAt
    have : score c w y < score c z y := (hmax w hw).lt_of_ne (by
      intro e
      exact (hsep w hw z hz e).elim hwz hwz')
    simpa
  obtain ⟨b, hyb, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds ((eventually_lt_nhds hyr).and (htop.and hrest)))
  obtain ⟨a, hya, hab⟩ := exists_between hyb
  refine ⟨z, hz, a, b, a - y, hy₀.trans hya, hab, (hb (right_mem_Icc.mpr hyb.le)).1,
    sub_pos.mpr hya, ?_⟩
  rintro v ⟨hav, hvb⟩
  obtain ⟨_, htop', hrest'⟩ := hb ⟨hya.le.trans hav, hvb⟩
  exact ⟨by linarith, fun w hw hwz hwz' => by linarith [hrest' w hw hwz hwz']⟩
lemma cos_interval_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ θ t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1 / 2 ≤ cos (θ - γ * u) := by
  have h : ∀ᶠ v in 𝓝 (0 : ℝ), 1 / 2 < cos (-γ * v) :=
    (show ContinuousAt (fun v => cos (-γ * v)) 0 from by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  obtain ⟨ℓ, hℓ, hinterval⟩ :=
    mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds h)
  have hperiod : 0 < 2 * π / γ := by positivity
  refine ⟨2 * π / γ + ℓ, ℓ, add_pos hperiod hℓ, hℓ, fun θ t => ?_⟩
  obtain ⟨n, ⟨hn, hn'⟩, _⟩ := existsUnique_add_zsmul_mem_Ico hperiod (θ / γ) t
  let x := θ / γ + n • (2 * π / γ)
  refine ⟨x, hn, by simpa [x, add_assoc] using add_le_add_left hn'.le ℓ, ?_⟩
  rintro u ⟨hu, hu'⟩
  have he : θ - γ * u = -γ * (u - x) - n * (2 * π) := by
    simp only [x, zsmul_eq_mul]
    field_simp
    ring
  rw [he, cos_sub_int_mul_two_pi]
  have : 1 / 2 < cos (-γ * (u - x)) := hinterval ⟨by linarith, by linarith⟩
  exact this.le
lemma phase_windows (c : ℝ) (z A : ℂ) (harg : z.im = 0 → A.arg = 0) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1 / 2 ≤ cos (A.arg + (phase c T u z).im) := by
  have lin (T u : ℝ) :
      A.arg + (phase c T u z).im = A.arg + (phase c T 0 z).im - z.im * u := by
    simp [phase]
    ring
  rcases lt_trichotomy 0 z.im with h | h | h
  · obtain ⟨L, ℓ, hL, hℓ, hw⟩ := cos_interval_pos h
    refine ⟨L, ℓ, hL, hℓ, fun T t => ?_⟩
    obtain ⟨x, lo, hi, hx⟩ := hw (A.arg + (phase c T 0 z).im) t
    exact ⟨x, lo, hi, fun u hu => by rw [lin]; exact hx _ hu⟩
  · refine ⟨1, 1, one_pos, one_pos, fun T t => ⟨t, le_rfl, le_rfl, fun u _ => ?_⟩⟩
    norm_num [phase, harg h.symm, ← h, pow_two]
  · obtain ⟨L, ℓ, hL, hℓ, hw⟩ := cos_interval_pos (neg_pos.mpr h)
    refine ⟨L, ℓ, hL, hℓ, fun T t => ?_⟩
    obtain ⟨x, lo, hi, hx⟩ := hw (-(A.arg + (phase c T 0 z).im)) t
    refine ⟨x, lo, hi, fun u hu => ?_⟩
    rw [lin, ← cos_neg]
    convert hx u hu using 2
    ring
lemma leading_term (A e : ℂ) (hcos : 1 / 2 ≤ cos (A.arg + e.im)) :
    (‖A‖ / 2) * exp e.re ≤ (A * Complex.exp e).re := by
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I A, mul_assoc, ← Complex.exp_add]
  simpa [Complex.exp_re, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hcos (mul_nonneg (norm_nonneg A) (exp_pos e.re).le)
lemma sum_lower_bound {z : ℂ} (hz : z ∈ S) (C : ℂ → ℂ) (hnz : C z ≠ 0)
    (hconj : C (conj z) = conj (C z)) {B gap : ℝ} (hgap : 0 < gap) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      B + gap ≤ score c z (u / T) →
      (∀ w ∈ S, w ≠ z → w ≠ conj z → score c w (u / T) + gap ≤ score c z (u / T)) →
      1 / 2 ≤ cos ((C z).arg + (phase c T u z).im) →
      exp (B * T) ≤ ∑ w ∈ S, (C w * Complex.exp (phase c T u w)).re := by
  classical
  let K := ∑ w ∈ S.erase z, ‖C w‖
  have hsmall : ∀ᶠ T in atTop, (1 + K) * exp (-gap * T) ≤ ‖C z‖ / 2 := by
    have hl : Tendsto (fun T => exp (-gap * T)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap))
    exact (hl.const_mul (1 + K)).eventually (ge_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [hsmall, eventually_gt_atTop 0] with T hsmall hT u hB hrest hcos
  let lead := exp (phase c T u z).re
  let minor := exp (-gap * T) * lead
  have lead_nn : 0 ≤ lead := (exp_pos _).le
  have minor_nn : 0 ≤ minor := by unfold minor; positivity
  have hlead : ‖C z‖ / 2 * lead ≤ (C z * Complex.exp (phase c T u z)).re :=
    leading_term _ _ hcos
  have minor_bound {s} (hs : s + gap ≤ score c z (u / T)) : exp (s * T) ≤ minor := by
    unfold minor lead
    rw [← exp_add, re_phase _ _ _ _ hT.ne', exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hs hT.le]
  have htail : -(K * minor) ≤
      ∑ w ∈ S.erase z, (C w * Complex.exp (phase c T u w)).re := by
    dsimp only [K]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    rcases eq_or_ne w (conj z) with rfl | hwz
    · have hphase : phase c T u (conj z) = conj (phase c T u z) := by simp [phase, map_ofNat]
      rw [hphase, hconj, Complex.exp_conj, ← map_mul, Complex.conj_re]
      exact (neg_nonpos.mpr (by positivity)).trans (le_trans (by positivity) hlead)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
    rw [neg_le]
    apply le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm _))
    rw [norm_mul, Complex.norm_exp, re_phase _ _ _ _ hT.ne']
    exact mul_le_mul_of_nonneg_left (minor_bound (hrest _ hmem hne hwz)) (norm_nonneg _)
  have hlast : minor + K * minor ≤ ‖C z‖ / 2 * lead := by
    simpa [minor, mul_assoc, add_mul] using mul_le_mul_of_nonneg_right hsmall lead_nn
  rw [← Finset.add_sum_erase _ _ hz]
  linarith [minor_bound hB]
variable {G : Type*} [Fintype G]
lemma choose_coefficient {z : ℂ} (C : G → ℂ → ℂ) (hnz : ∃ g, C g z ≠ 0)
    (hconj : ∀ g, C g (conj z) = conj (C g z)) (hsum : z.im = 0 → ∑ g, C g z = 0) :
    ∃ g, C g z ≠ 0 ∧ (z.im = 0 → (C g z).arg = 0) := by
  obtain ⟨g, hg⟩ := hnz
  by_cases h : z.im = 0
  swap
  · exact ⟨g, hg, fun H => (h H).elim⟩
  have him (k) : (C k z).im = 0 := Complex.conj_eq_iff_im.mp (by
    rw [← hconj, Complex.conj_eq_iff_im.mpr h])
  have hpos : ∃ k, 0 < (C k z).re := by
    by_contra! hnonpos
    have : ∑ k, (C k z).re < 0 :=
      Finset.sum_neg' (fun _ _ => hnonpos _) ⟨g, Finset.mem_univ _, (hnonpos g).lt_of_ne
        (fun e => hg (Complex.ext e (him _)))⟩
    rw [← Complex.re_sum, hsum h, Complex.zero_re] at this
    exact lt_irrefl _ this
  obtain ⟨k, hk⟩ := hpos
  exact ⟨k, fun e => by simp [e] at hk, fun _ => Complex.arg_eq_zero_iff.mpr ⟨hk.le, him _⟩⟩
theorem dominant_windows (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0)
    (C : G → ℂ → ℂ) (hnz : ∀ z ∈ S, ∃ g, C g z ≠ 0)
    (hconj : ∀ z ∈ S, ∀ g, C g (conj z) = conj (C g z))
    (hsum : ∀ z ∈ S, z.im = 0 → ∑ g, C g z = 0) :
    ∃ g : G, ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < radius ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T in atTop, ∀ t, a * T ≤ t → t + L ≤ b * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ),
          exp (B * T) ≤ ∑ z ∈ S, (C g z * Complex.exp (phase c T u z)).re := by
  obtain ⟨z, hz, a, b, gap, ha, hab, hb, hgap, hs⟩ := leading_score hc hr hρ hB
  obtain ⟨g, hnz', harg⟩ := choose_coefficient C (hnz z hz) (hconj z hz) (hsum z hz)
  obtain ⟨L, ℓ, hL, hℓ, hwin⟩ := phase_windows c z (C g z) harg
  refine ⟨g, a, b, L, ℓ, ha, hab, hb, hL, hℓ, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    sum_lower_bound (c := c) (B := B) hz (C g) hnz' (hconj z hz g) hgap] with T hT hsum' t ht ht'
  obtain ⟨x, hx, hx', hw⟩ := hwin T t
  refine ⟨x, hx, hx', fun u hu => ?_⟩
  have hinter : u / T ∈ Icc a b :=
    ⟨(le_div_iff₀ hT).mpr ((ht.trans hx).trans hu.1),
     (div_le_iff₀ hT).mpr ((hu.2.trans hx').trans ht')⟩
  exact hsum' u (hs _ hinter).1 (hs _ hinter).2 (hw _ hu)
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter
open scoped ComplexConjugate
public def Selects : Prop :=
  ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
    Gaussian.Explicit w r →
    (∀ g, r g 1 = 1 / (d : ℂ)) →
    (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
    (∀ x : ℝ, 1 / 2 < x → x < 1 → ∑ g, r g x = 0) →
    (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Selection
noncomputable section
open Filter Real Set Topology
public def delta (J : ℕ) : ℝ := 50 / (2 * J + 100)
lemma delta_pos (J : ℕ) : 0 < delta J := by
  unfold delta
  positivity
lemma delta_limit : Tendsto delta atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
lemma error_margin {b m T δ : ℝ} (hb : 4 ≤ b) (hm : 0 < m)
    (hb' : δ * T = 50 * log b) (hm' : log m = (1 / 2 - δ) * T) :
    2 * (b / m) + exp ((-1 / 2 + 5 * δ) * T) ≤ exp ((-1 / 2 + 6 * δ) * T) := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 0 < log b := log_pos (by linarith)
  have hsurplus : 4 ≤ exp (δ * T) :=
    le_trans hb ((log_le_iff_le_exp hb₀).mp (by linarith))
  have hbase : b / m ≤ exp ((-1 / 2 + 5 * δ) * T) := by
    rw [← log_le_iff_le_exp (by positivity), log_div hb₀.ne' hm.ne']
    linarith
  rw [show (-1 / 2 + 6 * δ) * T = δ * T + (-1 / 2 + 5 * δ) * T by ring, exp_add]
  exact le_trans (by linarith [exp_pos ((-1 / 2 + 5 * δ) * T)])
    (mul_le_mul_of_nonneg_right hsurplus (exp_pos _).le)
lemma scale_logs (J : ℕ) (b : ℕ) :
    let m := b ^ J
    let T := log (Xval b m)
    delta J * T = 50 * log b ∧ log m = (1 / 2 - delta J) * T := by
  simp only [delta, Xval, Nat.cast_pow, ← pow_mul, ← pow_add, log_pow]
  constructor <;> push_cast <;> field_simp
  ring
lemma scale_limit (J : ℕ) :
    Tendsto (fun b : ℕ => log (Xval b (b ^ J))) atTop atTop := by
  refine tendsto_log_atTop.comp ?_
  simpa only [Function.comp_def, Xval, Nat.cast_pow, ← pow_mul, ← pow_add] using
    (tendsto_pow_atTop (α := ℝ) (show J * 2 + 100 ≠ 0 by omega)).comp
      tendsto_natCast_atTop_atTop
lemma pack {lo hi L ℓ : ℝ} (hlo : 0 < lo) (hwidth : lo < hi) (hL : 0 < L) (hℓ : 0 < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b m : ℕ) (T : ℝ) (P : ℝ → Prop), 1 ≤ b →
      1 / c ≤ log m → log m ≤ T → hi * T ≤ log b →
      (∀ t, lo * T ≤ t → t + L ≤ hi * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ), P u) →
      ∃ H, RegularH b m c H ∧
        ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
  classical
  obtain ⟨c, hc, hc₁, hcℓ, hcL⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ c ≤ ℓ ∧ c ≤ (hi - lo) / (2 * L) :=
    ⟨min _ (min _ _), by positivity, min_le_left ..,
      (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..)⟩
  refine ⟨c, hc, ?_⟩
  intro b m T P hb hm hmT hTb hblock
  have hlogm : 0 < log m := lt_of_lt_of_le (by positivity) hm
  have hT := hlogm.trans_le hmT
  let n := ⌈c * log m⌉₊
  have hn : (n : ℝ) ≤ 2 * c * log m := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ c * log m by positivity),
      (div_le_iff₀ hc).mp hm]
  have hfit : lo * T + n * L ≤ hi * T := by
    calc
      _ ≤ lo * T + 2 * c * T * L := by gcongr; exact hn.trans (by gcongr)
      _ ≤ lo * T + (hi - lo) * T := by
        rw [show 2 * c * T * L = (c * (2 * L)) * T by ring]
        gcongr
        exact (le_div_iff₀ (by positivity)).mp hcL
      _ = _ := by ring
  let t (i : Fin n) := lo * T + (i.val : ℝ) * L
  have htlo (i : Fin n) : lo * T ≤ t i := le_add_of_nonneg_right (by positivity)
  have hthi (i : Fin n) : t i + L ≤ hi * T := by
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    unfold t
    linarith [mul_le_mul_of_nonneg_right hin hL.le]
  choose x hlo' hhi' hP using fun i => hblock (t i) (htlo i) (hthi i)
  let p (i : Fin n) := (exp (x i), exp (x i + ℓ))
  have hlt (i) : (p i).1 < (p i).2 := exp_lt_exp.mpr (lt_add_of_pos_right _ hℓ)
  have hsep {i j} (h : i < j) : (p i).2 ≤ (p j).1 := by
    apply exp_le_exp.mpr
    refine (hhi' i).trans (le_trans ?_ (hlo' j))
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    unfold t
    linarith [mul_le_mul_of_nonneg_right this hL.le]
  have hmono : StrictMono (fun i => (p i).1) := fun _ _ h => (hlt _).trans_le (hsep h)
  let emb : Fin n ↪ ℝ × ℝ :=
    ⟨p, fun _ _ e => hmono.injective (congrArg Prod.fst e)⟩
  let H : Band :=
    { intervals := Finset.univ.map emb
      pos := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact exp_pos _
      lt := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact hlt _
      separated := by
        intro z hz z' hz' h
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hz'
        exact (lt_or_gt_of_ne (ne_of_apply_ne _ h)).imp hsep hsep }
  have hcard : H.card = n := by simp [Band.card, H]
  have hgood : ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
    intro s hs
    have hpos := H.pos_of_mem hs
    obtain ⟨z, hz, hs₁, hs₂⟩ := H.mem_carrier.mp hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    have hinter : log s ∈ Icc (x i) (x i + ℓ) :=
      ⟨(le_log_iff_exp_le hpos).mpr hs₁, (log_le_iff_le_exp hpos).mpr hs₂⟩
    exact ⟨⟨le_trans (by positivity) (((htlo i).trans (hlo' i)).trans hinter.1),
      ((hinter.2.trans (hhi' i)).trans (hthi i)).trans hTb⟩, hP _ _ hinter⟩
  refine ⟨H, ⟨?_, ?_, ?_, ?_⟩, hgood⟩
  · intro s hs
    have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
    have hpos := H.pos_of_mem hs
    obtain ⟨⟨hs₁, hs₂⟩, -⟩ := hgood s hs
    exact ⟨(div_le_one_of_le₀ hb₁ (by linarith)).trans ((log_nonneg_iff hpos).mp hs₁),
      (log_le_log_iff hpos (by linarith)).mp hs₂⟩
  · rw [hcard]
    exact Nat.le_ceil _
  · rw [hcard]
    refine hn.trans (mul_le_mul_of_nonneg_right ?_ hlogm.le)
    exact le_trans (by linarith) ((one_le_inv₀ hc).mpr (by linarith))
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    change c ≤ log (exp (x i + ℓ)) - log (exp (x i))
    simpa
end
end Selection
open Selection Filter Real Set Topology
theorem selects : Selects := by
  intro G _ w r d hexp hmain hconj hreal hpole
  obtain ⟨g₀, ρ, hρ₀, hρ₁, hρ⟩ := hpole
  have hsmall := delta_limit.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hsmall' := delta_limit.eventually
    (gt_mem_nhds (div_pos (sub_pos.mpr hρ₀) (show (0 : ℝ) < 10 by norm_num)))
  filter_upwards [eventually_gt_atTop 0, hsmall, hsmall'] with J hJ hδ₁ hδ₂ q hq
  let δ := delta J
  have hδ := delta_pos J
  have hρδ : 1 / 2 + 10 * δ < ρ.re := by
    change δ < _ at hδ₂
    linarith
  let B := -1 / 2 + 6 * δ
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have : B < score 0 ρ 0 := by unfold score B; linarith
    exact (hc.continuousAt.eventually (lt_mem_nhds this)).filter_mono nhdsWithin_le_nhds
  specialize hexp δ hδ hδ₁ ρ hρδ hρ₁ ⟨g₀, hρ⟩
  obtain ⟨c, hc, hscore, S, hρS, _, hS, hnz, hexp⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hnear.and hexp)).exists
  obtain ⟨A, hA, hAc, _, hexp⟩ := hexp (log q) (log_pos (by exact_mod_cast hq))
  let C (g : G) (z : ℂ) := r g z * A z
  have hd := dominant_windows hc (div_pos hδ (show (0 : ℝ) < 50 by norm_num)) hρS hscore C
    (fun z hz => (hnz z hz).imp fun g hg => mul_ne_zero hg (hA _ hz))
    (by
      intro z hz g
      unfold C
      rw [map_mul, hconj _ _ (hS _ hz).1, hAc _ hz])
    (by
      intro z hz him
      have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      have h := hreal z.re (hS z hz).1 (hS z hz).2
      simp only [he] at h
      simp only [C, ← Finset.sum_mul, h, zero_mul])
  obtain ⟨g, lo, hi, L, ℓ, hlo, hwidth, hhi, hL, hℓ, hd⟩ := hd
  obtain ⟨k, hk, hpack⟩ := pack hlo hwidth hL hℓ
  refine ⟨g, k, hk, ?_⟩
  have hm : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 4, hm.eventually (eventually_ge_atTop (1 / k)),
    (scale_limit J).eventually hd, (scale_limit J).eventually hexp] with b hb hm₁ hd hexp
  let m := b ^ J
  let T := log (Xval b m)
  obtain ⟨hscale, hm₂⟩ := scale_logs J b
  have hb' : 1 < (b : ℝ) := by exact_mod_cast show 1 < b from by omega
  have hlog := log_pos hb'
  have hT : 0 < T := pos_of_mul_pos_right (by rw [hscale]; positivity) hδ.le
  have hmT : log m ≤ T := by
    rw [hm₂]
    exact mul_le_of_le_one_left hT.le (by linarith)
  have hhiT : hi * T ≤ log b := by
    linarith [mul_le_mul_of_nonneg_right hhi.le hT.le]
  obtain ⟨H, hH, hgood⟩ := hpack b m T _ (by omega) hm₁ hmT hhiT hd
  obtain ⟨W, hW, hlip, hper, hbound⟩ := hexp
  refine ⟨H, hH, W, hW, hlip, hper, ?_⟩
  intro s hs
  obtain ⟨⟨hs₀, hslog⟩, hsum⟩ := hgood s hs
  refine le_trans ?_ (hbound g (log s) _ (by rw [abs_of_nonneg hs₀]; linarith) (by linarith))
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast pow_pos (show 0 < b by omega) J
  have hmarg := error_margin (by exact_mod_cast hb) hm₀ hscale hm₂
  have hmain' : log q / d = log q * (r g 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  rw [hmain', add_sub_assoc]
  exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hmarg.trans hsum))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Rational ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
public def CriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)
theorem cardinality_ideals_rat (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // I.absNorm = n} = 1 := by
  let A : Ideal (𝓞 ℚ) := Ideal.span {↑n}
  have hA : A.absNorm = n := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨A, hA⟩, ?_⟩
  rintro ⟨I, hI⟩
  suffices A = I from Subtype.ext this.symm
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Ideal.absNorm_eq_zero_iff.mp hA, Ideal.absNorm_eq_zero_iff.mp hI]
  have h : A ≤ I := by simpa only [hI] using I.span_singleton_absNorm_le
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr h
  rw [hJ, map_mul, hI] at hA
  have : J = ⊤ :=
    Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ hn (hA.trans (mul_one n).symm))
  rw [hJ, this, ← Ideal.one_eq_top, mul_one]
variable {s : ℂ}
theorem dedekindZeta_rat (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  simp only [cardinality_ideals_rat, Nat.cast_one]
  rfl
theorem IsContinuation.meromorphicZeta_eq_riemannZeta {g : ℂ → ℂ}
    (hg : IsContinuation ℚ g) (hs : s ≠ 1) :
    meromorphicZeta g s = riemannZeta s := by
  have heq : g = riemannZeta₁ := by
    refine hg.eq_of_agrees differentiable_riemannZeta₁ (fun z hz ↦ ?_)
    have hz' : z ≠ 1 := by rintro rfl; simp at hz
    rw [dedekindZeta_rat hz, riemannZeta_eq_inv_sub_mul hz',
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hz')]
  rw [heq, meromorphicZeta, riemannZeta_eq_inv_sub_mul hs, div_eq_mul_inv, mul_comm]
theorem nontrivial_zero_in_strip (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  have hlt : s.re < 1 :=
    lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz
  refine ⟨lt_of_not_ge fun h ↦ ?_, hlt⟩
  have hzero : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hone : 1 - s ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hlt)
  have hGamma : Complex.Gammaℝ s ≠ 0 := by
    intro hbad
    obtain ⟨_ | n, heq⟩ := Complex.Gammaℝ_eq_zero_iff.mp hbad
    · exact hzero (by simpa using heq)
    · exact hnt ⟨n, by simpa [neg_mul] using heq⟩
  rw [riemannZeta_def_of_ne_zero hzero, div_eq_zero_iff] at hz
  apply riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simpa using h)
  rw [riemannZeta_def_of_ne_zero hone, completedRiemannZeta_one_sub,
    hz.resolve_right hGamma, zero_div]
theorem CriticalLine.riemannHypothesis (h : CriticalLine) : RiemannHypothesis := by
  obtain ⟨g, hg, hg1, hgeq, hgz⟩ := h ℚ
  have hcont : IsContinuation ℚ g := ⟨hg, hg1, hgeq⟩
  intro s hz hnt hs
  obtain ⟨h0, h1⟩ := nontrivial_zero_in_strip hz hnt
  apply hgz s h0 h1
  rw [← meromorphicZeta_zero_iff hs, hcont.meromorphicZeta_eq_riemannZeta hs, hz]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle ===
section
noncomputable section
open scoped Real Topology
open Complex Set Filter MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
public def xy (x y : ℝ) : ℂ := x + y * I
@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]
public def verticalEdge (f : ℂ → ℂ) (x c d : ℝ) : ℂ :=
  (∫ t in c..d, f (xy x t)) / (2 * π)
public def horizontalEdge (f : ℂ → ℂ) (y a b : ℝ) : ℂ :=
  (∫ t in a..b, f (xy t y)) / (2 * π * I)
public def boundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  verticalEdge f b c d - verticalEdge f a c d + (horizontalEdge f c a b - horizontalEdge f d a b)
public def closedRect (a b c d : ℝ) : Set ℂ := (uIcc a b) ×ℂ (uIcc c d)
public def innerRect (a b c d : ℝ) : Set ℂ := (Ioo a b) ×ℂ (Ioo c d)
variable {f g : ℂ → ℂ} {a b c d x y : ℝ}
public def edges (a b c d : ℝ) := closedRect a b c d \ innerRect a b c d
private lemma mem_verticalEdge (hx : x = a ∨ x = b) (hy : y ∈ uIcc c d) : xy x y ∈ edges a b c d := by
  rcases hx with rfl|rfl <;> simp [edges, closedRect, innerRect, mem_reProdIm, hy]
private lemma mem_horizontalEdge (hy : y = c ∨ y = d) (hx : x ∈ uIcc a b) : xy x y ∈ edges a b c d := by
  rcases hy with rfl|rfl <;> simp [edges, closedRect, innerRect, mem_reProdIm, hx]
lemma verticalEdge_sub (hf : ContinuousOn (fun y => f (xy x y)) (uIcc c d))
    (hg : ContinuousOn (fun y => g (xy x y)) (uIcc c d)) :
    verticalEdge (fun z => f z - g z) x c d = verticalEdge f x c d - verticalEdge g x c d := by
  rw [verticalEdge, verticalEdge, verticalEdge, intervalIntegral.integral_sub hf.intervalIntegrable
    hg.intervalIntegrable, sub_div]
lemma horizontalEdge_sub (hf : ContinuousOn (fun x => f (xy x y)) (uIcc a b))
    (hg : ContinuousOn (fun x => g (xy x y)) (uIcc a b)) :
    horizontalEdge (fun z => f z - g z) y a b = horizontalEdge f y a b - horizontalEdge g y a b := by
  rw [horizontalEdge, horizontalEdge, horizontalEdge, intervalIntegral.integral_sub hf.intervalIntegrable
    hg.intervalIntegrable, sub_div]
lemma verticalEdge_continuousOn {s : Set ℂ} (hf : ContinuousOn f s)
    (hx : ∀ ⦃y⦄, y ∈ uIcc c d → xy x y ∈ s) :
    ContinuousOn (fun y => f (xy x y)) (uIcc c d) :=
  hf.comp' (by unfold xy; fun_prop) hx
lemma horizontalEdge_continuousOn {s : Set ℂ} (hf : ContinuousOn f s)
    (hy : ∀ ⦃x⦄, x ∈ uIcc a b → xy x y ∈ s) :
    ContinuousOn (fun x => f (xy x y)) (uIcc a b) :=
  hf.comp' (by unfold xy; fun_prop) hy
lemma boundaryIntegral_sub (hf : ContinuousOn f (edges a b c d)) (hg : ContinuousOn g (edges a b c d)) :
    boundaryIntegral (fun z => f z - g z) a b c d = boundaryIntegral f a b c d - boundaryIntegral g a b c d := by
  unfold boundaryIntegral
  have V (x : ℝ) (h : x = a ∨ x = b) := verticalEdge_sub (verticalEdge_continuousOn hf (fun ⦃_⦄ => mem_verticalEdge h))
    (verticalEdge_continuousOn hg (fun ⦃_⦄ => mem_verticalEdge h))
  have H (y : ℝ) (h : y = c ∨ y = d) := horizontalEdge_sub (horizontalEdge_continuousOn hf (fun ⦃_⦄ => mem_horizontalEdge h))
    (horizontalEdge_continuousOn hg (fun ⦃_⦄ => mem_horizontalEdge h))
  rw [V b (.inr rfl), V a (.inl rfl), H c (.inl rfl), H d (.inr rfl)]
  abel
lemma boundaryIntegral_mul (m : ℂ) :
    boundaryIntegral (fun z => m * f z) a b c d = m * boundaryIntegral f a b c d := by
  unfold boundaryIntegral verticalEdge horizontalEdge
  simp only [intervalIntegral.integral_const_mul]
  ring
lemma verticalEdge_congr (h : ∀ y ∈ uIcc c d, f (xy x y) = g (xy x y)) :
    verticalEdge f x c d = verticalEdge g x c d := by
  unfold verticalEdge; congr 1; exact intervalIntegral.integral_congr h
lemma horizontalEdge_congr (h : ∀ x ∈ uIcc a b, f (xy x y) = g (xy x y)) :
    horizontalEdge f y a b = horizontalEdge g y a b := by
  unfold horizontalEdge; congr 1; exact intervalIntegral.integral_congr h
lemma boundaryIntegral_congr (h : EqOn f g (edges a b c d)) : boundaryIntegral f a b c d = boundaryIntegral g a b c d :=
  congrArg₂ (·+·) (congrArg₂ (·-·)
    (verticalEdge_congr fun _ hy => h (mem_verticalEdge (.inr rfl) hy))
    (verticalEdge_congr fun _ hy => h (mem_verticalEdge (.inl rfl) hy)))
    (congrArg₂ (·-·)
    (horizontalEdge_congr fun _ hx => h (mem_horizontalEdge (.inl rfl) hx))
    (horizontalEdge_congr fun _ hx => h (mem_horizontalEdge (.inr rfl) hx)))
lemma boundaryIntegral_zero (h : DifferentiableOn ℂ f (closedRect a b c d)) :
    boundaryIntegral f a b c d = 0 := by
  have T := integral_boundary_rect_eq_zero_of_differentiableOn f
    (xy a c) (xy b d) (by simpa only [xy_re, xy_im])
  simp only [xy_re, xy_im, smul_eq_mul] at T
  unfold boundaryIntegral verticalEdge horizontalEdge
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  unfold xy
  linear_combination T
private lemma int_log {l : ℝ → ℂ} (v : ℂ) {m : ℂ} (hm : m ≠ 0)
    (hl : ∀ t, HasDerivAt l v t) (hs : ∀ t, m * l t ∈ slitPlane) :
    v * (∫ t in a..b, (l t)⁻¹) = log (m * l b) - log (m * l a) := by
  have hne (t) := right_ne_zero_of_mul (slitPlane_ne_zero (hs t))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (m * l t)) ?_ ?_
  · intro t _
    have e := (hasDerivAt_log (hs t)).scomp t ((hl t).const_mul m)
    rw [smul_eq_mul, show m * v * (m * l t)⁻¹ = v * (l t)⁻¹ by field_simp] at e
    exact e
  · refine Continuous.intervalIntegrable (continuous_const.mul ?_) _ _
    exact (continuous_iff_continuousAt.mpr (fun t => (hl t).continuousAt)).inv₀ hne
private lemma log_neg_pos {z : ℂ} (h : 0 < z.im) : log (-z) = log z - π * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h, ofReal_sub]
  ring
private lemma log_neg_neg {z : ℂ} (h : z.im < 0) : log (-z) = log z + π * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h, ofReal_add]
  ring
lemma boundaryIntegral_inv {p : ℂ} (hp : p ∈ innerRect a b c d) :
    boundaryIntegral (fun z => (z-p)⁻¹) a b c d = 1 := by
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := mem_reProdIm.mp hp
  have co (t : ℝ) : HasDerivAt ofReal 1 t := by simpa using! ofRealCLM.hasDerivAt (x := t)
  have H (y t) : HasDerivAt (fun s => xy s y - p) 1 t :=
    ((co t).add_const _).sub_const _
  have V (x t) : HasDerivAt (fun s => xy x s - p) I t := by
    unfold xy
    simpa only [one_mul] using ((((co t).mul_const I).const_add (x : ℂ)).sub_const p)
  have C := int_log (a := a) (b := b) 1 one_ne_zero (H c)
    (fun _ => Or.inr (by simpa using sub_ne_zero.mpr hc.ne))
  have D := int_log (a := a) (b := b) 1 one_ne_zero (H d)
    (fun _ => Or.inr (by simpa using sub_ne_zero.mpr hd.ne'))
  have B := int_log (a := c) (b := d) I one_ne_zero (V b)
    (fun _ => Or.inl (by simpa using sub_pos.mpr hb))
  have A := int_log (a := c) (b := d) I (neg_ne_zero.mpr one_ne_zero) (V a)
    (fun _ => Or.inl (by simpa using sub_pos.mpr ha))
  simp only [one_mul, neg_mul] at A B C D
  rw [log_neg_pos (by simpa), log_neg_neg (by simpa)] at A
  unfold boundaryIntegral verticalEdge horizontalEdge
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  simp only [one_div]
  linear_combination B - A + C - D
lemma rect_nhds {p : ℂ} (hp : p ∈ innerRect a b c d) :
    closedRect a b c d ∈ 𝓝 p := by
  refine mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hp) ?_
  intro z hz
  obtain ⟨hx, hy⟩ := mem_reProdIm.mp hz
  exact mem_reProdIm.mpr ⟨Icc_subset_uIcc (Ioo_subset_Icc_self hx),
    Icc_subset_uIcc (Ioo_subset_Icc_self hy)⟩
lemma residues {s : Finset ℂ} {r : ℂ → ℂ} (hs : ∀ p ∈ s, p ∈ innerRect a b c d)
    (hf : DifferentiableOn ℂ f (closedRect a b c d \ s))
    (hr : ∀ p ∈ s, Tendsto (fun z => f z * (z-p)) (𝓝[≠] p) (𝓝 (r p))) :
    boundaryIntegral f a b c d = ∑ p ∈ s, r p := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty]
    exact boundaryIntegral_zero (by simpa using hf)
  | @insert p s hp ih =>
    have hi := hs p (Finset.mem_insert_self ..)
    let j := fun z => r p * (z-p)⁻¹
    let g := fun z => f z - j z
    let u := closedRect a b c d \ s
    let G := Function.update g p ((𝓝[≠] p).limUnder g)
    have dj (z : ℂ) (hz : z ≠ p) : DifferentiableAt ℂ j z := by
      have := sub_ne_zero.mpr hz
      unfold j
      fun_prop
    have dG : DifferentiableOn ℂ G u := by
      apply differentiableOn_update_limUnder_of_isLittleO
      · exact inter_mem (rect_nhds hi) (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hp)
      · refine (hf.mono ?_).sub (fun z hz => (dj z hz.2).differentiableWithinAt)
        intro z hz
        exact ⟨hz.1.1, fun h => (Finset.mem_insert.mp h).elim hz.2 hz.1.2⟩
      · rw [Asymptotics.isLittleO_iff_tendsto]
        · have hz : Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝 (p-p)) :=
            tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const p)
          have hh := ((hr p (Finset.mem_insert_self ..)).sub_const (r p)).sub
            (hz.const_mul (g p))
          simp only [sub_self, mul_zero] at hh
          refine hh.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz'
          have := sub_ne_zero.mpr (show z ≠ p from hz')
          dsimp [g, j]
          field_simp
        · simp [sub_eq_zero]
    have rest : boundaryIntegral G a b c d = ∑ q ∈ s, r q := by
      refine ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) dG ?_
      intro q hq
      have hqp : q ≠ p := ne_of_mem_of_not_mem hq hp
      have hj := tendsto_nhdsWithin_of_tendsto_nhds (s := {q}ᶜ)
        ((dj q hqp).continuousAt.tendsto.mul (tendsto_id.sub_const q))
      have t := (hr q (Finset.mem_insert_of_mem hq)).sub hj
      simp only [id_eq, sub_self, mul_zero, sub_zero] at t
      refine t.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hqp)]
        with z (hz : z ≠ p)
      simp [G, hz, g, sub_mul]
    have outside {z} (hz : z ∈ edges a b c d) : z ≠ p :=
      fun e => hz.2 (e.symm ▸ hi)
    have eg : EqOn G g (edges a b c d) := fun _ hz => Function.update_of_ne (outside hz) ..
    have cf : ContinuousOn f (edges a b c d) := hf.continuousOn.mono fun _ hz =>
      ⟨hz.1, fun hm => hz.2 (hs _ hm)⟩
    have cj : ContinuousOn j (edges a b c d) := fun z hz =>
      (dj z (outside hz)).continuousAt.continuousWithinAt
    rw [Finset.sum_insert hp, ← rest, boundaryIntegral_congr eg, boundaryIntegral_sub cf cj]
    unfold j
    rw [boundaryIntegral_mul, boundaryIntegral_inv hi, mul_one]
    abel
end OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Contour ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
public structure GoodBox (F r : ℂ → ℂ) (S : Finset ℂ) (δ c a H : ℝ) : Prop where
  left : a ∈ Icc (1 / 2) (1 / 2 + δ)
  width : a < 2
  pos : 0 < H
  high : 32 ≤ c * H ^ 2
  interior (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H
  regular (z : ℂ) (hx : z.re ∈ Icc a 2) (hy : z.im ∈ Icc (-H) H) (hz : z ∉ S) :
    DifferentiableAt ℂ F z
  residue (z : ℂ) (hz : z ∈ S) :
    Tendsto (fun s => F s * (s - z)) (𝓝[≠] z) (𝓝 (r z))
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
open Complex (I)
variable {F r : ℂ → ℂ} {S : Finset ℂ} {δ c a H T t : ℝ}
private lemma GoodBox.eval (B : GoodBox F r S δ c a H) (v t : ℝ) :
    boundaryIntegral (fun z => F z * kernel v t z) a 2 (-H) H = ∑ z ∈ S, r z * kernel v t z := by
  apply residues
  · intro z hz
    exact Complex.mem_reProdIm.mpr (B.interior z hz)
  · intro z hz
    have hm := Complex.mem_reProdIm.mp hz.1
    rw [uIcc_of_le B.width.le, uIcc_of_le (by linarith [B.pos] : -H ≤ H)] at hm
    exact ((B.regular z hm.1 hm.2 hz.2).mul (differentiable_kernel _ _ z)).differentiableWithinAt
  · intro z hz
    refine ((B.residue z hz).mul
      ((differentiable_kernel _ _ z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    exact Eventually.of_forall fun s => mul_right_comm (F s) _ _
private lemma edge {p q : ℝ} (hpq : p ≤ q) (z : ℝ → ℂ) (d : ℂ)
    (hz : Continuous z)
    (hF : ∀ x ∈ Icc p q, DifferentiableAt ℂ F (z x))
    (hk : ∀ T t : ℝ, Window δ c T t → ∀ x ∈ Icc p q,
      ‖kernel (c * T) t (z x)‖ ≤ err δ T) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∫ x in p..q, F (z x) * kernel (c * T) t (z x)) / d‖ ≤ C * err δ T := by
  have hc : ContinuousOn (fun x => F (z x)) (Icc p q) :=
    fun x hx => ((hF x hx).continuousAt.comp hz.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M * |q - p| / ‖d‖, fun T t ht => ?_⟩
  rw [norm_div, div_mul_eq_mul_div, mul_right_comm M]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hpq] at hx
  have hx' := Ioc_subset_Icc_self hx
  rw [norm_mul]
  exact mul_le_mul (hM x hx') (hk T t ht x hx') (norm_nonneg _)
    ((norm_nonneg _).trans (hM x hx'))
private lemma GoodBox.bound_verticalEdge (B : GoodBox F r S δ c a H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖verticalEdge (fun z => F z * kernel (c * T) t z) a (-H) H‖ ≤ C * err δ T := by
  refine edge (by linarith [B.pos] : -H ≤ H) (xy a) _ (by unfold xy; fun_prop) ?_ ?_
  · intro y hy
    apply B.regular _ (by simp [B.width.le]) (by simpa)
    intro h
    simpa using (B.interior _ h).1.1
  · intro T t ht y _
    exact ht.left (by simpa using B.left)
private lemma GoodBox.bound_horizontalEdge (B : GoodBox F r S δ c a H) {y : ℝ} (hy : |y| = H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖horizontalEdge (fun z => F z * kernel (c * T) t z) y a 2‖ ≤ C * err δ T := by
  refine edge B.width.le (fun x => xy x y) _ (by unfold xy; fun_prop) ?_ ?_
  · intro x hx
    apply B.regular _ (by simpa) (by simpa using abs_le.mp hy.le)
    intro h
    exact hy.not_lt (abs_lt.mpr (by simpa using (B.interior _ h).2))
  · intro T t ht x hx
    refine (ht.high ?_ ?_).trans (mul_le_of_le_one_right (err_nonneg _ _) ?_)
    · simpa using (show x ∈ Icc (1 / 2) 2 from ⟨B.left.1.trans hx.1, hx.2⟩)
    · rw [xy_im, ← sq_abs, hy]
      exact B.high
    · rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
variable {w : Nat.Primes → ℝ}
private lemma AtTwo.bound_tails (h : AtTwo F w) (hp : 0 < H) (hH : 32 ≤ c * H ^ 2) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖vertical (fun z => F z * kernel (c * T) t z) -
        verticalEdge (fun z => F z * kernel (c * T) t z) 2 (-H) H‖ ≤ C * err δ T := by
  refine ⟨(∫ y in (Ioc (-H) H)ᶜ, massTwo w * Real.exp (-(1 / 2) * y ^ 2)) /
    ‖(2 * π : ℂ)‖, fun T t ht => ?_⟩
  unfold vertical verticalEdge xy
  simp only [Complex.ofReal_ofNat]
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl (measurableSet_Ioc (a := -H) (b := H))
      (h.integrable_vertical ht.var_pos t),
    ← sub_div, add_sub_cancel_left, norm_div, div_mul_eq_mul_div, ← integral_mul_const]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine norm_integral_le_of_norm_le
    (((integrable_exp_neg_mul_sq ?_).const_mul _).mul_const _).restrict ?_
  · norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with y hy
    have hy' : H ≤ |y| := le_of_not_gt (fun hlt =>
      hy (Ioo_subset_Ioc_self (abs_lt.mp hlt)))
    rw [norm_mul, mul_right_comm, mul_assoc]
    refine mul_le_mul (h.bound (by simp)) ?_ (norm_nonneg _) (massTwo_nonneg w)
    have hi : 32 ≤ c * y ^ 2 := hH.trans <|
      mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ hp.le hy' 2) ht.cpos.le
    simpa using ht.high (z := 2 + y * I) (by norm_num) (by simpa)
lemma GoodBox.shift (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∑ z ∈ S, r z * kernel (c * T) t z) -
        vertical (fun z => F z * kernel (c * T) t z)‖ ≤ C * err δ T := by
  obtain ⟨L, hL⟩ := B.bound_verticalEdge
  obtain ⟨P, hP⟩ := B.bound_horizontalEdge (abs_of_pos B.pos)
  obtain ⟨N, hN⟩ := B.bound_horizontalEdge ((abs_neg H).trans (abs_of_pos B.pos))
  obtain ⟨R, hR⟩ := h.bound_tails (δ := δ) B.pos B.high
  refine ⟨(R + L) + (N + P), fun T t ht => ?_⟩
  rw [← B.eval, boundaryIntegral, add_sub_right_comm, sub_right_comm, add_mul, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ?_ (hL T t ht)))
    ((norm_sub_le _ _).trans (add_le_add (hN T t ht) (hP T t ht))))
  rw [norm_sub_rev]
  exact hR T t ht
lemma GoodBox.lower (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t → ∀ s : Finset Nat.Primes,
      (∀ p ∉ s, δ * T / 20000 ≤ |Real.log p.val - t|) →
      ∑ z ∈ S, (r z * kernel (c * T) t z).re ≤
        (∑ p ∈ s, w p * density (c * T) (Real.log p.val - t)) + C * err δ T := by
  obtain ⟨C, hC⟩ := B.shift h
  refine ⟨massTwo w + C, fun T t ht s hs => ?_⟩
  have hreal := (Complex.re_le_norm _).trans (hC T t ht)
  rw [Complex.sub_re, Complex.re_sum, sub_le_iff_le_add'] at hreal
  rw [add_mul, ← add_assoc]
  exact hreal.trans (add_le_add_left (h.vertical_le ht.var_pos (err_nonneg _ _) s
    (fun p hp => ht.density_tail _ (hs p hp))) _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Smoothing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
private lemma integrate {w : Nat.Primes → ℝ} {r : ℂ → ℂ}
    {S : Finset ℂ} {s : Finset Nat.Primes} {v t E b : ℝ}
    (hb : 0 ≤ b)
    (h : ∀ y ∈ Icc 0 b,
      ∑ z ∈ S, (r z * kernel v (t + y) z).re ≤
        (∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) + E) :
    ∑ z ∈ S, (r z * intervalFactor b z * kernel v t z).re ≤
      (∑ p ∈ s, w p * weight b v (Real.log p.val - t)) + b * E := by
  have hi (z : ℂ) : IntervalIntegrable (fun y => (r z * kernel v (t + y) z).re)
      volume 0 b := Continuous.intervalIntegrable (by unfold kernel; fun_prop) _ _
  have hd (p : Nat.Primes) : IntervalIntegrable
      (fun y => w p * density v (Real.log p.val - (t + y))) volume 0 b :=
    Continuous.intervalIntegrable
      (continuous_const.mul ((continuous_density v).comp' (by fun_prop))) _ _
  have his : IntervalIntegrable (fun y => ∑ z ∈ S, (r z * kernel v (t + y) z).re)
      volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun z _ => hi z)
  have hds : IntervalIntegrable
      (fun y => ∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun p _ => hd p)
  have hx := intervalIntegral.integral_mono_on hb his (hds.add intervalIntegrable_const) h
  rw [intervalIntegral.integral_finsetSum (fun z _ => hi z),
    intervalIntegral.integral_add hds intervalIntegrable_const,
    intervalIntegral.integral_finsetSum (fun p _ => hd p)] at hx
  simp_rw [integral_residue_kernel] at hx
  simpa only [intervalIntegral.integral_const_mul, ← sub_sub, weight,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hx
private lemma finite_cutoff (t R : ℝ) :
    ∃ s : Finset Nat.Primes, ∀ p, p ∈ s ↔ |Real.log p.val - t| ≤ R := by
  have hfin : {p : Nat.Primes | |Real.log p.val - t| ≤ R}.Finite := by
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    refine (finite_Iic ⌈Real.exp (R + t)⌉₊).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    have h : Real.log p.val ≤ R + t := sub_le_iff_le_add.mp (abs_le.mp hp).2
    exact mem_Iic.mpr (by exact_mod_cast (Real.le_exp_of_log_le h).trans (Nat.le_ceil _))
  exact ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
private lemma absorb {δ : ℝ} (hδ : 0 < δ) (b C : ℝ) :
    ∀ᶠ T : ℝ in atTop, b * (C * err δ T) ≤ Real.exp ((-1 / 2 + 5 * δ) * T) := by
  have ht : Tendsto (fun T => Real.exp (2 * δ * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop (b * C))] with T hT
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hT (err_nonneg _ _)).trans ?_
  rw [err, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)
lemma GoodBox.smoothed {F r : ℂ → ℂ} {w : Nat.Primes → ℝ}
    {S : Finset ℂ} {δ c a H : ℝ}
    (B : GoodBox F r S δ c a H)
    (h : AtTwo F w)
    (hδ : 0 < δ) (hδ' : δ < 1 / 1000)
    (hc : 0 < c) (hc' : c ≤ δ ^ 2 / 10 ^ 12)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
      ∑ z ∈ S, (r z * intervalFactor b z * kernel (c * T) (T - u) z).re -
        Real.exp ((-1 / 2 + 5 * δ) * T) ≤
      ∑' p : Nat.Primes, w p * (if |Real.log p.val - T + u| ≤ R then
        weight b (c * T) (Real.log p.val - T + u) else 0) := by
  obtain ⟨C, hC⟩ := B.lower h
  filter_upwards [absorb hδ b C,
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (20000 * b))]
    with T hE hvar hbuf u R hu hR
  obtain ⟨s, hs⟩ := finite_cutoff (T - u) R
  simp only [id_eq] at hvar hbuf
  simp_rw [show ∀ x : ℝ, x - T + u = x - (T - u) by intro; ring]
  rw [tsum_eq_sum (s := s)]
  · simp_rw [← hs]
    apply sub_le_iff_le_add.mpr
    refine (integrate (s := s) (w := w) hb.le ?_).trans (add_le_add ?_ hE)
    · intro y hy
      have hw : Window δ c T (T - u + y) := by
        refine ⟨hδ, hδ', hc, hc', hvar, abs_le.mpr ?_⟩
        constructor <;> linarith [hy.1, hy.2, (abs_le.mp hu).1, (abs_le.mp hu).2]
      apply hC T _ hw
      intro p hp
      have hf : R < |Real.log p.val - (T - u)| := not_le.mp (mt (hs p).mpr hp)
      have ht := abs_sub_le (Real.log p.val) (T - u + y) (T - u)
      rw [add_sub_cancel_left, abs_of_nonneg hy.1] at ht
      linarith [hy.2]
    · exact Finset.sum_le_sum fun p hp => by rw [if_pos hp]
  · intro p hp
    rw [if_neg (mt (hs p).mpr hp), mul_zero]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter Set
open scoped Topology ComplexConjugate
variable {δ c : ℝ}
private lemma avoid {s : Set ℝ} (hs : s.Finite) {x y : ℝ} (hxy : x < y) :
    ∃ z ∈ Ioo x y, z ∉ s := by
  by_contra! h
  exact (Ioo_infinite hxy) (hs.subset h)
private lemma rectangle (s : Set ℂ) (ρ : ℂ)
    (hδ : 0 < δ) (hc : 0 < c)
    (hf : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 1 / 2 < z.re) → (K ∩ s).Finite) :
    ∃ a ∈ Ioo (1 / 2) (1 / 2 + δ), ∃ H > |ρ.im|, 32 ≤ c * H ^ 2 ∧
    ∃ S : Finset ℂ,
      (∀ z ∈ S, a < z.re ∧ |z.im| < H) ∧
      ∀ z, z ∈ S ↔ a ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ H ∧ z ∈ s := by
  obtain ⟨x, hx₁, hx₂⟩ := exists_between (show (1 : ℝ) / 2 < 1 / 2 + δ by linarith)
  let L := max |ρ.im| (Real.sqrt (32 / c))
  let K := (Icc x 1) ×ℂ (Icc (-(L + 1)) (L + 1))
  have hK := hf K (isCompact_Icc.reProdIm isCompact_Icc)
    (fun z hz => hx₁.trans_le (Complex.mem_reProdIm.mp hz).1.1)
  obtain ⟨a, ha, hn⟩ := avoid (hK.image Complex.re) hx₂
  obtain ⟨H, hH, hm⟩ := avoid (hK.image (fun z => |z.im|)) (show L < L + 1 by linarith)
  refine ⟨a, ⟨hx₁.trans ha.1, ha.2⟩, H, (le_max_left _ _).trans_lt hH.1, ?_, ?_⟩
  · rw [← div_le_iff₀' hc]
    calc
      _ = Real.sqrt (32 / c) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hH.1.le) _
  · let t := {z : ℂ | a ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ H ∧ z ∈ s}
    have hsub : t ⊆ K ∩ s := by
      rintro z ⟨hle, hlt, hy, hs⟩
      exact ⟨Complex.mem_reProdIm.mpr
        ⟨⟨ha.1.le.trans hle, hlt.le⟩, abs_le.mp (hy.trans hH.2.le)⟩, hs⟩
    have ht := hK.subset hsub
    refine ⟨ht.toFinset, ?_, fun _ => ht.mem_toFinset⟩
    intro z hz
    have hz' := ht.mem_toFinset.mp hz
    exact ⟨hz'.1.lt_of_ne (fun e => hn ⟨z, hsub hz', e.symm⟩),
      hz'.2.2.1.lt_of_ne (fun e => hm ⟨z, hsub hz', e⟩)⟩
private lemma exists_goodBox
    {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}
    (h : PrimeAnalytic w r d)
    (hδ : δ < 1 / 1000)
    {a H : ℝ} (ha : a ∈ Ioo (1 / 2) (1 / 2 + δ))
    (hH : 0 < H) (hhigh : 32 ≤ c * H ^ 2)
    {S : Finset ℂ}
    (hint : ∀ z ∈ S, z.re ∈ Ioo a 1 ∧ |z.im| < H)
    (hS : ∀ z : ℂ, a ≤ z.re → z.re < 1 → |z.im| ≤ H → r z ≠ 0 → z ∈ S) :
    ∃ F : ℂ → ℂ, AtTwo F w ∧ GoodBox F r (insert 1 S) δ c a H := by
  classical
  obtain ⟨F, han, hr⟩ := h.hasResidues
  have inside (z : ℂ) (hz : z ∈ insert 1 S) :
      z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simpa [hH] using (show a < 1 by linarith [ha.2])
    · exact ⟨⟨(hint z hz).1.1, (hint z hz).1.2.trans (by norm_num)⟩,
        abs_lt.mp (hint z hz).2⟩
  refine ⟨F, fun z hz => (hr z (by rw [hz]; norm_num)).2, Ioo_subset_Icc_self ha,
    by linarith [ha.2], hH, hhigh, inside, ?_, ?_⟩
  · intro z hx hy hz
    rw [Finset.mem_insert, not_or] at hz
    have hzero : r z = 0 := by
      rcases lt_trichotomy z.re 1 with lt | eq | gt
      · by_contra ne
        exact hz.2 (hS z hx.1 lt (abs_le.mpr hy) ne)
      · rw [h.boundary z eq, if_neg hz.1]
      · exact (hr z gt).1
    simpa [hzero] using (han z (ha.1.trans_le hx.1)).differentiableAt
  · intro z hz
    have hz' := ha.1.trans (inside z hz).1.1
    simpa only [mul_comm] using HasResidues.tendsto_residue (han z hz')
theorem explicit {G : Type} [Finite G]
    {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ}
    (h : ∀ g, PrimeAnalytic (w g) (r g) d) :
    Explicit w r := by
  classical
  intro δ hδ hδ' ρ hρ hρ' hρpole
  filter_upwards [Ioc_mem_nhdsGT (show 0 < δ ^ 2 / 10 ^ 12 by positivity)] with c hc
  let s := ⋃ g, Function.support (r g)
  have hf (K : Set ℂ) (hK : IsCompact K) (hRe : ∀ z ∈ K, 1 / 2 < z.re) :
      (K ∩ s).Finite := by
    rw [show K ∩ s = ⋃ g, K ∩ Function.support (r g) from inter_iUnion K _]
    exact finite_iUnion (fun g => (h g).hasResidues.finite hK hRe)
  obtain ⟨a, ha, H, hH, hhigh, S, hlo, hS⟩ := rectangle s ρ hδ hc.1 hf
  have hi (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 1 ∧ |z.im| < H :=
    ⟨⟨(hlo z hz).1, ((hS z).mp hz).2.1⟩, (hlo z hz).2⟩
  have hr (z : ℂ) (hz : z ∈ S) : ∃ g, r g z ≠ 0 :=
    mem_iUnion.mp ((hS z).mp hz).2.2.2
  refine ⟨S, (hS ρ).mpr ⟨by linarith [ha.2], hρ', hH.le, mem_iUnion.mpr hρpole⟩, ?_,
    fun z hz => ⟨ha.1.trans (hi z hz).1.1, (hi z hz).1.2⟩, hr, ?_⟩
  · intro z hz
    obtain ⟨g, hg⟩ := hr z hz
    refine (hS _).mpr ⟨(hi z hz).1.1.le, (hi z hz).1.2, by simpa using (hi z hz).2.le,
      mem_iUnion.mpr ⟨g, ?_⟩⟩
    rw [Function.mem_support, (h g).conj (ha.1.trans (hi z hz).1.1)]
    simpa
  intro b hb
  refine ⟨intervalFactor b, fun z hz => intervalFactor_ne_zero hb (hi z hz).1.2,
    fun z _ => intervalFactor_conj hb.le z, fun _ _ him => intervalFactor_pos hb him, ?_⟩
  choose F hF box using fun g =>
    exists_goodBox (h g) hδ' ha ((abs_nonneg _).trans_lt hH) hhigh hi
      (fun z hz hz' hy hn => (hS z).mpr ⟨hz, hz', hy, mem_iUnion.mpr ⟨g, hn⟩⟩)
  filter_upwards [
    eventually_all.mpr (fun g => (box g).smoothed (hF g) hδ hδ' hc.1 hc.2 hb),
    (tendsto_id.const_mul_atTop hc.1).eventually (eventually_ge_atTop 1)] with T hT hv
  refine ⟨weight b (c * T), weight_nonneg hb.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz hv b x y)).2,
    weight_periodic_sum hb.le (lt_of_lt_of_le zero_lt_one hv), ?_⟩
  intro g u R hu hR
  specialize hT g u R hu hR
  have h1 : (1 : ℂ) ∉ S := fun hn => (by simpa using (hi 1 hn).1.2)
  have lone : (r g 1 * intervalFactor b 1 * kernel (c * T) (T - u) 1).re =
      b * (r g 1).re := by simp [intervalFactor_one, kernel, mul_comm]
  rw [Finset.sum_insert h1, lone] at hT
  simpa only [kernel, Complex.ofReal_mul, Complex.ofReal_sub] using hT
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Pad ===
section
noncomputable section
open NumberField Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
section
public structure Pad (K : Type) [Field K] (Q h : ℝ) where
  G : Type
  H : Type
  [groupG : AddCommGroup G]
  [finiteG : Finite G]
  [finiteH : Finite H]
  red : 𝓞 K →+ G
  rep : G → 𝓞 K
  red_rep (g) : red (rep g) = g
  tag : 𝓞 K → H
  tag_inj {x y : 𝓞 K} {g g' : G}
    (hx : WidthLE x h) (hy : WidthLE y h)
    (e : tag (x - rep g) = tag (y - rep g')) :
    x - rep g = y - rep g'
  log_G : log (Nat.card G) ≤ Q ^ 6
  log_H : log (Nat.card H) ≤ log (Nat.card G) + 1 / Q ^ 496
  rep_width (g) : WidthLE (rep g) (h + 1000 * log Q)
  sub_width {x : 𝓞 K} (hx : WidthLE x h) (g) :
    WidthLE (x - rep g) (h + 1000 * log Q)
public noncomputable instance _inst_pad_g {K : Type} [Field K] {Q h : ℝ} (p : Pad K Q h) : AddCommGroup p.G := p.groupG
public noncomputable instance _inst_pad_fg {K : Type} [Field K] {Q h : ℝ} (p : Pad K Q h) : Finite p.G := p.finiteG
public noncomputable instance _inst_pad_fh {K : Type} [Field K] {Q h : ℝ} (p : Pad K Q h) : Finite p.H := p.finiteH
public instance {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h) : Nonempty P.H :=
  ⟨P.tag 0⟩
end
variable (K : Type) [Field K] [NumberField K]
private abbrev Idx := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
private abbrev coord := (RingOfIntegers.basis K).equivFun
private def reduce (L : ℕ) : 𝓞 K →+ (Idx K → ZMod L) where
  toFun x i := coord K x i
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp
variable {K}
private def repr {L : ℕ} (g : Idx K → ZMod L) : 𝓞 K :=
  (coord K).symm (fun i => (g i).val)
variable {L : ℕ} [NeZero L]
private lemma reduce_repr (g : Idx K → ZMod L) :
    reduce K L (repr g) = g := by
  ext i
  change (coord K (repr g) i : ZMod L) = _
  rw [repr, LinearEquiv.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
private lemma repr_width (g : Idx K → ZMod L) :
    WidthLE (repr g) (log L + widthCoordCost K) := by
  apply WidthLE.of_coord
  intro i
  rw [exp_log (Nat.cast_pos.mpr (NeZero.pos L)), ← Module.Basis.equivFun_apply]
  change |(coord K (repr g) i : ℝ)| ≤ _
  rw [repr, LinearEquiv.apply_symm_apply, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (g i).val_lt.le
private lemma tag_inj {h : ℝ} {M : ℕ} (hM : L + 2 * exp (h + widthCoordCost K) ≤ M)
    {x y : 𝓞 K} {g g' : Idx K → ZMod L}
    (hx : WidthLE x h) (hy : WidthLE y h)
    (e : reduce K M (x - repr g) = reduce K M (y - repr g')) :
    x - repr g = y - repr g' := by
  apply (coord K).injective
  ext i
  rw [← sub_eq_zero]
  apply Int.eq_zero_of_abs_lt_dvd (m := M)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun e i
  · have eval {z : 𝓞 K} (hz : WidthLE z h) :
        |(coord K z i : ℝ)| ≤ exp (h + widthCoordCost K) := by
      simpa [coord, Module.Basis.equivFun_apply] using hz.coord i
    rw [← Int.cast_lt (R := ℝ)]
    simp only [repr, map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply,
      Int.cast_abs, Int.cast_sub, Int.cast_natCast]
    have hv (z : ZMod L) : (z.val : ℝ) ∈ Set.Ico 0 (L : ℝ) :=
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr z.val_lt⟩
    obtain ⟨_, _⟩ := abs_le.mp (eval hx)
    obtain ⟨_, _⟩ := abs_le.mp (eval hy)
    obtain ⟨_, _⟩ := hv (g i)
    obtain ⟨_, _⟩ := hv (g' i)
    rw [abs_lt]
    constructor <;> linarith
private lemma lengths {Q C h : ℝ} (hQ : 1000 ≤ Q)
    (hC : 0 < C) (hCQ : C ≤ log Q) (hh : 0 ≤ h) :
    ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ L + 2 * exp (h + C) ≤ M ∧
      log L ≤ h + 499 * log Q ∧ log M - log L ≤ 1 / Q ^ 497 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  let t := exp (h + C)
  have t1 : 1 ≤ t := one_le_exp (by linarith)
  let L := ⌈3 * t * Q ^ 497⌉₊
  let M := ⌈L + 2 * t⌉₊
  have l : 0 < L := by unfold L; positivity
  have m : 0 < M := by unfold M; positivity
  have l' : 0 < (L : ℝ) := Nat.cast_pos.mpr l
  have m' : 0 < (M : ℝ) := Nat.cast_pos.mpr m
  refine ⟨L, M, l, m, Nat.le_ceil _, ?_, ?_⟩
  · rw [log_le_iff_le_exp l']
    calc
      (L : ℝ) ≤ 3 * t * Q ^ 497 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 4 * t * Q ^ 497 := by
        linarith only [one_le_mul_of_one_le_of_one_le t1 (one_le_pow₀ (n := 497) q1)]
      _ ≤ Q * t * Q ^ 497 := by gcongr; linarith
      _ = exp (log Q + (h + C) + (497 : ℕ) * log Q) := by
        rw [exp_add, exp_add, exp_nat_mul, exp_log q0]
      _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith)
  · rw [← log_div m'.ne' l'.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one l'.ne', div_le_div_iff₀ l' (by positivity), one_mul]
    have me : (M : ℝ) < L + 2 * t + 1 := Nat.ceil_lt_add_one (by positivity)
    calc
      _ ≤ 3 * t * Q ^ 497 := by gcongr; linarith
      _ ≤ L := Nat.le_ceil _
variable (K)
private lemma log_card (n : ℕ) :
    log (Nat.card (Idx K → ZMod n)) = Nat.card (Idx K) * log n := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.cast_pow, log_pow]
theorem pads_exist :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ {h}, 0 ≤ h → h ≤ Q ^ 4 → Nonempty (Pad K Q h) := by
  refine ⟨max 1000 (max (exp (widthCoordCost K)) (Nat.card (Idx K))), ?_⟩
  intro Q hQ h h0 h4
  obtain ⟨q, hw⟩ := max_le_iff.mp hQ
  obtain ⟨hc, hd⟩ := max_le_iff.mp hw
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  have qlog : 0 ≤ log Q := log_nonneg q1
  have q2 : log 2 ≤ log Q := log_le_log (by norm_num) (by linarith)
  have c := (le_log_iff_exp_le q0).mpr hc
  obtain ⟨L, M, hl, hm, hM, hL, hgap⟩ := lengths q (widthCoordCost_pos K) c h0
  have : NeZero L := ⟨hl.ne'⟩
  have : NeZero M := ⟨hm.ne'⟩
  refine ⟨{
    G := Idx K → ZMod L
    H := Idx K → ZMod M
    red := reduce K L
    rep := repr
    red_rep := reduce_repr
    tag := reduce K M
    tag_inj := tag_inj hM
    log_G := ?_
    log_H := ?_
    rep_width g := (repr_width g).mono (by linarith)
    sub_width := ?_
  }⟩
  · rw [log_card, pow_succ Q 5, pow_succ' Q 4, mul_comm _ (log L)]
    have : log Q ≤ Q ^ 4 :=
      (log_le_self q0.le).trans (le_self_pow₀ q1 (by decide))
    have lm : log L ≤ 500 * Q ^ 4 := by linarith
    exact mul_le_mul (lm.trans (by gcongr; linarith)) hd (by positivity) (by positivity)
  · rw [log_card, log_card, add_comm, ← sub_le_iff_le_add, ← mul_sub]
    calc
      _ ≤ Nat.card (Idx K) * (1 / Q ^ 497) := by gcongr
      _ ≤ Q * (1 / Q ^ 497) := by gcongr
      _ = 1 / Q ^ 496 := by field_simp
  · intro x hx g
    apply (hx.sub (repr_width g)).mono
    rw [← max_add_add_right, max_le_iff]
    constructor <;> linarith
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
public structure Params (q : ℕ) where
  k : ℕ
  B : ℝ
  q_ge : 2 ≤ q
  k_ge : 2 ≤ k
  k_pow : ∃ a : ℕ, k = q ^ a
  k_le : (k : ℝ) ≤ B
  q_bound : 100 * (q : ℝ) ≤ B
  B_ge : 10 ^ 4 ≤ B
namespace Params
variable {q : ℕ} (p : Params q)
theorem B_pos : 0 < p.B := lt_of_lt_of_le (by positivity) p.B_ge
theorem k_pos : 0 < p.k := lt_of_lt_of_le (by decide) p.k_ge
theorem q_le : (q : ℝ) ≤ p.B := by
  linarith [p.q_bound, show 0 ≤ (q : ℝ) by positivity]
public def chi : ℝ := (p.B ^ 12)⁻¹
public def T : ℝ := p.B ^ 120
public def U : ℝ := p.B ^ 130
public def g : ℝ := (p.B ^ 200)⁻¹
public def wf : ℝ := (p.B ^ 250)⁻¹
public def W : ℝ := p.B ^ 5000
public def eta : ℝ := (p.B ^ 2)⁻¹
public def c : ℝ := (p.B ^ 60)⁻¹
public def sigma : ℝ := (p.B ^ 45)⁻¹
public def zeta : ℝ := (p.B ^ 40)⁻¹
public def w0 : ℝ := (p.B ^ 15)⁻¹
public def kappa : ℝ := p.sigma / p.T
theorem chi_pos : 0 < p.chi := inv_pos.mpr (pow_pos p.B_pos _)
theorem T_pos : 0 < p.T := pow_pos p.B_pos _
theorem U_pos : 0 < p.U := pow_pos p.B_pos _
theorem g_pos : 0 < p.g := inv_pos.mpr (pow_pos p.B_pos _)
theorem wf_pos : 0 < p.wf := inv_pos.mpr (pow_pos p.B_pos _)
theorem W_pos : 0 < p.W := pow_pos p.B_pos _
theorem eta_pos : 0 < p.eta := inv_pos.mpr (pow_pos p.B_pos _)
theorem c_pos : 0 < p.c := inv_pos.mpr (pow_pos p.B_pos _)
theorem sigma_pos : 0 < p.sigma := inv_pos.mpr (pow_pos p.B_pos _)
theorem zeta_pos : 0 < p.zeta := inv_pos.mpr (pow_pos p.B_pos _)
theorem w0_pos : 0 < p.w0 := inv_pos.mpr (pow_pos p.B_pos _)
theorem kappa_pos : 0 < p.kappa := div_pos p.sigma_pos p.T_pos
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Sig ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
public abbrev Sig (n : ℕ) (E R : Type) := Fin n → E → R
variable {n : ℕ} {E R S : Type}
public def scramble (π : E → Equiv.Perm (Fin n)) (x : Sig n E R) : Sig n E R :=
  fun i e ↦ x ((π e).symm i) e
theorem scramble_apply (π : E → Equiv.Perm (Fin n)) (x : Sig n E R)
    (i : Fin n) (e : E) :
    scramble π x i e = x ((π e).symm i) e := rfl
variable [CommRing R] [CommRing S]
public def sigMap (f : R →+* S) : Sig n E R →+* Sig n E S :=
  (f.compLeft E).compLeft (Fin n)
@[simp]
theorem sigMap_apply (f : R →+* S) (x : Sig n E R) (i : Fin n) (e : E) :
    sigMap f x i e = f (x i e) := rfl
variable (π : E → Equiv.Perm (Fin n))
theorem sigMap_scramble (f : R →+* S) (x : Sig n E R) :
    sigMap f (scramble π x) = scramble π (sigMap f x) := rfl
variable (R) in
public def permEntry (i j : Fin n) : E → R :=
  fun e ↦ if j = (π e).symm i then 1 else 0
theorem scramble_apply_eq_sum (x : Sig n E R) (i : Fin n) :
    scramble π x i = ∑ j, permEntry R π i j * x j := by
  funext e
  simp [scramble, permEntry, ite_mul]
variable (R)
theorem sum_permEntry (i : Fin n) :
    ∑ j, permEntry R π i j = 1 := by
  funext e
  simp [permEntry]
theorem permEntry_inv (i j : Fin n) :
    permEntry R π⁻¹ i j = permEntry R π j i := by
  funext e
  change (if j = π e i then (1 : R) else 0) = if i = (π e).symm j then 1 else 0
  simp only [Equiv.eq_symm_apply]
  simp only [eq_comm]
theorem permEntry_mul (i j l : Fin n) :
    permEntry R π i j * permEntry R π i l =
      if j = l then permEntry R π i j else 0 := by
  funext e
  rw [ite_apply]
  by_cases h : j = (π e).symm i
  · simp [permEntry, h, eq_comm]
  · simp [permEntry, h]
variable {R}
variable (φ : (E → R) →+* S)
private theorem proj_row (x : Fin n → S) (i j : Fin n) :
    φ (permEntry R π i j) * ∑ l, φ (permEntry R π i l) * x l =
      φ (permEntry R π i j) * x j := by
  simp [Finset.mul_sum, ← mul_assoc, ← map_mul, permEntry_mul, apply_ite φ, ite_mul]
private theorem proj_col (x : Fin n → S) (i j : Fin n) :
    φ (permEntry R π⁻¹ i j) * ∑ l, φ (permEntry R π j l) * x l =
      φ (permEntry R π⁻¹ i j) * x i := by
  rw [permEntry_inv]
  exact proj_row π φ x j i
private theorem rows_inv (x : Fin n → S) (i : Fin n) :
    ∑ j, φ (permEntry R π⁻¹ i j) * ∑ l, φ (permEntry R π j l) * x l = x i := by
  simp_rw [proj_col π φ x]
  rw [← Finset.sum_mul, ← map_sum, sum_permEntry, map_one, one_mul]
private theorem rows_mul (x y : Fin n → S) (i : Fin n) :
    ∑ j, φ (permEntry R π i j) * (x j * y j) =
      (∑ j, φ (permEntry R π i j) * x j) * ∑ j, φ (permEntry R π i j) * y j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_right_comm, proj_row, mul_right_comm, mul_assoc]
public def scrambleOver (φ : (E → R) →+* S) (π : E → Equiv.Perm (Fin n)) :
    (Fin n → S) ≃+* (Fin n → S) where
  toFun x i := ∑ j, φ (permEntry R π i j) * x j
  invFun x i := ∑ j, φ (permEntry R π⁻¹ i j) * x j
  left_inv x := funext (rows_inv π φ x)
  right_inv x := by
    funext i
    simpa only [inv_inv] using rows_inv π⁻¹ φ x i
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_mul' x y := funext (rows_mul π φ x y)
theorem scrambleOver_apply (x : Fin n → S) (i : Fin n) :
    scrambleOver φ π x i = ∑ j, φ (permEntry R π i j) * x j := by rfl
theorem scrambleOver_inv :
    scrambleOver φ π⁻¹ = (scrambleOver φ π).symm :=
  RingEquiv.ext fun _ ↦ rfl
theorem map_scramble (x : Sig n E R) :
    φ.compLeft (Fin n) (scramble π x) =
      scrambleOver φ π (φ.compLeft (Fin n) x) := by
  funext i
  simp [scrambleOver_apply, scramble_apply_eq_sum]
public def lead : Sig n E (R × R) →+* Sig n E R :=
  sigMap (RingHom.fst R R)
public def full : Sig n E (R × R) →+* Sig n E R :=
  sigMap (RingHom.snd R R)
@[simp]
theorem lead_apply (x : Sig n E (R × R)) (i : Fin n) (e : E) :
    lead x i e = (x i e).1 := rfl
@[simp]
theorem full_apply (x : Sig n E (R × R)) (i : Fin n) (e : E) :
    full x i e = (x i e).2 := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Defs ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q : ℕ}
public structure Tangent (p : Params q) (ψ : ℝ → ℝ) where
  A : ℝ
  C : ℝ
  t0 : ℝ
  t0_mem : t0 ∈ Set.Icc (1 + p.eta) (q - p.eta)
  A_mem : A ∈ Set.Icc 0 1
  C_nonpos : C ≤ 0
  support : ∀ t ∈ Set.Icc 1 (q : ℝ), A * t + C ≤ ψ t
  gap : ∀ t ∈ Set.Icc 1 (q : ℝ), p.w0 ≤ |t - t0| → A * t + C + p.zeta ≤ ψ t
public def TangentCover (p : Params q) (ψ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 1 (q : ℝ), ψ t ≤ q) ∧
    ∃ S : Finset (Tangent p ψ),
      ∀ t ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta), ∃ l ∈ S, l.A * t + l.C = ψ t
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
variable {q : ℕ} (p : Params q)
private theorem exists_samples : ∃ s : Finset ℝ,
    (∀ a ∈ s, a ∈ Set.Icc 1 (q : ℝ)) ∧
    (∀ t ∈ Set.Icc 1 (q : ℝ), ∃ a ∈ s, |t - a| < p.w0 / 2) := by
  obtain ⟨s, hs, hfin, hcov⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := (q : ℝ))).finite_cover_balls
      (half_pos p.w0_pos)
  refine ⟨hfin.toFinset, fun a ha => hs (hfin.mem_toFinset.mp ha), fun t ht => ?_⟩
  obtain ⟨a, ha, hd⟩ := Set.mem_iUnion₂.mp (hcov ht)
  exact ⟨a, hfin.mem_toFinset.mpr ha, (Real.dist_eq t a) ▸ Metric.mem_ball.mp hd⟩
private def samples : Finset ℝ := p.exists_samples.choose
private theorem samples_sub {a : ℝ} (ha : a ∈ p.samples) : a ∈ Set.Icc 1 (q : ℝ) :=
  p.exists_samples.choose_spec.1 a ha
private theorem samples_cover {t : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) :
    ∃ a ∈ p.samples, |t - a| < p.w0 / 2 := p.exists_samples.choose_spec.2 t ht
private theorem samples_nonempty : p.samples.Nonempty := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast le_trans (by decide) p.q_ge
  obtain ⟨a, ha, -⟩ := p.samples_cover ⟨le_rfl, hq⟩
  exact ⟨a, ha⟩
private def slopeAt (a : ℝ) := 1 - 3 * q * p.eta + 2 * p.eta * a
private def intercept (a : ℝ) := -(p.eta * a ^ 2)
private def line (a t : ℝ) := p.slopeAt a * t + p.intercept a
public def psi (t : ℝ) := p.samples.sup' p.samples_nonempty (fun a => p.line a t)
theorem psi_isMax :
    ∃ (s : Finset ℝ) (h : s.Nonempty) (a b : ℝ → ℝ),
      ∀ t, p.psi t = s.sup' h (fun i => a i * t + b i) :=
  ⟨p.samples, p.samples_nonempty, p.slopeAt, p.intercept, fun _ => rfl⟩
private theorem line_le {a : ℝ} (ha : a ∈ p.samples) (t : ℝ) : p.line a t ≤ p.psi t :=
  Finset.le_sup' (fun a => p.line a t) ha
private theorem active (t : ℝ) : ∃ a ∈ p.samples, p.psi t = p.line a t :=
  Finset.exists_mem_eq_sup' p.samples_nonempty (fun a => p.line a t)
private theorem line_formula (a t : ℝ) :
    p.line a t = (1 - 3 * q * p.eta) * t + p.eta * (t ^ 2 - (t - a) ^ 2) := by
  unfold line slopeAt intercept
  ring
private theorem slope_base_nonneg : 0 ≤ 1 - 3 * q * p.eta := by
  apply sub_nonneg.mpr
  have hB := p.B_pos
  unfold eta
  field_simp
  nlinarith [p.B_ge, p.q_bound]
private theorem w0_small : p.w0 ≤ p.eta ∧ p.w0 ≤ 1 := by
  have hB : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
  exact ⟨inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hB (by decide)),
    inv_le_one_of_one_le₀ (one_le_pow₀ hB)⟩
private theorem slope_mem {a : ℝ} (ha : a ∈ p.samples) :
    p.slopeAt a ∈ Set.Icc 0 1 := by
  obtain ⟨ha0, haq⟩ := p.samples_sub ha
  unfold slopeAt
  constructor
  · exact add_nonneg p.slope_base_nonneg (by have := p.eta_pos; positivity)
  · have hη := p.eta_pos
    have h : 2 * a ≤ 3 * q := by linarith
    linear_combination p.eta * h
private theorem intercept_nonpos (a : ℝ) : p.intercept a ≤ 0 := by
  have hη := p.eta_pos
  exact neg_nonpos.mpr (by positivity)
theorem psi_upper {t : ℝ} (ht : 0 ≤ t) : p.psi t ≤ t := by
  obtain ⟨a, ha, eq⟩ := p.active t
  rw [eq]
  unfold line
  linear_combination t * (p.slope_mem ha).2 + p.intercept_nonpos a
theorem psi_lower {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) :
    (1 - 3 * q * p.eta) * t ≤ p.psi t := by
  obtain ⟨a, ha, hd⟩ := p.samples_cover ⟨ht, htq⟩
  apply le_trans _ (p.line_le ha t)
  rw [p.line_formula]
  apply le_add_of_nonneg_right
  apply mul_nonneg p.eta_pos.le
  apply sub_nonneg.mpr
  exact sq_le_sq.mpr (le_trans (by linarith [p.w0_small.2]) (le_abs_self t))
theorem psi_nonneg {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) : 0 ≤ p.psi t :=
  le_trans (mul_nonneg p.slope_base_nonneg (by positivity)) (p.psi_lower ht htq)
theorem psi_convex : ConvexOn ℝ Set.univ p.psi := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  obtain ⟨a, ha, eq⟩ := p.active (u * x + v * y)
  calc
    _ = _ := eq
    _ = u * p.line a x + v * p.line a y := by
      unfold line
      linear_combination -p.intercept a * huv
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (p.line_le ha _) hu)
      (mul_le_mul_of_nonneg_left (p.line_le ha _) hv)
theorem psi_lipschitz : LipschitzWith 1 p.psi := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have aux (x y : ℝ) : p.psi x - p.psi y ≤ |x - y| := by
    obtain ⟨a, ha, eq⟩ := p.active x
    rw [eq]
    calc
      _ ≤ p.line a x - p.line a y := sub_le_sub_left (p.line_le ha _) _
      _ = p.slopeAt a * (x - y) := by unfold line; ring
      _ ≤ 1 * |x - y| := (mul_le_mul_of_nonneg_left
        (le_abs_self _) (p.slope_mem ha).1).trans
        (mul_le_mul_of_nonneg_right (p.slope_mem ha).2 (abs_nonneg _))
      _ = _ := one_mul _
  exact abs_le.mpr ⟨by linarith [aux y x, abs_sub_comm x y], aux x y⟩
private theorem zeta_budget :
    p.zeta ≤ p.eta * (p.w0 ^ 2 - (p.w0 / 2) ^ 2) := by
  have hB := p.B_pos
  unfold zeta eta w0
  field_simp
  have : (2 : ℝ) ≤ p.B ^ 8 := by
    have h := p.B_ge
    exact le_trans (by linarith : (2 : ℝ) ≤ p.B)
      (le_self_pow₀ (by linarith) (by decide))
  linarith
private theorem gap {t a : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) (hd : p.w0 ≤ |t - a|) :
    p.line a t + p.zeta ≤ p.psi t := by
  obtain ⟨b, hb, hd'⟩ := p.samples_cover ht
  apply le_trans _ (p.line_le hb t)
  rw [line_formula, line_formula]
  have hη := p.eta_pos
  have h₁ := sq_le_sq.mpr (le_trans hd'.le (le_abs_self _))
  have h₂ := sq_le_sq.mpr (le_trans (abs_of_pos p.w0_pos).le hd)
  linear_combination p.zeta_budget + p.eta * h₁ + p.eta * h₂
theorem psi_cover : TangentCover p p.psi := by
  classical
  let s := p.samples.filter (· ∈ Set.Icc (1 + p.eta) (q - p.eta))
  let tan (a : s) : Tangent p p.psi :=
    have ha := (Finset.mem_filter.mp a.property).1
    { A := p.slopeAt a
      C := p.intercept a
      t0 := a
      t0_mem := (Finset.mem_filter.mp a.property).2
      A_mem := p.slope_mem ha
      C_nonpos := p.intercept_nonpos _
      support := fun t _ => p.line_le ha t
      gap := fun _ ht hd => p.gap ht hd }
  refine ⟨fun t ht => le_trans (p.psi_upper (by linarith [ht.1])) ht.2,
    s.attach.image tan, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨a, ha, eq⟩ := p.active t
  have hη := p.eta_pos
  have hd : |t - a| < p.w0 := by
    by_contra! h
    have ht : t ∈ Set.Icc 1 (q : ℝ) := ⟨by linarith, by linarith⟩
    linarith [p.gap ht h, p.zeta_pos]
  have has : a ∈ s := by
    obtain ⟨_, _⟩ := abs_lt.mp (hd.trans_le p.w0_small.1)
    exact Finset.mem_filter.mpr ⟨ha, by constructor <;> linarith⟩
  exact ⟨tan ⟨a, has⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), eq.symm⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks ===
section
noncomputable section
open Function
variable {σ τ R : Type*}
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
open MvPowerSeries
public def sumIndex : ((σ →₀ ℕ) × (τ →₀ ℕ)) ≃+ (σ ⊕ τ →₀ ℕ) where
  toEquiv := Finsupp.sumFinsuppEquivProdFinsupp.symm
  map_add' x y := by ext i; cases i <;> rfl
@[simp] lemma sumIndex_inl (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inl i) = x.1 i := rfl
@[simp] lemma sumIndex_inr (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inr i) = x.2 i := rfl
lemma sumIndex_zero (i : σ →₀ ℕ) (j : τ →₀ ℕ) : sumIndex (i, j) = 0 ↔ i = 0 ∧ j = 0 := by
  rw [EmbeddingLike.map_eq_zero_iff]
  simp
open Finset in
private lemma antidiag [DecidableEq σ] [DecidableEq τ] [AddCommMonoid R]
    (i : σ →₀ ℕ) (j : τ →₀ ℕ) (f : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) → R) :
    ∑ p ∈ antidiagonal (sumIndex (i, j)), f p =
      ∑ a ∈ antidiagonal i, ∑ b ∈ antidiagonal j,
        f (sumIndex (a.1, b.1), sumIndex (a.2, b.2)) := by
  symm; rw [← sum_product']
  refine sum_equiv ((Equiv.prodProdProdComm ..).trans
    (Equiv.prodCongr sumIndex.toEquiv sumIndex.toEquiv)) ?_ (fun _ _ ↦ rfl)
  simp [← map_add]
section
variable [CommSemiring R]
public def sumFn (f : MvPowerSeries (σ ⊕ τ) R) : MvPowerSeries σ (MvPowerSeries τ R) :=
  fun i j ↦ coeff (sumIndex (i, j)) f
public def sumEquiv : MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ R) where
  toFun := sumFn
  invFun g k := coeff (sumIndex.symm k).2 (coeff (sumIndex.symm k).1 g)
  left_inv f := by
    ext k
    change f (sumIndex (sumIndex.symm k)) = f k
    rw [sumIndex.apply_symm_apply]
  right_inv g := by
    ext i j
    change g (sumIndex.symm (sumIndex (i, j))).1 (sumIndex.symm (sumIndex (i, j))).2 = g i j
    rw [sumIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_mul' f g := by
    classical
    apply MvPowerSeries.ext; intro i
    apply MvPowerSeries.ext; intro j
    conv => rhs; rw [coeff_mul, map_sum]; simp only [coeff_mul]
    exact (coeff_mul (sumIndex (i, j)) f g).trans (antidiag ..)
  commutes' r := by
    classical
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    ext i j
    change coeff (sumIndex (i, j)) (C r) = coeff j (coeff i (C (C r)))
    simp only [coeff_C, sumIndex_zero]
    split_ifs <;> simp_all [coeff_C]
lemma ext_blocks {f g : MvPowerSeries σ (MvPowerSeries τ R)}
    (h : ∀ i j, coeff j (coeff i f) = coeff j (coeff i g)) : f = g :=
  ext (fun i ↦ ext (h i))
@[simp] lemma coeff_sumEquiv (f : MvPowerSeries (σ ⊕ τ) R) (i j) :
    coeff j (coeff i (sumEquiv f)) = coeff (sumIndex (i, j)) f := rfl
@[simp] lemma coeff_sumEquiv_symm (f : MvPowerSeries σ (MvPowerSeries τ R)) (i j) :
    coeff (sumIndex (i, j)) (sumEquiv.symm f) = coeff j (coeff i f) := by
  rw [← coeff_sumEquiv, AlgEquiv.apply_symm_apply]
@[simp] lemma sumEquiv_C (x : R) : sumEquiv (σ := σ) (τ := τ) (C x) = C (C x) := by
  simpa [MvPowerSeries.algebraMap_apply] using (sumEquiv (σ := σ) (τ := τ)).commutes x
@[simp] lemma sumEquiv_monomial (i : σ →₀ ℕ) (j : τ →₀ ℕ) (x : R) :
    sumEquiv (monomial (sumIndex (i, j)) x) = monomial i (monomial j x) := by
  classical
  apply ext_blocks; intro k l
  by_cases e : k = i <;> simp [coeff_monomial, e]
lemma sumIndex_single_left (i : σ) (k : ℕ) :
    sumIndex (Finsupp.single i k, (0 : τ →₀ ℕ)) = Finsupp.single (.inl i) k := by
  classical ext x; cases x <;> simp [Finsupp.single_apply]
lemma sumIndex_single_right (i : τ) (k : ℕ) :
    sumIndex ((0 : σ →₀ ℕ), Finsupp.single i k) = Finsupp.single (.inr i) k := by
  classical ext x; cases x <;> simp [Finsupp.single_apply]
@[simp] lemma sumEquiv_X_inl (i : σ) :
    sumEquiv (R := R) (τ := τ) (X (.inl i)) = X i := by
  rw [X, ← sumIndex_single_left, sumEquiv_monomial, X]
  change monomial _ (C 1) = _
  rw [map_one]
@[simp] lemma sumEquiv_X_inr (i : τ) :
    sumEquiv (R := R) (σ := σ) (X (.inr i)) = C (X i) := by
  rw [X, ← sumIndex_single_right, sumEquiv_monomial]
  rfl
@[simp] lemma renameEquiv_C (e : σ ≃ τ) (x : R) : renameEquiv R e (C x) = C x := rename_C ..
@[simp] lemma renameEquiv_X (e : σ ≃ τ) (i) : renameEquiv R e (X i) = X (e i) := rename_X ..
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Split ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
open MvPowerSeries
variable {σ τ R : Type*} [CommSemiring R]
public def sumEquivRight :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries τ (MvPowerSeries σ R) :=
  (renameEquiv R (Equiv.sumComm σ τ)).trans sumEquiv
lemma coeff_sumEquivRight (a : MvPowerSeries (σ ⊕ τ) R) (s t) :
    coeff s (coeff t (sumEquivRight a)) = coeff (sumIndex (s, t)) a := by
  rw [sumEquivRight, AlgEquiv.trans_apply, coeff_sumEquiv, renameEquiv_apply]
  let e := Equiv.sumComm σ τ
  have h : (sumIndex (s, t)).embDomain e.toEmbedding = sumIndex (t, s) := by
    rw [Finsupp.embDomain_eq_mapDomain]
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    refine (Finsupp.mapDomain_apply e.injective _ i).trans ?_
    cases i <;> rfl
  rw [← h]
  exact coeff_embDomain_rename e.toEmbedding _ _
@[simp] lemma sumEquivRight_X_inl (i : σ) :
    sumEquivRight (X (Sum.inl i) : MvPowerSeries (σ ⊕ τ) R) = C (X i) := by
  simp [sumEquivRight]
@[simp] lemma sumEquivRight_X_inr (j : τ) :
    sumEquivRight (X (Sum.inr j) : MvPowerSeries (σ ⊕ τ) R) = X j := by
  simp [sumEquivRight]
@[simp] lemma sumEquivRight_C (r : R) :
    sumEquivRight (C r : MvPowerSeries (σ ⊕ τ) R) = C (C r) := by
  simp [sumEquivRight]
private lemma map_inl (s : σ →₀ ℕ) :
    s.mapDomain Sum.inl = sumIndex (s, (0 : τ →₀ ℕ)) := by
  ext (i|i)
  · exact Finsupp.mapDomain_apply Sum.inl_injective _ i
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
@[simp] lemma sumEquivRight_rename_inl [Finite σ] (a : MvPowerSeries σ R) :
    sumEquivRight (τ := τ) (rename Sum.inl a) = C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_C]
  split
  · subst t
    rw [Finset.sum_eq_single s]
    · simp [map_inl]
    · simp [map_inl]
  · rw [map_zero]
    rw [Finset.sum_eq_zero]
    simp [map_inl]
    grind
private lemma map_inr (t : τ →₀ ℕ) :
    t.mapDomain Sum.inr = sumIndex ((0 : σ →₀ ℕ), t) := by
  ext (i|i)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  · exact Finsupp.mapDomain_apply Sum.inr_injective _ i
@[simp] lemma sumEquivRight_rename_inr [Finite τ] (a : MvPowerSeries τ R) :
    sumEquivRight (σ := σ) (rename Sum.inr a) = map C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_map, coeff_C]
  split
  · subst s
    rw [Finset.sum_eq_single t]
    · simp [map_inr]
    · simp [map_inr]
  · rw [Finset.sum_eq_zero]
    simp [map_inr]
    grind
lemma coeff_block_mul [Finite σ] [Finite τ] (s t)
    (a : MvPowerSeries σ R) (b : MvPowerSeries τ R) :
    coeff (sumIndex (s, t)) (rename Sum.inl a * rename Sum.inr b) =
      coeff s a * coeff t b := by
  rw [← coeff_sumEquivRight, map_mul, sumEquivRight_rename_inl,
    sumEquivRight_rename_inr, coeff_C_mul, coeff_map, coeff_mul_C]
end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Coeff ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
open MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
variable {I σ K : Type*}
section
variable [CommRing K] [Fintype I]
private lemma coeff_sum_X_pow (r : I →₀ ℕ) (n : ℕ) :
    coeff r ((∑ i : I, X i : MvPowerSeries I K) ^ n) =
      if r.degree = n then (r.multinomial : K) else 0 := by
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := K) r n
  rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum] at h
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
    apply_ite Nat.cast, Nat.cast_zero] at h
  exact h
private lemma coeff_share_pow (r : I →₀ ℕ) (d : ℕ) (z : K) :
    coeff r ((C z - ∑ i : I, X i) ^ d) =
      if r.degree ≤ d then
        (-1) ^ r.degree * r.multinomial * z ^ (d - r.degree) * d.choose r.degree
      else 0 := by
  rw [sub_eq_neg_add, add_pow, map_sum]
  have h (i : ℕ) :
      coeff r ((-(∑ i : I, (X i : MvPowerSeries I K))) ^ i *
        C z ^ (d - i) * (d.choose i : MvPowerSeries I K)) =
      if i = r.degree then
        (-1) ^ i * r.multinomial * z ^ (d - i) * d.choose i else 0 := by
    rw [neg_pow, show (-1 : MvPowerSeries I K) = C (-1) by simp, ← map_pow C, ← map_pow C,
      ← map_natCast C,
      coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_sum_X_pow]
    by_cases hi : i = r.degree <;> simp [hi, Eq.comm]
  simp_rw [h]
  simp
end
section
variable [Finite σ] [CommRing K]
lemma coeff_subst_mul_fresh (f : PowerSeries K) (x : MvPowerSeries σ K) (n : ℕ) :
    coeff (Finsupp.single () n) (sumEquivRight
      (PowerSeries.subst (rename Sum.inl x * X (Sum.inr ())) f)) =
      C ((PowerSeries.coeff n) f) * x ^ n := by
  classical
  have ha : PowerSeries.HasSubst (rename Sum.inl x * X (Sum.inr ())) := by
    simp [PowerSeries.HasSubst]
  ext s
  rw [coeff_sumEquivRight, PowerSeries.coeff_subst ha, finsum_eq_single _ n]
  · rw [← coeff_sumEquivRight, map_pow, map_mul, sumEquivRight_X_inr, sumEquivRight_rename_inl,
      mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, coeff_C_mul,
      smul_eq_mul]
  · intro j hj
    rw [← coeff_sumEquivRight, map_pow, map_mul, sumEquivRight_X_inr, sumEquivRight_rename_inl,
      mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow]
    simp [hj.symm]
private lemma coeff_mul_fresh_pow (f : MvPowerSeries Unit K) (m n : ℕ) :
    coeff (Finsupp.single () n) (f * X () ^ m) =
      if m ≤ n then coeff (Finsupp.single () (n - m)) f else 0 := by
  rw [X_pow_eq, coeff_mul_monomial]
  simp
end
variable [Fintype I] [Field K] [CharZero K]
private lemma exchange_scalar (q : K) (r : I →₀ ℕ) (d : ℕ) (hr : r.degree ≤ d) :
    q ^ d / d.factorial * ((-1) ^ r.degree * r.multinomial * d.choose r.degree) =
      (∏ i, (-q) ^ r i / (r i).factorial) *
        (q ^ (d - r.degree) / (d - r.degree).factorial) := by
  have hrfl : (d.choose r.degree : K) * (r.degree.factorial : K) *
      ((d - r.degree).factorial : K) = (d.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have ht : (∏ i, ((r i).factorial : K)) * (r.multinomial : K) =
      (r.degree.factorial : K) := by
    rw [Finsupp.degree_eq_sum, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    exact_mod_cast Nat.multinomial_spec Finset.univ (⇑r)
  have hq : q ^ d = q ^ r.degree * q ^ (d - r.degree) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have h (n : ℕ) : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hg : (∏ i, ((r i).factorial : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => h _
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, neg_pow, hq]
  field_simp [h]
  rw [← hrfl, ← ht]
  ring
theorem exchange_coeff [Finite σ]
    (x g : MvPowerSeries σ K) (q : K) (r : I →₀ ℕ) (d : ℕ) (s : σ →₀ ℕ) :
    (q ^ d / d.factorial) *
      coeff (sumIndex (s, r))
        (rename Sum.inl g * (rename Sum.inl x - ∑ i, X (Sum.inr i)) ^ d) =
    (∏ i, (-q) ^ r i / (r i).factorial) *
      coeff (sumIndex (s, Finsupp.single () d))
        (rename Sum.inl g *
          (PowerSeries.subst (rename Sum.inl x * X (Sum.inr ()))
            (PowerSeries.rescale q (PowerSeries.exp K)) *
          ∏ i, X (Sum.inr ()) ^ r i)) := by
  rw [← coeff_sumEquivRight, ← coeff_sumEquivRight]
  simp only [map_mul, map_sub, map_sum, map_prod, map_pow, sumEquivRight_rename_inl,
    sumEquivRight_X_inr]
  rw [coeff_C_mul, coeff_share_pow, coeff_C_mul, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, coeff_mul_fresh_pow, coeff_subst_mul_fresh,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  split
  · next hr =>
      rw [map_div₀, map_one, map_natCast, ← mul_div_assoc, mul_one]
      rw [← coeff_C_mul, ← coeff_C_mul]
      congr 1
      rw [mul_left_comm _ g, mul_left_comm (C (∏ _i, _)) g]
      congr 1
      rw [← mul_assoc (C (∏ _i, _)), ← map_mul, ← exchange_scalar _ _ _ hr]
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
      ring
  · simp
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Width ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open ProbabilityTheory
open scoped RealInnerProductSpace Classical
public noncomputable def W {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (S : Finset E) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian E)
  else 0
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.MeanWidth ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks
open scoped Pointwise RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {S T : Finset E}
theorem W_eq (h : S.Nonempty) : W S = meanWidth S h :=
  dif_pos h
@[simp] theorem W_empty : W (∅ : Finset E) = 0 :=
  dif_neg Finset.not_nonempty_empty
variable [BorelSpace E]
theorem W_triangle [DecidableEq E] (a b c : E) :
    W {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_triangle]
theorem W_pair [DecidableEq E] (a b : E) : W {a, b} = dist a b := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_pair]
@[simp] theorem W_singleton (a : E) : W {a} = 0 := by
  classical
  simpa using W_pair a a
theorem W_le_support (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ g, support S hs g ≤ support T ht g) : W S ≤ W T := by
  rw [W_eq hs, W_eq ht]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_support ..) (integrable_support ..) h) (Real.sqrt_nonneg _)
private theorem W_le (hs : S.Nonempty) (h : S ⊆ T) : W S ≤ W T :=
  W_le_support hs (hs.mono h) fun _ =>
    Finset.sup'_le _ _ fun _ hx => Finset.le_sup' _ (h hx)
theorem W_nonneg (S : Finset E) : 0 ≤ W S := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a, ha⟩
  · exact le_of_eq W_empty.symm
  · rw [← W_singleton a]
    exact W_le (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr ha)
theorem W_mono (h : S ⊆ T) : W S ≤ W T := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [W_empty]
    exact W_nonneg T
  · exact W_le hs h
variable [dec : DecidableEq E]
theorem W_add (hs : S.Nonempty) (ht : T.Nonempty) : W (S + T) = W S + W T := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.add ht), W_eq hs, W_eq ht]
  exact meanWidth_add ..
omit [BorelSpace E] in
theorem W_image_smul (S : Finset E) {a : ℝ} (ha : 0 ≤ a) :
    W (S.image (a • ·)) = a * W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  · rw [W_eq (hs.image _), W_eq hs]
    exact meanWidth_smul _ _ ha
theorem W_translate (S : Finset E) (a : E) : W (S.image (a + ·)) = W S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  rw [show S.image (a + ·) = {a} + S by
    ext; simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton, exists_eq_left],
    W_add (Finset.singleton_nonempty _) hs, W_singleton, zero_add]
omit [BorelSpace E] in
theorem W_union_of_subset (hs : S.Nonempty)
    (ht : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : W (S ∪ T) = W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.mono Finset.subset_union_left), W_eq hs]
  exact meanWidth_union_of_subset_convexHull _ ht
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.PrincipalDefs ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open IsDedekindDomain NumberField
public def HasPrincipalPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.IsPrincipal ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      Nat.Prime v.asIdeal.absNorm ∧ n < v.asIdeal.absNorm
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.RiemannReal ===
section
noncomputable section
open Complex Filter Set Asymptotics Topology MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {s : ℂ}
private def integrand (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) * (t - ⌊t⌋₊)
private def remainder (s : ℂ) := ∫ t in Ioi 1, integrand s t
private theorem regularity (hs : 0 < s.re) :
    IntegrableOn (integrand s) (Ioi 1) ∧ DifferentiableAt ℂ remainder s := by
  let f := (Ioi (1 : ℝ)).indicator (fun t ↦ (t : ℂ) - ⌊t⌋₊)
  have bound (t : ℝ) : ‖f t‖ ≤ 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · have h : 0 ≤ t - ⌊t⌋₊ := sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans ht.le))
      unfold f
      rw [indicator_of_mem ht, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_of_nonneg h]
      linarith [Nat.lt_floor_add_one t]
    · simp [f, ht]
  have hloc : LocallyIntegrableOn f (Ioi 0) volume := by
    have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioi
    exact ((locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa using bound t)).locallyIntegrableOn _
  have htop : f =O[atTop] fun t ↦ t ^ (-(0 : ℝ)) :=
    .of_bound 1 (Eventually.of_forall fun t ↦ by simpa using bound t)
  obtain ⟨b, hb⟩ := exists_lt (-s).re
  have hbot : f =O[𝓝[>] 0] fun t ↦ t ^ (-b) := by
    apply IsBigO.of_bound 0
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with t ht
    simp [f, ht.not_gt]
  have hi (z : ℂ) : (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1) • f t) =
      (Ioi (1 : ℝ)).indicator (integrand z) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [f, integrand, ht]
  constructor
  · have := mellinConvergent_of_isBigO_rpow hloc htop (by simpa) hbot hb
    rw [MellinConvergent, hi, integrableOn_indicator_iff measurableSet_Ioi] at this
    simpa using this
  · have heq : remainder = fun z ↦ mellin f (-z) := by
      funext z
      rw [mellin, hi, setIntegral_indicator measurableSet_Ioi]
      simp [remainder]
    rw [heq]
    exact (mellin_differentiableAt_of_isBigO_rpow hloc htop
      (by simpa) hbot hb).comp s differentiableAt_id.neg
private theorem formula_right (hs : 1 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have h : (-s).re < -1 := by simpa
  have hsum : riemannZeta s =
      s * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) - integrand s t := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs]
    · refine congrArg (s * ·) (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
      have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have ht'' : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * t := by
        rw [cpow_sub _ _ ht', cpow_one, div_mul_cancel₀ _ ht']
      rw [ht'', integrand, mul_sub, sub_sub_cancel, neg_add']
      simp [mul_comm]
    · simpa using isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop
  have hs' : s ≠ 1 := by rintro rfl; simp at hs
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt h zero_lt_one)
    (regularity (zero_lt_one.trans hs)).1, integral_Ioi_cpow_of_lt h zero_lt_one,
    ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq,
    riemannZeta_eq_inv_sub_mul hs', inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hs')] at hsum
  rw [hsum, remainder]
  field_simp
  ring
private theorem formula (hs : 0 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have ha : AnalyticOnNhd ℂ (fun z ↦ z * (1 + (1 - z) * remainder z)) {z | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
      (isOpen_lt continuous_const continuous_re)
    have := (regularity hz).2
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ differentiable_riemannZeta₁.analyticAt z) ha
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num)
    (eventually_one_lt_re.mono fun _ ↦ formula_right) hs
theorem riemannZeta_real_ne_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    riemannZeta x ≠ 0 := by
  let I := ∫ t in Ioi (1 : ℝ), t ^ (-x - 1) * (t - ⌊t⌋₊)
  have hI : 0 ≤ I := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 ≤ t := zero_le_one.trans ht.le
    exact mul_nonneg (Real.rpow_nonneg ht' _) (sub_nonneg.mpr (Nat.floor_le ht'))
  have heq : (I : ℂ) = remainder x := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [integrand, ofReal_cpow (zero_le_one.trans ht.le)]
  have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx'.ne
  rw [riemannZeta_eq_inv_sub_mul h1, formula hx, ← heq]
  apply mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h1))
  have hpos : 0 < x * (1 + (1 - x) * I) :=
    mul_pos hx (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hx'.le) hI))
  exact_mod_cast hpos.ne'
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Symmetry ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public def ReflectsZeros (g : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → g (1 - s) = 0
public def ExistsContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ g, IsContinuation K g ∧ ReflectsZeros g
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
noncomputable local instance _linst_92ea_primes_fact_1 : ∀ (p : Nat.Primes), Fact (Nat.Prime ↑p) := @_root_.OAI.NumberTheory.Transcendence.Arith.primes_fact
public abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
public instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
public instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
public instance : CharZero (closureAt p) := by cases p <;> infer_instance
public instance : CharZero (completedAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
public instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
public instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
public structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
public def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
public def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
public def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
public def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι : Type*} (l : Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
public def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
variable (K : Type*) [Field K] [CharZero K]
public structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
public instance : Preorder (Stage K) := Preorder.lift field
public instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]
public def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
public def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))
variable {K} {p : Option Nat.Primes}
lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
public def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
public def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))
lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
public class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  abv : P → AbsoluteValue K ℝ
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  mean : (P → ℝ) → ℝ
  light : (P → ℝ) → Prop
export System (abv IsArch mean)
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
public abbrev Light (f : P → ℝ) : Prop := System.light f
public def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0
public class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f
public structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g
public structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x
public structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x
public def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)
variable {ι : Type*}
public def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))
public def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a
public def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0
public def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)
public def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)
public def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})
public def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)
public def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }
public def dual (v : P) (g : V → ℝ) (f : V →ₗ[K] K) : ℝ :=
  ⨆ x, abv v (f x) / g x
public def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}
lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := if_pos h
lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := if_neg h
@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]
lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_neg (v : P) (a : ℝ) : arch v (-a) = - arch v a := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_sub (v : P) (a b : ℝ) : arch v (a - b) = arch v a - arch v b := by
  rw [sub_eq_add_neg, arch_add, arch_neg, ← sub_eq_add_neg]
lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]
lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)
export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)
section
variable [Laws P] {f g : P → ℝ}
lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)
lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h
lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg
lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf
lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)
lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)
lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩
lemma Light.max (hf : Light f) (hg : Light g) : Light fun v => max (f v) (g v) := by
  refine light_squeeze hf (hf.abs.add hg.abs) (fun _ => le_max_left ..) fun v => ?_
  exact max_le
    ((le_abs_self _).trans <| le_add_of_nonneg_right (abs_nonneg _))
    ((le_abs_self _).trans <| le_add_of_nonneg_left (abs_nonneg _))
lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)
lemma mean_nonneg (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean f :=
  mean_zero.symm.trans_le (mean_mono light_zero hf h)
lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf
lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]
end
public structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m
theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩
section
variable [Laws P] {f g : P → ℝ} {a b : ℝ}
theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h
theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩
theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩
theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩
theorem HasMean.neg (hf : HasMean f a) : HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg, by rw [mean_neg hf.light, hf.eq]⟩
theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩
theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))
lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light
lemma mean_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) :
    mean (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, mean (f i) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).eq
lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
end
theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v
theorem isSeminorm_zero (v : P) : IsSeminorm v (fun _ : V => 0) where
  nonneg _ := le_rfl
  add_le := by simp
  smul := by simp
  nonarch _ _ _ := le_max_left ..
variable {v : P}
namespace IsSeminorm
variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg
theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0
theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x
theorem sub_le (x y : V) : g (x - y) ≤ g x + g y := by
  simpa only [sub_eq_add_neg, hg.map_neg] using hg.add_le x (-y)
theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _
theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc
theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)
theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h
theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)
end IsSeminorm
theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc
theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)
theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩
theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)
theorem submodule (S : Submodule K V) : IsGauge v (fun x : S => g x) :=
  hg.comp S.subtype_injective
theorem of_le {h : V → ℝ} (hh : IsSeminorm v h) (C : ℝ)
    (hC : ∀ x, g x ≤ C * h x) : IsGauge v h := by
  refine ⟨hh, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp f
  refine ⟨exp c * C, fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le
theorem scale {c : ℝ} (hc : 0 < c) : IsGauge v (fun x => c * g x) :=
  hg.of_le (hg.toIsSeminorm.scale hc.le) (c⁻¹) (fun _ => (inv_mul_cancel_left₀ hc.ne' _).symm.le)
end IsGauge
namespace Good
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩
theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x
theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx
theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero
theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)
theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective
variable [Laws P]
theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩
theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩
theorem of_compare {h : P → V → ℝ} (hs : ∀ v, IsSeminorm v (h v))
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v x ≤ exp (E v) * h v x)
    (hf : ∀ v x, h v x ≤ exp (F v) * g v x) : Good h := by
  refine ⟨hs, fun x => ?_, fun f => ?_⟩
  · obtain ⟨A, hA, ha⟩ := hg.upper x
    refine ⟨_, hF.add hA, fun v => (hf _ _).trans ?_⟩
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
  · obtain ⟨A, hA, ha⟩ := hg.lower f
    refine ⟨_, hA.add hE, fun v x => (ha _ _).trans ?_⟩
    rw [exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le
theorem scale {E : P → ℝ} (hE : Light E) :
    Good (fun v x => exp (E v) * g v x) := by
  refine hg.of_compare (fun v => (hg.seminorm v).scale (exp_pos _).le) hE.neg hE
    (fun v x => ?_) (fun _ _ => le_rfl)
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x
theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean
theorem height_zero : height g 0 = 0 := by simp [height, hg.map_zero, mean_zero]
theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)
theorem height_le {x : V} (hx : x ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))
theorem neg_le_height {x : V} {a : K} (ha : a ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x := by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))
end Good
theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc
omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i
theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)
theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i
theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)
theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩
theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩
theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)
theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc
theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _
theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies
theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies
@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x
theorem le_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) (x : V) (i : ι) :
    abv v (f x i) ≤ test v f x := le_sup v (f x) i
theorem test_le {f : V →ₗ[K] (ι → K)} {x : V} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, abv v (f x i) ≤ c) : test v f x ≤ c :=
  sup_le hc h
theorem test_nonneg (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : 0 ≤ test v f x :=
  sup_nonneg v (f x)
theorem isSeminorm_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) :
    IsSeminorm v (test v f) :=
  (isGauge_sup v).toIsSeminorm.comp f
theorem isGauge_test [Finite ι] (v : P) {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : IsGauge v (test v f) :=
  (isGauge_sup v).comp hf
theorem good_test [Laws P] [Finite ι] {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : Good (fun v : P => test v f) :=
  good_sup.comp hf
theorem height_sup_nonneg [Laws P] [Finite ι] (x : ι → K) :
    0 ≤ height (sup (P := P)) x := by
  by_cases hx : x = 0
  · rw [hx, good_sup.height_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  have := (good_sup (P := P)).neg_le_height (x := x) hi light_zero
    (fun v => by simpa using le_sup v x i)
  simpa [mean_zero] using this
theorem height_test_nonneg [Laws P] [Finite ι] (f : V →ₗ[K] (ι → K)) (x : V) :
    0 ≤ height (fun v : P => test v f) x :=
  height_sup_nonneg (f x)
theorem isGauge_repr [Finite ι] (v : P) (b : Basis ι K V) :
    IsGauge v (fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (isGauge_sup v).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]
theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)
theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))
theorem isGauge_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) (c : ℝ) (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) : IsGauge v g :=
  (isGauge_repr v b).of_le hg (exp c) fun x =>
    sup_le (mul_nonneg (exp_pos _).le (hg.nonneg _)) (h x)
theorem good_of_basis [Laws P] [Finite ι] {g : P → V → ℝ}
    (hg : ∀ v, IsSeminorm v (g v)) (b : Basis ι K V)
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v i, g v (b i) ≤ exp (E v))
    (hf : ∀ v x i, abv v (b.repr x i) ≤ exp (F v) * g v x) : Good g :=
  (good_repr b).of_compare hg hF ((light_arch _).add hE)
    (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
    (fun v x => (hg v).le_repr b (he v) x)
theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩
theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord
theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord
theorem IsSeminorm.compare_basis [Finite ι]
    {g h : V → ℝ} (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    (b : Basis ι K V) {c d : ℝ} (hc : ∀ i, g (b i) ≤ exp c)
    (hd : ∀ x i, abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x := by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le
theorem IsGauge.bound_map [FiniteDimensional K V]
    {g : V → ℝ} {h : W → ℝ} (hg : IsGauge v g) (hh : IsSeminorm v h) (f : V →ₗ[K] W) :
    ∃ c : ℝ, ∀ x, h (f x) ≤ exp c * g x := by
  let b := Module.finBasis K V
  obtain ⟨c, hc⟩ := exists_exp_upper (fun i => h (f (b i)))
  obtain ⟨d, hd⟩ := hg.lower_basis b
  exact ⟨_, (hh.comp f).compare_basis hg.toIsSeminorm b hc hd⟩
theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) (f : V →ₗ[K] W) :
    ∃ E, Light E ∧ ∀ v x, h v (f x) ≤ exp (E v) * g v x := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, he⟩ := hh.upper_finite (fun i => f (b i))
  obtain ⟨F, hF, hf⟩ := hg.lower_basis b
  exact ⟨_, ((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Det ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}
public def evalMatrix {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) : Matrix ι κ L :=
  Matrix.of fun i j => f i (x j)
@[simp]
theorem evalMatrix_apply {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) (i j) :
    evalMatrix f x i j = f i (x j) := rfl
theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]
section
variable {L : Type*} [Field L] [Algebra K L]
omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]
theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl
private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)
variable {α : AbsoluteValue L ℝ}
theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1
theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))
end
theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h
theorem exists_frame (v : P) (g : V → ℝ) (b : Basis ι K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, frameCost v g b a ≤ logDet v g b + ε := by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)
theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero
section
variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}
theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H
theorem tests_le_logDet (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (tests_le_frameCost hα f w hf b hd)
theorem det_tests_le (hα : IsSeminorm v α) (f : ι → V →ₗ[K] L)
    (hf : ∀ x i, α (f i x) ≤ g x) (b : Basis ι K V) :
    α (evalMatrix f b).det ≤
      exp (logDet v g b + finrank K V * arch v (log (finrank K V))) := by
  by_cases hd : (evalMatrix f b).det = 0
  · rw [hd, map_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (α.pos hd), ← sub_le_iff_le_add]
  simpa using tests_le_logDet (g := g) hα f (fun _ => 0) (by simpa) b hd
end
section
variable {g : V → ℝ}
theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a
theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)
theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H
@[simp]
theorem frameCost_self (v : P) (g : V → ℝ) (b : Basis ι K V) :
    frameCost v g b b = ∑ i, log (g (b i)) := by simp [frameCost, Basis.det_self]
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩
theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a
theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..
theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)
theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)
end IsGauge
end
section
variable (v : P) (g : V → ℝ) (h : W → ℝ)
theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring
theorem frameCost_map (f : V ≃ₗ[K] W) (b a : Basis ι K V) :
    frameCost v h (b.map f) (a.map f) = frameCost v (fun x => h (f x)) b a := by
  unfold frameCost
  rw [Basis.det_map, show f.symm ∘ (a.map f) = ⇑a from funext (by simp)]
  simp
theorem logDet_map (f : V ≃ₗ[K] W) (b : Basis ι K V) :
    logDet v h (b.map f) = logDet v (fun x => h (f x)) b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.map f) :=
    fun a => ⟨a.map f.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_map v h f b)
variable [Fintype κ] [DecidableEq κ]
theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp
theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)
end
theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)
section
variable {g h : V → ℝ}
lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem logDet_le_add (c : ℝ) (hle : ∀ x, g x ≤ exp c * h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c := by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf
theorem logDet_mono (hle : ∀ x, g x ≤ h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b := by
  simpa using hg.logDet_le_add (h := h) 0 (by simpa) b
theorem logDet_scale (c : ℝ) (b : Basis ι K V) :
    logDet v (fun x => exp c * g x) b = logDet v g b + finrank K V * c := by
  apply le_antisymm
  · exact (hg.scale (exp_pos _)).logDet_le_add c (fun _ => le_rfl) b
  · rw [← le_sub_iff_add_le, sub_eq_add_neg, ← mul_neg]
    exact hg.logDet_le_add _ (fun _ => by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]) b
end IsGauge
end
namespace Good
variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg
theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b
theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dif_pos this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]
theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩
omit [DecidableEq ι] in
theorem cost_le_sum_height (b : Basis ι K V) : cost g ≤ ∑ i, height g (b i) :=
  (hg.hasMean_logDet b).le (hasMean_sum (fun i _ => hg.hasMean_height (b i)))
    (fun v => (hg.isGauge v).logDet_le_sum b)
variable [FiniteDimensional K V]
theorem cost_le_add (hh : Good h) {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v x ≤ exp (E v) * h v x) : cost g ≤ cost h + finrank K V * mean E :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    ((hh.hasMean_logDet (Module.finBasis K V)).add (hE.hasMean.const_mul _))
    (fun v => (hg.isGauge v).logDet_le_add _ (hle v) _)
theorem cost_mono (hh : Good h) (hle : ∀ v x, g v x ≤ h v x) : cost g ≤ cost h :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    (hh.hasMean_logDet (Module.finBasis K V)) (fun v => (hg.isGauge v).logDet_mono (hle v) _)
theorem cost_scale {E : P → ℝ} (hE : Light E) :
    cost (fun v x => exp (E v) * g v x) = cost g + finrank K V * mean E := by
  let b := Module.finBasis K V
  rw [(hg.scale hE).cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_scale (E v) b]
  exact ((hg.hasMean_logDet b).add (hE.hasMean.const_mul _)).eq
theorem cost_equiv (f : W ≃ₗ[K] V) :
    cost (fun v x => g v (f x)) = cost g := by
  have := f.symm.finiteDimensional
  let b := Module.finBasis K W
  have h : Good (fun v x => g v (f x)) := hg.comp (f := f.toLinearMap) f.injective
  rw [h.cost_eq b, hg.cost_eq (b.map f)]
  simp_rw [logDet_map]
theorem cost_le_of_equiv {h : P → W → ℝ} (hh : Good h) (f : W ≃ₗ[K] V)
    {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v (f x) ≤ exp (E v) * h v x) :
    cost g ≤ cost h + finrank K V * mean E := by
  rw [← hg.cost_equiv f, ← f.finrank_eq]
  have := f.symm.finiteDimensional
  exact (hg.comp (f := f.toLinearMap) f.injective).cost_le_add hh hE hle
theorem cost_eq_of_equiv {h : P → W → ℝ} (f : W ≃ₗ[K] V)
    (heq : ∀ v x, g v (f x) = h v x) : cost g = cost h := by
  rw [← hg.cost_equiv f, show (fun v x => g v (f x)) = h from funext fun v => funext (heq v)]
end Good
theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]
theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]
theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring
theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl
theorem cost_abv [Laws P] : cost (fun v : P => abv v) = 0 :=
  (good_abv.cost_line (by simp) (one_ne_zero (α := K))).trans (product_formula 1)
theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)
theorem le_logDet_sup (v : P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι) := by
  have h (x : ι → K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x := by
    rw [Pi.basisFun_repr, exp_zero, one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi, zero_add] using le_logDet_of_repr_const _ 0 h
omit [Fintype ι] [DecidableEq ι] in
theorem cost_sup_le_zero [Finite ι] [Laws P] :
    cost (sup (P := P) (ι := ι)) ≤ 0 := by
  cases nonempty_fintype ι
  exact (good_sup.hasMean_logDet _).le hasMean_zero logDet_sup_le_zero
omit [DecidableEq ι] in
theorem le_cost_sup [Laws P] :
    - (Fintype.card ι * log (Fintype.card ι)) ≤ cost (sup (P := P) (ι := ι)) :=
  ((hasMean_arch _).const_mul _).neg.le (good_sup.hasMean_logDet _) le_logDet_sup
open Function (update)
theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]
theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩
theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))
theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e
public def Auerbach (v : P) (g : V → ℝ) (a : Basis ι K V) (ε : ℝ) : Prop :=
  ∀ x i, abv v (a.repr x i) * g (a i) ≤ exp ε * g x
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem auerbach {b a : Basis ι K V} {ε : ℝ}
    (h : frameCost v g b a ≤ logDet v g b + ε) :
    Auerbach v g a ε := by
  intro x i
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  by_cases hd : a.repr x i = 0
  · rw [hd, map_zero, zero_mul]
    exact mul_nonneg (exp_pos _).le (hg.nonneg _)
  obtain ⟨a', -, e⟩ := frame_update v g b a hd
  have h' := hg.logDet_le_frameCost b a'
  suffices log (abv v (a.repr x i)) + log (g (a i)) ≤ ε + log (g x) by
    rwa [← exp_le_exp, exp_add, exp_add, exp_log ((abv v).pos hd),
      exp_log (hg.pos (a.ne_zero _)), exp_log (hg.pos hx)] at this
  rw [e] at h'
  linear_combination h + h'
theorem exists_auerbach [FiniteDimensional K V] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin (finrank K V)) K V, Auerbach v g a ε := by
  obtain ⟨a, ha⟩ := exists_frame v g (Module.finBasis K V) hε
  exact ⟨a, hg.auerbach ha⟩
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl
end IsGauge
omit [Fintype ι] [DecidableEq ι] in
theorem Auerbach.repr_le {g : V → ℝ} {a : Basis ι K V} {ε : ℝ}
    (h : Auerbach v g a ε) (hg : IsGauge v g) (x i) :
    abv v (a.repr x i) ≤ exp (ε - log (g (a i))) * g x := by
  rw [exp_sub, exp_log (hg.pos (a.ne_zero _)), div_mul_eq_mul_div,
    le_div_iff₀ (hg.pos (a.ne_zero _))]
  exact h x i
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Operations ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}
open Function (Surjective)
section
variable {p : V →ₗ[K] W} {g : V → ℝ}
theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))
theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)
namespace IsSeminorm
variable (hg : IsSeminorm v g)
include hg
theorem quotient_le (p : V →ₗ[K] W) (x) : quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩
theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))
end IsSeminorm
theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x
theorem IsGauge.exists_lift (hg : IsGauge v g) (hp : Surjective p)
    (y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, hg.map_zero, (hg.quotient hp).map_zero, mul_zero]⟩
  obtain ⟨x, hpx, hx⟩ := exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x, hpx, hx.le⟩
theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x
end
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
private theorem ratio_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) (x) : abv v (f x) / g x ≤ C := by
  by_cases hx : x = 0
  · simp [hx, hC]
  exact (div_le_iff₀ (hg.pos hx)).mpr (h x)
private theorem ratio_bdd (f : V →ₗ[K] K) :
    BddAbove (Set.range fun x => abv v (f x) / g x) := by
  obtain ⟨c, hc⟩ := hg.bound_exp f
  exact ⟨exp c, by rintro _ ⟨x, rfl⟩; exact hg.ratio_le (exp_pos _).le hc x⟩
theorem dual_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) : dual v g f ≤ C :=
  ciSup_le (hg.ratio_le hC h)
theorem apply_le_dual (f : V →ₗ[K] K) (x) :
    abv v (f x) ≤ dual v g f * g x := by
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  exact (div_le_iff₀ (hg.pos hx)).mp (le_ciSup (hg.ratio_bdd f) x)
theorem dual_seminorm : IsSeminorm v (dual v g) := by
  refine isSeminorm_iSup (fun x => ?_) hg.ratio_bdd
  simp_rw [div_eq_inv_mul]
  exact ((isSeminorm_abv v).comp (Module.Dual.eval K V x)).scale
    (inv_nonneg.mpr (hg.nonneg _))
theorem dual_nonneg (f) : 0 ≤ dual v g f := hg.dual_seminorm.nonneg f
theorem dual [FiniteDimensional K V] : IsGauge v (dual v g) := by
  refine ⟨hg.dual_seminorm, fun f => ?_⟩
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
  exact ⟨g x, fun l => (hg.apply_le_dual l x).trans_eq (mul_comm ..)⟩
end IsGauge
theorem Good.dual [FiniteDimensional K V] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => dual v (g v)) := by
  refine ⟨fun v => (hg.isGauge v).dual_seminorm, fun l => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.lower l
    exact ⟨E, hE, fun v => (hg.isGauge v).dual_le (exp_pos _).le (h v)⟩
  · obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
    obtain ⟨E, hE, h⟩ := hg.upper x
    refine ⟨E, hE, fun v l => ((hg.isGauge v).apply_le_dual l x).trans ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h v) ((hg.isGauge v).dual_nonneg _)
section
variable {g : V → ℝ} {h : W → ℝ}
private abbrev Candidates (v : P) (g : V → ℝ) (h : W → ℝ) :=
  {r : V ⊗[K] W → ℝ // IsSeminorm v r ∧ ∀ x y, r (x ⊗ₜ y) ≤ g x * h y}
private lemma tensor_eq : tensor v g h = fun z => ⨆ r : Candidates v g h, r.val z := by
  funext z
  unfold tensor iSup
  congr 1
  ext a
  constructor
  · rintro ⟨r, h₁, h₂, ha⟩; exact ⟨⟨r,h₁,h₂⟩, ha⟩
  · rintro ⟨⟨r,h₁,h₂⟩, ha⟩; exact ⟨r,h₁,h₂,ha⟩
private lemma tensor_bdd (z : V ⊗[K] W) :
    BddAbove (Set.range (fun r : Candidates v g h => r.val z)) := by
  induction z with
  | zero => exact ⟨0, by rintro _ ⟨r, rfl⟩; exact r.2.1.map_zero.le⟩
  | tmul x y => exact ⟨g x * h y, by rintro _ ⟨r, rfl⟩; exact r.2.2 ..⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (r.2.1.add_le ..).trans (add_le_add (ha ⟨r,rfl⟩) (hb ⟨r,rfl⟩))
theorem isSeminorm_tensor (v : P) (g : V → ℝ) (h : W → ℝ) : IsSeminorm v (tensor v g h) := by
  rw [tensor_eq]
  exact isSeminorm_iSup (fun r => r.2.1) tensor_bdd
theorem tensor_nonneg (v : P) (g : V → ℝ) (h : W → ℝ) (z) :
    0 ≤ tensor v g h z :=
  (isSeminorm_tensor v g h).nonneg _
namespace IsSeminorm
theorem tensor_tmul_le (hg : IsSeminorm v g) (hh : IsSeminorm v h) (x y) :
    tensor v g h (x ⊗ₜ y) ≤ g x * h y := by
  rw [tensor_eq]
  exact Real.iSup_le (fun r => r.2.2 ..) (mul_nonneg (hg.nonneg _) (hh.nonneg _))
theorem le_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    (hb : ∀ x y, r (x ⊗ₜ y) ≤ g x * h y) (z) :
    r z ≤ tensor v g h z := by
  rw [tensor_eq]
  exact le_ciSup (tensor_bdd _) ⟨r,hr,hb⟩
theorem le_mul_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x y, r (x ⊗ₜ y) ≤ C * (g x * h y)) (z) :
    r z ≤ C * tensor v g h z := by
  rcases hC.eq_or_lt with rfl | hC
  · simp only [zero_mul] at hb ⊢
    induction z with
    | zero => simp [hr.map_zero]
    | tmul x y => exact hb ..
    | add x y hx hy => exact (hr.add_le ..).trans (add_nonpos hx hy)
  rw [← inv_mul_le_iff₀ hC]
  exact (hr.scale (inv_pos.mpr hC).le).le_tensor
    (fun x y => (inv_mul_le_iff₀ hC).mpr (hb x y)) z
theorem map_le_mul_tensor
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V ⊗[K] W →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (x ⊗ₜ y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v g h z :=
  (hr.comp f).le_mul_tensor hC hf z
variable {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
theorem tensor_map_le {g' : V' → ℝ} {h' : W' → ℝ}
    (hg' : IsSeminorm v g') (hh' : IsSeminorm v h')
    {f : V →ₗ[K] V'} {l : W →ₗ[K] W'} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ x, g' (f x) ≤ C * g x)
    (hl : ∀ y, h' (l y) ≤ D * h y) (z) :
    tensor v g' h' (TensorProduct.map f l z) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_tensor ..).map_le_mul_tensor _ (mul_nonneg hC hD) (fun x y => ?_) z
  rw [TensorProduct.map_tmul, mul_mul_mul_comm C D]
  exact (hg'.tensor_tmul_le hh' ..).trans
    (mul_le_mul (hf _) (hl _) (hh'.nonneg _) ((hg'.nonneg _).trans (hf _)))
end IsSeminorm
variable {ι κ : Type*}
theorem tensor_repr_le (b : Basis ι K V) (c : Basis κ K W)
    {i : ι} {j : κ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ x, abv v (b.repr x i) ≤ C * g x)
    (hc : ∀ y, abv v (c.repr y j) ≤ D * h y) (z) :
    abv v ((b.tensorProduct c).repr z (i,j)) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_abv v).map_le_mul_tensor ((b.tensorProduct c).coord (i,j))
    (mul_nonneg hC hD) (fun x y => ?_) z
  rw [Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    mul_comm (c.repr y j), map_mul, mul_mul_mul_comm C D]
  exact mul_le_mul (hb _) (hc _) ((abv v).nonneg _) (((abv v).nonneg _).trans (hb _))
theorem IsGauge.tensor [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : IsGauge v g) (hh : IsGauge v h) : IsGauge v (tensor v g h) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨d, hd⟩ := hg.lower_basis b
  obtain ⟨e, he⟩ := hh.lower_basis c
  apply isGauge_of_basis (isSeminorm_tensor ..) (b.tensorProduct c) (d + e)
  rintro z ⟨i, j⟩
  rw [exp_add]
  exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
    (fun x => hd x i) (fun y => he y j) z
end
theorem Good.tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) :
    Good (fun v => tensor v (g v) (h v)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨D, hD, hd⟩ := hg.lower_basis b
  obtain ⟨E, hE, he⟩ := hh.lower_basis c
  obtain ⟨B, hB, hb⟩ := hg.upper_finite b
  obtain ⟨F, hF, hf⟩ := hh.upper_finite c
  apply good_of_basis (fun _ => isSeminorm_tensor ..) (b.tensorProduct c)
    (hB.add hF) (hD.add hE)
  · rintro v ⟨i, j⟩
    rw [exp_add, Basis.tensorProduct_apply]
    exact ((hg.seminorm v).tensor_tmul_le (hh.seminorm v) ..).trans
      (mul_le_mul (hb ..) (hf ..) (hh.nonneg ..) (exp_pos _).le)
  · rintro v z ⟨i, j⟩
    rw [exp_add]
    exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
      (fun x => hd v x i) (fun y => he v y j) z
public def evalLeft (f : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)
public def evalRight (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)
@[simp]
theorem evalLeft_tmul (f : V →ₗ[K] K) (x : V) (y : W) :
    evalLeft f (x ⊗ₜ y) = f x • y := by simp [evalLeft]
@[simp]
theorem evalRight_tmul (f : W →ₗ[K] K) (x : V) (y : W) :
    evalRight f (x ⊗ₜ y) = f y • x := by simp [evalRight]
theorem evalLeft_right (f : V →ₗ[K] K) (l : W →ₗ[K] K) (z : V ⊗[K] W) :
    l (evalLeft f z) = f (evalRight l z) := by
  induction z with
  | zero => simp
  | tmul => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem sum_evalLeft {ι : Type*} [Fintype ι] (b : Basis ι K V) (z : V ⊗[K] W) :
    ∑ i, (b i ⊗ₜ evalLeft (b.coord i) z) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalLeft_tmul, Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
theorem sum_evalRight {ι : Type*} [Fintype ι] (b : Basis ι K W) (z : V ⊗[K] W) :
    ∑ i, (evalRight (b.coord i) z ⊗ₜ b i) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalRight_tmul, Basis.coord_apply, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
variable {g : V → ℝ} {h : W → ℝ}
theorem IsSeminorm.evalLeft_le (hh : IsSeminorm v h) (f : V →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, abv v (f x) ≤ C * g x) (z) :
    h (evalLeft f z) ≤ C * tensor v g h z := by
  refine hh.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalLeft_tmul, hh.smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x) (hh.nonneg _)
theorem IsSeminorm.evalRight_le (hg : IsSeminorm v g) (f : W →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, abv v (f y) ≤ C * h y) (z) :
    g (evalRight f z) ≤ C * tensor v g h z := by
  refine hg.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalRight_tmul, hg.smul, mul_comm (g x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (hg.nonneg _)
theorem map_le_tensor_quotient
    (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {p : V →ₗ[K] V'} {q : W →ₗ[K] W'}
    (hp : Surjective p) (hq : Surjective q)
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V' ⊗[K] W' →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (p x ⊗ₜ q y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v (quotient g p) (quotient h q) z := by
  refine hr.map_le_mul_tensor _ hC (fun x' y' => ?_) z
  rw [mul_comm (quotient g p x'), ← mul_assoc]
  apply le_mul_quotient hp (mul_nonneg hC ((hh.quotient hq).nonneg _))
  rintro x rfl
  rw [mul_right_comm]
  apply le_mul_quotient hq (mul_nonneg hC (hg.nonneg _))
  rintro y rfl
  rw [mul_assoc]
  exact hf x y
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Exact ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
open Function (Exact Injective Surjective)
variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}
section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
public def CompatibleDet (i : U →ₗ[K] V) (p : V →ₗ[K] W) (b : Basis ι K U) (c : Basis κ K W)
    (d : Basis (ι ⊕ κ) K V) : Prop :=
  ∀ (x : ι → U) (y : κ → V), d.det (Sum.elim (i ∘ x) y) = b.det x * c.det (p ∘ y)
theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]
lemma le_of_small_loss (C : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro t ht
  rcases le_or_gt C 0 with hc | hc
  · linear_combination h 1 one_pos + hc + ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)
variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}
theorem IsGauge.logDet_exact_le (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hp : Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c := by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q := Gauge.quotient g p
  obtain ⟨a, ha⟩ := exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a', ha'⟩ := exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd := h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A, hA⟩ := exists_basis_det (x := Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost, hA, hd, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have hpos j : y j ≠ 0 := by
    have := A.ne_zero (.inr j)
    rwa [hA, Sum.elim_inr] at this
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'
private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca
theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs
end
namespace Good
variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem cost_exact_le (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost g ≤ cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (hg.hasMean_logDet d).le
    (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _))
    (fun v => (hg.isGauge v).logDet_exact_le hd hp)
theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)
theorem cost_submodule_quotient_le (S : Submodule K V) :
    cost g ≤ cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ) :=
  hg.cost_exact_le (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
variable {h : P → W → ℝ} {r : P → U → ℝ} {E F : P → ℝ}
theorem le_cost_exact_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, r v x ≤ exp (E v) * g v (i x))
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost r + cost h ≤ cost g + finrank K U * (mean E + log (finrank K V))
      + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  have hf' (v) (z) : h v z ≤ exp (F v) * Gauge.quotient (g v) p z := by
    apply le_mul_quotient hp (exp_pos _).le
    rintro y rfl
    exact hf ..
  linear_combination hr.cost_le_add (hg.comp hi) hE he +
    hh.cost_le_add (hg.quotient hp) hF hf' + hg.le_cost_exact hi hp hip
theorem cost_exact_le_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v (i x) ≤ exp (E v) * r v x)
    (hf : ∀ v z, Gauge.quotient (g v) p z ≤ exp (F v) * h v z) :
    cost g ≤ cost r + cost h + finrank K U * mean E + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  linear_combination (hg.comp hi).cost_le_add hr hE he +
    (hg.quotient hp).cost_le_add hh hF hf + hg.cost_exact_le hi hp hip
theorem le_cost_of_surjective
    (hh : Good h) (hp : Surjective p) (hF : Light F)
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost (fun v (x : LinearMap.ker p) => g v x) + cost h
      ≤ cost g + finrank K (LinearMap.ker p) * log (finrank K V) + finrank K W * mean F := by
  simpa only [mean_zero, zero_add] using hg.le_cost_exact_of_bound
    (hg.submodule (LinearMap.ker p)) hh (LinearMap.ker p).subtype_injective hp
    (LinearMap.exact_subtype_ker_map p) light_zero hF (by simp) hf
end Good
variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}
private lemma nonbot_map {p : W →ₗ[K] V} (hp : Injective p)
    {S : Submodule K W} (hS : S ≠ ⊥) : S.map p ≠ ⊥ := by
  intro he
  apply hS
  exact Submodule.map_injective_of_injective hp (he.trans (Submodule.map_bot p).symm)
namespace Detect
variable (d : Detect g E)
include d
theorem comp {p : W →ₗ[K] V} (hp : Injective p) : Detect (fun v x => g v (p x)) E := by
  intro S hS
  obtain ⟨f, ⟨_, ⟨x,hx,rfl⟩, hf⟩, hb⟩ := d _ (nonbot_map hp hS)
  exact ⟨f.comp p, ⟨x,hx,hf⟩, fun v y hy => hb v _ ⟨y,hy,rfl⟩⟩
theorem submodule (S : Submodule K V) : Detect (fun v (x : S) => g v x) E :=
  d.comp S.subtype_injective
theorem of_bound {h : P → V → ℝ}
    (hb : ∀ v x, g v x ≤ exp (F v) * h v x) : Detect h (fun v => E v + F v) := by
  intro S hS
  obtain ⟨f, hf, hb'⟩ := d S hS
  refine ⟨f,hf,fun v x hx => (hb' v x hx).trans ?_⟩
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ..) (exp_pos _).le
theorem neg_le_height [Laws P] (hg : Good g) (hE : Light E) {x : V} (hx : x ≠ 0) :
    - mean E ≤ height g x := by
  obtain ⟨f, ⟨y,hy,hyf⟩, hf⟩ := d _ (Submodule.span_singleton_eq_bot.not.mpr hx)
  have hne : f x ≠ 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    intro h
    exact hyf (by rw [map_smul, h, smul_zero])
  exact hg.neg_le_height hne hE (fun v => hf v _ (Submodule.mem_span_singleton_self x))
end Detect
theorem detect_test [Finite ι] {f : V →ₗ[K] (ι → K)} (hf : Injective f) :
    Detect (fun v => test v f) (fun _ : P => 0) := by
  intro S hS
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨i, hi⟩ : ∃ i, f x i ≠ 0 := by simpa [funext_iff] using ((map_ne_zero_iff f hf).mpr hx0)
  exact ⟨(LinearMap.proj i).comp f, ⟨x,hx,hi⟩, fun v y _ => by
    rw [exp_zero, one_mul]; exact le_test v f y i⟩
namespace Detect
variable [FiniteDimensional K V]
theorem exists_line [Nontrivial V] (d : Detect g E) :
    ∃ S : Submodule K V, finrank K S = 1 ∧
      Detect (fun v => quotient (g v) S.mkQ) E := by
  let P' (S : Submodule K V) := ∀ T : Submodule K V, ¬ T ≤ S →
    ∃ f : V →ₗ[K] K, S ≤ LinearMap.ker f ∧ ¬ T ≤ LinearMap.ker f ∧
      ∀ v, ∀ x ∈ T, abv v (f x) ≤ exp (E v) * g v x
  obtain ⟨S, ⟨hS, hP⟩, hmin⟩ := (measure (fun S : Submodule K V => finrank K S)).wf.has_min
    {S | S ≠ ⊥ ∧ P' S} ⟨⊤, top_ne_bot, fun _ h => (h le_top).elim⟩
  refine ⟨S, le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr hS), ?_⟩
  · obtain ⟨f, ⟨x,hx,hxf⟩, hf⟩ := d S hS
    let R := S ⊓ LinearMap.ker f
    have hRS : R < S := lt_of_le_not_ge inf_le_left (fun he => hxf (he hx).2)
    have hbot : R = ⊥ := by
      by_contra hn
      refine hmin R ⟨hn, ?_⟩ (Submodule.finrank_lt_finrank_of_lt hRS)
      intro T hT
      by_cases ht : T ≤ S
      · exact ⟨f,inf_le_right,fun h => hT (le_inf ht h), fun _ _ hy => hf _ _ (ht hy)⟩
      · obtain ⟨f',hf',h⟩ := hP T ht
        exact ⟨f',hRS.le.trans hf',h⟩
    have hin : Injective (f.comp S.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy' : y.val ∈ R := ⟨y.prop, hy⟩
      rw [hbot, Submodule.mem_bot] at hy'
      exact Subtype.ext hy'
    simpa using LinearMap.finrank_le_finrank_of_injective hin
  · intro T hT
    have hn : ¬ T.comap S.mkQ ≤ S := by
      intro h
      apply hT
      rw [← le_bot_iff]
      intro y hy
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      have hx : x ∈ LinearMap.ker S.mkQ := by rw [Submodule.ker_mkQ]; exact h hy
      rw [Submodule.mem_bot]; exact hx
    obtain ⟨f,hS,hf,h⟩ := hP _ hn
    refine ⟨S.liftQ f hS, ?_, ?_⟩
    · by_contra! he
      exact hf (fun x hx => he (S.mkQ x) hx)
    · intro v y hy
      apply le_mul_quotient S.mkQ_surjective (exp_pos _).le
      rintro x rfl
      exact h v x hy
open scoped QuotientGroup
private theorem bound_aux [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E)
    (N : ℕ) (hN : finrank K V ≤ N) :
    -(finrank K V * (mean E + log N)) ≤ cost g := by
  induction n : finrank K V using Nat.strong_induction_on generalizing V with
  | h n' ih =>
    cases subsingleton_or_nontrivial V
    · simp [cost_subsingleton, ← n, Module.finrank_zero_of_subsingleton]
    obtain ⟨S,hS,hd⟩ := d.exists_line
    have hr := S.finrank_quotient_add_finrank
    rw [hS] at hr
    have hq := ih _ (show finrank K (V ⧸ S) < n' by omega) hd (hg.quotient S.mkQ_surjective)
      (by omega) rfl
    have := Module.nontrivial_of_finrank_pos (show 0 < finrank K S by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have hx' := (d.submodule S).neg_le_height (hg.submodule S) hE hx
    have he := hg.le_cost_submodule_quotient S
    rw [(hg.submodule S).cost_line hS hx, hS, Nat.cast_one, one_mul] at he
    have hl := Real.log_le_log (by exact_mod_cast Module.finrank_pos (R := K) (M := V))
      (Nat.cast_le (α := ℝ) |>.mpr hN)
    rw [← n, ← hr, Nat.cast_add, Nat.cast_one]
    linear_combination hq + hx' + he + hl
theorem le_cost [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E) :
    -(finrank K V * (mean E + log (finrank K V))) ≤ cost g :=
  d.bound_aux hg hE _ le_rfl
end Detect
lemma le_of_le_all_exp_mul {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ ε, 0 < ε → x ≤ exp ε * y) : x ≤ y := by
  by_contra! hx
  rcases hy.eq_or_lt with e | hy
  · have h' := h 1 one_pos
    rw [← e, mul_zero] at h'
    exact hx.not_ge (h'.trans e.le)
  have hl := le_of_forall_pos_le_add (fun ε he =>
    log_le_of_le_exp_mul (hy.trans hx) (h ε he))
  exact hl.not_gt (Real.log_lt_log hy hx)
theorem evalLeft_le_of_components [FiniteDimensional K W]
    {g : V → ℝ} {h : W → ℝ} (hg : IsSeminorm v g) (hh : IsGauge v h)
    (f : V →ₗ[K] K) {C : ℝ} (hC : 0 ≤ C)
    (z : V ⊗[K] W) (hf : ∀ l : W →ₗ[K] K,
      abv v (f (evalRight l z)) ≤ C * g (evalRight l z)) :
    h (evalLeft f z) ≤
      exp (arch v (log (finrank K W))) * (C * tensor v g h z) := by
  have h0 := mul_nonneg hC (tensor_nonneg v g h z)
  apply le_of_le_all_exp_mul (mul_nonneg (exp_pos _).le h0)
  intro ε hε
  obtain ⟨a,ha⟩ := hh.exists_auerbach hε
  rw [mul_left_comm]
  refine hh.le_of_basis a (mul_nonneg (exp_pos _).le h0) (fun i => ?_)
  rw [← Basis.coord_apply, evalLeft_right]
  have hi := hh.pos (a.ne_zero i)
  rw [← le_div_iff₀ hi, mul_left_comm, mul_div_assoc]
  apply (hf _).trans (mul_le_mul_of_nonneg_left _ hC)
  have hb := hg.evalRight_le (a.coord i) (exp_pos _).le (fun y => ha.repr_le hh y i) z
  rwa [exp_sub, exp_log hi, div_mul_eq_mul_div] at hb
theorem Detect.tensor [FiniteDimensional K W] (d : Detect g E) (d' : Detect h F)
    (hg : Good g) (hh : Good h) :
    Detect (fun v => tensor v (g v) (h v))
      (fun v => E v + F v + arch v (log (finrank K W))) := by
  intro S hS
  let T := ⨆ l : W →ₗ[K] K, S.map (evalRight l)
  have hT' (l : W →ₗ[K] K) (z) (hz : z ∈ S) : evalRight l z ∈ T :=
    (le_iSup (fun l => S.map (evalRight l)) l) ⟨z,hz,rfl⟩
  have hT : T ≠ ⊥ := by
    obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro he
    have h0 (l : W →ₗ[K] K) : evalRight l z = 0 := by simpa [he] using hT' l z hz
    exact hz0 (by simpa [h0] using (sum_evalRight (Module.finBasis K W) z).symm)
  obtain ⟨f,⟨x,hx,hx0⟩,hf⟩ := d _ hT
  have hn : S.map (evalLeft f) ≠ ⊥ := by
    intro he
    have ht : T ≤ LinearMap.ker f := by
      refine iSup_le fun l => ?_
      rintro _ ⟨z,hz,rfl⟩
      have h0 : evalLeft f z = 0 := by
        have : evalLeft f z ∈ S.map (evalLeft f) := ⟨z,hz,rfl⟩
        simpa [he] using this
      rw [LinearMap.mem_ker, ← evalLeft_right, h0, map_zero]
    exact hx0 (ht hx)
  obtain ⟨l,⟨_,⟨z,hz,rfl⟩,hzl⟩,hl⟩ := d' _ hn
  refine ⟨l.comp (evalLeft f), ⟨z,hz,hzl⟩, fun v y hy => ?_⟩
  apply (hl v _ ⟨y,hy,rfl⟩).trans
  have hy' := evalLeft_le_of_components (hg.seminorm v) (hh.isGauge v) f (exp_pos _).le
    y (fun l => hf v _ (hT' l y hy))
  refine (mul_le_mul_of_nonneg_left hy' (exp_pos _).le).trans_eq ?_
  rw [exp_add, exp_add]
  ring
variable [Fintype ι] [DecidableEq ι]
public def Framed (v : P) (g : V → ℝ) (b : Basis ι K V) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Basis ι K V, ∃ w : ι → ℝ,
    (∀ i, g (a i) ≤ exp (ε + w i)) ∧
    (∀ x i, abv v (a.repr x i) ≤ exp (ε - w i) * g x) ∧
    (∑ i, w i) - log (abv v (b.det a)) = t
theorem IsGauge.framed {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    Framed v g b (logDet v g b) := by
  intro ε hε
  cases isEmpty_or_nonempty ι
  · have : Nonempty (Basis ι K V) := ⟨b⟩
    exact ⟨b,0, isEmptyElim, fun _ => isEmptyElim, by simp [logDet, frameCost]⟩
  obtain ⟨a, ha⟩ := exists_frame v g b hε
  let c := (frameCost v g b a - logDet v g b) / Fintype.card ι
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hn' := zero_lt_one.trans_le hn
  have hc0 := sub_nonneg.mpr (hg.logDet_le_frameCost b a)
  have hc : 0 ≤ c := div_nonneg hc0 hn'.le
  have hc' : c ≤ ε := (div_le_self hc0 hn).trans (sub_le_iff_le_add'.mpr ha)
  refine ⟨a, fun i => log (g (a i)) - c, fun i => ?_, fun x i => ?_, ?_⟩
  · exact (le_exp_log _).trans (exp_le_exp.mpr (by linear_combination hc'))
  · exact ((hg.auerbach ha).repr_le hg x i).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr <| by linear_combination hc) (hg.nonneg _))
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ hn'.ne', frameCost]
    ring
theorem IsGauge.logDet_of_framed {g : V → ℝ} (hg : IsGauge v g)
    {b : Basis ι K V} {t} (h : Framed v g b t) :
    logDet v g b ≤ t ∧
    t ≤ logDet v g b + finrank K V * arch v (log (finrank K V)) := by
  constructor <;> apply le_of_small_loss (Fintype.card ι) <;> intro ε hε
  · obtain ⟨a,w,hg',-,he⟩ := h ε hε
    have h' := hg.logDet_le_of_basis a _ hg'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' + he
  · obtain ⟨a,w,-,hr,he⟩ := h ε hε
    have h' := le_logDet_of_repr (g := g) (v := v) a (fun i => w i - ε) (by simpa)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' - he
theorem Good.cost_of_framed [Laws P] (hg : Good g) {b : Basis ι K V}
    {T : P → ℝ} {t} (hm : HasMean T t)
    (h : ∀ v, Framed v (g v) b (T v)) :
    cost g ≤ t ∧ t ≤ cost g + finrank K V * log (finrank K V) := by
  have h' v := (hg.isGauge v).logDet_of_framed (h v)
  have hc := hg.hasMean_logDet b
  exact ⟨hc.le hm (fun v => (h' v).1),
    hm.le (hc.add ((hasMean_arch _).const_mul _)) (fun v => (h' v).2)⟩
variable [Fintype κ] [DecidableEq κ]
theorem det_tensorProduct (b a : Basis ι K V) (c d : Basis κ K W) :
    (b.tensorProduct c).det (a.tensorProduct d) =
      b.det a ^ Fintype.card κ * c.det d ^ Fintype.card ι := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_kronecker]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Basis.toMatrix_apply, Basis.tensorProduct_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl
theorem Framed.tensor {g : V → ℝ} {h : W → ℝ}
    {b : Basis ι K V} {c : Basis κ K W}
    {s t} (hs : Framed v g b s) (ht : Framed v h c t)
    (hg : IsSeminorm v g) (hh : IsSeminorm v h) :
    Framed v (tensor v g h) (b.tensorProduct c) (finrank K W * s + finrank K V * t) := by
  intro ε hε
  obtain ⟨a, u, ha, hr, rfl⟩ := hs _ (half_pos hε)
  obtain ⟨d, w, hd, hd', rfl⟩ := ht _ (half_pos hε)
  refine ⟨a.tensorProduct d, fun i => u i.1 + w i.2, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,
      show ε + (u i + w j) = (ε/2 + u i) + (ε/2 + w j) by ring, exp_add]
    exact (hg.tensor_tmul_le hh ..).trans
      (mul_le_mul (ha i) (hd j) (hh.nonneg _) (exp_pos _).le)
  · rintro z ⟨i,j⟩
    rw [show ε - (u i + w j) = (ε/2 - u i) + (ε/2 - w j) by ring, exp_add]
    exact tensor_repr_le a d (exp_pos _).le (exp_pos _).le
      (fun x => hr x i) (fun y => hd' y j) z
  · rw [det_tensorProduct, map_mul, map_pow, map_pow,
      log_mul (pow_ne_zero _ (det_pos ..).ne') (pow_ne_zero _ (det_pos ..).ne'),
      log_pow, log_pow, Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c,
      Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
theorem Good.cost_tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : Good g) (hh : Good h) :
    cost (fun v => Gauge.tensor v (g v) (h v)) ≤ finrank K W * cost g + finrank K V * cost h ∧
    finrank K W * cost g + finrank K V * cost h ≤
      cost (fun v => Gauge.tensor v (g v) (h v))
      + finrank K (V ⊗[K] W) * log (finrank K (V ⊗[K] W)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  exact (hg.tensor hh).cost_of_framed
    (((hg.hasMean_logDet b).const_mul _).add ((hh.hasMean_logDet c).const_mul _))
    (fun v => ((hg.isGauge v).framed b).tensor ((hh.isGauge v).framed c)
      (hg.seminorm v) (hh.seminorm v))
theorem det_dualBasis (b a : Basis ι K V) :
    b.dualBasis.det a.dualBasis = (b.det a)⁻¹ := by
  have hi := Basis.det_mul_det b a b
  rw [Basis.det_self] at hi
  rw [← eq_inv_of_mul_eq_one_right hi, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_transpose (a.toMatrix b)]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, Basis.dualBasis_repr]
theorem Framed.dual {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsGauge v g) :
    Framed v (dual v g) b.dualBasis (-t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨a.dualBasis, fun i => - w i, fun i => ?_, fun f i => ?_, ?_⟩
  · rw [← sub_eq_add_neg]
    exact hg.dual_le (exp_pos _).le (fun x => by simpa using hr x i)
  · rw [Basis.dualBasis_repr, sub_neg_eq_add, mul_comm]
    exact (hg.apply_le_dual f (a i)).trans
      (mul_le_mul_of_nonneg_left (ha i) (hg.dual_nonneg _))
  · rw [Finset.sum_neg_distrib, det_dualBasis, map_inv₀, log_inv]
    ring
theorem Good.cost_dual [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.dual v (g v)) ≤ - cost g ∧
    - cost g ≤ cost (fun v => Gauge.dual v (g v)) + finrank K V * log (finrank K V) := by
  let b := Module.finBasis K V
  have h := hg.dual.cost_of_framed (hg.hasMean_logDet b).neg
    (fun v => ((hg.isGauge v).framed b).dual (hg.isGauge v))
  rwa [show finrank K (V →ₗ[K] K) = _ from Subspace.dual_finrank_eq] at h
theorem det_pi_basis (b a : Basis ι K V) :
    (Pi.basis (fun _ : κ => b)).det (Pi.basis (fun _ : κ => a)) =
      b.det a ^ Fintype.card κ := by
  let e := (Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm ..)
  have he : (Pi.basis (fun _ : κ => b)).toMatrix (Pi.basis (fun _ : κ => a)) =
      (Matrix.blockDiagonal (fun _ : κ => b.toMatrix a)).submatrix e e := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Basis.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, Matrix.submatrix_apply]
    change (b.repr ((Pi.single j (a l) : κ → V) i)) k = Matrix.blockDiagonal _ (k,i) (l,j)
    by_cases h : i = j
    · rw [h, Pi.single_eq_same, Matrix.blockDiagonal_apply_eq, Basis.toMatrix_apply]
    · rw [Pi.single_eq_of_ne h, map_zero, Matrix.blockDiagonal_apply_ne _ _ _ h]
      rfl
  rw [Basis.det_apply, he, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal,
    Finset.prod_const, Finset.card_univ, Basis.det_apply]
theorem Framed.copies {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsSeminorm v g) :
    Framed v (copies g) (Pi.basis (fun _ : κ => b)) (Fintype.card κ * t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨Pi.basis (fun _ : κ => a), fun i => w i.2, fun i => ?_, fun x i => ?_, ?_⟩
  · rw [Pi.basis_apply, hg.copies_single]
    exact ha _
  · rw [Pi.basis_repr]
    exact (hr ..).trans (mul_le_mul_of_nonneg_left (le_copies ..) (exp_pos _).le)
  · rw [det_pi_basis, map_pow, log_pow, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sub]
omit [DecidableEq κ] in
theorem Good.cost_copies [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.copies (ι := κ) (g v)) ≤ Fintype.card κ * cost g ∧
    Fintype.card κ * cost g ≤ cost (fun v => Gauge.copies (ι := κ) (g v)) +
      finrank K (κ → V) * log (finrank K (κ → V)) := by
  let b := Module.finBasis K V
  exact hg.copies.cost_of_framed ((hg.hasMean_logDet b).const_mul _)
    (fun v => ((hg.isGauge v).framed b).copies (hg.seminorm v))
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Mahler ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open Matrix
universe u
public class MahlerCompact : Prop where
  compact (n : Type u) [DecidableEq n] [Fintype n] (d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set (GL n ℝ), IsCompact S ∧ ∀ L : GL n ℝ, |L.val.det| ≤ d →
      (∀ x : n → ℤ, x ≠ 0 → δ ≤ ‖L.val *ᵥ (Int.cast ∘ x)‖) →
      ∃ M : GL n ℤ, L * GeneralLinearGroup.map (Int.castRingHom ℝ) M ∈ S
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Minima ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
public def lowSpan (S : Set V) (h : V → ℝ) (t : ℝ) : Submodule K V :=
  Submodule.span K {x ∈ S | h x ≤ t}
public def minimum (S : Set V) (h : V → ℝ) (i : ℕ) : ℝ :=
  sInf {t | i < finrank K (lowSpan K S h t)}
public structure DiscreteCost (S : Set V) (h : V → ℝ) : Prop where
  span : Submodule.span K S = ⊤
  finite (t : ℝ) : (h '' {x ∈ S | h x ≤ t}).Finite
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {S : Set V} {h : V → ℝ}
lemma mem_lowSpan {x : V} {t : ℝ} (hm : x ∈ S) (hx : h x ≤ t) :
    x ∈ lowSpan K S h t :=
  Submodule.subset_span ⟨hm, hx⟩
lemma lowSpan_le {t : ℝ} {U : Submodule K V}
    (hU : ∀ x ∈ S, h x ≤ t → x ∈ U) :
    lowSpan K S h t ≤ U :=
  Submodule.span_le.mpr fun _ hx => hU _ hx.1 hx.2
lemma lowSpan_mono : Monotone (lowSpan K S h) :=
  fun _ _ h => lowSpan_le fun _ hx hy => mem_lowSpan hx (hy.trans h)
namespace DiscreteCost
variable (d : DiscreteCost K S h)
include d
lemma exists_min {T : Set V} (hs : T ⊆ S) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, h x ≤ h y := by
  obtain ⟨z, hz⟩ := hT
  have hf : (h '' {x ∈ T | h x ≤ h z}).Finite :=
    (d.finite (h z)).subset (Set.image_mono fun x hx => ⟨hs hx.1, hx.2⟩)
  obtain ⟨t, ⟨x, ⟨hx, hxz⟩, rfl⟩, hmin⟩ :=
    Set.exists_min_image _ id hf ⟨_, z, ⟨hz, le_rfl⟩, rfl⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total (h y) (h z) with hyz | hyz
  · exact hmin (h y) ⟨y, ⟨hy, hyz⟩, rfl⟩
  · exact hxz.trans hyz
variable [FiniteDimensional K V]
private lemma greedy {n : ℕ} (hn : n ≤ finrank K V) :
    ∃ b : Fin n → V, LinearIndependent K b ∧
      ∀ i, b i ∈ S ∧
        IsLeast {t | i.val < finrank K (lowSpan K S h t)} (h (b i)) ∧
        ∀ x ∈ S, x ∉ Submodule.span K (Set.range b) → h (b i) ≤ h x := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb, gb⟩ := ih (Nat.le_of_succ_le hn)
    let U := Submodule.span K (Set.range b)
    have hd : finrank K U = n := (finrank_span_eq_card hb).trans (Fintype.card_fin _)
    have : (S \ U).Nonempty := by
      apply Set.sdiff_nonempty.mpr
      intro hs
      have le := Submodule.span_le.mpr hs
      have q := Submodule.finrank_mono le
      rw [d.span, finrank_top, hd] at q
      exact (not_lt_of_ge q) hn
    obtain ⟨x, ⟨xs, xu⟩, hx⟩ := d.exists_min Set.sdiff_subset this
    have hli := linearIndependent_finSnoc.mpr ⟨hb, xu⟩
    let V' := Submodule.span K (Set.range (Fin.snoc b x))
    have sub : U ≤ V' := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.snoc_castSucc ..⟩)
    refine ⟨_, hli, ?_⟩
    refine Fin.lastCases ?_ ?_
    · rw [Fin.snoc_last]
      refine ⟨xs, ⟨?_, ?_⟩, fun y ys yu => hx y ⟨ys, fun h => yu (sub h)⟩⟩
      · have le : V' ≤ lowSpan K S h (h x) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact mem_lowSpan xs le_rfl
          | cast i =>
            rw [Fin.snoc_castSucc]
            exact mem_lowSpan (gb i).1 ((gb i).2.2 x xs xu)
        exact (show n.succ = _ from ((finrank_span_eq_card hli).trans
          (Fintype.card_fin _)).symm).le.trans (Submodule.finrank_mono le)
      · intro t ht
        by_contra! htx
        have le : lowSpan K S h t ≤ U := lowSpan_le fun y ys hy =>
          by_contra fun yu => (not_le_of_gt htx) ((hx y ⟨ys, yu⟩).trans hy)
        exact (not_lt_of_ge ((Submodule.finrank_mono le).trans hd.le)) ht
    · intro i
      rw [Fin.snoc_castSucc]
      exact ⟨(gb i).1, (gb i).2.1, fun y ys yu => (gb i).2.2 y ys (fun h => yu (sub h))⟩
theorem exists_basis {n : ℕ} (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V,
      (∀ i, b i ∈ S) ∧ ∀ i, h (b i) = minimum K S h i := by
  subst n
  obtain ⟨b, hb, gb⟩ := d.greedy le_rfl
  refine ⟨Basis.mk hb
    (hb.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨fun i => (gb i).1, fun i => (gb i).2.1.csInf_eq.symm⟩
lemma minimum_le_iff {i : ℕ} (hi : i < finrank K V) {t : ℝ} :
    minimum K S h i ≤ t ↔ i < finrank K (lowSpan K S h t) := by
  obtain ⟨b, _, gb⟩ := d.greedy le_rfl
  have hl := (gb ⟨i, hi⟩).2.1
  rw [show minimum K S h i = _ from hl.csInf_eq]
  exact ⟨fun ht => lt_of_lt_of_le hl.1 (Submodule.finrank_mono (lowSpan_mono ht)),
    fun ht => hl.2 ht⟩
lemma lt_finrank (i : ℕ) (hi : i < finrank K V) :
    i < finrank K (lowSpan K S h (minimum K S h i)) :=
  (d.minimum_le_iff hi).mp le_rfl
lemma minimum_le {i : ℕ} {t : ℝ} (ht : i < finrank K (lowSpan K S h t)) :
    minimum K S h i ≤ t :=
  (d.minimum_le_iff (ht.trans_le (Submodule.finrank_le _))).mpr ht
theorem minimum_mono {i j : ℕ} (hij : i ≤ j) (hj : j < finrank K V) :
    minimum K S h i ≤ minimum K S h j :=
  d.minimum_le (lt_of_le_of_lt hij (d.lt_finrank j hj))
lemma minimum_le_of_li {i : ℕ} {t : ℝ}
    {ι : Type*} [Fintype ι] {b : ι → V}
    (hi : i < Fintype.card ι) (hli : LinearIndependent K b)
    (hb : ∀ j, b j ∈ S) (ht : ∀ j, h (b j) ≤ t) :
    minimum K S h i ≤ t := by
  have le : Submodule.span K (Set.range b) ≤ lowSpan K S h t :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => mem_lowSpan (hb j) (ht j))
  rw [← finrank_span_eq_card hli] at hi
  exact d.minimum_le (hi.trans_le (Submodule.finrank_mono le))
lemma range_filter (t : ℝ) :
    (Finset.range (finrank K V)).filter (fun i => minimum K S h i ≤ t) =
      Finset.range (finrank K (lowSpan K S h t)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, ht⟩ => (d.minimum_le_iff hi).mp ht,
    fun ht => ⟨ht.trans_le (Submodule.finrank_le _), d.minimum_le ht⟩⟩
theorem lowSpan_eq {n : ℕ} (b : Basis (Fin n) K V) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, h (b i) = minimum K S h i) (t : ℝ) :
    lowSpan K S h t = Submodule.span K
      (b '' {i : Fin n | minimum K S h i ≤ t}) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact mem_lowSpan (hb i) ((hc i).trans_le hi)
  have hn := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hle := (lowSpan K S h t).finrank_le.trans_eq hn
  have : {i : Fin n | minimum K S h i ≤ t} = Set.range (Fin.castLE hle) := by
    rw [Fin.range_castLE]
    exact Set.ext fun i => d.minimum_le_iff (hn.symm ▸ i.isLt)
  rw [this, ← Set.range_comp, finrank_span_eq_card
    (b.linearIndependent.comp _ (Fin.castLE_injective hle)), Fintype.card_fin]
lemma minimum_le_of_repr {n : ℕ} (b : Basis (Fin n) K V) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, h (b i) = minimum K S h i)
    {x : V} (hx : x ∈ S) {i : Fin n} (hne : b.repr x i ≠ 0) :
    minimum K S h i ≤ h x := by
  have hmem : x ∈ lowSpan K S h (h x) := mem_lowSpan hx le_rfl
  rw [d.lowSpan_eq b hb hc, b.mem_span_image] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hne)
theorem minimum_compare
    {T : Set V} {k : V → ℝ} (d' : DiscreteCost K T k)
    {i : ℕ} (hi : i < finrank K V) {t : ℝ}
    (hsub : lowSpan K T k (minimum K T k i) ≤ lowSpan K S h t) :
    minimum K S h i ≤ t :=
  d.minimum_le ((d'.lt_finrank i hi).trans_le (Submodule.finrank_mono hsub))
lemma minimum_le_add
    {k : V → ℝ} (d' : DiscreteCost K S k) {C : ℝ}
    (hC : ∀ x ∈ S, x ≠ 0 → h x ≤ k x + C)
    {i : ℕ} (hi : i < finrank K V) :
    minimum K S h i ≤ minimum K S k i + C := by
  refine d.minimum_compare d' hi (lowSpan_le fun x hx ht => ?_)
  by_cases hz : x = 0
  · exact hz.symm ▸ Submodule.zero_mem _
  exact mem_lowSpan hx ((hC x hx hz).trans (by gcongr))
lemma minimum_abs_sub_le
    {k : V → ℝ} (d' : DiscreteCost K S k) {C : ℝ}
    (hC : ∀ x ∈ S, x ≠ 0 → |h x - k x| ≤ C)
    {i : ℕ} (hi : i < finrank K V) :
    |minimum K S h i - minimum K S k i| ≤ C := by
  simp only [abs_sub_le_iff, sub_le_iff_le_add'] at *
  exact ⟨d.minimum_le_add d' (fun x hx hn => (hC x hx hn).1) hi,
    d'.minimum_le_add d (fun x hx hn => (hC x hx hn).2) hi⟩
lemma exists_eq {i : ℕ} (hi : i < finrank K V) :
    ∃ x ∈ S, x ≠ 0 ∧ h x = minimum K S h i := by
  obtain ⟨b, hb, hc⟩ := d.exists_basis rfl
  exact ⟨b ⟨i, hi⟩, hb _, b.ne_zero _, hc _⟩
lemma minimum_zero_le {x : V} (hx : x ∈ S) (hne : x ≠ 0) :
    minimum K S h 0 ≤ h x := by
  apply d.minimum_le
  refine Submodule.one_le_finrank_iff.mpr (fun he => hne ?_)
  have hx' : x ∈ lowSpan K S h (h x) := mem_lowSpan hx le_rfl
  simpa [he] using hx'
end DiscreteCost
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Lattice ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
open MeasureTheory
public abbrev latticeMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) : ℕ → ℝ :=
  minimum ℝ (L : Set E) (‖·‖)
lemma finite_inter_discrete {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    {s : Set E} (hs : Bornology.IsBounded s) : (s ∩ L).Finite := by
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  change (s ∩ L.toAddSubgroup).Finite
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs
    AddSubgroup.isClosed_of_discrete
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
lemma discreteCost_lattice : DiscreteCost ℝ (L : Set E) (‖·‖) where
  span := IsZLattice.span_top
  finite t := ((finite_inter_discrete L
    (Metric.isBounded_closedBall (x := (0 : E)) (r := t))).subset
      (fun x h => ⟨by simpa using h.2, h.1⟩)).image _
lemma latticeMin_pos {i : ℕ} (hi : i < finrank ℝ E) : 0 < latticeMin L i := by
  obtain ⟨x, _, hx, he⟩ := (discreteCost_lattice L).exists_eq hi
  exact (norm_pos_iff.mpr hx).trans_le he.le
end
public def gonError (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ ((n + 2)^3)
theorem gonError_ge (n) : 1 ≤ gonError n := one_le_pow₀ (by linarith)
open Fintype
universe u
public class GonLaws : Prop where
  count {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 ≤ r) :
    let N := (Metric.closedBall (0 : ι → ℝ) r ∩ L).ncard
    let P := ∏ i ∈ Finset.range (card ι), max 1 (r / latticeMin L i)
    P ≤ gonError (card ι) * N ∧ (N : ℝ) ≤ gonError (card ι) * P
  covolume {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    let P := ∏ i ∈ Finset.range (card ι), latticeMin L i
    let V := ZLattice.covolume L volume
    P ≤ gonError (card ι) * V ∧ V ≤ gonError (card ι) * P
  basis {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : ι ≃ Fin (card ι)) :
    ∃ b : Basis ι ℤ L, ∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x, latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖
  volume_le_count {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t : Set (ι → ℝ)} (ht : Bornology.IsBounded t)
    (h : ∀ x ∈ s, Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    volume.real s ≤ (t ∩ L).ncard * ZLattice.covolume L volume
  count_le_volume {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t : Set (ι → ℝ)} (ht : Bornology.IsBounded t)
    (h : ∀ x ∈ s, Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    (s ∩ L).ncard * ZLattice.covolume L volume ≤ volume.real t
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Count ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open Function
universe u
namespace Parity
variable {V : Type u} [AddCommGroup V]
public def Bound (B : Set V) (r : ℝ) : Prop :=
  ∀ (X : Type u) [Fintype X] (f : X → V), Injective f →
    (∀ x y, f x - f y ∈ B) → Fintype.card X ≤ r
theorem Bound.ncard_le {B : Set V} {r} (h : Bound B r) {s : Set V} (hs : s.Finite)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ B) : s.ncard ≤ r := by
  let := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h _ _ Subtype.val_injective fun x y => hB x x.prop y y.prop
theorem Bound.mono {B : Set V} {r s : ℝ} (h : Bound B r) (hrs : r ≤ s) : Bound B s :=
  fun _ _ f hf hB => (h _ f hf hB).trans hrs
variable [Module.IsTorsionFree ℤ V]
theorem Bound.split {B B' : Set V} (hB : B.Finite)
    (hstep : ∀ x ∈ Submodule.span ℤ B, x + x ∈ B → x ∈ B')
    {r : ℝ} (h : Bound B' r) :
    Bound B (2 ^ finrank ℤ (Submodule.span ℤ B) * r) := by
  let M := Submodule.span ℤ B
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ hB
  have : Module.Free ℤ M := by infer_instance
  let := Fintype.ofFinite (ModN M 2)
  intro X _ f hf hd
  have : ∃ v, ∀ x, f x - v ∈ B := by
    cases isEmpty_or_nonempty X
    · exact ⟨0, isEmptyElim⟩
    · exact ⟨f Classical.ofNonempty, fun x => hd x _⟩
  obtain ⟨v, hv⟩ := this
  let g (x) : M := ⟨_, Submodule.subset_span (hv x)⟩
  let color (x) := ModN.mkQ 2 (g x)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma, Nat.cast_sum]
  have he : ∑ _c : ModN M 2, r = 2 ^ finrank ℤ M * r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ModN.natCard_eq]; norm_cast
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) he.le
  obtain ⟨d, rfl⟩ := (show Function.Surjective (ModN.mkQ (G := ↥M) 2) from
    Submodule.mkQ_surjective _) c
  let Y := {x // color x = ModN.mkQ 2 d}
  have lift (x : Y) : ∃ z : M, (z : V) + z = f x - v - d := by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp x.prop
    have hz' : z + z = g x - d := by simpa [two_smul] using hz
    exact ⟨z, congrArg Subtype.val hz'⟩
  choose z hz using lift
  have e (x y : Y) : (z x : V) - z y + ((z x : V) - z y) = f x - f y := by
    rw [sub_add_sub_comm, hz, hz]; abel
  refine h _ (fun x => z x) ?_ (fun x y =>
    hstep _ (M.sub_mem (z x).prop (z y).prop) (by rw [e]; exact hd _ _))
  intro x y hxy
  beta_reduce at hxy
  exact Subtype.ext (hf (sub_eq_zero.mp (by rw [← e, hxy, sub_self, add_zero])))
theorem bound_zero {B : Set V} (hB : B.Finite) (h : finrank ℤ (Submodule.span ℤ B) = 0) :
    Bound B 1 := by
  have := Module.Finite.span_of_finite ℤ hB
  rw [Submodule.finrank_eq_zero] at h
  intro X _ f hf hd
  have : Subsingleton X := ⟨fun x y => by
    have he : f x - f y ∈ Submodule.span ℤ B := Submodule.subset_span (hd x y)
    rw [h] at he
    exact hf (sub_eq_zero.mp he)⟩
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr this
variable {ι : Type*}
private theorem prod_max (s : Finset ι) (q : ι → ℝ) :
    2 ^ (s.filter (fun i => 1 ≤ q i)).card * ∏ i ∈ s, max 1 (q i) ≤
      ∏ i ∈ s, max 1 (2 * q i) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  next h => rw [max_eq_right h]; exact le_max_right ..
  next h => rw [max_eq_left (le_of_not_ge h), one_mul]; exact le_max_left ..
theorem count {T : Type*} (s : Finset ι) (d : ℕ)
    (B : T → Set V) (q : T → ι → ℝ) (half : T → T)
    (hq : ∀ t i, 2 * q (half t) i = q t i)
    (hB : ∀ t, (B t).Finite)
    (hstep : ∀ t, ∀ x ∈ Submodule.span ℤ (B t), x + x ∈ B t → x ∈ B (half t))
    (hd : ∀ t, finrank ℤ (Submodule.span ℤ (B t)) ≤
      (s.filter (fun i => 1 ≤ q t i)).card * d)
    (t : T) :
    Bound (B t) ((∏ i ∈ s, max 1 (2 * q t i)) ^ d) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ s, q t i < 2 ^ n := by
    obtain ⟨b, hb⟩ := (s.finite_toSet.image (q t)).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
    exact ⟨n, fun i hi => (hb ⟨i, hi, rfl⟩).trans_lt hn⟩
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at hn
    have h := hd t
    rw [Finset.filter_false_of_mem (fun i hi => (hn i hi).not_ge), Finset.card_empty, zero_mul] at h
    exact (bound_zero (hB t) (Nat.eq_zero_of_le_zero h)).mono
      (one_le_pow₀ (Finset.one_le_prod (fun _ _ => le_max_left ..)))
  | succ n ih =>
    specialize ih (half t) (fun i hi => by
      have h := hn i hi
      rw [← hq, pow_succ] at h
      linarith)
    simp_rw [hq] at ih
    refine (ih.split (hB t) (hstep t)).mono ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd t))
      (pow_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) _)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))) (prod_max ..) _
end Parity
theorem prod_le_card_of_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    {S : Set V} (hS : S.Finite) (b : Basis ι K V) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (u : ι → Finset K) (hu : ∀ i, q i ≤ (u i).card)
    (h : ∀ a : ι → K, (∀ i, a i ∈ u i) → (∑ i, a i • b i) ∈ S) :
    ∏ i, q i ≤ S.ncard := by
  refine (Finset.prod_le_prod (fun i _ => hq i) (fun i _ => hu i)).trans ?_
  rw [← Nat.cast_prod, Nat.cast_le, ← Fintype.card_piFinset, Set.ncard_eq_toFinset_card S hS]
  exact Finset.card_le_card_of_injOn b.equivFun.symm
    (fun a ha => hS.mem_toFinset.mpr (by
      rw [Basis.equivFun_symm_apply]; exact h a (Fintype.mem_piFinset.mp ha)))
    b.equivFun.symm.injective.injOn
namespace GoN
open Metric
variable {E : Type*} [NormedAddCommGroup E]
public def points (L : Submodule ℤ E) (r : ℝ) := closedBall (0 : E) r ∩ (L : Set E)
theorem mem_points {L : Submodule ℤ E} {r : ℝ} {x : E} :
    x ∈ points L r ↔ x ∈ L ∧ ‖x‖ ≤ r := by
  simp [points, and_comm]
theorem points_finite [ProperSpace E] (L : Submodule ℤ E) [DiscreteTopology L] (r : ℝ) :
    (points L r).Finite := finite_inter_discrete L isBounded_closedBall
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
theorem card_le (r : ℝ) :
    (points L r).ncard ≤
      ∏ i ∈ Finset.range (finrank ℝ E), max 1 (2 * ((2 * r) / latticeMin L i)) := by
  have span t : Submodule.span ℤ (points L t) ≤ L :=
    Submodule.span_le.mpr fun _ h => h.2
  have : Module.IsTorsionFree ℤ E := Module.IsTorsionFree.trans ℝ
  rw [← pow_one (∏ _ ∈ _, _)]
  refine (Parity.count _ 1 (points L) (fun t i => t / latticeMin L i) (· / 2)
    (fun t i => by ring) (points_finite L) ?_ ?_ (2*r)).ncard_le (points_finite L r) ?_
  · intro t x hx h
    rw [mem_points] at h ⊢
    rw [← two_smul ℝ, norm_smul, Real.norm_ofNat] at h
    exact ⟨span _ hx, by linarith [h.2]⟩
  · intro t
    have hd : DiscreteTopology (Submodule.span ℤ (points L t)) :=
      (Topology.IsEmbedding.inclusion (t := (L : Set E)) (span t)).discreteTopology
    change (points L t).finrank ℤ ≤ _
    have hf := Finset.filter_congr (fun i hi =>
      show 1 ≤ t / latticeMin L i ↔ minimum ℝ (L : Set E) (‖·‖) i ≤ t from
      one_le_div (latticeMin_pos L (Finset.mem_range.mp hi)))
    rw [← Real.finrank_eq_int_finrank_of_discrete hd, hf,
      (discreteCost_lattice L).range_filter, Finset.card_range, mul_one]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun x hx =>
      mem_lowSpan (mem_points.mp hx).1 (mem_points.mp hx).2)
  · intro x hx y hy
    rw [mem_points] at *
    exact ⟨L.sub_mem hx.1 hy.1, (norm_sub_le ..).trans (by linarith [hx.2, hy.2])⟩
theorem le_card (r : ℝ) (hr : 0 ≤ r) :
    ∏ i ∈ Finset.range (finrank ℝ E), max 1 ((r / (finrank ℝ E + 1)) / latticeMin L i) ≤
      (points L r).ncard := by
  let C := r / (finrank ℝ E + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨b, hb, he⟩ := (discreteCost_lattice L).exists_basis rfl
  let u (i : Fin (finrank ℝ E)) : Finset ℝ :=
    (Finset.range (⌊C / latticeMin L i⌋₊ + 1)).image Nat.cast
  have hb_i (i) (a) (ha : a ∈ u i) : a • b i ∈ L ∧ ‖a • b i‖ ≤ C := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    constructor
    · rw [Nat.cast_smul_eq_nsmul]; exact L.toAddSubgroup.nsmul_mem (hb i) j
    have hpos := latticeMin_pos L i.isLt
    rw [norm_smul, Real.norm_natCast, he]
    exact (le_div_iff₀ hpos).mp
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
        (Nat.floor_le (div_nonneg hC hpos.le)))
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_le_card_of_basis (points_finite L r) b (fun _ => by positivity) u ?_ ?_
  · intro i
    unfold u
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range,
      Nat.cast_add, Nat.cast_one]
    exact max_le (by simp) (Nat.lt_floor_add_one _).le
  intro a ha
  refine mem_points.mpr ⟨L.sum_mem (fun i _ => (hb_i i _ (ha i)).1), ?_⟩
  refine (norm_sum_le ..).trans
    ((Finset.sum_le_sum (fun i _ => (hb_i i _ (ha i)).2)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC).trans
    (mul_div_cancel₀ _ (by positivity)).le
public def k (n m : ℕ) : ℝ := ((n : ℝ) + 2) ^ m
lemma k_one (n) : k n 1 = n + (2:ℝ) := pow_one _
lemma k_le (n) : Monotone (k n) := fun _ _ h => pow_le_pow_right₀ (by linarith) h
lemma one_le_k (n m) : 1 ≤ k n m := one_le_pow₀ (by linarith)
lemma k_pos (n m) : 0 < k n m := one_pos.trans_le (one_le_k ..)
lemma k_mul (n a b) : k n a * k n b = k n (a+b) := (pow_add ..).symm
lemma k_pow (n a b) : k n a ^ b = k n (a*b) := (pow_mul ..).symm
lemma two_le_k (n) : 2 ≤ k n 1 := by rw [k_one]; simp
lemma nat_le_k (n) : n ≤ k n 1 := by rw [k_one]; simp
lemma k_le_error (n m) (h : m ≤ (n+2)^3) : k n m ≤ gonError n := k_le n h
public def profile (r : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (finrank ℝ E), max 1 (r / latticeMin L i)
omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_nonneg (r) : 0 ≤ profile L r := Finset.prod_nonneg (fun _ _ => by positivity)
omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_scale {c a : ℝ} (hc : 1 ≤ c) (ha : c ≤ a) (r : ℝ) :
    profile L (c*r) ≤ a^(finrank ℝ E) * profile L r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) ha _) (profile_nonneg L r))
  unfold profile
  nth_rw 2 [← Finset.card_range (finrank ℝ E)]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
  rw [mul_div_assoc]
  exact max_le (one_le_mul_of_one_le_of_one_le hc (le_max_left ..))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by linarith))
theorem card_le_profile (r : ℝ) :
    (points L r).ncard ≤ k (finrank ℝ E) (2 * finrank ℝ E) * profile L r := by
  rw [← k_pow]
  refine (card_le L r).trans (le_trans ?_ (profile_scale L (c := 4) (by norm_num) ?_ r))
  · simp_rw [← mul_div_assoc, ← mul_assoc, show (2:ℝ) * 2 = 4 by norm_num]; exact le_rfl
  · rw [show 4 = (2:ℝ)^2 by norm_num]; unfold k; gcongr; simp
theorem profile_le_card (r : ℝ) (hr : 0 ≤ r) :
    profile L r ≤ k (finrank ℝ E) (finrank ℝ E) * (points L r).ncard := by
  have h := profile_scale L (c := finrank ℝ E + 1) (a := finrank ℝ E + 2)
    (by linarith) (by linarith) (r / (finrank ℝ E + 1))
  rw [mul_div_cancel₀ _ (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_card L r hr) (by positivity))
theorem count (r : ℝ) (hr : 0 ≤ r) {n} (hn : finrank ℝ E = n) :
    let N := (points L r).ncard
    let P := ∏ i ∈ Finset.range n, max 1 (r / latticeMin L i)
    P ≤ gonError n * N ∧ (N : ℝ) ≤ gonError n * P := by
  subst n
  exact ⟨(profile_le_card L r hr).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (Nat.cast_nonneg _)),
    (card_le_profile L r).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (profile_nonneg ..))⟩
omit [IsZLattice ℝ L] in
private theorem exists_reduced {n : ℕ} (R : Fin n → ℝ)
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ points L (R i)) :
    ∃ a : Basis (Fin n) ℝ E, (∀ i, a i ∈ points L (R i)) ∧
      ∀ i, ∀ x ∈ points L (R i), |a.repr x i| < 1 → a.repr x i = 0 := by
  have hs : {a : Basis (Fin n) ℝ E | ∀ i, a i ∈ points L (R i)}.Finite :=
    (Set.Finite.pi' (fun i => points_finite L (R i))).preimage
      (DFunLike.coe_injective.injOn)
  obtain ⟨a, ha, hm⟩ := Set.exists_min_image _ (fun a : Basis (Fin n) ℝ E => |b.det a|) hs ⟨b, hb⟩
  refine ⟨a, ha, fun i x hx he => ?_⟩
  by_contra hn
  obtain ⟨c, hc⟩ := Gauge.exists_basis_det a
    (show a.det (update (⇑a) i x) ≠ 0 by rwa [Gauge.det_update])
  have h := hm c (fun j => by
    rw [hc]
    rcases eq_or_ne j i with rfl | hji
    · rwa [update_self]
    · rw [update_of_ne hji]; exact ha j)
  rw [← b.det_mul_det a c, abs_mul, hc, Gauge.det_update] at h
  exact h.not_gt (mul_lt_of_lt_one_right (abs_pos.mpr (b.isUnit_det a).ne_zero) he)
theorem lattice_basis_of_small_box {n : ℕ} (hn : finrank ℝ E = n)
    (a : Basis (Fin n) ℝ E) (ha : ∀ i, a i ∈ L)
    (h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, (b i : E) = a i := by
  let z (i) : L := ⟨a i, ha i⟩
  have hs : ⊤ ≤ Submodule.span ℤ (Set.range z) := by
    intro x _
    let m (i) := round (a.repr x i)
    let y := ∑ i, m i • z i
    have ey : (y : E) = ∑ i, (m i : ℝ) • a i := by simp [y, z, Int.cast_smul_eq_zsmul]
    have he : (x : E) - y = 0 := by
      apply h _ (L.sub_mem x.prop y.prop)
      intro i
      rw [map_sub, Finsupp.sub_apply, ey, a.repr_sum_self]
      exact abs_sub_round _
    rw [show x = y from Subtype.ext (sub_eq_zero.mp he)]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  have hi := linearIndependent_of_top_le_span_of_card_le_finrank hs
    (by rw [Fintype.card_fin, ZLattice.rank ℝ, hn])
  exact ⟨Basis.mk hi hs, fun i => by rw [Basis.coe_mk]⟩
theorem short_basis {n} (hn : finrank ℝ E = n) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, ‖b i‖ ≤ k n n * latticeMin L i := by
  have hi (i : Fin n) : i.val < finrank ℝ E := hn.symm ▸ i.isLt
  let R (i : Fin n) := k n i.val * latticeMin L i
  have hR i : 0 < R i := mul_pos (k_pos ..) (latticeMin_pos L (hi i))
  have hmono (j i : Fin n) (hji : j < i) : k n 1 * R j ≤ R i := by
    unfold R
    rw [← mul_assoc, mul_comm (k n 1), k_mul]
    exact mul_le_mul (k_le n hji)
      ((discreteCost_lattice L).minimum_mono (Fin.le_def.mp hji.le) (hi i))
      (latticeMin_pos L (hi j)).le (k_pos ..).le
  obtain ⟨d, hd, he⟩ := (discreteCost_lattice L).exists_basis hn
  obtain ⟨a, ha, ha'⟩ := exists_reduced L R d (fun i =>
    mem_points.mpr ⟨hd i, (he i).trans_le (le_mul_of_one_le_left
      (latticeMin_pos L (hi i)).le (one_le_k ..))⟩)
  simp_rw [mem_points] at ha
  suffices h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0 by
    obtain ⟨b, hb⟩ := lattice_basis_of_small_box L hn a (fun i => (ha i).1) h
    refine ⟨b, fun i => ?_⟩
    rw [← Submodule.norm_coe, hb]
    exact (ha i).2.trans (mul_le_mul_of_nonneg_right (k_le n i.isLt.le)
      (latticeMin_pos L (hi i)).le)
  intro x hx h
  by_contra hne
  obtain ⟨i, himem, himax⟩ := Finset.exists_max_image (a.repr x).support id
    (Finsupp.support_nonempty_iff.mpr (by simpa))
  refine (Finsupp.mem_support_iff.mp himem)
    (ha' i x (mem_points.mpr ⟨hx, ?_⟩) ((h i).trans_lt (by norm_num)))
  rw [← a.sum_repr x]
  refine (norm_sum_le ..).trans ?_
  have hj j : ‖a.repr x j • a j‖ ≤ R j / 2 := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul, ← one_div]
    exact mul_le_mul (h j) (ha j).2 (norm_nonneg _) (by norm_num)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_halves (R i)]
  refine add_le_add (hj i) ((mul_le_mul_iff_right₀ (k_pos n 1)).mp ?_)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (R i / 2) (fun j hj' => ?_)).trans ?_
  · by_cases hz : a.repr x j = 0
    · rw [hz, zero_smul, norm_zero, mul_zero]
      exact (half_pos (hR i)).le
    have hle : j ≤ i := himax j (Finsupp.mem_support_iff.mpr hz)
    refine (mul_le_mul_of_nonneg_left (hj j) (k_pos ..).le).trans ?_
    rw [← mul_div_assoc]
    gcongr
    exact hmono j i (hle.lt_of_ne (Finset.mem_erase.mp hj').1)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (nat_le_k n)) (half_pos (hR i)).le
    exact_mod_cast (Finset.card_erase_le ..).trans_eq (by simp)
open MeasureTheory Bornology
open scoped Pointwise ENNReal
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
omit [MeasurableSpace E] [BorelSpace E] in
theorem min_nonneg (i) : 0 ≤ latticeMin L i := by
  by_cases h : i < finrank ℝ E
  · exact (latticeMin_pos L h).le
  unfold latticeMin minimum
  rw [Set.eq_empty_of_forall_notMem (s := {t | i < finrank ℝ
    (lowSpan ℝ (L : Set E) (‖·‖) t)}) (fun _ ht => h (lt_of_lt_of_le ht (Submodule.finrank_le _))),
    Real.sInf_empty]
public def radius (n : ℕ) : ℝ := gonError n * latticeMin L (n-1)
omit [MeasurableSpace E] [BorelSpace E] in
lemma radius_nonneg (n) : 0 ≤ radius L n :=
  mul_nonneg (by linarith [gonError_ge n]) (min_nonneg ..)
omit [μ.IsAddHaarMeasure] in
theorem domain {n} (hn : finrank ℝ E = n) :
    ∃ F, IsAddFundamentalDomain L F μ ∧ F ⊆ closedBall (0 : E) (radius L n) := by
  obtain ⟨b, hb⟩ := short_basis L hn
  let a := b.ofZLatticeBasis ℝ L
  refine ⟨_, ZLattice.isAddFundamentalDomain b μ, fun x hx => ?_⟩
  have hw (i : Fin n) : ‖a.repr x i • a i‖ ≤ k n n * latticeMin L (n-1) := by
    obtain ⟨hl, hu⟩ := (ZSpan.mem_fundamentalDomain a).mp hx i
    rw [norm_smul, Real.norm_of_nonneg hl]
    unfold a; rw [Basis.ofZLatticeBasis_apply, Submodule.norm_coe]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu.le).trans ((hb i).trans ?_)
    exact mul_le_mul_of_nonneg_left ((discreteCost_lattice L).minimum_mono
      (by omega) (by have := i.isLt; omega)) (k_pos ..).le
  rw [mem_closedBall, dist_zero_right, ← a.sum_repr x]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => hw i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, radius]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (nat_le_k n)
    (k_pos n n).le).trans ?_) (min_nonneg ..)
  rw [k_mul]
  exact k_le_error _ _ (by ring_nf; omega)
omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L] in
lemma tsum_points {s : Set E} (hs : IsBounded s) (v : ℝ≥0∞) :
    (∑' x : L, if (x : E) ∈ s then v else 0) = (s ∩ L).ncard * v := by
  let t := {x : L | (x : E) ∈ s}
  have e : Subtype.val '' t = s ∩ L := by ext; simp [t, and_comm]
  have ht : t.Finite := Set.Finite.of_finite_image
    (e.symm ▸ finite_inter_discrete L hs) Subtype.val_injective.injOn
  rw [← e, Set.ncard_image_of_injective _ Subtype.val_injective,
    tsum_eq_sum (s := ht.toFinset)
      (fun x hx => if_neg (fun h : (x:E) ∈ s => hx (ht.mem_toFinset.mpr h)))]
  rw [Set.ncard_eq_toFinset_card t ht, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun x hx => if_pos (ht.mem_toFinset.mp hx))
theorem measure_compare {n} (hn : finrank ℝ E = n)
    {s t : Set E} (ht : IsBounded t)
    (h : ∀ x ∈ s, closedBall x (radius L n) ⊆ t) :
    μ.real s ≤ (t ∩ L).ncard * ZLattice.covolume L μ ∧
    (s ∩ L).ncard * ZLattice.covolume L μ ≤ μ.real t := by
  have : VAddInvariantMeasure L E μ := ⟨fun x u _ => measure_preimage_vadd μ (x:E) u⟩
  obtain ⟨F, hF, hf⟩ := domain L μ hn
  have hdist (x : L) {y : E} (hy : y ∈ x +ᵥ F) : dist y x ≤ radius L n := by
    obtain ⟨z, hz, rfl⟩ := hy
    change dist ((x:E) + z) x ≤ _
    simpa using hf hz
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF]
  constructor
  · have : μ s ≤ (t ∩ L).ncard * μ F := by
      rw [hF.measure_eq_tsum', ← tsum_points L ht]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      · exact (measure_mono Set.inter_subset_right).trans_eq (measure_vadd μ x F)
      next hx =>
        have he : s ∩ (x +ᵥ F) = ∅ := Set.eq_empty_of_forall_notMem (fun y hy =>
          hx (h y hy.1 (mem_closedBall'.mpr (hdist x hy.2))))
        rw [he, measure_empty]
    have hfb := isBounded_closedBall.subset hf
    simpa [measureReal_def] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) hfb.measure_lt_top.ne) this
  · have hs : IsBounded s := ht.subset
      (fun x hx => h x hx (mem_closedBall_self (radius_nonneg ..)))
    have : (s ∩ L).ncard * μ F ≤ μ t := by
      rw [hF.measure_eq_tsum' t, ← tsum_points L hs]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      next hx =>
        exact (measure_vadd μ x F).symm.trans_le
          (measure_mono (fun y hy => ⟨h x hx (hdist x hy), hy⟩))
      exact zero_le
    simpa [measureReal_def] using ENNReal.toReal_mono ht.measure_lt_top.ne this
public def prodMin (n : ℕ) := ∏ i ∈ Finset.range n, latticeMin L i
omit [MeasurableSpace E] [BorelSpace E] in
lemma prodMin_pos {n} (hn : finrank ℝ E = n) : 0 < prodMin L n :=
  Finset.prod_pos fun _ hi => latticeMin_pos L (by rw [hn]; exact Finset.mem_range.mp hi)
omit [MeasurableSpace E] [BorelSpace E] in
theorem profile_mul {n} (hn : finrank ℝ E = n) {r : ℝ} (hr : radius L n ≤ r) :
    profile L r * prodMin L n = r^n := by
  subst n
  unfold profile prodMin
  rw [← Finset.prod_mul_distrib]
  conv_rhs => rw [← Finset.card_range (finrank ℝ E), ← Finset.prod_const]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hpos := latticeMin_pos L hi
  have hle : latticeMin L i ≤ r :=
    ((discreteCost_lattice L).minimum_mono (j := finrank ℝ E - 1)
      (by omega) (by omega)).trans
        ((le_mul_of_one_le_left (min_nonneg ..) (gonError_ge _)).trans hr)
  rw [max_eq_right ((one_le_div hpos).mpr hle), div_mul_cancel₀ _ hpos.ne']
theorem covol_estimate {n} (hn : finrank ℝ E = n)
    (hμ : ∀ r : ℝ, 0 ≤ r → μ.real (closedBall (0 : E) r) = (2*r)^n) :
    prodMin L n ≤ k n (2*n) * ZLattice.covolume L μ ∧
    ZLattice.covolume L μ ≤ k n (3*n) * prodMin L n := by
  let r := radius L n + 1
  have hr : radius L n < r := lt_add_one _
  have hr0 := (radius_nonneg L n).trans_lt hr
  have h2r : r ≤ 2*r := by linarith
  obtain ⟨h₁, h₂⟩ := measure_compare L μ hn
    (s := closedBall (0:E) r) (t := closedBall (0:E) (2*r)) isBounded_closedBall
    (fun x hx y hy => (dist_triangle y x 0).trans (by
      rw [mem_closedBall] at hx hy; linarith))
  rw [hμ r hr0.le] at h₁
  rw [hμ _ (hr0.le.trans h2r), ← mul_assoc, mul_pow] at h₂
  have hv := ZLattice.covolume_pos L μ
  have hp t : 0 < profile L t := Finset.prod_pos (fun _ _ => by positivity)
  constructor
  · apply (mul_le_mul_iff_right₀ (hp (2*r))).mp
    rw [profile_mul L hn (hr.le.trans h2r), ← mul_assoc, mul_comm _ (k _ _)]
    exact h₁.trans (mul_le_mul_of_nonneg_right (hn ▸ card_le_profile L (2*r)) hv.le)
  · apply (mul_le_mul_iff_right₀ (hp r)).mp
    rw [mul_left_comm (profile _ r) (k n _), profile_mul L hn hr.le]
    have h := profile_le_card L r hr0.le
    rw [hn] at h
    refine (mul_le_mul_of_nonneg_right h hv.le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h₂ (k_pos ..).le).trans ?_
    rw [show 3*n = n + 2*n by omega, ← k_mul, ← k_pow, ← mul_assoc]
    have : 2 * 2 ≤ k n 2 := by
      rw [← k_mul n 1 1]
      exact mul_self_le_mul_self zero_le_two (two_le_k n)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) this _) (k_pos ..).le) (by positivity)
end GoN
open MeasureTheory Fintype
namespace GoN
variable {ι : Type*} [Fintype ι]
variable (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
theorem covol_pi :
    prodMin L (card ι) ≤ k (card ι) (2 * card ι) * ZLattice.covolume L volume ∧
    ZLattice.covolume L volume ≤ k (card ι) (3 * card ι) * prodMin L (card ι) :=
  covol_estimate L volume (Module.finrank_fintype_fun_eq_card ℝ) (fun r hr => by
    rw [measureReal_def, Real.volume_pi_closedBall _ hr,
      ENNReal.toReal_ofReal (by positivity)])
theorem det_le [DecidableEq ι] (x : ι → ι → ℝ) :
    |(Pi.basisFun ℝ ι).det x| ≤ k (card ι) (card ι) * ∏ i, ‖x i‖ := by
  rw [Basis.det_apply, Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (∏ i, ‖x i‖) (fun σ _ => ?_)).trans ?_
  · rw [abs_mul, ← Int.cast_abs, show |(Equiv.Perm.sign σ : ℤ)| = 1 by simp, Int.cast_one,
      one_mul, Finset.abs_prod]
    simp_rw [Basis.toMatrix_apply, Pi.basisFun_repr]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => norm_le_pi_norm (x i) (σ i))
  · rw [nsmul_eq_mul, Finset.card_univ, card_perm]
    gcongr
    refine le_trans (b := (card ι : ℝ) ^ card ι) (by exact_mod_cast Nat.factorial_le_pow _) ?_
    unfold k; gcongr; simp
theorem det_short [DecidableEq ι] (e : ι ≃ Fin (card ι)) (x : ι → ι → ℝ)
    (h : ∀ i, ‖x i‖ ≤ k (card ι) (card ι) * latticeMin L (e i)) :
    |(Pi.basisFun ℝ ι).det x| ≤ gonError (card ι) * ZLattice.covolume L volume := by
  have hm : ∏ i, latticeMin L (e i) = prodMin L (card ι) :=
    (e.prod_comp (fun i => latticeMin L i.val)).trans (Fin.prod_univ_eq_prod_range ..)
  refine (det_le x).trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ => norm_nonneg _) (fun i _ => h i)) (k_pos ..).le).trans ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hm,
    k_pow, ← mul_assoc, k_mul]
  refine (mul_le_mul_of_nonneg_left (covol_pi L).1 (k_pos ..).le).trans ?_
  rw [← mul_assoc, k_mul]
  exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
    (ZLattice.covolume_pos L volume).le
theorem covol_mul_det [DecidableEq ι] (b : Basis ι ℤ L) (x : ι → ι → ℝ) :
    ZLattice.covolume L volume * |(b.ofZLatticeBasis ℝ L).det x| =
      |(Pi.basisFun ℝ ι).det x| := by
  rw [ZLattice.covolume_eq_det L b, ← Pi.basisFun_det_apply]
  have e : ((↑) : L → _) ∘ b = ⇑(b.ofZLatticeBasis ℝ L) :=
    funext (fun _ => (Basis.ofZLatticeBasis_apply ..).symm)
  rw [e, ← abs_mul, Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
    Basis.toMatrix_mul_toMatrix]
theorem basis (e : ι ≃ Fin (card ι)) :
    ∃ b : Basis ι ℤ L, ∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x, latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖ := by
  have hn : finrank ℝ (ι → ℝ) = card ι := Module.finrank_fintype_fun_eq_card ℝ
  obtain ⟨d, hd⟩ := short_basis L hn
  let b := d.reindex e.symm
  have hb i : ‖b i‖ ≤ k (card ι) (card ι) * latticeMin L (e i) := by
    rw [show b i = d (e i) from Basis.reindex_apply ..]
    exact hd _
  let a := b.ofZLatticeBasis ℝ L
  refine ⟨b, fun i => ⟨(hb i).trans ?_, fun x => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega)) (min_nonneg ..)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' := norm_pos_iff.mpr hx
  let c := latticeMin L (e i) / ‖x‖
  have hc : 0 ≤ c := div_nonneg (min_nonneg ..) hx'.le
  have hj (j) : ‖update (⇑a) i (c • x) j‖ ≤ k (card ι) (card ι) * latticeMin L (e j) := by
    rcases eq_or_ne j i with rfl | h
    · rw [update_self, norm_smul, Real.norm_of_nonneg hc]
      unfold c
      rw [div_mul_cancel₀ _ hx'.ne']
      exact le_mul_of_one_le_left (min_nonneg ..) (one_le_k ..)
    · unfold a
      rw [update_of_ne h, Basis.ofZLatticeBasis_apply]
      exact hb j
  have h := det_short L e _ hj
  unfold a at h
  rw [← covol_mul_det L b, Gauge.det_update, mul_comm (gonError _),
    mul_le_mul_iff_right₀ (ZLattice.covolume_pos L volume), map_smul, Finsupp.smul_apply,
    smul_eq_mul, abs_mul, abs_of_nonneg hc] at h
  exact (div_le_iff₀ hx').mp (by rwa [mul_div_right_comm])
end GoN
open GoN
theorem GonLaws.assemblyStep : GonLaws where
  count L _ _ r hr := GoN.count L r hr (Module.finrank_fintype_fun_eq_card ℝ)
  basis L _ _ := GoN.basis L
  volume_le_count L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).1
  count_le_volume L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).2
  covolume L _ _ :=
    ⟨(covol_pi L).1.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (ZLattice.covolume_pos L volume).le),
     (covol_pi L).2.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (prodMin_pos L (Module.finrank_fintype_fun_eq_card ℝ)).le)⟩
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Operator in
theorem GoN.isCompact_box (B D : ℝ) (hD : 0 < D) :
    IsCompact {g : GL ι ℝ | (∀ i j, |g.val i j| ≤ B) ∧ D ≤ |g.val.det|} := by
  have hc : IsCompact {M : Matrix ι ι ℝ | ∀ i j, |M i j| ≤ B} := by
    have hp : IsCompact {x : ι → ι → ℝ | ∀ i j, |x i j| ≤ B} :=
      isCompact_pi_infinite (fun _ : ι => isCompact_pi_infinite (fun _ : ι =>
        show IsCompact {a : ℝ | |a| ≤ B} by simp only [abs_le]; exact isCompact_Icc))
    exact hp
  have he : Topology.IsEmbedding (Units.val : GL ι ℝ → Matrix ι ι ℝ) :=
    (Units.isOpenEmbedding_val (R := Matrix ι ι ℝ)).isEmbedding
  refine he.isCompact_preimage' (hc.inter_right
    (isClosed_le continuous_const continuous_id.matrix_det.abs)) ?_
  rintro M ⟨-, hm⟩
  exact (M.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp (hD.trans_le hm))))
namespace GoN
private theorem exists_lattice (g : GL ι ℝ) :
    ∃ (L : Submodule ℤ (ι → ℝ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
        (b : Basis ι ℤ L), ∀ i j, (b j : ι → ℝ) i = g.val i j := by
  let c := fun j i => g.val i j
  obtain ⟨a, ha⟩ := Gauge.exists_basis_det (Pi.basisFun ℝ ι)
    (show (Pi.basisFun ℝ ι).det c ≠ 0 by
      rw [Pi.basisFun_det_apply, show of c = g.val.transpose from rfl, det_transpose]
      exact (g.val.isUnit_iff_isUnit_det.mp g.isUnit).ne_zero)
  exact ⟨_, inferInstance, inferInstance, a.restrictScalars ℤ,
    fun i j => by rw [Basis.restrictScalars_apply, ha]⟩
variable {L : Submodule ℤ (ι → ℝ)} (b : Basis ι ℤ L) (g : GL ι ℝ)
variable (hb : ∀ i j, (b j : ι → ℝ) i = g.val i j)
include hb
private theorem mul_repr (x : L) (i : ι) :
    (∑ j, g.val i j * (b.repr x j : ℝ)) = (x : ι → ℝ) i := by
  have h := congrArg (fun y : L => (y : ι → ℝ) i) (b.sum_repr x)
  simpa [-Basis.sum_repr, hb, mul_comm] using h
private theorem exists_change (c : Basis ι ℤ L) :
    ∃ m : GL ι ℤ, ∀ i j, (c j : ι → ℝ) i =
      (g * GeneralLinearGroup.map (Int.castRingHom ℝ) m).val i j := by
  have hu := b.isUnit_det c
  rw [Basis.det_apply, ← isUnit_iff_isUnit_det] at hu
  refine ⟨hu.unit, fun i j => ?_⟩
  rw [Units.val_mul, mul_apply]
  simp only [GeneralLinearGroup.map_apply, IsUnit.unit_spec, Basis.toMatrix_apply]
  exact (mul_repr b g hb (c j) i).symm
variable [DiscreteTopology L] [IsZLattice ℝ L]
private theorem covol_gl : ZLattice.covolume L volume = |g.val.det| := by
  rw [ZLattice.covolume_eq_det L b,
    show of (((↑) : L → _) ∘ b) = g.val.transpose from Matrix.ext (fun i j => hb j i),
    det_transpose]
private theorem leMin {δ : ℝ}
    (hx : ∀ x : ι → ℤ, x ≠ 0 → δ ≤ ‖g.val *ᵥ (Int.cast ∘ x)‖)
    (i : ℕ) (hi : i ∈ Finset.range (card ι)) : δ ≤ latticeMin L i := by
  obtain ⟨x, hL, hne, he⟩ := (discreteCost_lattice L).exists_eq (i := i)
    (by rw [Module.finrank_fintype_fun_eq_card]; exact Finset.mem_range.mp hi)
  let z := fun j => b.repr (⟨x, hL⟩ : L) j
  have e : g.val *ᵥ (Int.cast ∘ z) = x :=
    funext (mul_repr b g hb (⟨x, hL⟩ : L))
  have hz : z ≠ 0 := by
    intro h
    have ez : Int.cast (R := ℝ) ∘ z = 0 := by rw [h]; ext; simp
    exact hne (by rw [← e, ez, mulVec_zero])
  exact (show δ ≤ ‖x‖ by rw [← e]; exact hx z hz).trans_eq he
end GoN
theorem MahlerCompact.assemblyStep : MahlerCompact where
  compact ι _ _ d δ hδ := by
    let n := card ι
    let C := k n (2*n)
    have hc := k_pos n (2*n)
    refine ⟨_, isCompact_box (gonError n * (C*d / δ^(n-1))) (δ^n / C)
      (div_pos (pow_pos hδ _) hc), fun g hd hx => ?_⟩
    obtain ⟨L, _, _, b, hb⟩ := exists_lattice g
    have hd' : ZLattice.covolume L volume ≤ d := by rwa [covol_gl b g hb]
    have hprod : prodMin L n ≤ C * d :=
      (covol_pi L).1.trans (mul_le_mul_of_nonneg_left hd' hc.le)
    have hl := leMin b g hb hx
    have hdlo : δ^n ≤ prodMin L n := by
      exact (show δ ^ n = ∏ _ ∈ Finset.range n, δ from by simp).trans_le
        (Finset.prod_le_prod (fun _ _ => hδ.le) hl)
    have hu (i) (hi : i ∈ Finset.range n) : latticeMin L i ≤ C*d / δ^(n-1) := by
      refine (le_div_iff₀ (pow_pos hδ _)).mpr (le_trans ?_ hprod)
      rw [prodMin, ← Finset.mul_prod_erase _ _ hi]
      refine mul_le_mul_of_nonneg_left ?_ (min_nonneg ..)
      rw [show n-1 = ((Finset.range n).erase i).card by rw [Finset.card_erase_of_mem hi,
        Finset.card_range], ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hδ.le)
        (fun j hj => hl j (Finset.mem_erase.mp hj).2)
    let e := Fintype.equivFin ι
    obtain ⟨b', hb'⟩ := GoN.basis L e
    obtain ⟨m, hm⟩ := exists_change b g hb b'
    refine ⟨m, fun i j => ?_, ?_⟩
    · rw [← hm]
      exact (norm_le_pi_norm (b' j : ι → ℝ) i).trans ((hb' j).1.trans
        (mul_le_mul_of_nonneg_left (hu (e j) (Finset.mem_range.mpr (e j).isLt))
          (zero_le_one.trans (gonError_ge n))))
    · rw [← covol_gl b' _ hm]
      exact (div_le_iff₀' hc).mpr (hdlo.trans (covol_pi L).1)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module Matrix
open scoped InnerProductSpace
public def gaussian : Subring ℂ := GaussianInt.toComplex.range
theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩
theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩
public class TransferLaws : Prop where
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Transference ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open scoped RealInnerProductSpace
namespace TransferProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
section Blichfeldt
open MeasureTheory ZSpan
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem exists_short (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E)
    {r : ℝ} (hr : 0 < r) (hd : |e.toBasis.det b| < r ^ finrank ℝ E) :
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ≤ r * √(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hm : MeasurableSet (r • fundamentalDomain e.toBasis) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image'
      (fundamentalDomain_measurableSet _)
  have (p : Submodule ℤ E) : VAddInvariantMeasure p E μ :=
    inferInstanceAs (VAddInvariantMeasure p.toAddSubgroup E μ)
  have hmeas (p : Submodule ℤ E) : MeasurableVAdd p E :=
    inferInstanceAs (MeasurableVAdd p.toAddSubgroup E)
  have hlt : μ (fundamentalDomain b) < μ (r • fundamentalDomain e.toBasis) := by
    rw [measure_fundamentalDomain b μ e.toBasis, μ.addHaar_smul_of_nonneg hr.le]
    exact (ENNReal.mul_lt_mul_iff_left
      ((ZSpan.isAddFundamentalDomain e.toBasis μ).measure_ne_zero (NeZero.ne μ))
      (fundamentalDomain_isBounded _).measure_lt_top.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd)
  obtain ⟨x, y, hxy, h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain b μ) hm.nullMeasurableSet hlt
  obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, _, ⟨t, ht, rfl⟩, he⟩ := Set.not_disjoint_iff.mp h
  refine ⟨_, (x-y).property, fun h => sub_ne_zero.mpr hxy (Subtype.ext h), ?_⟩
  change y.val + r • t = x.val + r • s at he
  rw [show (x-y).val = r • (t-s) by
       rw [Submodule.coe_sub, smul_sub]; linear_combination (norm := abel) -he,
      norm_smul, Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [le_sqrt (norm_nonneg _) (by positivity), ← e.sum_sq_norm_inner_right]
  rw [Module.finrank_eq_card_basis b]
  apply le_trans (b := ∑ _i : ι, (1 : ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_one₀ (norm_nonneg _)
  have hs := hs i
  have ht := ht i
  simp only [e.coe_toBasis_repr_apply, e.repr_apply_apply, Set.mem_Ico] at hs ht
  rw [Real.norm_eq_abs, abs_le, inner_sub_right]
  constructor <;> linarith
private theorem dual_basis (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    ∃ c : Basis ι ℝ E, (∀ i x, ⟪c i, x⟫ = b.repr x i) ∧
      |e.toBasis.det c| * |e.toBasis.det b| = 1 := by
  let D : E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let c := b.dualBasis.map (LinearMap.toContinuousLinearMap.trans D.symm)
  have h (i : ι) (x : E) : ⟪c i, x⟫ = b.repr x i := by
    change D (c i) x = _
    rw [Basis.map_apply, LinearEquiv.trans_apply, D.apply_symm_apply]
    exact b.dualBasis_apply i x
  refine ⟨c, h, ?_⟩
  have hd : (e.toBasis.toMatrix c).transpose * e.toBasis.toMatrix b = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      e.coe_toBasis_repr_apply, e.repr_apply_apply, real_inner_comm (c i)]
    rw [e.sum_inner_mul_inner, h]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← abs_mul, Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_mul, hd, Matrix.det_one, abs_one]
end Blichfeldt
private def Dual (Γ : Submodule ℤ E) (y : E) : Prop :=
  ∀ z ∈ Γ, ∃ n : ℤ, ⟪y, z⟫ = n
private theorem short_dual [Nontrivial E] (Γ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Γ : Set E) = ⊤)
    {h : ℝ} (hh : 0 < h) (hΓ : ∀ x ∈ Γ, x ≠ 0 → 2 * finrank ℝ E < ‖x‖ * h) :
    ∃ y, Dual Γ y ∧ y ≠ 0 ∧ ‖y‖ ≤ h := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have : DiscreteTopology Γ := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_iff]
    rintro _ rfl
    refine ⟨2 * finrank ℝ E / h, by positivity, fun x hx => Subtype.ext ?_⟩
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hh] at hx
    exact of_not_not (fun h => hx.asymm (hΓ _ x.property h))
  have : IsZLattice ℝ Γ := ⟨hspan⟩
  let b := Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)
  let a := b.ofZLatticeBasis ℝ Γ
  let e := stdOrthonormalBasis ℝ E
  let s := √(finrank ℝ E)
  have hs : 0 < s := by positivity
  have hs' : s ^ 2 = (finrank ℝ E : ℝ) := sq_sqrt hn.le
  have hd : (2*s/h) ^ finrank ℝ E ≤ |e.toBasis.det a| := by
    by_contra! hh'
    obtain ⟨x, hx, hx0, hxn⟩ := exists_short _ _ (by positivity) hh'
    rw [b.ofZLatticeBasis_span ℝ] at hx
    refine (hΓ x hx hx0).not_ge ((mul_le_mul_of_nonneg_right hxn hh.le).trans ?_)
    change 2*s/h*s*h ≤ _
    rw [mul_right_comm, div_mul_cancel₀ _ hh.ne', mul_assoc, ← sq, hs']
  obtain ⟨c, hc, hcd⟩ := dual_basis e a
  have hd' : |e.toBasis.det c| < (h/s) ^ finrank ℝ E := by
    by_contra! hh'
    have := mul_le_mul hh' hd (by positivity) (abs_nonneg _)
    rw [hcd, ← mul_pow, show h / s * (2*s/h) = 2 by field_simp] at this
    exact (one_lt_pow₀ (by norm_num) Module.finrank_pos.ne').not_ge this
  obtain ⟨y, hy, hy0, hyn⟩ := exists_short _ _ (by positivity) hd'
  refine ⟨y, ?_, hy0, hyn.trans (div_mul_cancel₀ _ hs.ne').le⟩
  obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  suffices ∀ z : Γ, ∃ n : ℤ, ⟪∑ i, m i • c i, (z : E)⟫ = n from
    fun z hz => this ⟨z, hz⟩
  intro z
  use ∑ i, m i * b.repr z i
  rw [sum_inner, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hc,
    b.ofZLatticeBasis_repr_apply ℝ, Int.cast_mul]
omit [FiniteDimensional ℝ E] in
private theorem primitive (Γ : Submodule ℤ E) (hs : Submodule.span ℝ (Γ : Set E) = ⊤)
    {y : E} (hd : Dual Γ y) (hy : y ≠ 0) :
    ∃ w, Dual Γ w ∧ ‖w‖ ≤ ‖y‖ ∧ ∃ z ∈ Γ, ⟪w, z⟫ = 1 := by
  let f := innerₛₗ ℝ y
  let H := ((f.toAddMonoidHom).comp Γ.toAddSubgroup.subtype).range.comap (Int.castAddHom ℝ)
  obtain ⟨d, hd'⟩ := IsAddCyclic.exists_generator (α := H)
  obtain ⟨z, hz⟩ := d.property
  change ⟪y, (z : E)⟫ = d.val at hz
  have ha (x : E) (hx : x ∈ Γ) : ∃ m : ℤ, ⟪y, x⟫ = m * (d.val : ℝ) := by
    obtain ⟨n, hn⟩ := hd x hx
    obtain ⟨m, hm⟩ := hd' ⟨n, ⟨⟨x, hx⟩, hn⟩⟩
    refine ⟨m, hn.trans ?_⟩
    have hm' : n = m * d.val := congrArg Subtype.val hm.symm
    exact_mod_cast hm'
  have hd0 : d.val ≠ 0 := by
    intro h
    have : Submodule.span ℝ (Γ : Set E) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun x hx => by
        obtain ⟨m, hm⟩ := ha x hx
        exact show ⟪y, x⟫ = 0 by simp [hm, h]
    exact hy (inner_self_eq_zero.mp (@this y (by simp [hs])))
  have hd1 : 1 ≤ |(d.val : ℝ)| := by exact_mod_cast (show 1 ≤ |d.val| by have := abs_pos.mpr hd0; omega)
  have hd2 : (d.val : ℝ) ≠ 0 := by exact_mod_cast hd0
  refine ⟨(d.val : ℝ)⁻¹ • y, ?_, ?_, z, z.property, by
    rw [real_inner_smul_left, hz, inv_mul_cancel₀ hd2]⟩
  · intro x hx
    obtain ⟨m, hm⟩ := ha x hx
    exact ⟨m, by rw [real_inner_smul_left, hm]; field_simp⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd1)
open Submodule
private def Near (r : ℝ) := ∃ n : ℤ, |r-n| ≤ 1/8
private def Hyp (n : ℕ) (h : ℝ) (Γ : Submodule ℤ E) (x : E) :=
  ∀ y, Dual Γ y → ‖y‖^2 ≤ n * h^2 → Near ⟪y, x⟫
private def Claim (h : ℝ) (n : ℕ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], finrank ℝ F = n →
  ∀ (Λ : Submodule ℤ F) (u : F), Hyp n h Λ u →
  ∃ z ∈ Λ, ‖u-z‖^2 * h^2 ≤ (n:ℝ)^3
variable {n : ℕ} {h : ℝ} {Γ : Submodule ℤ E} {x : E}
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem short_sq (hh : 0 < h) {w : E} (hw : ‖w‖ ≤ h) :
    ‖w‖^2 ≤ (↑(n+1 : ℕ):ℝ) * h^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
    (le_mul_of_one_le_left (by positivity) (by simp))
omit [FiniteDimensional ℝ E] in
private theorem combine (hh : 0 < h) {w : E} (hw : w ≠ 0)
    (ho : ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x‖^2 * h^2 ≤ (n:ℝ)^3)
    (hi : |⟪w, x⟫| * h ≤ (n+1) * ‖w‖) :
    ‖x‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have hl : ‖(ℝ ∙ w).orthogonalProjectionOnto x‖ * h ≤ n + 1 := by
    change ‖(ℝ ∙ w).starProjection x‖ * h ≤ _
    rw [starProjection_singleton, RCLike.ofReal_real_eq_id, norm_smul,
      Real.norm_eq_abs, abs_div, id_eq, abs_of_pos (sq_pos_of_pos hpos)]
    field_simp
    rwa [mul_comm ‖w‖]
  rw [norm_sq_eq_add_norm_sq_projection x (ℝ ∙ w), add_mul, ← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by positivity) hl _) ho).trans ?_
  push_cast
  nlinarith
private theorem near_small {r : ℝ} (hn : Near r) (hb : |r| ≤ 1/2) : |r| ≤ 1/8 := by
  obtain ⟨m, hm⟩ := hn
  have h : |m| < 1 := by
    have : |(m:ℝ)| < 1 := by rw [abs_le] at hb hm; rw [abs_lt]; constructor <;> linarith
    exact_mod_cast this
  have hm0 : m = 0 := by rw [abs_lt] at h; omega
  simpa [hm0] using hm
private theorem project (hh : 0 < h) (ih : Claim h n) (hn : finrank ℝ E = n+1)
    (hx : Hyp (n+1) h Γ x) {w : E} (hw : w ≠ 0)
    (he : (w ∈ Γ ∧ ‖w‖ * h ≤ 2 * (n+1)) ∨ (∀ z ∈ Γ, ⟪w, z⟫ = 0)) :
    ∃ z ∈ Γ, ‖x-z‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
  let W := (ℝ ∙ w)ᗮ
  let P := W.orthogonalProjectionOnto
  let Λ := Γ.map (P.toLinearMap.restrictScalars ℤ)
  have h₁ : Hyp n h Λ (P x) := by
    intro u hu hn
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
    apply hx u.val _ (hn.trans (by gcongr; omega))
    intro z hz
    rw [← inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hu _ ⟨_, hz, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hb⟩ := ih (finrank_orthogonal_span_singleton hw) _ _ h₁
  change ‖P x - P z‖^2 * _ ≤ _ at hb
  rcases he with ⟨hwΓ, hwh⟩ | he
  · let r := ⟪w, x-z⟫ / ‖w‖^2
    refine ⟨_, Γ.add_mem hz (Γ.smul_mem (round r) hwΓ), combine hh hw ?_ ?_⟩
    · rwa [map_sub, map_add, map_zsmul,
        orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    · have hr : r * ‖w‖^2 = ⟪w, x-z⟫ := div_mul_cancel₀ _ (by positivity)
      rw [← sub_sub, inner_sub_right, ← hr, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
      calc
        _ = |r - (round r : ℝ)| * (‖w‖ * h) * ‖w‖ := by ring
        _ ≤ 1/2 * (2 * (n+1)) * ‖w‖ := by gcongr; exact abs_sub_round r
        _ = _ := by ring
  · refine ⟨_, hz, combine hh hw (by rwa [map_sub]) ?_⟩
    rw [inner_sub_right, he _ hz, sub_zero]
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (by simp))
    by_contra! hbig
    have hne : ⟪w, x⟫ ≠ 0 := by intro h; rw [h, abs_zero, zero_mul] at hbig; exact hpos.asymm hbig
    let t := 1/2 / ⟪w, x⟫
    have hd : Dual Γ (t • w) := fun u hu =>
      ⟨0, by rw [real_inner_smul_left, he _ hu, mul_zero, Int.cast_zero]⟩
    have hs : ‖t • w‖ ≤ h := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      field_simp
      linarith
    have hnear := hx _ hd (short_sq hh hs)
    rw [real_inner_smul_left, div_mul_cancel₀ _ hne] at hnear
    have := near_small hnear (by norm_num)
    norm_num at this
omit [FiniteDimensional ℝ E] in
private theorem residue (hh : 0 < h) (hx : Hyp (n+1) h Γ x)
    {w : E} (hw : Dual Γ w) (hd : |⟪w, x⟫| ≤ 1/8) :
    |⟪w, x⟫| * h ≤ ‖w‖ := by
  by_contra! hbig
  have hd0 : 0 < |⟪w, x⟫| := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hbig) hh.le
  let m := ⌈1/4 / |⟪w, x⟫|⌉
  have hm : 1/4 ≤ m * |⟪w, x⟫| := (div_le_iff₀ hd0).mp (Int.le_ceil _)
  have hm' : m * |⟪w, x⟫| ≤ 1/2 := by
    have : ((m:ℝ)-1) * |⟪w, x⟫| < 1/4 :=
      (lt_div_iff₀ hd0).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
    linarith
  have hm0 : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < m * |⟪w, x⟫|) hd0.le
  have hd : Dual Γ ((m:ℝ) • w) := by
    intro z hz
    obtain ⟨k, hk⟩ := hw z hz
    use m*k
    rw [real_inner_smul_left, hk, Int.cast_mul]
  have hs : ‖(m:ℝ) • w‖ ≤ h := by
    rw [norm_smul, Real.norm_of_nonneg hm0.le]
    linarith [mul_le_mul_of_nonneg_left hbig.le hm0.le,
      mul_le_mul_of_nonneg_right hm' hh.le]
  have hb := near_small (hx _ hd (short_sq hh hs))
  rw [real_inner_smul_left, abs_mul, abs_of_pos hm0] at hb
  linarith [hb hm']
private theorem interpolate {t a d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : |d| ≤ 1/8) (h₁ : Near (a + t*d)) (h₂ : Near (a + (t-1)*d)) : Near a := by
  obtain ⟨m, hm⟩ := h₁
  have hk : |a+(t-1)*d-m| ≤ 1/8 := near_small (by
      obtain ⟨k, hk⟩ := h₂
      exact ⟨k-m, by rwa [Int.cast_sub, sub_sub_sub_cancel_right]⟩)
    (by rw [abs_le] at *; constructor <;> linarith)
  use m
  rcases le_total d 0 with h|h <;> rw [abs_le] at * <;>
    constructor <;> nlinarith
omit [FiniteDimensional ℝ E] in
private theorem restrict (hx : Hyp (n+1) h Γ x)
    {w z : E} (hw : Dual Γ w) (hs : ‖w‖ ≤ h) (hd : |⟪w, x⟫| ≤ 1/8)
    (hz : z ∈ Γ) (ho : ⟪w, z⟫ = 1) :
    let W := (ℝ ∙ w)ᗮ
    Hyp n h (Γ.comap (W.subtype.restrictScalars ℤ)) (W.orthogonalProjectionOnto x) := by
  intro W u hu hn
  have step (s : ℝ) (k : ℤ) (hk : ⟪(u:E), z⟫ + s = k) (hs' : |s| ≤ 1) :
      Near (⟪(u:E), x⟫ + s*⟪w, x⟫) := by
    rw [← real_inner_smul_left, ← inner_add_left]
    apply hx
    · intro v hv
      obtain ⟨m, hm⟩ := hw v hv
      have hv' : v - m • z ∈ W := mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hm, ho]
        ring)
      obtain ⟨l, hl⟩ := hu ⟨_, hv'⟩ (Γ.sub_mem hv (Γ.smul_mem m hz))
      change ⟪(u:E), v - m • z⟫ = _ at hl
      rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right] at hl
      use l + k*m
      rw [inner_add_left, real_inner_smul_left, hm, Int.cast_add, Int.cast_mul, ← hl, ← hk]
      ring
    · have hsw : ‖s • w‖ ≤ h := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans hs
      have : ⟪w, (u:E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp u.property
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w, this,
        mul_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add hn (pow_le_pow_left₀ (norm_nonneg _) hsw 2)
  let k := ⌈⟪(u:E), z⟫⌉
  let t := k - ⟪(u:E), z⟫
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.le_ceil _)
  have ht' : t ≤ 1 := sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact interpolate ht ht' hd
    (step _ k (by dsimp [t]; ring) (by rwa [abs_of_nonneg ht]))
    (step _ (k-1) (by dsimp [t]; push_cast; ring) (by rw [abs_le]; constructor <;> linarith))
private theorem main (hh : 0 < h) (N : ℕ) : Claim h N := by
  induction N with
  | zero =>
      intro E _ _ _ hn Γ x hx
      have : Subsingleton E := Module.finrank_zero_iff.mp hn
      exact ⟨0, Γ.zero_mem, by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
      intro E _ _ _ hn Γ x hx
      have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
      have : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hn]; omega)
      by_cases hopen : Submodule.span ℝ (Γ : Set E) ≠ ⊤
      · have horth := mt orthogonal_eq_bot_iff.mp hopen
        obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot horth
        exact project hh ih hn hx hw0 (.inr fun z hz => by
          rw [real_inner_comm]; exact hw z (subset_span hz))
      rw [not_ne_iff] at hopen
      by_cases hΓ : ∀ u ∈ Γ, u ≠ 0 → 2 * finrank ℝ E < ‖u‖ * h
      swap
      · push Not at hΓ
        obtain ⟨u, hu, hu0, hs⟩ := hΓ
        exact project hh ih hn hx hu0 (.inl ⟨hu, by simpa [hn] using hs⟩)
      obtain ⟨y, hd, hy, hys⟩ := short_dual Γ hopen hh hΓ
      obtain ⟨w, hw, hws, z, hz, ho⟩ := primitive Γ hopen hd hy
      have hw0 : w ≠ 0 := by rintro rfl; simp at ho
      have hs := hws.trans hys
      obtain ⟨m, hm⟩ := hx w hw (short_sq hh hs)
      let x' := x - m • z
      have hd : |⟪w, x'⟫| ≤ 1/8 := by
        dsimp [x']
        rwa [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ho, mul_one]
      have hx' : Hyp (n+1) h Γ x' := by
        intro u hu hs
        obtain ⟨k, hk⟩ := hx _ hu hs
        obtain ⟨l, hl⟩ := hu _ (Γ.smul_mem m hz)
        exact ⟨k-l, by dsimp [x']; rwa [inner_sub_right, hl, Int.cast_sub,
          sub_sub_sub_cancel_right]⟩
      obtain ⟨u, hu, hb⟩ := ih (finrank_orthogonal_span_singleton hw0) _ _
        (restrict hx' hw hs hd hz ho)
      refine ⟨m • z + (u:E), Γ.add_mem (Γ.smul_mem m hz) hu, ?_⟩
      rw [← sub_sub]
      apply combine hh hw0
      · rwa [map_sub, orthogonalProjectionOnto_mem_subspace_eq_self]
      · rw [inner_sub_right, mem_orthogonal_singleton_iff_inner_right.mp u.property, sub_zero]
        exact (residue hh hx' hw hd).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
private theorem euclidean (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y, ‖y‖ ≤ H → Dual Γ y → Near ⟪y, x⟫) :
    ∃ z ∈ Γ, ‖z-x‖ ≤ (finrank ℝ E : ℝ)^2 / H := by
  cases subsingleton_or_nontrivial E
  · exact ⟨0, Γ.zero_mem, by rw [Subsingleton.elim x 0, sub_zero, norm_zero]; positivity⟩
  let n : ℝ := finrank ℝ E
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  let h := H / √n
  have he : n * h^2 = H^2 := by
    rw [div_pow, sq_sqrt hn.le]
    field_simp
  have hx' : Hyp (finrank ℝ E) h Γ x := fun y hd hs =>
    hx y ((sq_le_sq₀ (norm_nonneg _) hH.le).mp (hs.trans_eq he)) hd
  obtain ⟨z, hz, hs⟩ := main (by positivity : 0 < h) _ rfl Γ x hx'
  refine ⟨z, hz, ?_⟩
  change ‖z-x‖ ≤ n^2 / H
  rw [norm_sub_rev, le_div_iff₀ hH, ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, ← he]
  change _ ≤ n^3 at hs
  linear_combination n * hs
private theorem ellipsoid {F : Type} [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hs : Function.Surjective T)
    (Γ : Submodule ℤ F) (x : F) (H : ℝ) (hH : 0 < H)
    (hx : ∀ f : Module.Dual ℝ F, (∀ u, f (T u) ≤ H * ‖u‖) →
      (∀ z ∈ Γ, ∃ n : ℤ, f z = n) → Near (f x)) :
    ∃ u, x - T u ∈ Γ ∧ ‖u‖ ≤ (finrank ℝ F : ℝ)^2 / H := by
  let W := T.kerᗮ
  let P := W.orthogonalProjectionOnto
  let S := T.domRestrict W
  have hp (u : E) : S (P u) = T u := by
    have h : u - W.starProjection u ∈ Wᗮ := sub_starProjection_mem_orthogonal u
    rw [orthogonal_orthogonal] at h
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact h) : T u = T (P u)).symm
  have hb : Function.Bijective S := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => Subtype.ext ?_, ?_⟩
    · exact inner_self_eq_zero.mp (w.property w hw)
    · intro z
      obtain ⟨u, rfl⟩ := hs z
      exact ⟨_, hp u⟩
  let e := (LinearEquiv.ofBijective _ hb).symm
  let Λ := Γ.comap (S.restrictScalars ℤ)
  have he (z : F) : S (e z) = z := e.symm_apply_apply z
  obtain ⟨w, hw, hd⟩ := euclidean Λ (e x) H hH (fun y hy hd => by
    apply hx ((innerₛₗ ℝ y).comp e.toLinearMap)
    · intro u
      change ⟪y, e (T u)⟫ ≤ _
      rw [show e (T u) = P u from hb.1 ((he _).trans (hp u).symm),
        inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    · intro z hz
      exact hd _ (show S (e z) ∈ Γ by rwa [he]))
  refine ⟨((e x - w : W) : E), ?_, ?_⟩
  · change x - S (e x - w) ∈ Γ
    rw [map_sub, he, sub_sub_cancel]
    exact hw
  · change ‖e x - w‖ ≤ _
    rwa [e.finrank_eq, norm_sub_rev]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem dual_dot {K : Type} [Field K] (f : Module.Dual K (ι → K)) (z : ι → K) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ z = f z := by
  have h : ∑ i, z i • Pi.single i (1:K) = z := by ext; simp [Pi.single_apply]
  simpa only [map_sum, map_smul, dotProduct, smul_eq_mul, mul_comm] using congrArg f h
open WithLp
private theorem sup_norm (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
      (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → Near (y ⬝ᵥ x)) :
    ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H := by
  let Λ := Γ.comap ((WithLp.linearEquiv 2 ℝ _).toLinearMap.restrictScalars ℤ)
  have he (y : EuclideanSpace ℝ ι) (z : ι → ℝ) : ⟪y, toLp 2 z⟫ = y.ofLp ⬝ᵥ z := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  obtain ⟨w, hw, hd⟩ := euclidean Λ (toLp 2 x) H hH (fun y hy hd => by
    rw [he]
    apply hx _ (fun i => (PiLp.norm_apply_le _ _).trans hy)
    intro z hz
    rw [← he]
    exact hd _ hz)
  refine ⟨w.ofLp, hw, ?_⟩
  rw [← finrank_euclideanSpace (𝕜 := ℝ)]
  refine le_trans ?_ hd
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le (w - toLp 2 x))
open Matrix
private theorem complex_ellipsoid {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] (ι → ℂ)) (hs : Function.Surjective T)
    (x : ι → ℂ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ u, ‖p ⬝ᵥ T u‖ ≤ H * ‖u‖) → p ⬝ᵥ x = 0) :
    ∃ u, (∀ i, x i - T u i ∈ gaussian) ∧ ‖u‖ ≤ (2 * Fintype.card ι : ℝ)^2 / H := by
  let Γ := Submodule.pi Set.univ (fun _ : ι => gaussian.toAddSubgroup.toIntSubmodule)
  have hn : (finrank ℝ (ι → ℂ) : ℝ) = 2 * Fintype.card ι := by
    simp [Module.finrank_pi_fintype, mul_comm,
      Module.finrank_eq_card_basis Complex.basisOneI]
  rw [← hn]
  let := InnerProductSpace.rclikeToReal ℂ F
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  apply Exists.imp (fun u h => ⟨fun i => h.1 i trivial, h.2⟩)
    (ellipsoid (T.restrictScalars ℝ) hs Γ x H hH ?_)
  intro f hb hd
  let p := fun i => f.extendRCLike (Pi.single i 1) (𝕜 := ℂ)
  have hp := dual_dot (f.extendRCLike (𝕜 := ℂ))
  rw [← f.re_extendRCLike_apply (𝕜 := ℂ), ← hp, hx p, map_zero]
  · exact ⟨0, by norm_num⟩
  · intro i
    have he : Pi.single i 1 ∈ Γ := by
      intro j _
      change (Pi.single i (1:ℂ) : ι → ℂ) j ∈ gaussian
      rw [Pi.single_apply]
      split
      · exact gaussian.one_mem
      · exact gaussian.zero_mem
    obtain ⟨m, hm⟩ := hd _ he
    obtain ⟨n, hn⟩ := hd (Complex.I • Pi.single i 1) (fun j hj =>
      gaussian.mul_mem I_mem_gaussian (he j hj))
    dsimp [p]
    rw [f.extendRCLike_apply]
    change (↑(f _) : ℂ) - Complex.I * ↑(f (Complex.I • Pi.single i 1)) ∈ _
    rw [hm, hn, Complex.ofReal_intCast, Complex.ofReal_intCast]
    exact gaussian.sub_mem (intCast_mem gaussian _)
      (gaussian.mul_mem I_mem_gaussian (intCast_mem gaussian _))
  · intro u
    rw [hp]
    have ha : ‖f.extendRCLike (T u) (𝕜 := ℂ)‖ ^2 ≤
        H * (‖f.extendRCLike (T u) (𝕜 := ℂ)‖ * ‖u‖) := by
      rw [f.norm_extendRCLike_apply_sq, ← map_smul]
      apply (hb _).trans
      rw [norm_smul, Complex.norm_conj]
    nlinarith [show 0 ≤ H * ‖u‖ by positivity]
private theorem torus (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε)
    (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      p ⬝ᵥ y = 0) :
    ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
      ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε := by
  let F := EuclideanSpace ℂ (ι ⊕ κ)
  let L : F →ₗ[ℂ] (ι → ℂ) := ⟨⟨fun u i => u (.inl i), by intros; rfl⟩, by intros; rfl⟩
  let R : F →ₗ[ℂ] (κ → ℂ) := ⟨⟨fun u i => u (.inr i), by intros; rfl⟩, by intros; rfl⟩
  let T := (ε : ℂ) • L + X.mulVecLin.comp ((B : ℂ) • R)
  have ht (u : F) : T u = (ε : ℂ) • L u + X *ᵥ ((B : ℂ) • R u) := rfl
  have hs : Function.Surjective T := by
    intro v
    refine ⟨toLp 2 (Sum.elim ((ε : ℂ)⁻¹ • v) 0), ?_⟩
    change (ε : ℂ) • (ε : ℂ)⁻¹ • v + X *ᵥ ((B : ℂ) • 0) = v
    rw [smul_inv_smul₀ (by exact_mod_cast hε.ne'), smul_zero, mulVec_zero, add_zero]
  let H := 100 * ((Fintype.card ι : ℝ)+1)^3
  have hH : 0 < H := by positivity
  obtain ⟨u, hu, hd⟩ := complex_ellipsoid T hs y H hH (by
    intro p hp hb
    apply hy p hp
    · intro i
      let v : F := PiLp.single 2 (.inl i) 1
      have hl : L v = Pi.single i 1 := by
        funext j
        change v (.inl j) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      have hr : R v = 0 := by
        funext j
        change v (.inr j) = 0
        simp [v]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, mulVec_zero, add_zero, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le] using hb
    · intro j
      let v : F := PiLp.single 2 (.inr j) 1
      have hl : L v = 0 := by
        funext i
        change v (.inl i) = 0
        simp [v]
      have hr : R v = Pi.single j 1 := by
        funext i
        change v (.inr i) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, zero_add, dotProduct_mulVec, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le] using hb)
  have hd' : ‖u‖ ≤ 1 := by
    refine hd.trans ((div_le_one hH).mpr ?_)
    dsimp [H]
    nlinarith [show (0:ℝ) ≤ (Fintype.card ι : ℝ)^3 by positivity]
  refine ⟨(B : ℂ) • R u, fun j => ?_, fun i => ⟨_, hu i, ?_⟩⟩
  · rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
    exact mul_le_of_le_one_right hB.le ((PiLp.norm_apply_le u (.inr j)).trans hd')
  · rw [ht, Pi.add_apply, sub_sub_sub_cancel_left, add_sub_cancel_right, Pi.smul_apply,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le ((PiLp.norm_apply_le u (.inl i)).trans hd')
end TransferProof
theorem TransferLaws.assemblyStep : TransferLaws where
  euclidean := TransferProof.euclidean
  real := TransferProof.sup_norm
  torus := TransferProof.torus
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Herbrand ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Function Subgroup
variable {A B G : Type*} [CommGroup A] [CommGroup B] [Group G]
public abbrev MAction (G A : Type*) [Group G] [CommGroup A] :=
  G →* Monoid.End A
namespace MAction
variable (ρ : MAction G A)
public def fixed : Subgroup A where
  carrier := {x | ∀ g, ρ g x = x}
  one_mem' _ := map_one _
  mul_mem' hx hy g := by rw [map_mul, hx, hy]
  inv_mem' hx g := by rw [map_inv, hx]
lemma mem_fixed (x : A) : x ∈ ρ.fixed ↔ ∀ g, ρ g x = x := Iff.rfl
public def D (g : G) : A →* A :=
  MonoidHom.id A / (show A →* A from ρ g)
lemma D_apply (g : G) (x : A) : ρ.D g x = x / ρ g x := rfl
variable [Fintype G]
public def N : A →* A where
  toFun x := ∏ g, ρ g x
  map_one' := by simp
  map_mul' := by simp [Finset.prod_mul_distrib]
lemma N_apply (x : A) : ρ.N x = ∏ g, ρ g x := rfl
public def h0 : ℕ := ρ.N.range.relIndex ρ.fixed
public def H90 (g : G) : Prop := ρ.N.ker ≤ (ρ.D g).range
lemma range_N : ρ.N.range ≤ ρ.fixed := by
  rintro _ ⟨x, rfl⟩ g
  rw [N_apply, map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun h ↦ by simp)
lemma range_D (g : G) : (ρ.D g).range ≤ ρ.N.ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, D_apply, map_div, div_eq_one, N_apply, N_apply]
  exact (Fintype.prod_equiv (Equiv.mulRight g) _ _ (fun h ↦ by simp)).symm
lemma ker_N_eq {g : G} (h90 : ρ.H90 g) : ρ.N.ker = (ρ.D g).range :=
  le_antisymm h90 (range_D ρ g)
lemma ker_D {g : G} (hg : ∀ a, a ∈ zpowers g) : (ρ.D g).ker = ρ.fixed := by
  ext x
  rw [mem_fixed, MonoidHom.mem_ker, D_apply, div_eq_one]
  refine ⟨fun e a ↦ ?_, fun h ↦ (h g).symm⟩
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change ρ (g ^ n) x = x
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, ← e] using ih
lemma h0_eq (i : B →* A) (hi : Injective i) (hf : i.range = ρ.fixed)
    (f : A →* B) (he : ∀ x, ρ.N x = i (f x)) :
    ρ.h0 = f.range.index := by
  rw [h0, ← hf, ← index_comap]
  congr 1
  ext x
  simp [he, hi.eq_iff]
private lemma cat (i : A →* B) (hi : Injective i)
    (D : A →* A) (E : B →* B) (h : ∀ x, E (i x) = i (D x)) :
    (D.ker.map i).relIndex E.ker * (D.range.map i).relIndex E.range = i.range.index := by
  have h₁ : D.ker.map i = i.range ⊓ E.ker := by
    ext x
    simp only [mem_map, mem_inf, MonoidHom.mem_range, MonoidHom.mem_ker]
    rw [← exists_and_right]
    exact exists_congr (fun a ↦ by
      by_cases e : i a = x
      · simp [← e, h, map_eq_one_iff i hi]
      · simp [e])
  have h₂ : D.range.map i = i.range.map E := by
    ext
    simp [h]
  rw [h₁, inf_relIndex_right, h₂, ← index_comap, comap_map_eq,
    ← relIndex_sup_left]
  exact relIndex_mul_index le_sup_left
variable (σ : MAction G B)
lemma transfer {g : G} (hg : ∀ a, a ∈ zpowers g)
    (ha : ρ.H90 g) (hb : σ.H90 g)
    (i : A →* B) (hi : Injective i) (hf : i.range.index ≠ 0)
    (he : ∀ a x, σ a (i x) = i (ρ a x)) :
    ρ.h0 = σ.h0 := by
  have e (x) : σ.N (i x) = i (ρ.N x) := by simp [N_apply, he]
  have h₁ := cat i hi (ρ.D g) (σ.D g) (by simp [D_apply, he])
  rw [ker_D ρ hg, ker_D σ hg, mul_comm] at h₁
  have h₂ := cat i hi _ _ e
  rw [ker_N_eq ρ ha, ker_N_eq σ hb] at h₂
  rw [← h₁, mul_ne_zero_iff] at hf
  have k := mul_left_cancel₀ hf.1 (h₁.trans h₂.symm)
  have hf' : ρ.fixed.map i ≤ σ.fixed := by
    rintro _ ⟨x,hx,rfl⟩ a
    rw [he, hx]
  have hn : ρ.N.range.map i ≤ σ.N.range := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_, e x⟩
  apply mul_right_cancel₀ hf.2
  rw [h0, h0, ← relIndex_map_map_of_injective _ _ hi,
    relIndex_mul_relIndex _ _ _ (map_mono ρ.range_N) hf', k, mul_comm,
    relIndex_mul_relIndex _ _ _ hn σ.range_N]
public def prod : MAction G (A × B) where
  toFun g := MonoidHom.prodMap (ρ g) (σ g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' _ _ := by rw [map_mul, map_mul]; rfl
lemma N_prod (x : A × B) :
    (prod ρ σ).N x = (ρ.N x.1, σ.N x.2) := by
  rw [N_apply]
  apply Prod.ext
  · exact map_prod (MonoidHom.fst A B) _ _
  · exact map_prod (MonoidHom.snd A B) _ _
lemma H90_prod {g : G} (h : ρ.H90 g) (k : σ.H90 g) :
    (prod ρ σ).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_prod, Prod.ext_iff] at hx
  obtain ⟨a,ha⟩ := h hx.1
  obtain ⟨b,hb⟩ := k hx.2
  exact ⟨(a,b),Prod.ext ha hb⟩
lemma h0_prod : (prod ρ σ).h0 = ρ.h0 * σ.h0 := by
  let i := ρ.fixed.subtype.prodMap σ.fixed.subtype
  have hf : (prod ρ σ).fixed = i.range := by
    ext ⟨a,b⟩
    simp [prod, mem_fixed, i, mem_prod]
    rw [← forall_and]
    exact forall_congr' (fun _ ↦ Prod.ext_iff)
  rw [h0, hf, ← index_comap, h0, h0, relIndex, relIndex, ← index_prod]
  congr 1
  ext ⟨a,b⟩
  simp [i, N_prod]
  rfl
lemma index_pow_Z (n : ℕ) :
    (powMonoidHom (α := Multiplicative ℤ) n).range.index = n := by
  have e : (powMonoidHom (α := Multiplicative ℤ) n).range =
      (AddSubgroup.zmultiples (n : ℤ)).toSubgroup := by
    ext x
    change (∃ y : ℤ, n • y = x.toAdd) ↔ (∃ y : ℤ, y • (n : ℤ) = x.toAdd)
    simp [mul_comm]
  rw [e, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]
public def Z (G : Type*) [Group G] : MAction G (Multiplicative ℤ) :=
  1
lemma N_Z (x) : (Z G).N x = x ^ Fintype.card G := by
  rw [N_apply]
  change ∏ _g : G, x = _
  simp
lemma H90_Z (g : G) : (Z G).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_Z] at hx
  have : x = 1 := pow_left_injective (Fintype.card_pos (α := G)).ne'
    (hx.trans (one_pow _).symm)
  rw [this]
  exact one_mem _
lemma h0_Z : (Z G).h0 = Fintype.card G := by
  have hf : (Z G).fixed = ⊤ := top_unique (fun _ _ _ ↦ rfl)
  have e : (Z G).N = powMonoidHom (Fintype.card G) := MonoidHom.ext N_Z
  rw [h0, hf, relIndex_top_right, e, index_pow_Z]
open scoped Classical
public def perm (G I A : Type*) [Group G] [MulAction G I] [CommGroup A] :
    MAction G (I → A) where
  toFun g :=
    { toFun := fun x i ↦ x (g⁻¹ • i)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext; simp; rfl
  map_mul' := by intros; ext; simp [mul_smul]; rfl
variable {I J : Type*} [MulAction G I]
omit [Fintype G] in
lemma perm_apply (g : G) (x : I → A) (i : I) :
    perm G I A g x i = x (g⁻¹ • i) := rfl
lemma div_mem_D {g : G} (hg : ∀ a, a ∈ zpowers g) (x : A) (a : G) :
    x / ρ a x ∈ (ρ.D g).range := by
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change x / ρ (g ^ n) x ∈ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, ← div_mul_div_cancel x (ρ (g ^ n) x)]
    exact mul_mem ih ⟨_,rfl⟩
private lemma sparse [Fintype I] {g : G} (hg : ∀ a, a ∈ zpowers g)
    (rep : I → Prop) (hr : ∀ i, ∃ a : G, rep (a • i)) (x : I → A) :
    ∃ y : I → A, (∀ i, ¬ rep i → y i = 1) ∧ x / y ∈ ((perm G I A).D g).range := by
  choose a ha using hr
  refine ⟨∏ i, perm G I A (a i) (Pi.mulSingle i (x i)), ?_, ?_⟩
  · intro j hj
    rw [Finset.prod_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [perm_apply, Pi.mulSingle_eq_of_ne]
    intro e
    exact hj (by rw [inv_smul_eq_iff.mp e]; exact ha i)
  · have e : x = ∏ i : I, (Pi.mulSingle i (x i) : I → A) := by
      ext j
      simp [Finset.prod_apply, Pi.mulSingle_apply]
    nth_rw 1 [e]
    rw [← Finset.prod_div_distrib]
    exact prod_mem (fun i _ ↦ div_mem_D _ hg _ _)
lemma herbrand_perm (A : Type*) [CommGroup A] [Fintype I] [Fintype J]
    {g : G} (hg : ∀ a, a ∈ zpowers g)
    (b : I → J) (r : J → I) (hb : ∀ a : G, ∀ i, b (a • i) = b i)
    (hr : ∀ j, b (r j) = j)
    (ho : ∀ i, ∃ a : G, a • i = r (b i))
    (d : J → ℕ) (hd : ∀ j, d j = Nat.card (MulAction.stabilizer G (r j)))
    (hi : ∀ j, Injective (fun x : A ↦ x ^ d j)) :
    (perm G I A).H90 g ∧
    (perm G I A).h0 = ∏ j, (powMonoidHom (α := A) (d j)).range.index := by
  let t := perm G I A
  let f : (J → A) →* (I → A) := ⟨⟨fun x i ↦ x (b i), rfl⟩, fun _ _ ↦ rfl⟩
  have hfix {y} (hy : y ∈ t.fixed) (i) : y (r (b i)) = y i := by
    obtain ⟨a,ha⟩ := ho i
    simpa [t, perm_apply, ha] using congrFun (hy a⁻¹) i
  have hf : t.fixed = f.range := by
    apply le_antisymm
    · exact fun y hy ↦ ⟨fun j ↦ y (r j), funext (hfix hy)⟩
    · rintro _ ⟨x,rfl⟩ a
      ext i
      exact congrArg x (hb a⁻¹ i)
  have comp (y : I → A) (hy : ∀ i, r (b i) ≠ i → y i = 1) (j) :
      t.N y (r j) = y (r j) ^ d j := by
    let S := MulAction.stabilizer G (r j)
    rw [N_apply, Finset.prod_apply, hd]
    simp only [t, perm_apply]
    have e (a : G) : y (a⁻¹ • r j) = if a ∈ S then y (r j) else 1 := by
      split_ifs with h
      · rw [show a⁻¹ • r j = _ from S.inv_mem h]
      · apply hy
        rw [hb, hr]
        intro e
        exact h (inv_smul_eq_iff.mp e.symm).symm
    simp_rw [e]
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    exact (Fintype.card_subtype _).symm.trans (Nat.card_eq_fintype_card (α := S)).symm
  have rep (x : I → A) : ∃ y, x / y ∈ (t.D g).range ∧
      (∀ i, r (b i) ≠ i → y i = 1) ∧ ∀ j, t.N x (r j) = y (r j) ^ d j := by
    obtain ⟨y,hy,h⟩ := sparse hg (fun i ↦ r (b i) = i) (by
      intro i; obtain ⟨a,ha⟩ := ho i; exact ⟨a, by rw [hb, ha]⟩) x
    have e := range_D t g h
    rw [MonoidHom.mem_ker, map_div, div_eq_one] at e
    exact ⟨y,h,hy, e.symm ▸ comp y hy⟩
  constructor
  · intro x (hx : t.N x = 1)
    obtain ⟨y,h,hy,k⟩ := rep x
    have : y = 1 := by
      ext i
      by_cases e : r (b i) = i
      · specialize k (b i)
        rw [hx, e] at k
        exact hi (b i) (k.symm.trans (one_pow _).symm)
      exact hy i e
    rwa [this, div_one] at h
  · rw [h0, hf, ← index_comap, ← index_pi]
    congr 1
    ext x
    rw [mem_comap, mem_pi]
    constructor
    · rintro ⟨y,e⟩ j -
      obtain ⟨z,-,-,k⟩ := rep y
      specialize k j
      rw [e] at k
      change x (b (r j)) = _ at k
      rw [hr] at k
      exact ⟨_,k.symm⟩
    intro h
    choose z hz using fun j ↦ (show ∃ w, w ^ d j = x j from h j trivial)
    let y (i) := if r (b i) = i then z (b i) else 1
    refine ⟨y, funext (fun i ↦ ?_)⟩
    change t.N y i = x (b i)
    rw [← hfix (range_N t ⟨y,rfl⟩), comp y (fun i h ↦ if_neg h)]
    simp [y, hr, hz]
lemma regular (G A : Type*) [Group G] [Fintype G] [CommGroup A]
    {g : G} (hg : ∀ a, a ∈ zpowers g) :
    (perm G G A).H90 g ∧ (perm G G A).h0 = 1 := by
  have hd : 1 = Nat.card (MulAction.stabilizer G (1 : G)) := by
    simp
  have hi : (powMonoidHom (α := A) 1).range = ⊤ :=
    top_unique (fun x _ ↦ ⟨x,pow_one x⟩)
  simpa [hi] using herbrand_perm A hg (fun _ : G ↦ ()) (fun _ ↦ 1)
    (by intros; rfl) (by intros; rfl) (fun i ↦ ⟨i⁻¹, inv_mul_cancel i⟩)
    (fun _ ↦ 1) (fun _ ↦ hd) (by simp [Injective])
end MAction
namespace MAction
variable (K L : Type) [Field K] [Field L] [Algebra K L]
public def field : MAction Gal(L/K) Lˣ where
  toFun g := Units.map g.toAlgHom.toMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl
variable [FiniteDimensional K L] [IsGalois K L]
lemma field_fixed :
    (field K L).fixed = (Units.map (algebraMap K L).toMonoidHom).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := (IsGalois.mem_bot_iff_fixed (F := K) x.val).mpr
      (fun g ↦ congrArg Units.val (hx g))
    have ne : a ≠ 0 := fun e ↦ x.ne_zero (by rw [← ha, e, map_zero])
    exact ⟨Units.mk0 _ ne, Units.ext ha⟩
  · rintro _ ⟨a,rfl⟩ g
    exact Units.ext (g.commutes _)
lemma field_N (x : Lˣ) :
    (field K L).N x = Units.map (algebraMap K L).toMonoidHom
      (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [N_apply]
  refine (map_prod (Units.coeHom L) _ _).trans ?_
  exact (Algebra.norm_eq_prod_automorphisms K x.val).symm
lemma field_h0 :
    (field K L).h0 = (Units.map (Algebra.norm K (S := L))).range.index :=
  h0_eq _ _ (Units.map_injective (algebraMap K L).injective)
    (field_fixed K L).symm _ (field_N K L)
lemma field_H90 [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ zpowers g) :
    (field K L).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, field_N,
    (map_eq_one_iff _ (Units.map_injective (algebraMap K L).injective))] at hx
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg
    (x := x.val) (congrArg Units.val hx)
  refine ⟨y,Units.ext ?_⟩
  rw [D_apply, Units.val_div_eq_div_val]
  exact hy
end MAction
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IsLocalRing
public def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring
public abbrev res (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  ResidueField (integers K)
variable (p : ℕ) [Fact p.Prime]
public abbrev Qpbar := PadicAlgCl p
section IntermediateField
variable {K L M : Type*} [Field K] [NormedField L]
  [Algebra K L] [NormedField M] [NormedAlgebra L M]
  (F : IntermediateField K L)
scoped instance : NormedAlgebra F M where
  norm_smul_le x y := norm_smul_le (x : L) y
end IntermediateField
scoped instance {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)
section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)
scoped instance : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩
scoped instance [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F
end IntermediateField
section Padic
variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]
scoped instance (priority := 100) [ProperSpace K] : FiniteDimensional ℚ_[p] K :=
  FiniteDimensional.of_locallyCompactSpace ℚ_[p]
include p in
theorem charZero : CharZero K :=
  (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one
scoped instance (priority := 100) [NormedAlgebra K L] : IsScalarTower ℚ_[p] K L :=
  IsScalarTower.of_algebraMap_eq <| by
    let := charZero p K
    let := charZero p L
    exact fun x => congrFun ((Padic.denseRange_ratCast p).equalizer
      (continuous_algebraMap ℚ_[p] L)
      ((continuous_algebraMap K L).comp (continuous_algebraMap ℚ_[p] K))
      (funext fun y => by simp)) x
section Zp
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem norm_algebraMap_zp (x : ℤ_[p]) : ‖algebraMap ℤ_[p] K x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K, norm_algebraMap']
  rfl
scoped instance (priority := 100) : IsBoundedSMul ℤ_[p] K :=
  IsBoundedSMul.of_norm_smul_le fun x y => by rw [Algebra.smul_def, norm_mul, norm_algebraMap_zp]
scoped instance (priority := 100) [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [NormedAlgebra K L] : IsScalarTower ℤ_[p] K L :=
  IsScalarTower.to₁₃₄ ℤ_[p] ℚ_[p] K L
end Zp
scoped instance : UniformContinuousConstSMul ℤ_[p] (Qpbar p) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _
scoped instance : IsScalarTower ℤ_[p] ℚ_[p] ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap (Qpbar p) ℂ_[p])
      (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qpbar p) x)
end Padic
section Inclusion
variable {k L : Type*} [Field k] [NormedField L] [Algebra k L]
  {E F : IntermediateField k L}
public abbrev inclusionAlgebra (h : E ≤ F) : NormedAlgebra E F :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { norm_smul_le := fun x y => (norm_mul (x : L) (y : L)).le }
theorem coe_inclusionAlgebra (h : E ≤ F) (x : E) :
    letI := inclusionAlgebra h
    (algebraMap E F x : L) = x := rfl
theorem inclusionAlgebra_tower (h : E ≤ F) :
    letI := inclusionAlgebra h
    IsScalarTower E F L :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq fun _ => rfl
end Inclusion
variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]
@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop
theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop
theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _
theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  valuation_integers.dvd_iff_le
theorem mem_span_iff_norm_le {x y : integers K} : x ∈ Ideal.span {y} ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Ideal.mem_span_singleton, dvd_iff_norm_le]
theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm
theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit
theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩
theorem residue_eq_zero_iff_norm {x : integers K} :
    residue (integers K) x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm
theorem residue_eq_iff_norm {x y : integers K} :
    residue (integers K) x = residue (integers K) y ↔ ‖x - y‖ < 1 := by
  rw [← residue_eq_zero_iff_norm, map_sub, sub_eq_zero]
variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp
variable (K) in
theorem isOpen_integers : IsOpen (integers K : Set K) := by
  rw [coe_integers]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
variable (K) in
theorem isClosed_integers : IsClosed (integers K : Set K) := by
  rw [coe_integers]
  exact Metric.isClosed_closedBall
public instance [CompleteSpace K] : CompleteSpace (integers K) :=
  letI := isClosed_integers K
  IsClosed.completeSpace_coe
public instance [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)
section Proper
open scoped NormedField
variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
private theorem proper_arithmetic :
    IsDiscreteValuationRing (integers F) ∧ Finite (res F) := by
  let : Valuation.RankOne (Valued.v (R := F)) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F)).mp (inferInstanceAs (CompactSpace (integers F)))).2
public instance : IsDiscreteValuationRing (integers F) := (proper_arithmetic F).1
public instance : Finite (res F) := (proper_arithmetic F).2
end Proper
section Algebras
variable [NormedAlgebra K L]
theorem algebraMap_mem_integers {x : K} :
    algebraMap K L x ∈ integers L ↔ x ∈ integers K := by
  rw [mem_integers, mem_integers, norm_algebraMap']
public instance algebraIntegers : Algebra (integers K) (integers L) where
  smul x y := ⟨x.val • y.val, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_integers.mpr x.prop) y.prop⟩
  algebraMap :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap_mem_integers.mpr x.prop⟩
      map_zero' := Subtype.ext <| map_zero (algebraMap K L)
      map_one' := Subtype.ext <| map_one (algebraMap K L)
      map_add' x y := Subtype.ext <| map_add (algebraMap K L) x.val y.val
      map_mul' x y := Subtype.ext <| map_mul (algebraMap K L) x.val y.val }
  commutes' _ _ := mul_comm ..
  smul_def' x y := Subtype.ext <| Algebra.smul_def (x : K) (y : L)
@[simp]
theorem coe_algebraMap_integers (x : integers K) :
    (algebraMap (integers K) (integers L) x : L) = algebraMap K L x := rfl
@[simp]
theorem coe_smul_integers (x : integers K) (y : integers L) :
    (↑(x • y) : L) = (x : K) • (y : L) := rfl
theorem norm_algebraMap_integers (x : integers K) :
    ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x : K)
public instance : IsLocalHom (algebraMap (integers K) (integers L)) :=
  ⟨fun _ h => isUnit_iff_norm.mpr
    ((norm_algebraMap_integers _).symm.trans (isUnit_iff_norm.mp h))⟩
public instance : IsBoundedSMul (integers K) (integers L) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) (y : L)
public instance : IsBoundedSMul (integers K) L :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) y
public instance : Module.IsTorsionFree (integers K) (integers L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
theorem algebraMap_integers_apply {A : Type*} [Semiring A] [Algebra K A]
    (x : integers K) : algebraMap (integers K) A x = algebraMap K A x := rfl
theorem smul_integers_apply {A : Type*} [SMul K A] (x : integers K) (y : A) :
    x • y = (x : K) • y := rfl
variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]
public instance : IsScalarTower (integers K) (integers L) M :=
  IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply K L M (x : K)
public instance : IsScalarTower (integers K) (integers L) (integers M) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))
end Algebras
section Padic
variable [NormedAlgebra ℚ_[p] K]
public def equivZp : ℤ_[p] ≃+* integers ℚ_[p] :=
  RingEquiv.refl ℤ_[p]
@[simp] theorem coe_equivZp (x : ℤ_[p]) :
    (equivZp p x : ℚ_[p]) = x := rfl
@[simp] theorem coe_equivZp_symm (x : integers ℚ_[p]) :
    ((equivZp p).symm x : ℚ_[p]) = x := rfl
public instance : Algebra ℤ_[p] (integers K) :=
  Algebra.compHom (integers K) (equivZp p).toRingHom
theorem algebraMap_zp_integers (x : ℤ_[p]) :
    algebraMap ℤ_[p] (integers K) x =
      algebraMap (integers ℚ_[p]) (integers K) (equivZp p x) := rfl
@[simp] theorem coe_algebraMap_zp_integers (x : ℤ_[p]) :
    (algebraMap ℤ_[p] (integers K) x : K) = algebraMap ℚ_[p] K x := rfl
@[simp] theorem coe_smul_zp_integers (x : ℤ_[p]) (y : integers K) :
    (↑(x • y) : K) = (x : ℚ_[p]) • (y : K) := rfl
theorem norm_algebraMap_zp_integers (x : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (integers K) x‖ = ‖x‖ := norm_algebraMap' K (x : ℚ_[p])
public instance : IsLocalHom (algebraMap ℤ_[p] (integers K)) :=
  ⟨fun _ h => PadicInt.isUnit_iff.mpr
    ((norm_algebraMap_zp_integers _ _).symm.trans (isUnit_iff_norm.mp h))⟩
public instance : IsBoundedSMul ℤ_[p] (integers K) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : ℚ_[p]) (y : K)
public instance : Module.IsTorsionFree ℤ_[p] (integers K) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap ℚ_[p] K).injective (congrArg Subtype.val h))
variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
public instance : IsScalarTower ℤ_[p] (integers K) (integers L) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
public instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    IsScalarTower ℤ_[p] (integers K) L :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L x).trans
      (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
public def resQpEquiv : res ℚ_[p] ≃+* ZMod p :=
  (ResidueField.mapEquiv (equivZp p).symm).trans PadicInt.residueField
@[simp]
theorem card_res_qp : Nat.card (res ℚ_[p]) = p := by
  rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]
scoped instance : CharP (ResidueField ℤ_[p]) p :=
  CharP.of_ringHom_of_ne_zero PadicInt.residueField.symm.toRingHom p
    (Fact.out : p.Prime).ne_zero
variable (K) in
theorem norm_p_integers : ‖(p : integers K)‖ = (p : ℝ)⁻¹ := norm_p p K
variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K
variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)
variable (K) in
theorem charP_res : CharP (res K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue (integers K)), residue_eq_zero_iff]
  exact p_mem_maximalIdeal p K
public instance : CharP (res ℚ_[p]) p := charP_res p _
public instance : CharP (res (Qpbar p)) p := charP_res p _
public instance : CharP (res ℂ_[p]) p := charP_res p _
public instance (F : IntermediateField ℚ_[p] K) : CharP (res F) p := charP_res p _
end Padic
theorem cp_norm_eq_valuation (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : NNReal) : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding,
    Valuation.embedding_restrict]
theorem integers_cp : integers ℂ_[p] = 𝓞_ℂ_[p] := by
  ext x
  rw [mem_integers, cp_norm_eq_valuation]
  rfl
public def mapInt (f : K →+* L) (hf : Isometry f) : integers K →+* integers L :=
  (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
    (hf.norm_map_of_map_zero (map_zero f) (x : K)).le.trans (norm_coe_le_one x)
@[simp]
theorem coe_mapInt (f : K →+* L) (hf : Isometry f) (x : integers K) :
    (mapInt f hf x : L) = f x := rfl
public instance (f : K →+* L) (hf : Isometry f) : IsLocalHom (mapInt f hf) := by
  refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
  exact (hf.norm_map_of_map_zero (map_zero f) (x : K)).symm.trans (isUnit_iff_norm.mp hx)
theorem mapInt_isometry (f : K →+* L) (hf : Isometry f) :
    Isometry (mapInt f hf) :=
  fun _ _ => hf _ _
public def mapRes (f : K →+* L) (hf : Isometry f) : res K →+* res L :=
  ResidueField.map (mapInt f hf)
@[simp]
theorem mapRes_residue (f : K →+* L) (hf : Isometry f) (x : integers K) :
    mapRes f hf (residue _ x) = residue _ (mapInt f hf x) := rfl
@[simp]
theorem mapRes_id :
    mapRes (RingHom.id K) isometry_id = RingHom.id (res K) :=
  ResidueField.map_id
theorem mapRes_comp (f : K →+* L) (hf : Isometry f) (g : L →+* M) (hg : Isometry g) :
    mapRes (g.comp f) (hg.comp hf) = (mapRes g hg).comp (mapRes f hf) :=
  ResidueField.map_comp (mapInt f hf) (mapInt g hg)
section
variable (K L) [NormedAlgebra K L]
theorem mapInt_algebraMap :
    mapInt (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (integers K) (integers L) := rfl
theorem mapRes_algebraMap :
    mapRes (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (res K) (res L) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [mapRes_residue, ResidueField.algebraMap_residue, mapInt_algebraMap]
end
scoped instance (priority := 2000) : SMul ℚ ℂ_[p] :=
  DivisionRing.toRatAlgebra.toSMul
open scoped NNRat in
scoped instance (priority := 2000) : SMul ℚ≥0 ℂ_[p] :=
  DivisionSemiring.toNNRatAlgebra.toSMul
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

namespace OAI.ERH
public def _m2 : Prop := 0 < OAI.NumberTheory.ExtendedRiemannHypothesis.widthCoordCost ℚ
end OAI.ERH

namespace OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1
def H1 : Prop := OAI.ERH._m2
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R4.H2 :=
  fun h1 h2 hm1 => h2 hm1 h1

end OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1
