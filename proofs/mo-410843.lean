import OMAStatements.S_mo_410843
import Mathlib


namespace MO410843

open Filter Topology
open scoped BigOperators

/-- Cyclic successor index in `Fin (m + 1)`. -/
def cycNext {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Cyclic squared-difference sum along a tuple `p : Fin (m + 1) → ℕ`. -/
def cyclicSq {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) : ℝ :=
  ∑ i : Fin (m + 1), (x (p i) - x (p (cycNext i))) ^ 2

/-- Cyclic Euclidean seminorm along `p : Fin (m + 1) → ℕ`. -/
noncomputable def cyclicVec {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (fun i => x (p i) - x (p (cycNext i)))

noncomputable def cyclicNorm {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) : ℝ :=
  ‖cyclicVec x p‖

lemma cyclicSq_nonneg {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) : 0 ≤ cyclicSq x p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cyclicNorm_nonneg {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) : 0 ≤ cyclicNorm x p :=
  norm_nonneg _

lemma cyclicNorm_sq {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) :
    cyclicNorm x p ^ 2 = cyclicSq x p := by
  unfold cyclicNorm cyclicVec cyclicSq
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma cyclicNorm_eq_sqrt {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) :
    cyclicNorm x p = Real.sqrt (cyclicSq x p) := by
  rw [← cyclicNorm_sq, Real.sqrt_sq (cyclicNorm_nonneg x p)]

lemma cyclicVec_zero {m : ℕ} (p : Fin (m + 1) → ℕ) :
    cyclicVec (fun _ => (0 : ℝ)) p = 0 := by
  ext i; simp [cyclicVec]

lemma cyclicVec_add {m : ℕ} (x y : ℕ → ℝ) (p : Fin (m + 1) → ℕ) :
    cyclicVec (fun n => x n + y n) p = cyclicVec x p + cyclicVec y p := by
  ext i; simp [cyclicVec]; ring

lemma cyclicVec_neg {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) :
    cyclicVec (fun n => -x n) p = -cyclicVec x p := by
  ext i; simp [cyclicVec]; ring

lemma cyclicVec_smul {m : ℕ} (c : ℝ) (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) :
    cyclicVec (fun n => c * x n) p = c • cyclicVec x p := by
  ext i; simp [cyclicVec]; ring

lemma cyclicNorm_zero {m : ℕ} (p : Fin (m + 1) → ℕ) :
    cyclicNorm (fun _ => (0 : ℝ)) p = 0 := by
  simp [cyclicNorm, cyclicVec_zero]

lemma cyclicNorm_add_le {m : ℕ} (x y : ℕ → ℝ) (p : Fin (m + 1) → ℕ) :
    cyclicNorm (fun n => x n + y n) p ≤ cyclicNorm x p + cyclicNorm y p := by
  unfold cyclicNorm; rw [cyclicVec_add]; exact norm_add_le _ _

lemma cyclicNorm_neg {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) :
    cyclicNorm (fun n => -x n) p = cyclicNorm x p := by
  unfold cyclicNorm; rw [cyclicVec_neg, norm_neg]

lemma cyclicNorm_smul {m : ℕ} (c : ℝ) (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) :
    cyclicNorm (fun n => c * x n) p = |c| * cyclicNorm x p := by
  unfold cyclicNorm; rw [cyclicVec_smul, norm_smul, Real.norm_eq_abs]

lemma cyclicSq_shift_const {m : ℕ} (x : ℕ → ℝ) (c : ℝ) (p : Fin (m + 1) → ℕ) :
    cyclicSq (fun n => x n + c) p = cyclicSq x p := by
  unfold cyclicSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Index type for all finite monotone tuples in `ℕ`. -/
abbrev MonoTuple := Σ m : ℕ, {p : Fin (m + 1) → ℕ // Monotone p}

noncomputable def tupleNorm (x : ℕ → ℝ) (t : MonoTuple) : ℝ :=
  cyclicNorm x t.2.1

/-- The set of cyclic norms of `x` over all finite monotone tuples. -/
def cyclicSet (x : ℕ → ℝ) : Set ℝ :=
  Set.range (tupleNorm x)

lemma cyclicSet_nonempty (x : ℕ → ℝ) : (cyclicSet x).Nonempty :=
  ⟨tupleNorm x ⟨0, fun _ => 0, monotone_const⟩, ⟨⟨0, fun _ => 0, monotone_const⟩, rfl⟩⟩

/-- The extended-like James norm of any sequence `x : ℕ → ℝ` (returns `0` if unbounded). -/
noncomputable def jNorm (x : ℕ → ℝ) : ℝ :=
  sSup (cyclicSet x)

lemma jNorm_nonneg (x : ℕ → ℝ) : 0 ≤ jNorm x := by
  have h0 : (0 : ℝ) ∈ cyclicSet x := by
    refine ⟨⟨0, fun _ => 0, monotone_const⟩, ?_⟩
    simp [tupleNorm, cyclicNorm_eq_sqrt, cyclicSq]
  by_cases hbdd : BddAbove (cyclicSet x)
  · exact le_csSup hbdd h0
  · exact Real.sSup_nonneg fun r hr => by
      rcases hr with ⟨t, rfl⟩; exact cyclicNorm_nonneg _ _

lemma cyclicNorm_le_jNorm {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x))
    {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : Monotone p) :
    cyclicNorm x p ≤ jNorm x :=
  le_csSup hx ⟨⟨m, p, hp⟩, rfl⟩

lemma cyclicSq_le_jNorm_sq {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x))
    {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : Monotone p) :
    cyclicSq x p ≤ jNorm x ^ 2 := by
  rw [← cyclicNorm_sq]
  exact pow_le_pow_left₀ (cyclicNorm_nonneg _ _) (cyclicNorm_le_jNorm hx hp) 2

lemma jNorm_le_of_forall {x : ℕ → ℝ} {C : ℝ} (_ : 0 ≤ C)
    (h : ∀ (m : ℕ) (p : Fin (m + 1) → ℕ), Monotone p → cyclicNorm x p ≤ C) :
    jNorm x ≤ C :=
  csSup_le (cyclicSet_nonempty x) fun _ ⟨t, hr⟩ => hr ▸ h t.1 t.2.1 t.2.2

lemma bddAbove_of_forall {x : ℕ → ℝ} {C : ℝ}
    (h : ∀ (m : ℕ) (p : Fin (m + 1) → ℕ), Monotone p → cyclicNorm x p ≤ C) :
    BddAbove (cyclicSet x) :=
  ⟨C, fun _ ⟨t, hr⟩ => hr ▸ h t.1 t.2.1 t.2.2⟩

/-- Two-point bound: `2 * (x i - x j)^2 ≤ jNorm x ^ 2` for `i ≤ j`. -/
lemma two_mul_diff_sq_le {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x)) {i j : ℕ} (hij : i ≤ j) :
    2 * (x i - x j) ^ 2 ≤ jNorm x ^ 2 := by
  let p : Fin 2 → ℕ := ![i, j]
  have hp : Monotone p := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact hij
    · exact absurd hab (by decide)
    · exact le_rfl
  have h := cyclicSq_le_jNorm_sq hx hp
  have hcalc : cyclicSq x p = 2 * (x i - x j) ^ 2 := by
    simp [cyclicSq, cycNext, p, Fin.sum_univ_two]; ring
  linarith

lemma abs_diff_le_jNorm {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x)) (i j : ℕ) :
    |x i - x j| ≤ jNorm x := by
  have hsq : (x i - x j) ^ 2 ≤ jNorm x ^ 2 := by
    rcases le_total i j with hij | hji
    · have h := two_mul_diff_sq_le hx hij
      nlinarith [sq_nonneg (x i - x j)]
    · have h := two_mul_diff_sq_le hx hji
      have heq : (x j - x i) ^ 2 = (x i - x j) ^ 2 := by ring
      nlinarith [sq_nonneg (x i - x j)]
  rw [← sq_abs] at hsq
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (jNorm_nonneg _)] at h

lemma abs_le_jNorm_of_tendsto_zero {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x))
    (h0 : Tendsto x atTop (𝓝 0)) (i : ℕ) : |x i| ≤ jNorm x := by
  have hlim : Tendsto (fun j => |x i - x j|) atTop (𝓝 |x i - 0|) :=
    (tendsto_const_nhds.sub h0).abs
  rw [sub_zero] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall fun j => abs_diff_le_jNorm hx i j)

lemma two_mul_sq_le_jNorm_sq_of_tendsto_zero {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x))
    (h0 : Tendsto x atTop (𝓝 0)) (i : ℕ) : 2 * (x i) ^ 2 ≤ jNorm x ^ 2 := by
  have hlim : Tendsto (fun j => 2 * (x i - x j) ^ 2) atTop (𝓝 (2 * (x i - 0) ^ 2)) :=
    ((tendsto_const_nhds.sub h0).pow 2).const_mul 2
  rw [sub_zero] at hlim
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨i, fun j hj => two_mul_diff_sq_le hx hj⟩)

/-- Any sequence with bounded cyclic norms is Cauchy, hence converges to some real limit. -/
lemma cauchySeq_of_bddAbove {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x)) : CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  by_contra hnc
  push Not at hnc
  rcases hnc with ⟨ε, hε, hbad⟩
  -- Build a strictly increasing sequence of pairs `(a_k, b_k)` with `|x (a_k) - x (b_k)| ≥ ε`
  have hstep : ∀ N : ℕ, ∃ a b : ℕ, N ≤ a ∧ a < b ∧ ε ≤ |x a - x b| := by
    intro N
    rcases hbad N with ⟨a, ha, b, hb, hab⟩
    rw [Real.dist_eq] at hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨a, b, ha, hlt, hab⟩
    · simp at hab; linarith
    · rw [abs_sub_comm] at hab
      exact ⟨b, a, hb, hgt, hab⟩
  choose fa fb hfa hltf hgap using hstep
  let seq : ℕ → ℕ × ℕ :=
    Nat.rec (fa 0, fb 0) (fun _ prev => (fa (prev.2 + 1), fb (prev.2 + 1)))
  have hseq_lt : ∀ k, (seq k).1 < (seq k).2 := by
    intro k; cases k <;> exact hltf _
  have hseq_step : ∀ k, (seq k).2 < (seq (k + 1)).1 :=
    fun k => Nat.lt_of_succ_le (hfa _)
  have hseq_gap : ∀ k, ε ≤ |x (seq k).1 - x (seq k).2| := by
    intro k; cases k <;> exact hgap _
  -- Pick `K` large enough that `K * ε^2 > jNorm x ^ 2`
  obtain ⟨K, hK⟩ := exists_nat_gt (jNorm x ^ 2 / ε ^ 2)
  have hK' : jNorm x ^ 2 < (K : ℝ) * ε ^ 2 := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rwa [div_lt_iff₀ hε2] at hK
  -- Build a monotone tuple of length `2 * K + 1`
  let p : Fin (2 * K + 1) → ℕ := fun i =>
    if h : i.val < 2 * K then
      if i.val % 2 = 0 then (seq (i.val / 2)).1 else (seq (i.val / 2)).2
    else (seq K).1
  have hmono_step : ∀ k : ℕ, (if k < 2 * K then
      (if k % 2 = 0 then (seq (k / 2)).1 else (seq (k / 2)).2) else (seq K).1) ≤
      (if k + 1 < 2 * K then
      (if (k + 1) % 2 = 0 then (seq ((k + 1) / 2)).1 else (seq ((k + 1) / 2)).2) else (seq K).1) := by
    intro k
    by_cases hk1 : k + 1 < 2 * K
    · have hk : k < 2 * K := by omega
      simp only [hk, hk1, ↓reduceIte]
      by_cases he : k % 2 = 0
      · have hne : (k + 1) % 2 ≠ 0 := by omega
        have hd : (k + 1) / 2 = k / 2 := by omega
        simp only [he, hne, ↓reduceIte, hd]
        exact le_of_lt (hseq_lt _)
      · have he1 : (k + 1) % 2 = 0 := by omega
        have hd : (k + 1) / 2 = k / 2 + 1 := by omega
        simp only [he, he1, ↓reduceIte, hd]
        exact le_of_lt (hseq_step _)
    · by_cases hk : k < 2 * K
      · have hkeq : k = 2 * K - 1 := by omega
        have hKpos : 0 < K := by omega
        have hne : k % 2 ≠ 0 := by omega
        have hd : k / 2 + 1 = K := by omega
        simp only [hk, hk1, ↓reduceIte, hne]
        have := hseq_step (k / 2)
        rw [hd] at this
        exact le_of_lt this
      · simp only [hk, hk1, ↓reduceIte, le_refl]
  have hp : Monotone p := by
    have haux : ∀ a b : ℕ, a ≤ b →
        (if a < 2 * K then (if a % 2 = 0 then (seq (a / 2)).1 else (seq (a / 2)).2) else (seq K).1) ≤
        (if b < 2 * K then (if b % 2 = 0 then (seq (b / 2)).1 else (seq (b / 2)).2) else (seq K).1) := by
      intro a b hab
      induction hab with
      | refl => exact le_refl _
      | step _ ih => exact le_trans ih (hmono_step _)
    intro a b hab
    exact haux a.val b.val hab
  have hle := cyclicSq_le_jNorm_sq hx hp
  -- Sum over the `K` even indices `2 * k`
  let evens : Finset (Fin (2 * K + 1)) :=
    (Finset.range K).attach.image (fun k => ⟨2 * k.1, by have := Finset.mem_range.mp k.2; omega⟩)
  have hsum_ge : (K : ℝ) * ε ^ 2 ≤ cyclicSq x p := by
    calc (K : ℝ) * ε ^ 2
        = ∑ _i ∈ evens, ε ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hinj : Function.Injective (fun k : {k // k ∈ Finset.range K} =>
              (⟨2 * k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin (2 * K + 1))) := by
            intro a b h
            apply Subtype.ext
            have := congrArg Fin.val h
            dsimp at this; omega
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]
      _ ≤ ∑ i ∈ evens, (x (p i) - x (p (cycNext i))) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          rcases Finset.mem_image.mp hi with ⟨⟨k, hk⟩, _, rfl⟩
          have hklt : k < K := Finset.mem_range.mp hk
          have hp1 : p ⟨2 * k, by omega⟩ = (seq k).1 := by
            simp [p, show 2 * k < 2 * K by omega, Nat.mul_div_right k (by omega : 0 < 2)]
          have hnxt : cycNext (⟨2 * k, by omega⟩ : Fin (2 * K + 1)) = ⟨2 * k + 1, by omega⟩ := by
            ext; simp [cycNext, Nat.mod_eq_of_lt (show 2 * k + 1 < 2 * K + 1 by omega)]
          have hp2 : p ⟨2 * k + 1, by omega⟩ = (seq k).2 := by
            have hdiv : (2 * k + 1) / 2 = k := by omega
            simp [p, show 2 * k + 1 < 2 * K by omega, hdiv]
          rw [hnxt, hp1, hp2, ← sq_abs (x (seq k).1 - x (seq k).2)]
          exact pow_le_pow_left₀ (le_of_lt hε) (hseq_gap k) 2
      _ ≤ cyclicSq x p :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  linarith

/-- The real James space `J`: sequences tending to `0` with bounded cyclic quadratic variation. -/
structure JamesSpace where
  val : ℕ → ℝ
  tendsto_zero : Tendsto val atTop (𝓝 0)
  bdd : BddAbove (cyclicSet val)

namespace JamesSpace

lemma ext {x y : JamesSpace} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact funext h

lemma bdd_zero : BddAbove (cyclicSet (fun _ => (0 : ℝ))) :=
  bddAbove_of_forall (C := 0) fun _ p _ => by simp [cyclicNorm_zero]

lemma bdd_add {x y : ℕ → ℝ} (hx : BddAbove (cyclicSet x)) (hy : BddAbove (cyclicSet y)) :
    BddAbove (cyclicSet (fun n => x n + y n)) :=
  bddAbove_of_forall fun _ p hp =>
    (cyclicNorm_add_le x y p).trans (add_le_add (cyclicNorm_le_jNorm hx hp) (cyclicNorm_le_jNorm hy hp))

lemma bdd_neg {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x)) :
    BddAbove (cyclicSet (fun n => -x n)) :=
  bddAbove_of_forall fun _ p hp => by
    rw [cyclicNorm_neg]; exact cyclicNorm_le_jNorm hx hp

lemma bdd_smul (c : ℝ) {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x)) :
    BddAbove (cyclicSet (fun n => c * x n)) :=
  bddAbove_of_forall fun _ p hp => by
    rw [cyclicNorm_smul]
    exact mul_le_mul_of_nonneg_left (cyclicNorm_le_jNorm hx hp) (abs_nonneg c)

instance : Zero JamesSpace where
  zero := ⟨fun _ => 0, tendsto_const_nhds, bdd_zero⟩

instance : Add JamesSpace where
  add x y := ⟨fun n => x.val n + y.val n, by simpa using x.tendsto_zero.add y.tendsto_zero,
    bdd_add x.bdd y.bdd⟩

instance : Neg JamesSpace where
  neg x := ⟨fun n => -x.val n, by simpa using x.tendsto_zero.neg, bdd_neg x.bdd⟩

instance : Sub JamesSpace where
  sub x y := ⟨fun n => x.val n - y.val n, by simpa using x.tendsto_zero.sub y.tendsto_zero, by
    simpa [sub_eq_add_neg] using bdd_add x.bdd (bdd_neg y.bdd)⟩

instance : SMul ℝ JamesSpace where
  smul c x := ⟨fun n => c * x.val n, by simpa using x.tendsto_zero.const_mul c,
    bdd_smul c x.bdd⟩

@[simp] lemma zero_val (n : ℕ) : (0 : JamesSpace).val n = 0 := rfl
@[simp] lemma add_val (x y : JamesSpace) (n : ℕ) : (x + y).val n = x.val n + y.val n := rfl
@[simp] lemma neg_val (x : JamesSpace) (n : ℕ) : (-x).val n = -x.val n := rfl
@[simp] lemma sub_val (x y : JamesSpace) (n : ℕ) : (x - y).val n = x.val n - y.val n := rfl
@[simp] lemma smul_val (c : ℝ) (x : JamesSpace) (n : ℕ) : (c • x).val n = c * x.val n := rfl

instance : AddCommGroup JamesSpace where
  add_assoc a b c := JamesSpace.ext fun n => add_assoc (a.val n) (b.val n) (c.val n)
  zero_add a := JamesSpace.ext fun n => zero_add (a.val n)
  add_zero a := JamesSpace.ext fun n => add_zero (a.val n)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := JamesSpace.ext fun n => neg_add_cancel (a.val n)
  add_comm a b := JamesSpace.ext fun n => add_comm (a.val n) (b.val n)
  sub_eq_add_neg a b := JamesSpace.ext fun n => sub_eq_add_neg (a.val n) (b.val n)

instance : Module ℝ JamesSpace where
  one_smul a := JamesSpace.ext fun n => one_mul (a.val n)
  mul_smul c d a := JamesSpace.ext fun n => mul_assoc c d (a.val n)
  smul_zero c := JamesSpace.ext fun _ => mul_zero c
  smul_add c a b := JamesSpace.ext fun n => mul_add c (a.val n) (b.val n)
  add_smul c d a := JamesSpace.ext fun n => add_mul c d (a.val n)
  zero_smul a := JamesSpace.ext fun n => zero_mul (a.val n)

noncomputable instance : Norm JamesSpace where
  norm x := jNorm x.val

lemma norm_def (x : JamesSpace) : ‖x‖ = jNorm x.val := rfl

lemma jNorm_zero : jNorm (fun _ => (0 : ℝ)) = 0 :=
  le_antisymm (jNorm_le_of_forall le_rfl fun _ p _ => by simp [cyclicNorm_zero]) (jNorm_nonneg _)

lemma jNorm_add_le {x y : ℕ → ℝ} (hx : BddAbove (cyclicSet x)) (hy : BddAbove (cyclicSet y)) :
    jNorm (fun n => x n + y n) ≤ jNorm x + jNorm y :=
  jNorm_le_of_forall (add_nonneg (jNorm_nonneg _) (jNorm_nonneg _)) fun _ p hp =>
    (cyclicNorm_add_le x y p).trans (add_le_add (cyclicNorm_le_jNorm hx hp) (cyclicNorm_le_jNorm hy hp))

lemma jNorm_neg {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x)) :
    jNorm (fun n => -x n) = jNorm x := by
  apply le_antisymm
  · exact jNorm_le_of_forall (jNorm_nonneg _) fun _ p hp => by
      rw [cyclicNorm_neg]; exact cyclicNorm_le_jNorm hx hp
  · exact jNorm_le_of_forall (jNorm_nonneg _) fun _ p hp => by
      have h1 := cyclicNorm_le_jNorm (bdd_neg hx) hp
      rwa [cyclicNorm_neg] at h1

lemma jNorm_smul (c : ℝ) {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x)) :
    jNorm (fun n => c * x n) = |c| * jNorm x := by
  by_cases hc : c = 0
  · subst hc; simp [jNorm_zero]
  · apply le_antisymm
    · exact jNorm_le_of_forall (mul_nonneg (abs_nonneg c) (jNorm_nonneg _)) fun _ p hp => by
        rw [cyclicNorm_smul]
        exact mul_le_mul_of_nonneg_left (cyclicNorm_le_jNorm hx hp) (abs_nonneg c)
    · have hinv : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hinv]
      refine jNorm_le_of_forall (div_nonneg (jNorm_nonneg _) (le_of_lt hinv)) fun _ p hp => ?_
      rw [le_div_iff₀' hinv, ← cyclicNorm_smul]
      exact cyclicNorm_le_jNorm (bdd_smul c hx) hp

noncomputable instance : NormedAddCommGroup JamesSpace where
  dist x y := ‖-x + y‖
  dist_self x := by
    change jNorm (-x + x).val = 0
    rw [neg_add_cancel]
    exact jNorm_zero
  dist_comm x y := by
    change jNorm (-x + y).val = jNorm (-y + x).val
    have h : (-x + y).val = fun n => -(-y + x).val n := by ext n; simp
    rw [h, jNorm_neg (-y + x).bdd]
  dist_triangle x y z := by
    change jNorm (-x + z).val ≤ jNorm (-x + y).val + jNorm (-y + z).val
    have h : (-x + z).val = fun n => (-x + y).val n + (-y + z).val n := by ext n; simp
    rw [h]
    exact jNorm_add_le (-x + y).bdd (-y + z).bdd
  eq_of_dist_eq_zero {x y} h := by
    change jNorm (-x + y).val = 0 at h
    refine JamesSpace.ext fun n => ?_
    have h1 := abs_le_jNorm_of_tendsto_zero (-x + y).bdd (-x + y).tendsto_zero n
    rw [h] at h1
    have h2 : -x.val n + y.val n = 0 := abs_nonpos_iff.mp h1
    linarith
  dist_eq _ _ := rfl

instance : NormedSpace ℝ JamesSpace where
  norm_smul_le c x := by
    change jNorm (fun n => c * x.val n) ≤ ‖c‖ * jNorm x.val
    rw [jNorm_smul c x.bdd, Real.norm_eq_abs]

lemma abs_val_le_norm (x : JamesSpace) (i : ℕ) : |x.val i| ≤ ‖x‖ :=
  abs_le_jNorm_of_tendsto_zero x.bdd x.tendsto_zero i

lemma two_mul_val_sq_le_norm_sq (x : JamesSpace) (i : ℕ) : 2 * (x.val i) ^ 2 ≤ ‖x‖ ^ 2 :=
  two_mul_sq_le_jNorm_sq_of_tendsto_zero x.bdd x.tendsto_zero i

lemma cyclicNorm_le_norm (x : JamesSpace) {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : Monotone p) :
    cyclicNorm x.val p ≤ ‖x‖ :=
  cyclicNorm_le_jNorm x.bdd hp

lemma cyclicSq_le_norm_sq (x : JamesSpace) {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : Monotone p) :
    cyclicSq x.val p ≤ ‖x‖ ^ 2 :=
  cyclicSq_le_jNorm_sq x.bdd hp

/-- Completeness of `JamesSpace`. -/
instance : CompleteSpace JamesSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hpt : ∀ n : ℕ, CauchySeq (fun k => (u k).val n) := by
    intro n
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk l hl => ?_⟩
    have h1 := abs_val_le_norm (u k - u l) n
    have h2 : dist (u k) (u l) < ε := hN k hk l hl
    rw [dist_eq_norm] at h2
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h1 h2
  have hlim_ex : ∀ n, ∃ a : ℝ, Tendsto (fun k => (u k).val n) atTop (𝓝 a) :=
    fun n => cauchySeq_tendsto_of_complete (hpt n)
  choose x hx_lim using hlim_ex
  -- Uniform convergence from Cauchy bound
  have hunif : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ n, |(u k).val n - x n| ≤ ε := by
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk n => ?_⟩
    have ht : Tendsto (fun l => |(u k).val n - (u l).val n|) atTop (𝓝 |(u k).val n - x n|) :=
      (tendsto_const_nhds.sub (hx_lim n)).abs
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun l hl => ?_⟩)
    have h1 := abs_val_le_norm (u k - u l) n
    have h2 : ‖u k - u l‖ < ε := by simpa [dist_eq_norm] using hN k hk l hl
    exact le_of_lt (lt_of_le_of_lt h1 h2)
  -- `x` tends to `0`
  have hx0 : Tendsto x atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hunif (ε / 2) (half_pos hε) with ⟨N, hN⟩
    rcases Metric.tendsto_atTop.mp (u N).tendsto_zero (ε / 2) (half_pos hε) with ⟨M, hM⟩
    refine ⟨M, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h1 := hN N le_rfl n
    have h2 : |(u N).val n| < ε / 2 := by simpa [Real.dist_eq] using hM n hn
    calc |x n| = |((u N).val n - ((u N).val n - x n))| := by ring_nf
      _ ≤ |(u N).val n| + |(u N).val n - x n| := abs_sub _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  -- Cyclic norm bound on `u k - x`
  have hcyc_diff : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ (m : ℕ) (p : Fin (m + 1) → ℕ),
      Monotone p → cyclicNorm (fun n => (u k).val n - x n) p ≤ ε := by
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk m p hp => ?_⟩
    have hsq_lim : Tendsto (fun l => cyclicSq (fun n => (u k).val n - (u l).val n) p)
        atTop (𝓝 (cyclicSq (fun n => (u k).val n - x n) p)) := by
      unfold cyclicSq
      refine tendsto_finsetSum _ fun i _ => ?_
      exact ((tendsto_const_nhds.sub (hx_lim (p i))).sub
        (tendsto_const_nhds.sub (hx_lim (p (cycNext i))))).pow 2
    have hnorm_lim : Tendsto (fun l => cyclicNorm (fun n => (u k).val n - (u l).val n) p)
        atTop (𝓝 (cyclicNorm (fun n => (u k).val n - x n) p)) := by
      simp_rw [cyclicNorm_eq_sqrt]
      exact hsq_lim.sqrt
    refine le_of_tendsto hnorm_lim (eventually_atTop.mpr ⟨N, fun l hl => ?_⟩)
    have h1 := cyclicNorm_le_norm (u k - u l) hp
    have h2 : ‖u k - u l‖ < ε := by simpa [dist_eq_norm] using hN k hk l hl
    exact le_of_lt (lt_of_le_of_lt h1 h2)
  -- `x` has bounded cyclic set
  have hxbdd : BddAbove (cyclicSet x) := by
    rcases hcyc_diff 1 one_pos with ⟨N, hN⟩
    refine bddAbove_of_forall (C := ‖u N‖ + 1) fun m p hp => ?_
    have heq : x = fun n => (u N).val n + -( (u N).val n - x n ) := by ext n; ring
    rw [heq]
    calc cyclicNorm (fun n => (u N).val n + -((u N).val n - x n)) p
        ≤ cyclicNorm (u N).val p + cyclicNorm (fun n => -((u N).val n - x n)) p :=
          cyclicNorm_add_le _ _ p
      _ = cyclicNorm (u N).val p + cyclicNorm (fun n => (u N).val n - x n) p := by
          rw [cyclicNorm_neg]
      _ ≤ ‖u N‖ + 1 := add_le_add (cyclicNorm_le_norm (u N) hp) (hN N le_rfl m p hp)
  let xJ : JamesSpace := ⟨x, hx0, hxbdd⟩
  refine ⟨xJ, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hcyc_diff (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u k - xJ‖ ≤ ε / 2 :=
    jNorm_le_of_forall (le_of_lt (half_pos hε)) fun m p hp => hN k hk m p hp
  linarith

/-- Coordinate evaluation functional `e_n^* : J →L[ℝ] ℝ`. -/
noncomputable def coordFunc (n : ℕ) : StrongDual ℝ JamesSpace :=
  LinearMap.mkContinuous
    { toFun := fun x => x.val n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by simp [Real.norm_eq_abs, abs_val_le_norm])

@[simp] lemma coordFunc_apply (n : ℕ) (x : JamesSpace) : coordFunc n x = x.val n := rfl

/-- Standard unit basis vector `e_n ∈ J`. -/
def basisVec (n : ℕ) : JamesSpace where
  val := fun k => if k = n then 1 else 0
  tendsto_zero := tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk =>
    if_neg (by omega)
  bdd := by
    refine bddAbove_of_forall (C := 2) fun m p hp => ?_
    rw [cyclicNorm_eq_sqrt]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    -- At most 2 transitions along a monotone tuple into `{0, 1}` supported at a single point `n`!
    -- Even simpler: bound `cyclicSq` by `4`? Actually exact bound `2` is easy!
    -- Wait: let's prove `cyclicSq ≤ 2` directly!
    -- If `S = {i | p i = n}` is empty or univ, `cyclicSq = 0`.
    -- Otherwise, since `p` is monotone, `S` is a contiguous interval `[a, b]` in `Fin (m + 1)`.
    -- Only transitions are entering `a` (at `a - 1`) and leaving `b` (at `b`): at most 2 terms of `1`.
    by_cases hne : ∃ i : Fin (m + 1), p i = n
    · let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i => p i = n
      have hSne : S.Nonempty := by
        rcases hne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let a := S.min' hSne
      let b := S.max' hSne
      have hmem_iff : ∀ i : Fin (m + 1), p i = n ↔ a ≤ i ∧ i ≤ b := by
        intro i
        constructor
        · intro hi
          have hS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          exact ⟨Finset.min'_le _ _ hS, Finset.le_max' _ _ hS⟩
        · rintro ⟨ha, hb⟩
          have hpa : p a = n := (Finset.mem_filter.mp (Finset.min'_mem _ hSne)).2
          have hpb : p b = n := (Finset.mem_filter.mp (Finset.max'_mem _ hSne)).2
          exact le_antisymm ((hp hb).trans_eq hpb) (hpa ▸ hp ha)
      -- Count transitions: if `i` has `(f (p i) - f (p (cycNext i)))^2 ≠ 0`, then either `i = b` or `cycNext i = a`
      have hsub : ∀ i : Fin (m + 1),
          ((if p i = n then (1 : ℝ) else 0) - (if p (cycNext i) = n then 1 else 0)) ^ 2 ≤
            (if i = b then 1 else 0) + (if cycNext i = a then 1 else 0) := by
        intro i
        by_cases h1 : p i = n <;> by_cases h2 : p (cycNext i) = n
        · simp [h1, h2]; positivity
        · have hi := (hmem_iff i).mp h1
          have hib : i = b := by
            by_contra hne_b
            have hlt : i.val < b.val := lt_of_le_of_ne hi.2 (fun h => hne_b (Fin.ext h))
            have hnxt : cycNext i = ⟨i.val + 1, by omega⟩ := by
              ext; simp [cycNext, Nat.mod_eq_of_lt (show i.val + 1 < m + 1 by omega)]
            have hle_b : cycNext i ≤ b := by rw [hnxt]; exact hlt
            have ha_le : a ≤ cycNext i := by
              have : a.val ≤ i.val := hi.1
              rw [hnxt]; change a.val ≤ i.val + 1; omega
            exact h2 ((hmem_iff _).mpr ⟨ha_le, hle_b⟩)
          rw [if_pos h1, if_neg h2, if_pos hib]
          split_ifs <;> norm_num
        · have h2' := (hmem_iff (cycNext i)).mp h2
          have hca : cycNext i = a := by
            by_contra hne_a
            have hlt : a.val < (cycNext i).val :=
              lt_of_le_of_ne h2'.1 (fun h => hne_a (Fin.ext h.symm))
            have hpos : 0 < (cycNext i).val := by omega
            have hval : (cycNext i).val = i.val + 1 := by
              dsimp [cycNext] at hpos ⊢
              by_cases hlast : i.val + 1 = m + 1
              · rw [hlast, Nat.mod_self] at hpos; omega
              · exact Nat.mod_eq_of_lt (by omega)
            have ha_le : a ≤ i := by change a.val ≤ i.val; omega
            have hi_le : i ≤ b := by
              have : (cycNext i).val ≤ b.val := h2'.2
              change i.val ≤ b.val; omega
            exact h1 ((hmem_iff i).mpr ⟨ha_le, hi_le⟩)
          rw [if_neg h1, if_pos h2, if_pos hca]
          split_ifs <;> norm_num
        · simp [h1, h2]; positivity
      have hbij : Function.Bijective (cycNext (m := m)) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
        intro i j hij
        have hv := congrArg Fin.val hij
        dsimp [cycNext] at hv
        by_cases hi : i.val + 1 = m + 1 <;> by_cases hj : j.val + 1 = m + 1
        · exact Fin.ext (by omega)
        · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [hj, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact Fin.ext (by omega)
      have hsum1 : ∑ i : Fin (m + 1), (if i = b then (1 : ℝ) else 0) = 1 := by simp
      have hsum2 : ∑ i : Fin (m + 1), (if cycNext i = a then (1 : ℝ) else 0) = 1 := by
        let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective cycNext hbij
        have := Equiv.sum_comp e (fun j => if j = a then (1 : ℝ) else 0)
        simpa [e] using this
      calc cyclicSq (fun k => if k = n then 1 else 0) p
          ≤ ∑ i : Fin (m + 1), ((if i = b then (1 : ℝ) else 0) + (if cycNext i = a then 1 else 0)) :=
            Finset.sum_le_sum fun i _ => hsub i
        _ = 2 := by rw [Finset.sum_add_distrib, hsum1, hsum2]; norm_num
        _ ≤ (2 : ℝ) ^ 2 := by norm_num
    · push Not at hne
      have : cyclicSq (fun k => if k = n then 1 else 0) p = 0 := by
        unfold cyclicSq
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hne i, hne (cycNext i)]
      linarith

@[simp] lemma basisVec_val (n k : ℕ) : (basisVec n).val k = if k = n then 1 else 0 := rfl

/-- Truncation of a raw sequence `x : ℕ → ℝ` to indices `< N`. -/
def truncSeq (x : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  fun k => if k < N then x k else 0

lemma truncSeq_tendsto_zero (x : ℕ → ℝ) (N : ℕ) : Tendsto (truncSeq x N) atTop (𝓝 0) :=
  tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => if_neg (by omega)

lemma truncSeq_eq_finset_sum (x : ℕ → ℝ) (N : ℕ) :
    ∀ k, truncSeq x N k = (∑ i ∈ Finset.range N, x i • basisVec i).val k := by
  have hsum_val : ∀ (s : Finset ℕ) (f : ℕ → JamesSpace) (k : ℕ),
      (∑ i ∈ s, f i).val k = ∑ i ∈ s, (f i).val k := by
    intro s f k
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  intro k
  rw [hsum_val]
  simp only [smul_val, basisVec_val, mul_ite, mul_one, mul_zero, truncSeq]
  by_cases hk : k < N
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; exact if_neg (Ne.symm hbk)
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [if_neg hk]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < N := Finset.mem_range.mp hi
    exact if_neg (by omega)

lemma truncSeq_bdd (x : ℕ → ℝ) (N : ℕ) : BddAbove (cyclicSet (truncSeq x N)) := by
  have heq : truncSeq x N = (∑ i ∈ Finset.range N, x i • basisVec i).val :=
    funext (truncSeq_eq_finset_sum x N)
  rw [heq]
  exact (∑ i ∈ Finset.range N, x i • basisVec i).bdd

/-- Truncated sequence bundled as an element of `JamesSpace`. -/
def truncJ (x : ℕ → ℝ) (N : ℕ) : JamesSpace :=
  ⟨truncSeq x N, truncSeq_tendsto_zero x N, truncSeq_bdd x N⟩

@[simp] lemma truncJ_val (x : ℕ → ℝ) (N k : ℕ) :
    (truncJ x N).val k = if k < N then x k else 0 := rfl

lemma truncJ_eq_sum (x : ℕ → ℝ) (N : ℕ) :
    truncJ x N = ∑ i ∈ Finset.range N, x i • basisVec i :=
  JamesSpace.ext fun k => truncSeq_eq_finset_sum x N k

/-- Key exact contraction: for `x ∈ c₀`, `‖truncJ x.val N‖ ≤ ‖x‖` (exact norm 1!). -/
lemma cyclicSq_trunc_le {x : ℕ → ℝ} (hx : BddAbove (cyclicSet x))
    (h0 : Tendsto x atTop (𝓝 0)) (N : ℕ) {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : Monotone p) :
    cyclicSq (truncSeq x N) p ≤ jNorm x ^ 2 := by
  -- For any `M ≥ N`, define monotone tuple `q M i := if p i < N then p i else M`.
  -- As `M → ∞`, `x (q M i) → truncSeq x N (p i)`!
  have hmono : ∀ M ≥ N, Monotone (fun i : Fin (m + 1) => if p i < N then p i else M) := by
    intro M hMN a b hab
    have hpab : p a ≤ p b := hp hab
    by_cases ha : p a < N <;> by_cases hb : p b < N
    · simp [ha, hb, hpab]
    · simp [ha, hb]; omega
    · omega
    · simp [ha, hb]
  have hlim_pt : ∀ i : Fin (m + 1),
      Tendsto (fun M => x (if p i < N then p i else M)) atTop (𝓝 (truncSeq x N (p i))) := by
    intro i
    by_cases hi : p i < N
    · simp only [hi, ↓reduceIte, truncSeq]; exact tendsto_const_nhds
    · simp only [hi, ↓reduceIte, truncSeq]; exact h0
  have hlim : Tendsto (fun M => cyclicSq x (fun i => if p i < N then p i else M))
      atTop (𝓝 (cyclicSq (truncSeq x N) p)) := by
    unfold cyclicSq
    refine tendsto_finsetSum _ fun i _ => ((hlim_pt i).sub (hlim_pt (cycNext i))).pow 2
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun M hM => ?_⟩)
  exact cyclicSq_le_jNorm_sq hx (hmono M hM)

/-- Truncation projection `P_N : J →L[ℝ] J`, with exact operator norm `≤ 1`. -/
noncomputable def truncProj (N : ℕ) : JamesSpace →L[ℝ] JamesSpace :=
  LinearMap.mkContinuous
    { toFun := fun x => truncJ x.val N
      map_add' := fun x y => JamesSpace.ext fun k => by simp [truncJ_val]; split_ifs <;> ring
      map_smul' := fun c x => JamesSpace.ext fun k => by simp [truncJ_val] }
    1
    (fun x => by
      rw [one_mul]
      refine jNorm_le_of_forall (norm_nonneg x) fun m p hp => ?_
      rw [cyclicNorm_eq_sqrt]
      exact Real.sqrt_le_iff.mpr ⟨norm_nonneg x, cyclicSq_trunc_le x.bdd x.tendsto_zero N hp⟩)

@[simp] lemma truncProj_apply (N : ℕ) (x : JamesSpace) :
    truncProj N x = truncJ x.val N := rfl

lemma opNorm_truncProj_le (N : ℕ) : ‖truncProj N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Open-path squared-difference sum of a list `L : List ℕ` (adjacent consecutive pairs). -/
def openSq (x : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (x a - x b) ^ 2 + openSq x (b :: rest)

lemma openSq_nonneg (x : ℕ → ℝ) : ∀ L : List ℕ, 0 ≤ openSq x L
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: b :: rest => add_nonneg (sq_nonneg _) (openSq_nonneg x (b :: rest))

lemma openSq_append_ge (x : ℕ → ℝ) :
    ∀ L₁ L₂ : List ℕ, openSq x L₁ + openSq x L₂ ≤ openSq x (L₁ ++ L₂)
  | [], L₂ => by simp [openSq]
  | [a], [] => by simp [openSq]
  | [a], b :: rest => by
      simp only [List.singleton_append, openSq, zero_add]
      linarith [sq_nonneg (x a - x b)]
  | a :: b :: rest, L₂ => by
      have ih := openSq_append_ge x (b :: rest) L₂
      rw [List.cons_append] at ih
      simp only [List.cons_append, openSq]
      linarith

lemma openSq_le_cyclicSq (x : ℕ → ℝ) {m : ℕ} (p : Fin (m + 1) → ℕ) :
    openSq x (List.ofFn p) ≤ cyclicSq x p := by
  -- Express `openSq x (List.ofFn p)` as `∑ i : Fin m, (x (p i.castSucc) - x (p i.succ))^2`
  have hopen : ∀ (k : ℕ) (f : Fin (k + 1) → ℕ),
      openSq x (List.ofFn f) = ∑ i : Fin k, (x (f i.castSucc) - x (f i.succ)) ^ 2 := by
    intro k
    induction k with
    | zero => intro f; simp [List.ofFn_succ, openSq]
    | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.ofFn_succ, openSq]
        have htail : List.ofFn (fun i : Fin (k + 1) => f i.succ) =
            f (Fin.succ 0) :: List.ofFn (fun i : Fin k => f i.succ.succ) := by
          rw [List.ofFn_succ]
        rw [← htail, ih (fun i : Fin (k + 1) => f i.succ), Fin.sum_univ_succ]
        rfl
  rw [hopen m p]
  unfold cyclicSq
  rw [Fin.sum_univ_castSucc]
  have heq : ∑ i : Fin m, (x (p i.castSucc) - x (p (cycNext i.castSucc))) ^ 2 =
      ∑ i : Fin m, (x (p i.castSucc) - x (p i.succ)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnxt : cycNext i.castSucc = i.succ := by
      ext; simp [cycNext, Nat.mod_eq_of_lt (show i.val + 1 < m + 1 by omega)]
    rw [hnxt]
  rw [heq]
  linarith [sq_nonneg (x (p (Fin.last m)) - x (p (cycNext (Fin.last m))))]

/-- Tail sequence `x - P_N x` tends to `0` in `JamesSpace` norm (density of finitely supported vectors). -/
lemma tendsto_truncProj (x : JamesSpace) : Tendsto (fun N => truncProj N x) atTop (𝓝 x) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  -- For every `M`, we can extract a nonempty sorted list `L` with all entries `≥ M` and `openSq x.val L ≥ ε^2 / 2`!
  have hblock : ∀ M : ℕ, ∃ L : List ℕ, L.Pairwise (· ≤ ·) ∧ (∀ a ∈ L, M ≤ a) ∧
      ε ^ 2 / 2 ≤ openSq x.val L := by
    intro M
    have hδ : 0 < ε / 4 := by linarith
    rcases Metric.tendsto_atTop.mp x.tendsto_zero (ε / 4) hδ with ⟨M1, hM1⟩
    rcases hbad (max M M1) with ⟨N, hN, hdist⟩
    rw [dist_eq_norm, norm_sub_rev] at hdist
    have hsmall : ∀ n ≥ N, |x.val n| < ε / 4 := fun n hn => by
      have := hM1 n (le_trans (le_max_right M M1) (le_trans hN hn))
      simpa [Real.dist_eq] using this
    -- Pick a monotone tuple `p` for `x - P_N x` with `cyclicSq (x - P_N x) p > 3 * ε^2 / 4`
    have hlt : Real.sqrt (3 * ε ^ 2 / 4) < ‖x - truncProj N x‖ := by
      have h1 : Real.sqrt (3 * ε ^ 2 / 4) < ε := by
        rw [Real.sqrt_lt' hε]; nlinarith
      exact lt_of_lt_of_le h1 hdist
    obtain ⟨r, ⟨⟨m, p, hp⟩, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (cyclicSet_nonempty _) hlt
    have hsq : 3 * ε ^ 2 / 4 < cyclicSq (x - truncProj N x).val p := by
      have h1 : (Real.sqrt (3 * ε ^ 2 / 4)) ^ 2 < (cyclicNorm (x - truncProj N x).val p) ^ 2 :=
        pow_lt_pow_left₀ hr (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt (by positivity), cyclicNorm_sq] at h1
      exact h1
    have htail_val : ∀ n, (x - truncProj N x).val n = if n < N then 0 else x.val n := by
      intro n; simp [truncProj_apply, truncJ_val]; split_ifs <;> ring
    -- Must have some `i` with `N ≤ p i`, else `cyclicSq = 0`
    have hex : ∃ i : Fin (m + 1), N ≤ p i := by
      by_contra hall; push Not at hall
      have h0 : cyclicSq (x - truncProj N x).val p = 0 := by
        unfold cyclicSq; refine Finset.sum_eq_zero fun i _ => ?_
        rw [htail_val, htail_val, if_pos (hall i), if_pos (hall (cycNext i))]; ring
      nlinarith
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i => N ≤ p i
    have hSne : S.Nonempty := by
      rcases hex with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let a := S.min' hSne
    have haN : N ≤ p a := (Finset.mem_filter.mp (Finset.min'_mem _ hSne)).2
    have hge_iff : ∀ i : Fin (m + 1), N ≤ p i ↔ a ≤ i := by
      intro i
      constructor
      · intro hi; exact Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · intro hi; exact le_trans haN (hp hi)
    -- Sub-tuple `q : Fin (m - a.val + 1) → ℕ` of indices `a..m`
    let q : Fin (m - a.val + 1) → ℕ := fun j => p ⟨a.val + j.val, by omega⟩
    have hq_mono : Monotone q := fun i j hij => hp (by change a.val + i.val ≤ a.val + j.val; omega)
    have hq_ge : ∀ j, N ≤ q j := fun j => (hge_iff _).mpr (by change a.val ≤ a.val + j.val; omega)
    -- Express `openSq x.val (List.ofFn q)` as the sum over `Ipath = {i | a ≤ i ∧ i < m}`
    let Ipath : Finset (Fin (m + 1)) := Finset.univ.filter fun i => a.val ≤ i.val ∧ i.val < m
    have hopen_eq : openSq x.val (List.ofFn q) =
        ∑ i ∈ Ipath, (x.val (p i) - x.val (p (cycNext i))) ^ 2 := by
      have hopen : ∀ (k : ℕ) (f : Fin (k + 1) → ℕ),
          openSq x.val (List.ofFn f) = ∑ i : Fin k, (x.val (f i.castSucc) - x.val (f i.succ)) ^ 2 := by
        intro k
        induction k with
        | zero => intro f; simp [List.ofFn_succ, openSq]
        | succ k ih =>
            intro f
            rw [List.ofFn_succ, List.ofFn_succ, openSq]
            have htail : List.ofFn (fun i : Fin (k + 1) => f i.succ) =
                f (Fin.succ 0) :: List.ofFn (fun i : Fin k => f i.succ.succ) := by
              rw [List.ofFn_succ]
            rw [← htail, ih (fun i : Fin (k + 1) => f i.succ), Fin.sum_univ_succ]; rfl
      rw [hopen (m - a.val) q]
      refine Finset.sum_nbij (fun j : Fin (m - a.val) => (⟨a.val + j.val, by omega⟩ : Fin (m + 1)))
        ?_ ?_ ?_ ?_
      · intro j _
        have := j.isLt; have := a.isLt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro i hi
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val - a.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro j _
        have hnxt : cycNext (⟨a.val + j.val, by omega⟩ : Fin (m + 1)) =
            ⟨a.val + j.val + 1, by omega⟩ := by
          ext; simp [cycNext, Nat.mod_eq_of_lt (show a.val + j.val + 1 < m + 1 by omega)]
        rw [hnxt]; rfl
    -- Bound `cyclicSq (x - P_N x) p ≤ openSq x.val (List.ofFn q) + ε^2 / 4`
    have htail_le : cyclicSq (x - truncProj N x).val p ≤ openSq x.val (List.ofFn q) + ε ^ 2 / 4 := by
      have hsplit : cyclicSq (x - truncProj N x).val p =
          (∑ i ∈ Ipath, ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2) +
          (∑ i ∈ Finset.univ \ Ipath, ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2) := by
        unfold cyclicSq; rw [← Finset.sum_sdiff (Finset.subset_univ Ipath), add_comm]
      have hIpath_eq : (∑ i ∈ Ipath, ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2) =
          openSq x.val (List.ofFn q) := by
        rw [hopen_eq]
        refine Finset.sum_congr rfl fun i hi => ?_
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        have hpi : ¬ p i < N := not_lt.mpr ((hge_iff i).mpr h1)
        have hnxt_val : (cycNext i).val = i.val + 1 := by
          dsimp [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        have hpnxt : ¬ p (cycNext i) < N := not_lt.mpr ((hge_iff (cycNext i)).mpr (by
          change a.val ≤ (cycNext i).val; omega))
        rw [htail_val, htail_val, if_neg hpi, if_neg hpnxt]
      rw [hsplit, hIpath_eq]
      have hbd : ∀ i : Fin (m + 1), |(x - truncProj N x).val (p i)| ≤ ε / 4 := fun i => by
        rw [htail_val]; split_ifs with h
        · simpa using le_of_lt hδ
        · exact le_of_lt (hsmall _ (not_lt.mp h))
      -- Every `i ∈ univ \ Ipath` has zero term except at most `⟨m, _⟩` and (if `a > 0`) `⟨a - 1, _⟩`
      have hrem : ∑ i ∈ Finset.univ \ Ipath,
          ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2 ≤ ε ^ 2 / 4 := by
        by_cases ha0 : a.val = 0
        · have hsub : Finset.univ \ Ipath ⊆ {⟨m, Nat.lt_succ_self m⟩} := by
            intro i hi
            have hni := (Finset.mem_sdiff.mp hi).2
            simp only [Ipath, Finset.mem_filter, Finset.mem_univ, true_and, ha0, Nat.zero_le,
              true_and, not_lt] at hni
            have := i.isLt
            exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))
          calc _ ≤ ∑ i ∈ ({⟨m, Nat.lt_succ_self m⟩} : Finset (Fin (m + 1))),
                    ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
            _ = ((x - truncProj N x).val (p ⟨m, Nat.lt_succ_self m⟩) -
                  (x - truncProj N x).val (p (cycNext ⟨m, Nat.lt_succ_self m⟩))) ^ 2 := by simp
            _ ≤ (ε / 2) ^ 2 := by
                have h1 := hbd ⟨m, Nat.lt_succ_self m⟩
                have h2 := hbd (cycNext ⟨m, Nat.lt_succ_self m⟩)
                have htri : |(x - truncProj N x).val (p ⟨m, Nat.lt_succ_self m⟩) -
                    (x - truncProj N x).val (p (cycNext ⟨m, Nat.lt_succ_self m⟩))| ≤ ε / 2 := by
                  calc _ ≤ _ + _ := abs_sub _ _
                    _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
                    _ = ε / 2 := by ring
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) htri 2
            _ = ε ^ 2 / 4 := by ring
        · let iLast : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
          let iPrev : Fin (m + 1) := ⟨a.val - 1, by omega⟩
          have hzero : ∀ i ∈ Finset.univ \ Ipath, i ≠ iLast → i ≠ iPrev →
              ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2 = 0 := by
            intro i hi hneL hneP
            have hni := (Finset.mem_sdiff.mp hi).2
            simp only [Ipath, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hni
            have him : i.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hneL (Fin.ext h))
            have hia : i.val < a.val := by rcases hni with h | h; exact h; omega
            have hia1 : i.val + 1 < a.val := by have : i.val ≠ a.val - 1 := fun h => hneP (Fin.ext h); omega
            have hpi : p i < N := by
              by_contra h; exact absurd ((hge_iff i).mp (not_lt.mp h)) (not_le.mpr hia)
            have hnxt_val : (cycNext i).val = i.val + 1 := by
              dsimp [cycNext]; exact Nat.mod_eq_of_lt (by omega)
            have hpnxt : p (cycNext i) < N := by
              by_contra h; have := (hge_iff (cycNext i)).mp (not_lt.mp h)
              change a.val ≤ (cycNext i).val at this; omega
            rw [htail_val, htail_val, if_pos hpi, if_pos hpnxt]; ring
          have hpair : ∀ i : Fin (m + 1), i = iLast ∨ i = iPrev →
              ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2 ≤ ε ^ 2 / 16 := by
            intro i hor
            rcases hor with rfl | rfl
            · have hnxt0 : cycNext iLast = ⟨0, Nat.succ_pos m⟩ := by ext; simp [cycNext, iLast]
              have hp0 : p ⟨0, Nat.succ_pos m⟩ < N := by
                by_contra h; have := (hge_iff ⟨0, Nat.succ_pos m⟩).mp (not_lt.mp h)
                change a.val ≤ 0 at this; omega
              rw [hnxt0, htail_val (p ⟨0, Nat.succ_pos m⟩), if_pos hp0, sub_zero, ← sq_abs]
              have h1 := hbd iLast
              nlinarith [abs_nonneg ((x - truncProj N x).val (p iLast))]
            · have hpp : p iPrev < N := by
                by_contra h; have := (hge_iff iPrev).mp (not_lt.mp h)
                change a.val ≤ a.val - 1 at this; omega
              rw [htail_val (p iPrev), if_pos hpp, zero_sub, neg_sq, ← sq_abs]
              have h2 := hbd (cycNext iPrev)
              nlinarith [abs_nonneg ((x - truncProj N x).val (p (cycNext iPrev)))]
          have hle_two : ∑ i ∈ Finset.univ \ Ipath,
              ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2 ≤
              ∑ i ∈ ({iLast, iPrev} : Finset (Fin (m + 1))),
                ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2 := by
            calc _ = ∑ i ∈ (Finset.univ \ Ipath) ∩ {iLast, iPrev},
                    ((x - truncProj N x).val (p i) - (x - truncProj N x).val (p (cycNext i))) ^ 2 := by
                  symm
                  refine Finset.sum_subset Finset.inter_subset_left fun i hi hni => ?_
                  have hnot : ¬ (i = iLast ∨ i = iPrev) := by
                    intro h; apply hni; exact Finset.mem_inter.mpr ⟨hi, by rcases h with rfl | rfl <;> simp⟩
                  push Not at hnot; exact hzero i hi hnot.1 hnot.2
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
          calc _ ≤ ∑ i ∈ ({iLast, iPrev} : Finset (Fin (m + 1))), (ε ^ 2 / 16) :=
                  hle_two.trans (Finset.sum_le_sum fun i hi => hpair i (by simpa using hi))
            _ = (({iLast, iPrev} : Finset (Fin (m + 1))).card : ℝ) * (ε ^ 2 / 16) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * (ε ^ 2 / 16) := by
                  have hcard : (({iLast, iPrev} : Finset (Fin (m + 1))).card : ℝ) ≤ 2 := by
                    exact_mod_cast (Finset.card_le_two (a := iLast) (b := iPrev))
                  nlinarith [sq_nonneg ε]
            _ ≤ ε ^ 2 / 4 := by nlinarith [sq_nonneg ε]
      linarith
    refine ⟨List.ofFn q, ?_, ?_, by linarith⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact hq_mono (le_of_lt hij)
    · intro v hv
      rcases List.mem_ofFn.mp hv with ⟨j, rfl⟩
      exact le_trans (le_max_left M M1) (le_trans hN (hq_ge j))
  -- Iterate `hblock` to get `K` consecutive sorted lists whose concatenation exceeds `‖x‖^2`!
  choose fL hfP hfM hfSq using hblock
  let listMax : List ℕ → ℕ := fun L => L.foldl max 0
  have hle_listMax : ∀ L a, a ∈ L → a ≤ listMax L := by
    have haux : ∀ (L : List ℕ) (acc a : ℕ), (a ≤ acc ∨ a ∈ L) → a ≤ L.foldl max acc := by
      intro L
      induction L with
      | nil => intro acc a h; rcases h with h | h; exact h; cases h
      | cons b rest ih =>
          intro acc a h
          simp only [List.foldl_cons]
          apply ih
          rcases h with h | h
          · left; exact le_trans h (le_max_left _ _)
          · rcases List.mem_cons.mp h with rfl | hr
            · left; exact le_max_right _ _
            · right; exact hr
    intro L a ha; exact haux L 0 a (Or.inr ha)
  let blocks : ℕ → List ℕ :=
    Nat.rec [] (fun _ prev => prev ++ fL (listMax prev))
  have hblocks_pw : ∀ k : ℕ, (blocks k).Pairwise (· ≤ ·) := by
    intro k
    induction k with
    | zero => exact List.Pairwise.nil
    | succ k ih =>
        change (blocks k ++ fL (listMax (blocks k))).Pairwise (· ≤ ·)
        rw [List.pairwise_append]
        refine ⟨ih, hfP _, fun a ha b hb => ?_⟩
        exact le_trans (hle_listMax _ a ha) (hfM _ b hb)
  have hblocks_sq : ∀ k : ℕ, (k : ℝ) * (ε ^ 2 / 2) ≤ openSq x.val (blocks k) := by
    intro k
    induction k with
    | zero =>
        change ((0 : ℕ) : ℝ) * (ε ^ 2 / 2) ≤ openSq x.val []
        simp [openSq]
    | succ k ih =>
        change ((k + 1 : ℕ) : ℝ) * (ε ^ 2 / 2) ≤ openSq x.val (blocks k ++ fL (listMax (blocks k)))
        push_cast
        have h1 := openSq_append_ge x.val (blocks k) (fL (listMax (blocks k)))
        have h2 := hfSq (listMax (blocks k))
        linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ‖x‖ ^ 2 / ε ^ 2)
  have hKpos : 0 < K := by
    by_contra h0; have hK0 : K = 0 := by omega
    subst hK0; simp at hK
    have : (0 : ℝ) ≤ 2 * ‖x‖ ^ 2 / ε ^ 2 := by positivity
    linarith
  have hKgt : ‖x‖ ^ 2 < (K : ℝ) * (ε ^ 2 / 2) := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rw [div_lt_iff₀ hε2] at hK
    linarith
  have hKne : blocks K ≠ [] := by
    intro hemp
    have h1 := hblocks_sq K
    rw [hemp, openSq] at h1
    have hpos : 0 < (K : ℝ) * (ε ^ 2 / 2) := by positivity
    linarith
  have hlen : 0 < (blocks K).length := List.length_pos_iff.mpr hKne
  let p : Fin ((blocks K).length - 1 + 1) → ℕ :=
    fun i => (blocks K)[i.val]'(by omega)
  have hp : Monotone p := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp (hblocks_pw K)) i.val j.val (by omega) (by omega) hlt
  have hofFn : List.ofFn p = blocks K := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, p]
  have hfinal := (hblocks_sq K).trans (hofFn ▸ openSq_le_cyclicSq x.val p)
  have hbd := cyclicSq_le_norm_sq x hp
  linarith

/-- Helper: if `u_0, ..., u_{K-1}` in `JamesSpace` are supported on pairwise separated intervals
`[a_r, b_r]` with `b_r + 1 < a_{r+1}` and `‖u_r‖ ≤ 1`, then `‖∑ u_r‖ ≤ √(3 * K)`. -/
lemma norm_sum_disjoint_blocks {K : ℕ} (u : Fin K → JamesSpace) (a b : Fin K → ℕ)
    (hsupp : ∀ r n, (u r).val n ≠ 0 → a r ≤ n ∧ n ≤ b r)
    (hsep : ∀ (r s : Fin K), r < s → b r + 1 < a s)
    (hnorm : ∀ r, ‖u r‖ ≤ 1) :
    ‖∑ r : Fin K, u r‖ ≤ Real.sqrt (3 * (K : ℝ)) := by
  have hsum_val : ∀ n, (∑ r : Fin K, u r).val n = ∑ r : Fin K, (u r).val n := by
    intro n
    have haux : ∀ (s : Finset (Fin K)) (f : Fin K → JamesSpace),
        (∑ r ∈ s, f r).val n = ∑ r ∈ s, (f r).val n := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => simp [Finset.sum_insert hc, ih]
    exact haux Finset.univ u
  -- For each `r`, `(u r).val n ^ 2 ≤ 1 / 2`
  have hpt_sq : ∀ (r : Fin K) (n : ℕ), (u r).val n ^ 2 ≤ 1 / 2 := by
    intro r n
    have h1 := two_mul_val_sq_le_norm_sq (u r) n
    have h2 : ‖u r‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg (u r)) (hnorm r) 2
    linarith
  refine jNorm_le_of_forall (Real.sqrt_nonneg _) fun m p hp => ?_
  rw [cyclicNorm_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  -- Partition edges `i : Fin (m + 1)` into:
  --   same-block `r`: both `p i` and `p (cycNext i)` lie in `[a r, b r]`
  --   bridge edges: at least one endpoint lies outside the other's block.
  -- Notice for any block `r`, let `S_r = {i | a r ≤ p i ∧ p i ≤ b r}`.
  -- Because `p` is monotone, `S_r` is a contiguous interval `[lo_r, hi_r]` in `Fin (m + 1)`!
  -- So at most 2 edges of `Fin (m + 1)` cross the boundary of `S_r` (leaving at `hi_r` or entering at `lo_r`)!
  -- Wait: for EVERY bridge edge `(i, cycNext i)` (not both in the same `S_r`):
  --   `((∑ u)(p i) - (∑ u)(p (cycNext i)))^2 ≤ 2 * ((∑ u)(p i))^2 + 2 * ((∑ u)(p (cycNext i)))^2`.
  --   If `p i ∈ [a r, b r]` and `p (cycNext i) ∉ [a r, b r]`, then `i` is the UNIQUE exit of `S_r` (`i = hi_r`),
  --   contributing `2 * (u r (p i))^2 ≤ 2 * (1/2) = 1`!
  --   If `p (cycNext i) ∈ [a s, b s]` and `p i ∉ [a s, b s]`, then `cycNext i` is the UNIQUE entry of `S_s` (`cycNext i = lo_s`),
  --   contributing `2 * (u s (p (cycNext i)))^2 ≤ 2 * (1/2) = 1`!
  --   AND the internal edges inside `S_r` have sum `≤ cyclicSq (u r) p ≤ ‖u r‖^2 ≤ 1`!
  -- Total per block `r`: `1 + 1 + 1 = 3`!! Total across `K` blocks: `≤ 3 * K`!!
  let w := (∑ r : Fin K, u r).val
  have hw_eq : ∀ n, w n = ∑ r : Fin K, (u r).val n := hsum_val
  have hw_in : ∀ (r : Fin K) (n : ℕ), a r ≤ n → n ≤ b r → w n = (u r).val n := by
    intro r n ha hb
    rw [hw_eq, Finset.sum_eq_single r]
    · intro s _ hsr
      by_contra hs
      have ⟨has, hbs⟩ := hsupp s n hs
      rcases lt_or_gt_of_ne hsr with hlt | hgt
      · have := hsep s r hlt; omega
      · have := hsep r s hgt; omega
    · intro h; exact absurd (Finset.mem_univ r) h
  have hw_out : ∀ n, (∀ r : Fin K, ¬ (a r ≤ n ∧ n ≤ b r)) → w n = 0 := by
    intro n hout
    rw [hw_eq]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_contra hr; exact hout r (hsupp r n hr)
  -- Per-block indicator predicates on `Fin (m + 1)`
  let inB (r : Fin K) (i : Fin (m + 1)) : Prop := a r ≤ p i ∧ p i ≤ b r
  let g (i : Fin (m + 1)) (r : Fin K) : ℝ :=
    (if inB r i ∧ inB r (cycNext i) then ((u r).val (p i) - (u r).val (p (cycNext i))) ^ 2 else 0) +
    (if inB r i ∧ ¬ inB r (cycNext i) then 2 * ((u r).val (p i)) ^ 2 else 0) +
    (if ¬ inB r i ∧ inB r (cycNext i) then 2 * ((u r).val (p (cycNext i))) ^ 2 else 0)
  have hg_nonneg : ∀ i r, 0 ≤ g i r := fun i r => by dsimp only [g]; positivity
  have hEdgeBound : ∀ i : Fin (m + 1),
      (w (p i) - w (p (cycNext i))) ^ 2 ≤ ∑ r : Fin K, g i r := by
    intro i
    -- Split into whether `p i` lies in some block `r₁` and `p (cycNext i)` lies in some block `r₂`
    have huniq : ∀ (r s : Fin K) (k : Fin (m + 1)), inB r k → inB s k → r = s := by
      intro r s k hr hs
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hsep r s hlt; omega
      · have := hsep s r hgt; omega
    by_cases h1 : ∃ r, inB r i
    · rcases h1 with ⟨r₁, hr₁⟩
      by_cases h2 : ∃ r, inB r (cycNext i)
      · rcases h2 with ⟨r₂, hr₂⟩
        by_cases hrr : r₁ = r₂
        · subst hrr
          have hval : (w (p i) - w (p (cycNext i))) ^ 2 =
              ((u r₁).val (p i) - (u r₁).val (p (cycNext i))) ^ 2 := by
            rw [hw_in r₁ (p i) hr₁.1 hr₁.2, hw_in r₁ (p (cycNext i)) hr₂.1 hr₂.2]
          rw [hval]
          have hterm : ((u r₁).val (p i) - (u r₁).val (p (cycNext i))) ^ 2 ≤ g i r₁ := by
            simp [g, hr₁, hr₂]
          exact hterm.trans (Finset.single_le_sum (f := g i) (fun r _ => hg_nonneg i r) (Finset.mem_univ r₁))
        · have hn1 : ¬ inB r₁ (cycNext i) := fun h => hrr (huniq r₁ r₂ _ h hr₂)
          have hn2 : ¬ inB r₂ i := fun h => hrr (huniq r₁ r₂ _ hr₁ h)
          have hval : (w (p i) - w (p (cycNext i))) ^ 2 ≤
              2 * ((u r₁).val (p i)) ^ 2 + 2 * ((u r₂).val (p (cycNext i))) ^ 2 := by
            rw [hw_in r₁ (p i) hr₁.1 hr₁.2, hw_in r₂ (p (cycNext i)) hr₂.1 hr₂.2]
            nlinarith [sq_nonneg ((u r₁).val (p i) + (u r₂).val (p (cycNext i)))]
          have hsub : ({r₁, r₂} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
          have hpair_sum : 2 * ((u r₁).val (p i)) ^ 2 + 2 * ((u r₂).val (p (cycNext i))) ^ 2 ≤
              ∑ r ∈ ({r₁, r₂} : Finset (Fin K)), g i r := by
            rw [Finset.sum_pair hrr]
            simp [g, hr₁, hr₂, hn1, hn2]
          exact hval.trans (hpair_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hg_nonneg i r))
      · push Not at h2
        have hval : (w (p i) - w (p (cycNext i))) ^ 2 ≤ 2 * ((u r₁).val (p i)) ^ 2 := by
          rw [hw_in r₁ (p i) hr₁.1 hr₁.2, hw_out (p (cycNext i)) h2, sub_zero]
          nlinarith [sq_nonneg ((u r₁).val (p i))]
        have hterm : 2 * ((u r₁).val (p i)) ^ 2 ≤ g i r₁ := by
          simp [g, hr₁, h2 r₁]
        exact hval.trans (hterm.trans (Finset.single_le_sum (f := g i) (fun r _ => hg_nonneg i r) (Finset.mem_univ r₁)))
    · push Not at h1
      by_cases h2 : ∃ r, inB r (cycNext i)
      · rcases h2 with ⟨r₂, hr₂⟩
        have hval : (w (p i) - w (p (cycNext i))) ^ 2 ≤ 2 * ((u r₂).val (p (cycNext i))) ^ 2 := by
          rw [hw_out (p i) h1, hw_in r₂ (p (cycNext i)) hr₂.1 hr₂.2, zero_sub, neg_sq]
          nlinarith [sq_nonneg ((u r₂).val (p (cycNext i)))]
        have hterm : 2 * ((u r₂).val (p (cycNext i))) ^ 2 ≤ g i r₂ := by
          simp [g, hr₂, h1 r₂]
        exact hval.trans (hterm.trans (Finset.single_le_sum (f := g i) (fun r _ => hg_nonneg i r) (Finset.mem_univ r₂)))
      · push Not at h2
        rw [hw_out (p i) h1, hw_out (p (cycNext i)) h2, sub_self, sq, mul_zero]
        exact Finset.sum_nonneg fun r _ => hg_nonneg i r
  -- Now swap the double sum and bound each block `r`'s contribution by `3`!
  have hBlockBound : ∀ r : Fin K, ∑ i : Fin (m + 1), g i r ≤ 3 := by
    intro r
    dsimp only [g]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    -- Part 1: internal edges ≤ cyclicSq (u r) p ≤ ‖u r‖^2 ≤ 1
    have hP1 : ∑ i : Fin (m + 1),
        (if inB r i ∧ inB r (cycNext i) then ((u r).val (p i) - (u r).val (p (cycNext i))) ^ 2 else 0) ≤ 1 := by
      calc _ ≤ ∑ i : Fin (m + 1), ((u r).val (p i) - (u r).val (p (cycNext i))) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs <;> [exact le_rfl; exact sq_nonneg _]
        _ = cyclicSq (u r).val p := rfl
        _ ≤ ‖u r‖ ^ 2 := cyclicSq_le_norm_sq (u r) hp
        _ ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg (u r)) (hnorm r) 2
    -- For Parts 2 & 3: if `S_r = {i | inB r i}` is empty, both sums are 0;
    -- otherwise `S_r` is `[lo, hi]`, so at most 1 exit (`i = hi`) and 1 entry (`cycNext i = lo`)!
    by_cases hne : ∃ i : Fin (m + 1), inB r i
    · let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i => inB r i
      have hSne : S.Nonempty := by
        rcases hne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let lo := S.min' hSne
      let hi := S.max' hSne
      have hmem_iff : ∀ i : Fin (m + 1), inB r i ↔ lo ≤ i ∧ i ≤ hi := by
        intro i
        constructor
        · intro h
          have hS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          exact ⟨Finset.min'_le _ _ hS, Finset.le_max' _ _ hS⟩
        · rintro ⟨h1, h2⟩
          have hlo : inB r lo := (Finset.mem_filter.mp (Finset.min'_mem _ hSne)).2
          have hhi : inB r hi := (Finset.mem_filter.mp (Finset.max'_mem _ hSne)).2
          exact ⟨le_trans hlo.1 (hp h1), le_trans (hp h2) hhi.2⟩
      have hP2 : ∑ i : Fin (m + 1),
          (if inB r i ∧ ¬ inB r (cycNext i) then 2 * ((u r).val (p i)) ^ 2 else 0) ≤ 1 := by
        calc _ ≤ ∑ i : Fin (m + 1), (if i = hi then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hc : inB r i ∧ ¬ inB r (cycNext i)
                · have hi_eq : i = hi := by
                    by_contra hne_hi
                    have hmem := (hmem_iff i).mp hc.1
                    have hlt : i.val < hi.val := lt_of_le_of_ne hmem.2 (fun h => hne_hi (Fin.ext h))
                    have hnxt : cycNext i = ⟨i.val + 1, by omega⟩ := by
                      ext; simp [cycNext, Nat.mod_eq_of_lt (show i.val + 1 < m + 1 by omega)]
                    have hnxt_in : inB r (cycNext i) := (hmem_iff _).mpr ⟨by
                      have : lo.val ≤ i.val := hmem.1; rw [hnxt]; change lo.val ≤ i.val + 1; omega,
                      by rw [hnxt]; exact hlt⟩
                    exact hc.2 hnxt_in
                  rw [if_pos hc, if_pos hi_eq, hi_eq]
                  linarith [hpt_sq r (p hi)]
                · rw [if_neg hc]; split_ifs <;> norm_num
          _ = 1 := by simp
      have hP3 : ∑ i : Fin (m + 1),
          (if ¬ inB r i ∧ inB r (cycNext i) then 2 * ((u r).val (p (cycNext i))) ^ 2 else 0) ≤ 1 := by
        have hbij : Function.Bijective (cycNext (m := m)) := by
          refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
          intro i j hij
          have hv := congrArg Fin.val hij; dsimp [cycNext] at hv
          by_cases h1 : i.val + 1 = m + 1 <;> by_cases h2 : j.val + 1 = m + 1
          · exact Fin.ext (by omega)
          · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
            exact Fin.ext (by omega)
        calc _ ≤ ∑ i : Fin (m + 1), (if cycNext i = lo then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hc : ¬ inB r i ∧ inB r (cycNext i)
                · have hlo_eq : cycNext i = lo := by
                    by_contra hne_lo
                    have hmem := (hmem_iff (cycNext i)).mp hc.2
                    have hlt : lo.val < (cycNext i).val :=
                      lt_of_le_of_ne hmem.1 (fun h => hne_lo (Fin.ext h.symm))
                    have hpos : 0 < (cycNext i).val := by omega
                    have hval : (cycNext i).val = i.val + 1 := by
                      dsimp [cycNext] at hpos ⊢
                      by_cases hlast : i.val + 1 = m + 1
                      · rw [hlast, Nat.mod_self] at hpos; omega
                      · exact Nat.mod_eq_of_lt (by omega)
                    have hi_in : inB r i := (hmem_iff i).mpr ⟨by change lo.val ≤ i.val; omega,
                      by have : (cycNext i).val ≤ hi.val := hmem.2; change i.val ≤ hi.val; omega⟩
                    exact hc.1 hi_in
                  rw [if_pos hc, if_pos hlo_eq, hlo_eq]
                  linarith [hpt_sq r (p lo)]
                · rw [if_neg hc]; split_ifs <;> norm_num
          _ = 1 := by
                let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective cycNext hbij
                have := Equiv.sum_comp e (fun j => if j = lo then (1 : ℝ) else 0)
                simpa [e] using this
      linarith
    · push Not at hne
      have hP2 : ∑ i : Fin (m + 1),
          (if inB r i ∧ ¬ inB r (cycNext i) then 2 * ((u r).val (p i)) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hne i]
      have hP3 : ∑ i : Fin (m + 1),
          (if ¬ inB r i ∧ inB r (cycNext i) then 2 * ((u r).val (p (cycNext i))) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hne (cycNext i)]
      linarith
  calc cyclicSq w p
      ≤ ∑ i : Fin (m + 1), ∑ r : Fin K, g i r :=
        Finset.sum_le_sum fun i _ => hEdgeBound i
    _ = ∑ r : Fin K, ∑ i : Fin (m + 1), g i r := Finset.sum_comm
    _ ≤ ∑ _r : Fin K, (3 : ℝ) := Finset.sum_le_sum fun r _ => hBlockBound r
    _ = 3 * (K : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Shrinking basis property of `JamesSpace`: for every `φ ∈ J^*`, `‖φ - φ ∘ P_N‖ → 0` as `N → ∞`. -/
lemma tendsto_dual_sub_comp_truncProj (φ : StrongDual ℝ JamesSpace) :
    Tendsto (fun N => ‖φ - φ.comp (truncProj N)‖) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  -- For any `M`, extract a finitely supported unit-ish vector `u` supported in `[M, B]` with `φ u ≥ ε / 4`!
  have hstep : ∀ M : ℕ, ∃ (B : ℕ) (u : JamesSpace), M ≤ B ∧
      (∀ n, u.val n ≠ 0 → M ≤ n ∧ n ≤ B) ∧ ‖u‖ ≤ 1 ∧ ε / 4 ≤ φ u := by
    intro M
    rcases hbad M with ⟨N, hNM, hnorm⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnorm
    -- Since `‖φ - φ ∘ P_N‖ ≥ ε`, pick `x` with `‖x‖ ≤ 1` and `|(φ - φ ∘ P_N) x| > 3 * ε / 4`
    have hlt : 3 * ε / 4 < ‖φ - φ.comp (truncProj N)‖ := by linarith
    have hex : ∃ x : JamesSpace, ‖x‖ ≤ 1 ∧ 3 * ε / 4 < |(φ - φ.comp (truncProj N)) x| := by
      by_contra hall
      push Not at hall
      have hle : ‖φ - φ.comp (truncProj N)‖ ≤ 3 * ε / 4 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        by_cases hx0 : x = 0
        · rw [hx0, map_zero, norm_zero, norm_zero, mul_zero]
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hu : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ (ne_of_gt hxpos)]
          have h1 := hall (‖x‖⁻¹ • x) hu
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos), inv_mul_le_iff₀ hxpos] at h1
          simpa [Real.norm_eq_abs, mul_comm] using h1
      linarith
    rcases hex with ⟨x, hx1, hφx⟩
    -- Replace `x` by `±x` so `(φ - φ ∘ P_N) x = φ (x - P_N x) > 3 * ε / 4`
    obtain ⟨y, hy1, hφy⟩ : ∃ y : JamesSpace, ‖y‖ ≤ 1 ∧ 3 * ε / 4 < φ (y - truncProj N y) := by
      by_cases hpos : 0 ≤ (φ - φ.comp (truncProj N)) x
      · rw [abs_of_nonneg hpos] at hφx
        exact ⟨x, hx1, by simpa [map_sub] using hφx⟩
      · rw [abs_of_neg (not_le.mp hpos)] at hφx
        refine ⟨-x, by simpa using hx1, ?_⟩
        simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
          map_neg, map_sub] at hφx ⊢
        linarith
    -- Truncate `y - P_N y` at a large `B ≥ N` using `tendsto_truncProj` so `φ (P_B (y - P_N y)) ≥ ε / 2`!
    have hlim : Tendsto (fun B => φ (truncProj B (y - truncProj N y))) atTop (𝓝 (φ (y - truncProj N y))) :=
      φ.continuous.continuousAt.tendsto.comp (tendsto_truncProj (y - truncProj N y))
    rcases Metric.tendsto_atTop.mp hlim (ε / 4) (by linarith) with ⟨B0, hB0⟩
    let B : ℕ := max (max B0 N) M
    let v : JamesSpace := truncProj B (y - truncProj N y)
    have hφv : ε / 2 < φ v := by
      have h1 := hB0 B (le_trans (le_max_left _ _) (le_max_left _ _))
      rw [Real.dist_eq] at h1
      linarith [abs_lt.mp h1]
    have hv_norm : ‖v‖ ≤ 2 := by
      calc ‖v‖ = ‖truncProj B (y - truncProj N y)‖ := rfl
        _ ≤ ‖truncProj B‖ * ‖y - truncProj N y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (‖y‖ + ‖truncProj N y‖) := by
            gcongr
            · exact opNorm_truncProj_le B
            · exact norm_sub_le _ _
        _ ≤ 1 * (1 + 1 * 1) := by
            have hny : ‖truncProj N y‖ ≤ 1 * 1 :=
              (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (opNorm_truncProj_le N) hy1 (norm_nonneg _) zero_le_one)
            linarith
        _ = 2 := by norm_num
    refine ⟨B, (1 / 2 : ℝ) • v, le_max_right _ _, ?_, ?_, ?_⟩
    · intro n hn
      simp only [smul_val, v, truncProj_apply, truncJ_val, sub_val] at hn
      by_cases hltB : n < B
      · by_cases hltN : n < N
        · simp [hltB, hltN] at hn
        · omega
      · simp [hltB] at hn
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    · rw [map_smul, smul_eq_mul]; linarith
  choose fB fu hfge hfsupp hfnorm hfval using hstep
  -- Build an infinite chain of disjointly supported unit blocks with `b_r + 1 < a_{r+1}`
  let aseq : ℕ → ℕ := Nat.rec 0 (fun _ prev => fB prev + 2)
  have haseq_lt : ∀ k, fB (aseq k) + 1 < aseq (k + 1) := fun k => by
    change fB (aseq k) + 1 < fB (aseq k) + 2; omega
  have haseq_mono : ∀ k, aseq k < aseq (k + 1) := fun k => by
    have := hfge (aseq k); change aseq k < fB (aseq k) + 2; omega
  have haseq_strict : StrictMono aseq := strictMono_nat_of_lt_succ haseq_mono
  -- Pick `K` large enough that `K * (ε / 4) > ‖φ‖ * √(3 * K)`
  obtain ⟨K, hK⟩ := exists_nat_gt (48 * ‖φ‖ ^ 2 / ε ^ 2 + 1)
  have hKpos : 0 < K := by
    by_contra h0; have hK0 : K = 0 := by omega
    subst hK0; simp at hK
    have : (0 : ℝ) ≤ 48 * ‖φ‖ ^ 2 / ε ^ 2 := by positivity
    linarith
  let u : Fin K → JamesSpace := fun r => fu (aseq r.val)
  let a : Fin K → ℕ := fun r => aseq r.val
  let b : Fin K → ℕ := fun r => fB (aseq r.val)
  have hsep : ∀ (r s : Fin K), r < s → b r + 1 < a s := by
    intro r s hrs
    have h1 : b r + 1 < aseq (r.val + 1) := haseq_lt r.val
    have h2 : aseq (r.val + 1) ≤ aseq s.val := haseq_strict.monotone hrs
    exact lt_of_lt_of_le h1 h2
  have hsum_norm : ‖∑ r : Fin K, u r‖ ≤ Real.sqrt (3 * (K : ℝ)) :=
    norm_sum_disjoint_blocks u a b (fun r n hn => hfsupp (aseq r.val) n hn) hsep (fun r => hfnorm (aseq r.val))
  have hsum_phi : (K : ℝ) * (ε / 4) ≤ φ (∑ r : Fin K, u r) := by
    rw [map_sum]
    calc (K : ℝ) * (ε / 4) = ∑ _r : Fin K, (ε / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin K, φ (u r) := Finset.sum_le_sum fun r _ => hfval (aseq r.val)
  have hupper : φ (∑ r : Fin K, u r) ≤ ‖φ‖ * Real.sqrt (3 * (K : ℝ)) :=
    (le_abs_self _).trans ((ContinuousLinearMap.le_opNorm φ _).trans
      (mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg φ)))
  have hcomb : (K : ℝ) * (ε / 4) ≤ ‖φ‖ * Real.sqrt (3 * (K : ℝ)) := hsum_phi.trans hupper
  have hsq : ((K : ℝ) * (ε / 4)) ^ 2 ≤ (‖φ‖ * Real.sqrt (3 * (K : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcomb 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hKreal : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hKgt : 48 * ‖φ‖ ^ 2 < (K : ℝ) * ε ^ 2 := by
    have : 48 * ‖φ‖ ^ 2 / ε ^ 2 < (K : ℝ) := by linarith
    rwa [div_lt_iff₀ hε2] at this
  nlinarith

end JamesSpace

end MO410843


namespace MO410843

open Filter Topology
open scoped BigOperators

namespace JamesSpace

/-- Cyclic shift permutation `i ↦ (i + shift) mod (m + 1)` on `Fin (m + 1)`. -/
def cycShift {m : ℕ} (shift : ℕ) (i : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(i.val + shift) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

lemma cycShift_bijective {m : ℕ} (shift : ℕ) : Function.Bijective (cycShift (m := m) shift) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro i j hij
  have hv := congrArg Fin.val hij
  dsimp [cycShift] at hv
  -- `(i + shift) ≡ (j + shift) [MOD m + 1]` ⇒ `i ≡ j [MOD m + 1]` ⇒ `i = j`
  have hmod : i.val ≡ j.val [MOD m + 1] := by
    have h1 : i.val + shift ≡ j.val + shift [MOD m + 1] := hv
    exact Nat.ModEq.add_right_cancel' shift h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
  exact Fin.ext hmod

lemma cycShift_cycNext {m : ℕ} (shift : ℕ) (i : Fin (m + 1)) :
    cycShift shift (cycNext i) = cycNext (cycShift shift i) := by
  ext
  simp only [cycShift, cycNext, Nat.mod_add_mod]
  congr 1; ring

/-- Cyclic invariance of `cyclicSq` under index rotation `cycShift shift`. -/
lemma cyclicSq_comp_cycShift {m : ℕ} (x : ℕ → ℝ) (p : Fin (m + 1) → ℕ) (shift : ℕ) :
    cyclicSq x (fun i => p (cycShift shift i)) = cyclicSq x p := by
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective (cycShift shift) (cycShift_bijective shift)
  unfold cyclicSq
  have hrew : (fun i : Fin (m + 1) => (x (p (cycShift shift i)) - x (p (cycShift shift (cycNext i)))) ^ 2) =
      (fun j : Fin (m + 1) => (x (p j) - x (p (cycNext j))) ^ 2) ∘ e := by
    funext i
    simp [e, cycShift_cycNext]
  rw [hrew]
  exact Equiv.sum_comp e (fun j => (x (p j) - x (p (cycNext j))) ^ 2)

/-- The shifted sequence `(-c, y 0 - c, y 1 - c, ...)` associated to `(y, c)`. -/
def shiftedOf (y : ℕ → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => -c
  | n + 1 => y n - c

/-- Forward finite-tuple bijection: every monotone tuple `q` on `truncSeq y N` has the exact same
`cyclicSq` as a monotone tuple `p` on `shiftedOf y c`. -/
lemma exists_mono_cyclicSq_shifted_eq_trunc (y : ℕ → ℝ) (c : ℝ) (N : ℕ)
    {m : ℕ} {q : Fin (m + 1) → ℕ} (hq : Monotone q) :
    ∃ p : Fin (m + 1) → ℕ, Monotone p ∧ cyclicSq (shiftedOf y c) p = cyclicSq (truncSeq y N) q := by
  -- Let `r = #{i : Fin (m + 1) | q i < N}`. Since `q` is monotone, `q i < N ↔ i.val < r`!
  let r : ℕ := (Finset.univ.filter fun i : Fin (m + 1) => q i < N).card
  have hr_le : r ≤ m + 1 := by
    calc r ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_filter_le _ _
      _ = m + 1 := by simp
  have hlt_iff : ∀ i : Fin (m + 1), q i < N ↔ i.val < r := by
    -- Wait: the filter `{i | q i < N}` is a downward-closed subset of `Fin (m + 1)`, so it equals `{i | i.val < r}`!
    have hdown : ∀ i j : Fin (m + 1), i ≤ j → q j < N → q i < N :=
      fun i j hij hj => lt_of_le_of_lt (hq hij) hj
    -- Count how many `i` have `q i < N`: if `S = {i | q i < N}`, then `S = {i | i.val < r}`!
    let S := Finset.univ.filter fun i : Fin (m + 1) => q i < N
    have hSeq : S = Finset.univ.filter fun i : Fin (m + 1) => i.val < r := by
      -- Prove by contradiction on min/max or simply prove `∀ i, i ∈ S ↔ i.val < r`:
      -- If `i ∈ S`, then `{j | j ≤ i} ⊆ S`, so `i.val + 1 ≤ S.card = r`, hence `i.val < r`.
      -- Since both sets have the same cardinality `r` and `S ⊆ {i | i.val < r}`, they are equal!
      have hsub : S ⊆ Finset.univ.filter fun i : Fin (m + 1) => i.val < r := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hle_sub : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ i.val) ⊆ S := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hdown j i (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2⟩
        have hcard1 : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ i.val).card = i.val + 1 := by
          have heq : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ i.val) =
              (Finset.range (i.val + 1)).attach.image
                (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · intro hj; exact ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
            · rintro ⟨k, hk, rfl⟩; have := Finset.mem_range.mp hk; dsimp only; omega
          rw [heq, Finset.card_image_of_injective]
          · rw [Finset.card_attach, Finset.card_range]
          · intro a b hab; apply Subtype.ext; exact congrArg Fin.val hab
        have hcard_le := Finset.card_le_card hle_sub
        rw [hcard1] at hcard_le
        change i.val + 1 ≤ r at hcard_le
        omega
      have hcard_rhs : (Finset.univ.filter fun i : Fin (m + 1) => i.val < r).card = r := by
        have heq : (Finset.univ.filter fun i : Fin (m + 1) => i.val < r) =
            (Finset.range r).attach.image
              (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · intro hj; exact ⟨j.val, Finset.mem_range.mpr hj, Fin.ext rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact Finset.mem_range.mp hk
        rw [heq, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; apply Subtype.ext; exact congrArg Fin.val hab
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs])
    intro i
    have h := Finset.ext_iff.mp hSeq i
    simpa [S] using h
  -- Define `p` by putting `m + 1 - r` zeros at the front, followed by `q 0 + 1, ..., q (r - 1) + 1`!
  let s : ℕ := m + 1 - r
  let p : Fin (m + 1) → ℕ := fun k =>
    if h : k.val < s then 0 else q ⟨k.val - s, by omega⟩ + 1
  have hp_mono : Monotone p := by
    intro i j hij
    dsimp only [p]
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp [hi, hj]
    · simp [hi, hj]
    · omega
    · simp only [hi, hj, ↓reduceDIte]
      have hle : q ⟨i.val - s, by omega⟩ ≤ q ⟨j.val - s, by omega⟩ :=
        hq (by change i.val - s ≤ j.val - s; omega)
      omega
  -- Check that `shiftedOf y c (p k) = truncSeq y N (q (cycShift r k)) - c` for every `k : Fin (m + 1)`!
  have hval : ∀ k : Fin (m + 1),
      shiftedOf y c (p k) = truncSeq y N (q (cycShift r k)) - c := by
    intro k
    dsimp only [p, cycShift]
    by_cases hk : k.val < s
    · simp only [hk, ↓reduceDIte, shiftedOf]
      have hmod : (k.val + r) % (m + 1) = k.val + r := Nat.mod_eq_of_lt (by omega)
      have hge : ¬ q ⟨(k.val + r) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ < N := by
        rw [hlt_iff]; dsimp; omega
      simp [truncSeq, hge]
    · simp only [hk, ↓reduceDIte, shiftedOf]
      have hmod : (k.val + r) % (m + 1) = k.val - s := by
        have h1 : k.val + r = (k.val - s) + (m + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hidx : (⟨(k.val + r) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
          ⟨k.val - s, by omega⟩ := Fin.ext hmod
      rw [hidx]
      have hlt : q ⟨k.val - s, by omega⟩ < N := (hlt_iff _).mpr (by dsimp; omega)
      simp [truncSeq, hlt]
  refine ⟨p, hp_mono, ?_⟩
  have h1 : cyclicSq (shiftedOf y c) p =
      cyclicSq (fun n => truncSeq y N n + (-c)) (fun k => q (cycShift r k)) := by
    unfold cyclicSq
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [hval k, hval (cycNext k)]
    ring
  rw [h1, cyclicSq_shift_const, cyclicSq_comp_cycShift]

/-- Backward finite-tuple bijection: every monotone tuple `p` on `shiftedOf y c` has the exact same
`cyclicSq` as a monotone tuple `q` on `truncSeq y N` for `N = p m + 1`. -/
lemma exists_mono_cyclicSq_trunc_eq_shifted (y : ℕ → ℝ) (c : ℝ)
    {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : Monotone p) :
    ∃ (N : ℕ) (q : Fin (m + 1) → ℕ), Monotone q ∧
      cyclicSq (truncSeq y N) q = cyclicSq (shiftedOf y c) p := by
  let N : ℕ := p ⟨m, Nat.lt_succ_self m⟩ + 1
  have hp_lt_N : ∀ i : Fin (m + 1), p i < N := fun i => by
    have : p i ≤ p ⟨m, Nat.lt_succ_self m⟩ := hp (Nat.le_of_lt_succ i.isLt)
    omega
  -- Let `s = #{i : Fin (m + 1) | p i = 0}`. Since `p` is monotone, `p i = 0 ↔ i.val < s`!
  let s : ℕ := (Finset.univ.filter fun i : Fin (m + 1) => p i = 0).card
  have hs_le : s ≤ m + 1 := by
    calc s ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_filter_le _ _
      _ = m + 1 := by simp
  have hzero_iff : ∀ i : Fin (m + 1), p i = 0 ↔ i.val < s := by
    let S := Finset.univ.filter fun i : Fin (m + 1) => p i = 0
    have hsub : S ⊆ Finset.univ.filter fun i : Fin (m + 1) => i.val < s := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hle_sub : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ i.val) ⊆ S := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : p j ≤ p i := hp (Finset.mem_filter.mp hj).2
        have h2 : p i = 0 := (Finset.mem_filter.mp hi).2
        omega
      have hcard1 : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ i.val).card = i.val + 1 := by
        have heq : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≤ i.val) =
            (Finset.range (i.val + 1)).attach.image
              (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · intro hj; exact ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
          · rintro ⟨k, hk, rfl⟩; have := Finset.mem_range.mp hk; dsimp only; omega
        rw [heq, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; apply Subtype.ext; exact congrArg Fin.val hab
      have hcard_le := Finset.card_le_card hle_sub
      rw [hcard1] at hcard_le
      change i.val + 1 ≤ s at hcard_le
      omega
    have hcard_rhs : (Finset.univ.filter fun i : Fin (m + 1) => i.val < s).card = s := by
      have heq : (Finset.univ.filter fun i : Fin (m + 1) => i.val < s) =
          (Finset.range s).attach.image
            (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hj; exact ⟨j.val, Finset.mem_range.mpr hj, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact Finset.mem_range.mp hk
      rw [heq, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab; apply Subtype.ext; exact congrArg Fin.val hab
    have hSeq : S = Finset.univ.filter fun i : Fin (m + 1) => i.val < s :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs])
    intro i
    have h := Finset.ext_iff.mp hSeq i
    simpa [S] using h
  let r : ℕ := m + 1 - s
  let q : Fin (m + 1) → ℕ := fun k =>
    if h : k.val < r then p ⟨k.val + s, by omega⟩ - 1 else N
  have hq_mono : Monotone q := by
    intro i j hij
    dsimp only [q]
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [hi, hj, ↓reduceDIte]
      have hle : p ⟨i.val + s, by omega⟩ ≤ p ⟨j.val + s, by omega⟩ :=
        hp (by change i.val + s ≤ j.val + s; omega)
      omega
    · simp only [hi, hj, ↓reduceDIte]
      have hlt := hp_lt_N ⟨i.val + s, by omega⟩
      omega
    · omega
    · simp only [hi, hj, ↓reduceDIte, le_refl]
  -- Check `truncSeq y N (q k) = shiftedOf y c (p (cycShift s k)) + c` for every `k : Fin (m + 1)`!
  have hval : ∀ k : Fin (m + 1),
      truncSeq y N (q k) = shiftedOf y c (p (cycShift s k)) + c := by
    intro k
    dsimp only [q, cycShift]
    by_cases hk : k.val < r
    · simp only [hk, ↓reduceDIte]
      have hmod : (k.val + s) % (m + 1) = k.val + s := Nat.mod_eq_of_lt (by omega)
      have hidx : (⟨(k.val + s) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
          ⟨k.val + s, by omega⟩ := Fin.ext hmod
      rw [hidx]
      have hpos : p ⟨k.val + s, by omega⟩ ≠ 0 := by
        intro h0; have := (hzero_iff _).mp h0; dsimp at this; omega
      have hltN : p ⟨k.val + s, by omega⟩ - 1 < N := by
        have := hp_lt_N ⟨k.val + s, by omega⟩; omega
      have hsucc : p ⟨k.val + s, by omega⟩ = (p ⟨k.val + s, by omega⟩ - 1) + 1 := by omega
      rw [truncSeq, if_pos hltN]
      conv_rhs => rw [hsucc]
      simp [shiftedOf]
    · simp only [hk, ↓reduceDIte]
      have hmod : (k.val + s) % (m + 1) = k.val - r := by
        have h1 : k.val + s = (k.val - r) + (m + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h0 : p ⟨(k.val + s) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ = 0 :=
        (hzero_iff _).mpr (by dsimp; omega)
      rw [h0, truncSeq, if_neg (lt_irrefl N)]
      simp [shiftedOf]
  refine ⟨N, q, hq_mono, ?_⟩
  have h1 : cyclicSq (truncSeq y N) q =
      cyclicSq (fun n => shiftedOf y c n + c) (fun k => p (cycShift s k)) := by
    unfold cyclicSq
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [hval k, hval (cycNext k)]
  rw [h1, cyclicSq_shift_const, cyclicSq_comp_cycShift]

/-- Coordinate sequence `y n = Φ (coordFunc n)` of a bidual functional `Φ ∈ J^{**}`. -/
noncomputable def bidualSeq (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) : ℕ → ℝ :=
  fun n => Φ (coordFunc n)

/-- Decomposition of `φ ∘ P_N` as a finite linear combination of coordinate functionals. -/
lemma comp_truncProj_eq_sum (φ : StrongDual ℝ JamesSpace) (N : ℕ) :
    φ.comp (truncProj N) = ∑ i ∈ Finset.range N, φ (basisVec i) • coordFunc i := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, truncProj_apply, truncJ_eq_sum, map_sum, map_smul,
    smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, coordFunc_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Action of `Φ ∈ J^{**}` on `φ ∘ P_N` equals `φ (truncJ (bidualSeq Φ) N)`. -/
lemma bidual_comp_truncProj (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace))
    (φ : StrongDual ℝ JamesSpace) (N : ℕ) :
    Φ (φ.comp (truncProj N)) = φ (truncJ (bidualSeq Φ) N) := by
  rw [comp_truncProj_eq_sum, map_sum, truncJ_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, smul_eq_mul, bidualSeq, mul_comm]

/-- Key bound: every truncation of `bidualSeq Φ` has James norm at most `‖Φ‖`. -/
lemma norm_truncJ_bidualSeq_le (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) (N : ℕ) :
    ‖truncJ (bidualSeq Φ) N‖ ≤ ‖Φ‖ := by
  by_cases h0 : truncJ (bidualSeq Φ) N = 0
  · rw [h0, norm_zero]; exact norm_nonneg Φ
  · obtain ⟨φ, hφ_norm, hφ_val⟩ :=
      exists_dual_vector ℝ (truncJ (bidualSeq Φ) N) (norm_ne_zero_iff.mpr h0)
    have h1 : ‖truncJ (bidualSeq Φ) N‖ = Φ (φ.comp (truncProj N)) := by
      rw [bidual_comp_truncProj, hφ_val]; simp
    calc ‖truncJ (bidualSeq Φ) N‖
        = Φ (φ.comp (truncProj N)) := h1
      _ ≤ |Φ (φ.comp (truncProj N))| := le_abs_self _
      _ ≤ ‖Φ‖ * ‖φ.comp (truncProj N)‖ := ContinuousLinearMap.le_opNorm Φ _
      _ ≤ ‖Φ‖ * (‖φ‖ * ‖truncProj N‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le φ (truncProj N)
      _ ≤ ‖Φ‖ * (1 * 1) := by
          gcongr
          · exact le_of_eq hφ_norm
          · exact opNorm_truncProj_le N
      _ = ‖Φ‖ := by ring

lemma bddAbove_bidualSeq (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) :
    BddAbove (cyclicSet (bidualSeq Φ)) := by
  refine bddAbove_of_forall (C := ‖Φ‖) fun m p hp => ?_
  let N := p ⟨m, Nat.lt_succ_self m⟩ + 1
  have hpt : ∀ i : Fin (m + 1), truncSeq (bidualSeq Φ) N (p i) = bidualSeq Φ (p i) := fun i => by
    have hlt : p i < N := by
      have : p i ≤ p ⟨m, Nat.lt_succ_self m⟩ := hp (Nat.le_of_lt_succ i.isLt); omega
    simp [truncSeq, hlt]
  have hsq : cyclicSq (bidualSeq Φ) p = cyclicSq (truncSeq (bidualSeq Φ) N) p := by
    unfold cyclicSq
    refine Finset.sum_congr rfl fun i _ => by rw [hpt i, hpt (cycNext i)]
  rw [cyclicNorm_eq_sqrt, hsq, ← cyclicNorm_eq_sqrt]
  exact (cyclicNorm_le_norm (truncJ (bidualSeq Φ) N) hp).trans (norm_truncJ_bidualSeq_le Φ N)

/-- The asymptotic limit `c = lim_{n → ∞} Φ (coordFunc n)` of a bidual element. -/
noncomputable def bidualLim (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) : ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_of_bddAbove (bddAbove_bidualSeq Φ)))

lemma tendsto_bidualSeq (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) :
    Tendsto (bidualSeq Φ) atTop (𝓝 (bidualLim Φ)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_of_bddAbove (bddAbove_bidualSeq Φ)))

lemma tendsto_shiftedSeq_zero (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) :
    Tendsto (shiftedOf (bidualSeq Φ) (bidualLim Φ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp (tendsto_bidualSeq Φ) ε hε with ⟨N, hN⟩
  refine ⟨N + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ k =>
      simp only [shiftedOf, Real.dist_eq, sub_zero]
      simpa [Real.dist_eq] using hN k (by omega)

lemma bddAbove_shiftedSeq (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) :
    BddAbove (cyclicSet (shiftedOf (bidualSeq Φ) (bidualLim Φ))) := by
  refine bddAbove_of_forall (C := ‖Φ‖) fun m p hp => ?_
  obtain ⟨N, q, hq, heq⟩ := exists_mono_cyclicSq_trunc_eq_shifted (bidualSeq Φ) (bidualLim Φ) hp
  rw [cyclicNorm_eq_sqrt, ← heq, ← cyclicNorm_eq_sqrt]
  exact (cyclicNorm_le_norm (truncJ (bidualSeq Φ) N) hq).trans (norm_truncJ_bidualSeq_le Φ N)

/-- James's exact isometric linear map `J^{**} → J`, sending `Φ ↦ (-c, y_0 - c, y_1 - c, ...)`. -/
noncomputable def bidualToJamesFun (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) : JamesSpace :=
  ⟨shiftedOf (bidualSeq Φ) (bidualLim Φ), tendsto_shiftedSeq_zero Φ, bddAbove_shiftedSeq Φ⟩

lemma bidualToJamesFun_norm (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) :
    ‖bidualToJamesFun Φ‖ = ‖Φ‖ := by
  apply le_antisymm
  · -- `‖bidualToJamesFun Φ‖ ≤ ‖Φ‖`
    refine jNorm_le_of_forall (norm_nonneg Φ) fun m p hp => ?_
    obtain ⟨N, q, hq, heq⟩ := exists_mono_cyclicSq_trunc_eq_shifted (bidualSeq Φ) (bidualLim Φ) hp
    change cyclicNorm (shiftedOf (bidualSeq Φ) (bidualLim Φ)) p ≤ ‖Φ‖
    rw [cyclicNorm_eq_sqrt, ← heq, ← cyclicNorm_eq_sqrt]
    exact (cyclicNorm_le_norm (truncJ (bidualSeq Φ) N) hq).trans (norm_truncJ_bidualSeq_le Φ N)
  · -- `‖Φ‖ ≤ ‖bidualToJamesFun Φ‖`
    have htrunc_le : ∀ N, ‖truncJ (bidualSeq Φ) N‖ ≤ ‖bidualToJamesFun Φ‖ := by
      intro N
      refine jNorm_le_of_forall (norm_nonneg _) fun m q hq => ?_
      obtain ⟨p, hp, heq⟩ := exists_mono_cyclicSq_shifted_eq_trunc (bidualSeq Φ) (bidualLim Φ) N hq
      change cyclicNorm (truncSeq (bidualSeq Φ) N) q ≤ ‖bidualToJamesFun Φ‖
      rw [cyclicNorm_eq_sqrt, ← heq, ← cyclicNorm_eq_sqrt]
      exact cyclicNorm_le_norm (bidualToJamesFun Φ) hp
    refine ContinuousLinearMap.opNorm_le_bound Φ (norm_nonneg _) fun φ => ?_
    -- Since `φ.comp (truncProj N) → φ` in norm, `Φ (φ.comp (truncProj N)) → Φ φ`!
    have hcomp_lim : Tendsto (fun N => φ.comp (truncProj N)) atTop (𝓝 φ) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [norm_sub_rev] using tendsto_dual_sub_comp_truncProj φ
    have hval_lim : Tendsto (fun N => ‖Φ (φ.comp (truncProj N))‖) atTop (𝓝 ‖Φ φ‖) :=
      (Φ.continuous.continuousAt.tendsto.comp hcomp_lim).norm
    refine le_of_tendsto hval_lim (Eventually.of_forall fun N => ?_)
    rw [bidual_comp_truncProj]
    calc ‖φ (truncJ (bidualSeq Φ) N)‖
        ≤ ‖φ‖ * ‖truncJ (bidualSeq Φ) N‖ := ContinuousLinearMap.le_opNorm φ _
      _ ≤ ‖φ‖ * ‖bidualToJamesFun Φ‖ := mul_le_mul_of_nonneg_left (htrunc_le N) (norm_nonneg φ)
      _ = ‖bidualToJamesFun Φ‖ * ‖φ‖ := mul_comm _ _

lemma bidualToJamesFun_add (Φ Ψ : StrongDual ℝ (StrongDual ℝ JamesSpace)) :
    bidualToJamesFun (Φ + Ψ) = bidualToJamesFun Φ + bidualToJamesFun Ψ := by
  have hlim : bidualLim (Φ + Ψ) = bidualLim Φ + bidualLim Ψ := by
    have h1 : Tendsto (bidualSeq (Φ + Ψ)) atTop (𝓝 (bidualLim Φ + bidualLim Ψ)) := by
      have heq : bidualSeq (Φ + Ψ) = fun n => bidualSeq Φ n + bidualSeq Ψ n := rfl
      rw [heq]; exact (tendsto_bidualSeq Φ).add (tendsto_bidualSeq Ψ)
    exact tendsto_nhds_unique (tendsto_bidualSeq (Φ + Ψ)) h1
  refine JamesSpace.ext fun n => ?_
  cases n with
  | zero => simp [bidualToJamesFun, shiftedOf, hlim]; ring
  | succ k => simp [bidualToJamesFun, shiftedOf, bidualSeq, hlim]; ring

lemma bidualToJamesFun_smul (a : ℝ) (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) :
    bidualToJamesFun (a • Φ) = a • bidualToJamesFun Φ := by
  have hlim : bidualLim (a • Φ) = a * bidualLim Φ := by
    have h1 : Tendsto (bidualSeq (a • Φ)) atTop (𝓝 (a * bidualLim Φ)) := by
      have heq : bidualSeq (a • Φ) = fun n => a * bidualSeq Φ n := rfl
      rw [heq]; exact (tendsto_bidualSeq Φ).const_mul a
    exact tendsto_nhds_unique (tendsto_bidualSeq (a • Φ)) h1
  refine JamesSpace.ext fun n => ?_
  cases n with
  | zero => simp [bidualToJamesFun, shiftedOf, hlim]
  | succ k => simp [bidualToJamesFun, shiftedOf, bidualSeq, hlim]; ring

/-- Surjectivity of `bidualToJamesFun`: every `z ∈ J` comes from a `Φ ∈ J^{**}` via
`y n = z.val (n + 1) - z.val 0`. -/
lemma bidualToJamesFun_surjective : Function.Surjective bidualToJamesFun := by
  intro z
  let y : ℕ → ℝ := fun n => z.val (n + 1) - z.val 0
  have hshifted : shiftedOf y (-z.val 0) = z.val := by
    funext n; cases n with
    | zero => simp [shiftedOf]
    | succ k => simp [shiftedOf, y]
  have htrunc_le : ∀ N, ‖truncJ y N‖ ≤ ‖z‖ := by
    intro N
    refine jNorm_le_of_forall (norm_nonneg z) fun m q hq => ?_
    obtain ⟨p, hp, heq⟩ := exists_mono_cyclicSq_shifted_eq_trunc y (-z.val 0) N hq
    change cyclicNorm (truncSeq y N) q ≤ ‖z‖
    rw [cyclicNorm_eq_sqrt, ← heq, hshifted, ← cyclicNorm_eq_sqrt]
    exact cyclicNorm_le_norm z hp
  -- For every `φ ∈ J^*`, the sequence `N ↦ φ (truncJ y N)` is Cauchy in `ℝ`!
  have hcauchy : ∀ φ : StrongDual ℝ JamesSpace, CauchySeq (fun N => φ (truncJ y N)) := by
    intro φ
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim := tendsto_dual_sub_comp_truncProj φ
    rcases Metric.tendsto_atTop.mp hlim (ε / (2 * (‖z‖ + 1))) (div_pos hε (by positivity)) with ⟨N0, hN0⟩
    have hbound : ∀ N ≥ N0, ‖φ - φ.comp (truncProj N)‖ < ε / (2 * (‖z‖ + 1)) := fun N hN => by
      have h1 := hN0 N hN
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    refine ⟨N0, fun M hM N hN => ?_⟩
    -- Prove `|φ (truncJ y M) - φ (truncJ y N)| < ε` by bounding both against `truncJ y N0`!
    have hstep : ∀ K ≥ N0, |φ (truncJ y K) - φ (truncJ y N0)| < ε / 2 := by
      intro K hK
      have hproj : truncProj N0 (truncJ y K) = truncJ y N0 := by
        refine JamesSpace.ext fun k => ?_
        simp only [truncProj_apply, truncJ_val]
        by_cases hk : k < N0
        · simp [hk, lt_of_lt_of_le hk hK]
        · simp [hk]
      have hdiff : φ (truncJ y K) - φ (truncJ y N0) = (φ - φ.comp (truncProj N0)) (truncJ y K) := by
        simp [hproj]
      rw [hdiff, ← Real.norm_eq_abs]
      calc ‖(φ - φ.comp (truncProj N0)) (truncJ y K)‖
          ≤ ‖φ - φ.comp (truncProj N0)‖ * ‖truncJ y K‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖φ - φ.comp (truncProj N0)‖ * ‖z‖ := mul_le_mul_of_nonneg_left (htrunc_le K) (norm_nonneg _)
        _ ≤ ‖φ - φ.comp (truncProj N0)‖ * (‖z‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (2 * (‖z‖ + 1))) * (‖z‖ + 1) :=
            mul_lt_mul_of_pos_right (hbound N0 le_rfl) (by positivity)
        _ = ε / 2 := by
            have hpos : (0 : ℝ) < ‖z‖ + 1 := by positivity
            field_simp
    have h1 := hstep M hM
    have h2 := hstep N hN
    rw [Real.dist_eq]
    calc |φ (truncJ y M) - φ (truncJ y N)|
        = |(φ (truncJ y M) - φ (truncJ y N0)) - (φ (truncJ y N) - φ (truncJ y N0))| := by ring_nf
      _ ≤ |φ (truncJ y M) - φ (truncJ y N0)| + |φ (truncJ y N) - φ (truncJ y N0)| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hex_lim : ∀ φ : StrongDual ℝ JamesSpace, ∃ a : ℝ, Tendsto (fun N => φ (truncJ y N)) atTop (𝓝 a) :=
    fun φ => cauchySeq_tendsto_of_complete (hcauchy φ)
  choose L htend using hex_lim
  let Φ : StrongDual ℝ (StrongDual ℝ JamesSpace) :=
    LinearMap.mkContinuous
      { toFun := L
        map_add' := fun φ ψ => by
          have h1 : Tendsto (fun N => (φ + ψ) (truncJ y N)) atTop (𝓝 (L φ + L ψ)) := by
            simpa using (htend φ).add (htend ψ)
          exact tendsto_nhds_unique (htend (φ + ψ)) h1
        map_smul' := fun c φ => by
          have h1 : Tendsto (fun N => (c • φ) (truncJ y N)) atTop (𝓝 (c * L φ)) := by
            simpa using (htend φ).const_mul c
          exact tendsto_nhds_unique (htend (c • φ)) h1 }
      ‖z‖
      (fun φ => by
        refine le_of_tendsto (htend φ).norm (Eventually.of_forall fun N => ?_)
        calc ‖φ (truncJ y N)‖ ≤ ‖φ‖ * ‖truncJ y N‖ := ContinuousLinearMap.le_opNorm φ _
          _ ≤ ‖φ‖ * ‖z‖ := mul_le_mul_of_nonneg_left (htrunc_le N) (norm_nonneg φ)
          _ = ‖z‖ * ‖φ‖ := mul_comm _ _)
  have hseq : bidualSeq Φ = y := by
    funext n
    have hconst : Tendsto (fun N => coordFunc n (truncJ y N)) atTop (𝓝 (y n)) :=
      tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN => by
        simp [coordFunc_apply, truncJ_val, show n < N by omega]
    exact tendsto_nhds_unique (htend (coordFunc n)) hconst
  have hlim : bidualLim Φ = -z.val 0 := by
    have h1 : Tendsto (bidualSeq Φ) atTop (𝓝 (-z.val 0)) := by
      rw [hseq]
      have hz0 : Tendsto (fun n => z.val (n + 1)) atTop (𝓝 0) :=
        z.tendsto_zero.comp (tendsto_add_atTop_nat 1)
      simpa [y] using hz0.sub (tendsto_const_nhds (x := z.val 0))
    exact tendsto_nhds_unique (tendsto_bidualSeq Φ) h1
  refine ⟨Φ, JamesSpace.ext fun n => ?_⟩
  change shiftedOf (bidualSeq Φ) (bidualLim Φ) n = z.val n
  rw [hseq, hlim, hshifted]

lemma bidualToJamesFun_injective : Function.Injective bidualToJamesFun := by
  intro Φ Ψ h
  have hneg : Φ - Ψ = Φ + (-1 : ℝ) • Ψ := by ext φ; simp [sub_eq_add_neg]
  have hsub : bidualToJamesFun (Φ - Ψ) = 0 := by
    rw [hneg, bidualToJamesFun_add, bidualToJamesFun_smul, neg_one_smul, h, add_neg_cancel]
  have hnorm : ‖Φ - Ψ‖ = 0 := by
    rw [← bidualToJamesFun_norm, hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- James's 1951 Theorem: exact linear isometric equivalence `J^{**} ≃ₗᵢ[ℝ] J`. -/
noncomputable def jamesBidualIso :
    StrongDual ℝ (StrongDual ℝ JamesSpace) ≃ₗᵢ[ℝ] JamesSpace :=
  { LinearEquiv.ofBijective
      ({ toFun := bidualToJamesFun
         map_add' := bidualToJamesFun_add
         map_smul' := bidualToJamesFun_smul } :
        StrongDual ℝ (StrongDual ℝ JamesSpace) →ₗ[ℝ] JamesSpace)
      ⟨bidualToJamesFun_injective, bidualToJamesFun_surjective⟩ with
    norm_map' := bidualToJamesFun_norm }

/-- Non-reflexivity of `JamesSpace`: the canonical embedding `J → J^{**}` is not surjective. -/
theorem james_not_reflexive :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ JamesSpace) := by
  intro hsurj
  -- Take `Φ = jamesBidualIso.symm (-basisVec 0)`: then `bidualToJamesFun Φ = -basisVec 0`,
  -- so `bidualLim Φ = 1`, hence `bidualSeq Φ n → 1`.
  let Φ := jamesBidualIso.symm (-basisVec 0)
  obtain ⟨x, hx⟩ := hsurj Φ
  have hval : bidualToJamesFun Φ = -basisVec 0 := by
    change jamesBidualIso (jamesBidualIso.symm (-basisVec 0)) = -basisVec 0
    exact jamesBidualIso.apply_symm_apply _
  have hlim1 : bidualLim Φ = 1 := by
    have h0 := congrArg (fun u : JamesSpace => u.val 0) hval
    simp [bidualToJamesFun, shiftedOf] at h0
    linarith
  have hseq_eq : bidualSeq Φ = x.val := by
    funext n
    change Φ (coordFunc n) = x.val n
    rw [← hx]
    rfl
  have hlim0 : bidualLim Φ = 0 := by
    have ht : Tendsto (bidualSeq Φ) atTop (𝓝 0) := by
      rw [hseq_eq]; exact x.tendsto_zero
    exact tendsto_nhds_unique (tendsto_bidualSeq Φ) ht
  linarith

end JamesSpace

end MO410843


namespace MO410843

open Filter Topology

/-- Functorial action of a linear isometry equivalence on strong duals. -/
noncomputable def dualCongr {A : Type*} {B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃ₗᵢ[ℝ] B) :
    StrongDual ℝ A ≃ₗᵢ[ℝ] StrongDual ℝ B where
  toFun φ := φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  invFun ψ := ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv φ := by
    ext a
    simp
  right_inv ψ := by
    ext b
    simp
  map_add' φ₁ φ₂ := by
    ext b
    simp
  map_smul' c φ := by
    ext b
    simp
  norm_map' φ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun b => ?_
      change ‖φ (e.symm b)‖ ≤ ‖φ‖ * ‖b‖
      calc ‖φ (e.symm b)‖ ≤ ‖φ‖ * ‖e.symm b‖ := ContinuousLinearMap.le_opNorm φ _
        _ = ‖φ‖ * ‖b‖ := by rw [e.symm.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg _) fun a => ?_
      have h : φ a = (φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) (e a) := by simp
      rw [h]
      calc ‖(φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) (e a)‖
          ≤ ‖φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖e a‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖a‖ := by rw [e.norm_map]

/-- Universe-lifted copy of a `Type` Banach space into `Type u`. -/
structure Lifted.{u} (E : Type) : Type u where
  down : E

namespace Lifted

universe u

variable {E : Type}

lemma ext {x y : Lifted.{u} E} (h : x.down = y.down) : x = y := by
  cases x; cases y; congr

instance [Zero E] : Zero (Lifted.{u} E) where
  zero := ⟨0⟩

instance [Add E] : Add (Lifted.{u} E) where
  add x y := ⟨x.down + y.down⟩

instance [Neg E] : Neg (Lifted.{u} E) where
  neg x := ⟨-x.down⟩

instance [Sub E] : Sub (Lifted.{u} E) where
  sub x y := ⟨x.down - y.down⟩

instance [SMul ℝ E] : SMul ℝ (Lifted.{u} E) where
  smul c x := ⟨c • x.down⟩

instance [AddCommGroup E] : AddCommGroup (Lifted.{u} E) where
  add_assoc a b c := Lifted.ext (add_assoc a.down b.down c.down)
  zero_add a := Lifted.ext (zero_add a.down)
  add_zero a := Lifted.ext (add_zero a.down)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := Lifted.ext (neg_add_cancel a.down)
  add_comm a b := Lifted.ext (add_comm a.down b.down)
  sub_eq_add_neg a b := Lifted.ext (sub_eq_add_neg a.down b.down)

instance [AddCommGroup E] [Module ℝ E] : Module ℝ (Lifted.{u} E) where
  one_smul a := Lifted.ext (one_smul ℝ a.down)
  mul_smul c d a := Lifted.ext (mul_smul c d a.down)
  smul_zero c := Lifted.ext (smul_zero c)
  smul_add c a b := Lifted.ext (smul_add c a.down b.down)
  add_smul c d a := Lifted.ext (add_smul c d a.down)
  zero_smul a := Lifted.ext (zero_smul ℝ a.down)

instance [NormedAddCommGroup E] : Norm (Lifted.{u} E) where
  norm x := ‖x.down‖

instance [NormedAddCommGroup E] : NormedAddCommGroup (Lifted.{u} E) where
  dist x y := dist x.down y.down
  dist_self x := dist_self x.down
  dist_comm x y := dist_comm x.down y.down
  dist_triangle x y z := dist_triangle x.down y.down z.down
  eq_of_dist_eq_zero h := Lifted.ext (eq_of_dist_eq_zero h)
  dist_eq x y := NormedAddCommGroup.dist_eq x.down y.down

instance [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (Lifted.{u} E) where
  norm_smul_le c x := norm_smul_le c x.down

instance [NormedAddCommGroup E] [CompleteSpace E] : CompleteSpace (Lifted.{u} E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs => ?_
  have hs' : CauchySeq (fun n => (s n).down) := by
    rw [Metric.cauchySeq_iff] at hs ⊢
    exact hs
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hs'
  refine ⟨⟨a⟩, ?_⟩
  rw [Metric.tendsto_atTop] at ha ⊢
  exact ha

/-- Canonical linear isometry equivalence `Lifted.{u} E ≃ₗᵢ[ℝ] E`. -/
def equiv (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lifted.{u} E ≃ₗᵢ[ℝ] E where
  toFun x := x.down
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

end Lifted

universe u

/-- Universe-`u` James Banach space bundled as an `OMA.S_mo_410843.BanachSpace ℝ`. -/
noncomputable def jamesBanach : OMA.S_mo_410843.BanachSpace.{u} ℝ where
  carrier := Lifted.{u} JamesSpace
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  completeSpace := inferInstance

/-- Exact isometric bidual of `Lifted.{u} JamesSpace`. -/
noncomputable def liftedJamesBidualIso :
    StrongDual ℝ (StrongDual ℝ (Lifted.{u} JamesSpace)) ≃ₗᵢ[ℝ] Lifted.{u} JamesSpace :=
  ((dualCongr (dualCongr (Lifted.equiv.{u} JamesSpace))).trans
    JamesSpace.jamesBidualIso).trans (Lifted.equiv.{u} JamesSpace).symm

/-- Every even iterated dual of `jamesBanach.{u}` is isometrically isomorphic to `Lifted.{u} JamesSpace`. -/
lemma nthDual_even_iso (k : ℕ) :
    Nonempty ((OMA.S_mo_410843.BanachSpace.nthDual (2 * k) jamesBanach.{u}).carrier ≃ₗᵢ[ℝ]
      Lifted.{u} JamesSpace) := by
  induction k with
  | zero =>
      exact ⟨LinearIsometryEquiv.refl ℝ (Lifted.{u} JamesSpace)⟩
  | succ k ih =>
      rcases ih with ⟨e⟩
      have hstep : OMA.S_mo_410843.BanachSpace.nthDual (2 * (k + 1)) jamesBanach.{u} =
          OMA.S_mo_410843.BanachSpace.dual
            (OMA.S_mo_410843.BanachSpace.dual
              (OMA.S_mo_410843.BanachSpace.nthDual (2 * k) jamesBanach.{u})) := by
        unfold OMA.S_mo_410843.BanachSpace.nthDual
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hstep]
      exact ⟨(dualCongr (dualCongr e)).trans liftedJamesBidualIso.{u}⟩

/-- `Lifted.{u} JamesSpace` has a predual of every order `n ≥ 1`. -/
lemma liftedJames_hasPredualOfOrder (n : ℕ) (_ : 1 ≤ n) :
    OMA.S_mo_410843.HasPredualOfOrder.{u} ℝ n (Lifted.{u} JamesSpace) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨jamesBanach.{u}, ?_⟩
    rw [← two_mul]
    exact nthDual_even_iso.{u} k
  · refine ⟨jamesBanach.{u}.dual, ?_⟩
    have heq : OMA.S_mo_410843.BanachSpace.nthDual (2 * k + 1) jamesBanach.{u}.dual =
        OMA.S_mo_410843.BanachSpace.nthDual (2 * (k + 1)) jamesBanach.{u} := by
      unfold OMA.S_mo_410843.BanachSpace.nthDual
      rw [← Function.iterate_succ_apply, show (2 * k + 1).succ = 2 * (k + 1) by omega]
    rw [heq]
    exact nthDual_even_iso.{u} (k + 1)

/-- `Lifted.{u} JamesSpace` is not reflexive. -/
lemma liftedJames_not_reflexive :
    ¬ OMA.S_mo_410843.IsReflexive.{u} ℝ (Lifted.{u} JamesSpace) := by
  intro hsurj
  apply JamesSpace.james_not_reflexive
  intro Φ
  let e := Lifted.equiv.{u} JamesSpace
  let Ψ : StrongDual ℝ (StrongDual ℝ (Lifted.{u} JamesSpace)) :=
    Φ.comp (dualCongr e).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨a, ha⟩ := hsurj Ψ
  refine ⟨e a, ?_⟩
  ext ψ
  have h1 : (NormedSpace.inclusionInDoubleDual ℝ (Lifted.{u} JamesSpace) a) ((dualCongr e).symm ψ) =
      Ψ ((dualCongr e).symm ψ) := by
    rw [ha]
  change ψ (e a) = Φ ψ
  have h2 : (NormedSpace.inclusionInDoubleDual ℝ (Lifted.{u} JamesSpace) a) ((dualCongr e).symm ψ) =
      ψ (e a) := rfl
  have h3 : Ψ ((dualCongr e).symm ψ) = Φ ψ := by
    change Φ ((dualCongr e) ((dualCongr e).symm ψ)) = Φ ψ
    rw [(dualCongr e).apply_symm_apply]
  rw [← h2, h1, h3]

/-- Disproof of `the target statement`. -/
theorem disproof_main :
    ¬ (∀ (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [CompleteSpace X],
        (∀ n : ℕ, 1 ≤ n → OMA.S_mo_410843.HasPredualOfOrder.{u} 𝕜 n X) →
        OMA.S_mo_410843.IsReflexive.{u} 𝕜 X) := by
  intro hmain
  exact liftedJames_not_reflexive.{u}
    (hmain ℝ (Lifted.{u} JamesSpace) liftedJames_hasPredualOfOrder.{u})

end MO410843

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410843.main) :=
  MO410843.disproof_main
