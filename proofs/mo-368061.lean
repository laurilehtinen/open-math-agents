import OMAStatements.S_mo_368061
import Mathlib

/-!
# Spectral upper bounds on the chromatic number

Source: https://mathoverflow.net/questions/368061
References: https://arxiv.org/abs/1701.09133 and
https://www.sciencedirect.com/science/article/pii/S009589569991910X

The trace of the cube of the adjacency matrix is six times the
number of triangles, so it is a spectral parameter. Zero trace
allows Molloy's triangle-free bound. More generally, each
neighborhood has at most one sixth of the trace many edges, and
the Alon–Krivelevich–Sudakov sparse-neighborhood bound applies.
-/

namespace MO368061
open OMA.S_mo_368061

/-!
# Finite uniform probability, Lopsided Lovász Local Lemma, and Chernoff bounds

Self-contained discrete probability toolkit on finite nonempty types `Ω` for `mo-368061`.
`prob` uses classical decidability internally so downstream proofs never face `DecidablePred`
instance mismatches.
-/


section FiniteProb

variable {Ω : Type*} [Fintype Ω]

noncomputable def prob (P : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

noncomputable def expect (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

lemma card_pos_real [Nonempty Ω] : (0 : ℝ) < (Fintype.card Ω : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma prob_eq_card_div (P : Ω → Prop) [DecidablePred P] :
    prob P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob
  congr 3
  ext ω
  simp

lemma prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by
  classical
  rw [prob_eq_card_div]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma prob_le_one [Nonempty Ω] (P : Ω → Prop) : prob P ≤ 1 := by
  classical
  rw [prob_eq_card_div, div_le_one card_pos_real]
  exact_mod_cast Finset.card_le_univ _

lemma prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  rw [prob_eq_card_div]
  simp

lemma prob_false : prob (fun _ : Ω => False) = 0 := by
  rw [prob_eq_card_div]
  simp

lemma prob_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q := by
  classical
  rw [prob_eq_card_div P, prob_eq_card_div Q]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ω (Finset.mem_filter.mp hω).2⟩)

lemma prob_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : prob P = prob Q := by
  classical
  rw [prob_eq_card_div P, prob_eq_card_div Q]
  congr 3
  ext ω
  simp [h]

lemma prob_and_add_prob_and_not (P Q : Ω → Prop) :
    prob (fun ω => P ω ∧ Q ω) + prob (fun ω => ¬ P ω ∧ Q ω) = prob Q := by
  classical
  rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, ← add_div]
  congr 1
  rw [← Nat.cast_add]
  congr 1
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ω
    by_cases hP : P ω <;> simp [hP]
  · rw [Finset.disjoint_filter]
    intro ω _ h1 h2
    exact h2.1 h1.1

lemma prob_compl [Nonempty Ω] (P : Ω → Prop) :
    prob (fun ω => ¬ P ω) = 1 - prob P := by
  have h := prob_and_add_prob_and_not P (fun _ : Ω => True)
  have h1 : prob (fun ω => P ω ∧ True) = prob P := prob_congr (fun _ => by simp)
  have h2 : prob (fun ω => ¬ P ω ∧ True) = prob (fun ω => ¬ P ω) := prob_congr (fun _ => by simp)
  rw [h1, h2, prob_true] at h
  linarith

lemma prob_or_le (P Q : Ω → Prop) :
    prob (fun ω => P ω ∨ Q ω) ≤ prob P + prob Q := by
  classical
  rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]
  exact_mod_cast (by
    calc (Finset.univ.filter (fun ω => P ω ∨ Q ω)).card
        = (Finset.univ.filter P ∪ Finset.univ.filter Q).card := by
            congr 1; ext ω; simp
      _ ≤ (Finset.univ.filter P).card + (Finset.univ.filter Q).card :=
            Finset.card_union_le _ _)

lemma prob_exists_le {ι : Type*} (s : Finset ι) (P : ι → Ω → Prop) :
    prob (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, prob (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h : prob (fun ω : Ω => ∃ i ∈ (∅ : Finset ι), P i ω) = prob (fun _ : Ω => False) :=
      prob_congr (fun _ => by simp)
    rw [h, prob_false]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : prob (fun ω => ∃ i ∈ insert a s, P i ω) =
        prob (fun ω => P a ω ∨ ∃ i ∈ s, P i ω) :=
      prob_congr (fun _ => by simp)
    have h2 := prob_or_le (P a) (fun ω => ∃ i ∈ s, P i ω)
    linarith

lemma exists_of_prob_pos {P : Ω → Prop} (h : 0 < prob P) :
    ∃ ω : Ω, P ω := by
  classical
  rw [prob_eq_card_div] at h
  have hc : 0 < (Finset.univ.filter P).card := by
    by_contra h0
    push Not at h0
    have hcard : (Finset.univ.filter P).card = 0 := Nat.eq_zero_of_le_zero h0
    simp [hcard] at h
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp hc
  exact ⟨ω, (Finset.mem_filter.mp hω).2⟩

lemma expect_add (f g : Ω → ℝ) : expect (fun ω => f ω + g ω) = expect f + expect g := by
  unfold expect
  rw [Finset.sum_add_distrib, add_div]

lemma expect_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expect (f i) := by
  unfold expect
  rw [Finset.sum_comm, Finset.sum_div]

lemma expect_const_mul (c : ℝ) (f : Ω → ℝ) :
    expect (fun ω => c * f ω) = c * expect f := by
  unfold expect
  rw [← Finset.mul_sum, mul_div_assoc]

lemma expect_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : expect f ≤ expect g := by
  unfold expect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma expect_indicator (P : Ω → Prop) [DecidablePred P] :
    expect (fun ω => if P ω then (1 : ℝ) else 0) = prob P := by
  unfold expect
  rw [prob_eq_card_div, Finset.sum_boole]

lemma markov_le {f : Ω → ℝ} {t : ℝ} (hf : ∀ ω, 0 ≤ f ω) (ht : 0 < t) :
    prob (fun ω => t ≤ f ω) ≤ expect f / t := by
  classical
  rw [le_div_iff₀ ht, ← expect_indicator, mul_comm, ← expect_const_mul]
  apply expect_mono
  intro ω
  by_cases h : t ≤ f ω
  · simp [h]
  · simp [h, hf ω]

lemma exists_of_expect_le_cond [Nonempty Ω] {G : Ω → Prop}
    {f : Ω → ℝ} {B : ℝ} (hf : ∀ ω, 0 ≤ f ω) (hG : 0 < prob G)
    (hB : expect f ≤ B * prob G) :
    ∃ ω : Ω, G ω ∧ f ω ≤ B := by
  classical
  by_contra hall
  push Not at hall
  have hlt : B * prob G < expect f := by
    have hstep : B * prob G < expect (fun ω => if G ω then f ω else 0) := by
      rw [← expect_indicator, ← expect_const_mul]
      unfold expect
      apply div_lt_div_of_pos_right _ card_pos_real
      apply Finset.sum_lt_sum
      · intro ω _
        by_cases hω : G ω
        · simp [hω, le_of_lt (hall ω hω)]
        · simp [hω]
      · obtain ⟨ω₀, hω₀⟩ := exists_of_prob_pos hG
        exact ⟨ω₀, Finset.mem_univ _, by simp [hω₀, hall ω₀ hω₀]⟩
    have hle : expect (fun ω => if G ω then f ω else 0) ≤ expect f := by
      apply expect_mono
      intro ω
      by_cases hω : G ω <;> simp [hω, hf ω]
    exact lt_of_lt_of_le hstep hle
  linarith

end FiniteProb

/-! ### Lopsided Symmetric Lovász Local Lemma -/

section LLL

private lemma bernoulli_sub {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      nlinarith [sq_nonneg x]
    exact le_trans h3 h2

theorem lopsided_lll {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (B : ι → Ω → Prop)
    (Γ : ι → Finset ι) (p : ℝ) (D : ℕ)
    (hp0 : 0 ≤ p) (hp2 : 2 * p < 1) (h4pD : 4 * p * (D : ℝ) ≤ 1)
    (hΓ : ∀ i, (Γ i).card ≤ D)
    (hcond : ∀ i (Z : Finset ι), Disjoint Z (insert i (Γ i)) →
      prob (fun ω => B i ω ∧ ∀ j ∈ Z, ¬ B j ω) ≤ p * prob (fun ω => ∀ j ∈ Z, ¬ B j ω)) :
    0 < prob (fun ω => ∀ i : ι, ¬ B i ω) := by
  let E : Finset ι → Ω → Prop := fun S ω => ∀ j ∈ S, ¬ B j ω
  have hmain : ∀ m : ℕ, ∀ S : Finset ι, S.card = m →
      0 < prob (E S) ∧ ∀ i ∉ S, prob (fun ω => B i ω ∧ E S ω) ≤ 2 * p * prob (E S) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hScard
      have hpos : 0 < prob (E S) := by
        by_cases hSe : S = ∅
        · subst hSe
          have htr : prob (E ∅) = 1 := by
            rw [prob_congr (Q := fun _ : Ω => True) (fun _ => by simp [E]), prob_true]
          linarith
        · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
          let S' := S.erase j
          have hcard' : S'.card < m := by
            rw [← hScard]
            exact Finset.card_erase_lt_of_mem hj
          have ⟨hpos', hbd'⟩ := ih S'.card hcard' S' rfl
          have hjnot : j ∉ S' := Finset.notMem_erase j S
          have hsplit := prob_and_add_prob_and_not (B j) (E S')
          have hEq : prob (fun ω => ¬ B j ω ∧ E S' ω) = prob (E S) := by
            apply prob_congr
            intro ω
            simp only [E, S']
            constructor
            · rintro ⟨hnb, hrest⟩ k hk
              by_cases hkj : k = j
              · subst hkj; exact hnb
              · exact hrest k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
            · intro hall
              exact ⟨hall j hj, fun k hk => hall k (Finset.mem_of_mem_erase hk)⟩
          rw [hEq] at hsplit
          have hle := hbd' j hjnot
          have h12p : 0 < 1 - 2 * p := by linarith
          nlinarith
      refine ⟨hpos, ?_⟩
      intro i hiS
      let S1 := S ∩ Γ i
      let S2 := S \ Γ i
      have hS_eq : S1 ∪ S2 = S := by
        ext x; by_cases hx : x ∈ Γ i <;> simp [S1, S2, hx]
      have hdisj12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hdisj2 : Disjoint S2 (insert i (Γ i)) := by
        rw [Finset.disjoint_insert_right]
        refine ⟨fun h => hiS (Finset.mem_sdiff.mp h).1, ?_⟩
        exact Finset.sdiff_disjoint
      have hnum : prob (fun ω => B i ω ∧ E S ω) ≤ p * prob (E S2) := by
        calc prob (fun ω => B i ω ∧ E S ω)
            ≤ prob (fun ω => B i ω ∧ E S2 ω) := by
              apply prob_mono
              intro ω ⟨hBi, hES⟩
              exact ⟨hBi, fun j hj => hES j (Finset.mem_sdiff.mp hj).1⟩
          _ ≤ p * prob (E S2) := hcond i S2 hdisj2
      have hden_aux : ∀ T : Finset ι, T ⊆ S1 →
          (1 - 2 * p) ^ T.card * prob (E S2) ≤ prob (E (T ∪ S2)) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          simp
        | insert a T ha ihT =>
          intro hTsub
          have haS1 : a ∈ S1 := hTsub (Finset.mem_insert_self a T)
          have hTsub' : T ⊆ S1 := Finset.Subset.trans (Finset.subset_insert a T) hTsub
          have hih := ihT hTsub'
          have haS2 : a ∉ S2 := Finset.disjoint_left.mp hdisj12 haS1
          have haTS2 : a ∉ T ∪ S2 := by simp [ha, haS2]
          have hsub_ss : T ∪ S2 ⊂ S := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨a, (Finset.mem_inter.mp haS1).1, haTS2⟩
            · rw [← hS_eq]
              exact Finset.union_subset_union_left hTsub'
          have hcard_lt : (T ∪ S2).card < m := by
            rw [← hScard]
            exact Finset.card_lt_card hsub_ss
          have ⟨_, hbd_a⟩ := ih (T ∪ S2).card hcard_lt (T ∪ S2) rfl
          have hle_a := hbd_a a haTS2
          have hsplit := prob_and_add_prob_and_not (B a) (E (T ∪ S2))
          have hEq : prob (fun ω => ¬ B a ω ∧ E (T ∪ S2) ω) = prob (E (insert a T ∪ S2)) := by
            apply prob_congr
            intro ω
            simp only [E, Finset.insert_union, Finset.mem_insert]
            constructor
            · rintro ⟨hna, hrest⟩ k (rfl | hk)
              · exact hna
              · exact hrest k hk
            · intro hall
              exact ⟨hall a (Or.inl rfl), fun k hk => hall k (Or.inr hk)⟩
          rw [hEq] at hsplit
          have hstep : (1 - 2 * p) * prob (E (T ∪ S2)) ≤ prob (E (insert a T ∪ S2)) := by
            linarith
          rw [Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
          have h12p : 0 ≤ 1 - 2 * p := by linarith
          exact le_trans (mul_le_mul_of_nonneg_left hih h12p) hstep
      have hden := hden_aux S1 (Finset.Subset.refl _)
      rw [hS_eq] at hden
      have hS1_le : (S1.card : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) (hΓ i)
      have hhalf : (1 / 2 : ℝ) ≤ (1 - 2 * p) ^ S1.card := by
        have hb := bernoulli_sub (x := 2 * p) (by linarith) S1.card
        have hmul : (S1.card : ℝ) * (2 * p) ≤ (D : ℝ) * (2 * p) :=
          mul_le_mul_of_nonneg_right hS1_le (by linarith)
        linarith
      have hE2_nonneg : 0 ≤ prob (E S2) := prob_nonneg _
      have hden2 : (1 / 2 : ℝ) * prob (E S2) ≤ prob (E S) :=
        le_trans (mul_le_mul_of_nonneg_right hhalf hE2_nonneg) hden
      nlinarith
  have ⟨hpos, _⟩ := hmain (Fintype.card ι) Finset.univ rfl
  simpa [E] using hpos

end LLL

/-! ### Chernoff bounds via elementary MGF expansion -/

section Chernoff

lemma mgf_neg_corr {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    (hnc : ∀ S : Finset ι, prob (fun ω => ∀ i ∈ S, P i ω) ≤ ∏ i ∈ S, prob (P i))
    {a : ℝ} (ha : 0 ≤ a) :
    expect (fun ω => (1 + a) ^ (Finset.univ.filter (fun i => P i ω)).card) ≤
      ∏ i : ι, (1 + a * prob (P i)) := by
  classical
  have hpoint : ∀ ω : Ω,
      (1 + a) ^ (Finset.univ.filter (fun i => P i ω)).card =
        ∑ S ∈ (Finset.univ : Finset ι).powerset,
          a ^ S.card * (if ∀ i ∈ S, P i ω then (1 : ℝ) else 0) := by
    intro ω
    have h1 : (1 + a) ^ (Finset.univ.filter (fun i => P i ω)).card =
        ∏ i : ι, ((if P i ω then a else 0) + 1) := by
      have hsplit : ∏ i : ι, ((if P i ω then a else 0) + 1) =
          (∏ i ∈ Finset.univ.filter (fun i => P i ω), ((if P i ω then a else 0) + 1)) *
          (∏ i ∈ Finset.univ.filter (fun i => ¬ P i ω), ((if P i ω then a else 0) + 1)) := by
        exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => P i ω)
          (fun i => (if P i ω then a else 0) + 1)).symm
      rw [hsplit]
      have hp1 : ∏ i ∈ Finset.univ.filter (fun i => P i ω), ((if P i ω then a else 0) + 1) =
          (1 + a) ^ (Finset.univ.filter (fun i => P i ω)).card := by
        calc ∏ i ∈ Finset.univ.filter (fun i => P i ω), ((if P i ω then a else 0) + 1)
            = ∏ _i ∈ Finset.univ.filter (fun i => P i ω), (1 + a) := by
              apply Finset.prod_congr rfl
              intro i hi
              simp [(Finset.mem_filter.mp hi).2, add_comm]
          _ = (1 + a) ^ (Finset.univ.filter (fun i => P i ω)).card := by simp
      have hp2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ P i ω), ((if P i ω then a else 0) + 1) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        simp [(Finset.mem_filter.mp hi).2]
      rw [hp1, hp2, mul_one]
    rw [h1, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Finset.prod_const_one, mul_one]
    by_cases hS : ∀ i ∈ S, P i ω
    · rw [if_pos hS, mul_one]
      calc ∏ i ∈ S, (if P i ω then a else 0)
          = ∏ _i ∈ S, a := Finset.prod_congr rfl fun i hi => by simp [hS i hi]
        _ = a ^ S.card := by simp
    · rw [if_neg hS, mul_zero]
      push Not at hS
      obtain ⟨i, hiS, hni⟩ := hS
      exact Finset.prod_eq_zero hiS (by simp [hni])
  have hEq : expect (fun ω => (1 + a) ^ (Finset.univ.filter (fun i => P i ω)).card) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset, a ^ S.card * prob (fun ω => ∀ i ∈ S, P i ω) := by
    have hcongr : expect (fun ω => (1 + a) ^ (Finset.univ.filter (fun i => P i ω)).card) =
        expect (fun ω => ∑ S ∈ (Finset.univ : Finset ι).powerset,
          a ^ S.card * (if ∀ i ∈ S, P i ω then (1 : ℝ) else 0)) := by
      unfold expect
      congr 1
      exact Finset.sum_congr rfl fun ω _ => hpoint ω
    rw [hcongr, expect_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [expect_const_mul, expect_indicator]
  rw [hEq]
  calc ∑ S ∈ (Finset.univ : Finset ι).powerset, a ^ S.card * prob (fun ω => ∀ i ∈ S, P i ω)
      ≤ ∑ S ∈ (Finset.univ : Finset ι).powerset, a ^ S.card * ∏ i ∈ S, prob (P i) := by
        apply Finset.sum_le_sum
        intro S _
        exact mul_le_mul_of_nonneg_left (hnc S) (pow_nonneg ha _)
    _ = ∑ S ∈ (Finset.univ : Finset ι).powerset, ∏ i ∈ S, (a * prob (P i)) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = ∏ i : ι, (a * prob (P i) + 1) := by
        rw [Finset.prod_add]
        simp
    _ = ∏ i : ι, (1 + a * prob (P i)) := by
        apply Finset.prod_congr rfl
        intro i _
        ring

lemma prod_one_add_le_exp {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ 1 + f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod h (fun i _ => by linarith [Real.add_one_le_exp (f i)])

theorem chernoff_upper_exp {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    (hnc : ∀ S : Finset ι, prob (fun ω => ∀ i ∈ S, P i ω) ≤ ∏ i ∈ S, prob (P i))
    {t M : ℝ} (ht : 0 < t) :
    prob (fun ω => M ≤ ((Finset.univ.filter (fun i => P i ω)).card : ℝ)) ≤
      Real.exp ((Real.exp t - 1) * (∑ i : ι, prob (P i)) - t * M) := by
  let a := Real.exp t - 1
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp (le_of_lt ht)
    linarith
  have h1a : 1 + a = Real.exp t := by simp [a]
  have hmgf := mgf_neg_corr P hnc ha
  rw [h1a] at hmgf
  have hprod : ∏ i : ι, (1 + a * prob (P i)) ≤ Real.exp (a * ∑ i : ι, prob (P i)) := by
    rw [Finset.mul_sum]
    exact prod_one_add_le_exp Finset.univ (fun i => a * prob (P i))
      (fun i _ => by linarith [mul_nonneg ha (prob_nonneg (P i))])
  have hexp_le : expect (fun ω => (Real.exp t) ^ (Finset.univ.filter (fun i => P i ω)).card) ≤
      Real.exp (a * ∑ i : ι, prob (P i)) := le_trans hmgf hprod
  have hmono : prob (fun ω => M ≤ ((Finset.univ.filter (fun i => P i ω)).card : ℝ)) ≤
      prob (fun ω => Real.exp (t * M) ≤
        (Real.exp t) ^ (Finset.univ.filter (fun i => P i ω)).card) := by
    apply prob_mono
    intro ω hω
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmk := markov_le
    (f := fun ω => (Real.exp t) ^ (Finset.univ.filter (fun i => P i ω)).card)
    (t := Real.exp (t * M))
    (fun ω => pow_nonneg (le_of_lt (Real.exp_pos t)) _)
    (Real.exp_pos (t * M))
  calc prob (fun ω => M ≤ ((Finset.univ.filter (fun i => P i ω)).card : ℝ))
      ≤ expect (fun ω => (Real.exp t) ^ (Finset.univ.filter (fun i => P i ω)).card) /
          Real.exp (t * M) := le_trans hmono hmk
    _ ≤ Real.exp (a * ∑ i : ι, prob (P i)) / Real.exp (t * M) :=
        div_le_div_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (a * ∑ i : ι, prob (P i) - t * M) := (Real.exp_sub _ _).symm

theorem chernoff_lower_half {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    (hnc : ∀ S : Finset ι, prob (fun ω => ∀ i ∈ S, ¬ P i ω) ≤ ∏ i ∈ S, prob (fun ω => ¬ P i ω))
    {M : ℝ} (hM : M ≤ ∑ i : ι, prob (P i)) (hM0 : 0 ≤ M) :
    prob (fun ω => ((Finset.univ.filter (fun i => P i ω)).card : ℝ) ≤ M / 2) ≤
      Real.exp (-M / 8) := by
  let μ := ∑ i : ι, prob (P i)
  have hmgf := mgf_neg_corr (fun i ω => ¬ P i ω) hnc (a := (1 : ℝ)) (by norm_num)
  have hdiv : expect (fun ω => (1 / 2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card) ≤
      Real.exp (-μ / 2) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    have h1 : expect (fun ω => (1 / 2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card) =
        expect (fun ω => (1 + (1 : ℝ)) ^ (Finset.univ.filter (fun i => ¬ P i ω)).card) /
          (2 : ℝ) ^ Fintype.card ι := by
      unfold expect
      rw [div_right_comm]
      congr 1
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ω _
      have hcard_sum :
          (Finset.univ.filter (fun i => P i ω)).card +
          (Finset.univ.filter (fun i => ¬ P i ω)).card = Fintype.card ι := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : Finset.univ.filter (fun i => P i ω) ∪
              Finset.univ.filter (fun i => ¬ P i ω) = Finset.univ := by
            ext i; by_cases h : P i ω <;> simp [h]
          rw [hun, Finset.card_univ]
        · rw [Finset.disjoint_filter]
          intro i _ h1 h2; exact h2 h1
      have hpow : (2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card *
          (2 : ℝ) ^ (Finset.univ.filter (fun i => ¬ P i ω)).card =
          (2 : ℝ) ^ Fintype.card ι := by
        rw [← pow_add, hcard_sum]
      have htwo : (1 + (1 : ℝ)) = 2 := by norm_num
      have h2ne : (2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card ≠ 0 := by positivity
      dsimp only
      rw [htwo, one_div, inv_pow, eq_div_iff (ne_of_gt h2pos)]
      calc ((2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card)⁻¹ * (2 : ℝ) ^ Fintype.card ι
          = ((2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card)⁻¹ *
            ((2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card *
             (2 : ℝ) ^ (Finset.univ.filter (fun i => ¬ P i ω)).card) := by rw [hpow]
        _ = (2 : ℝ) ^ (Finset.univ.filter (fun i => ¬ P i ω)).card := by
            rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    rw [h1]
    have hprod_div : (∏ i : ι, (1 + 1 * prob (fun ω => ¬ P i ω))) / (2 : ℝ) ^ Fintype.card ι =
        ∏ i : ι, (1 + (- prob (P i) / 2)) := by
      have h2f : (2 : ℝ) ^ Fintype.card ι = ∏ _i : ι, (2 : ℝ) := by simp
      rw [h2f, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [one_mul, prob_compl (P i)]
      ring
    calc expect (fun ω => (1 + (1 : ℝ)) ^ (Finset.univ.filter (fun i => ¬ P i ω)).card) /
            (2 : ℝ) ^ Fintype.card ι
        ≤ (∏ i : ι, (1 + 1 * prob (fun ω => ¬ P i ω))) / (2 : ℝ) ^ Fintype.card ι :=
          div_le_div_of_nonneg_right hmgf (le_of_lt h2pos)
      _ = ∏ i : ι, (1 + (-prob (P i) / 2)) := hprod_div
      _ ≤ Real.exp (∑ i : ι, (-prob (P i) / 2)) := by
          apply prod_one_add_le_exp
          intro i _
          have := prob_le_one (P i)
          linarith
      _ = Real.exp (-μ / 2) := by
          congr 1
          simp only [μ, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  have hmono : prob (fun ω => ((Finset.univ.filter (fun i => P i ω)).card : ℝ) ≤ M / 2) ≤
      prob (fun ω => Real.exp (-(Real.log 2) * (M / 2)) ≤
        (1 / 2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card) := by
    apply prob_mono
    intro ω hω
    have hpow_eq : (1 / 2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card =
        Real.exp (-(Real.log 2) * ((Finset.univ.filter (fun i => P i ω)).card : ℝ)) := by
      have h2e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
      calc (1 / 2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card
          = ((Real.exp (Real.log 2)) ^ (Finset.univ.filter (fun i => P i ω)).card)⁻¹ := by
            rw [← h2e, one_div, inv_pow]
        _ = Real.exp (-(((Finset.univ.filter (fun i => P i ω)).card : ℝ) * Real.log 2)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_neg]
        _ = Real.exp (-(Real.log 2) * ((Finset.univ.filter (fun i => P i ω)).card : ℝ)) := by
            congr 1; ring
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hmk := markov_le
    (f := fun ω => (1 / 2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card)
    (t := Real.exp (-(Real.log 2) * (M / 2)))
    (fun ω => by positivity)
    (Real.exp_pos _)
  calc prob (fun ω => ((Finset.univ.filter (fun i => P i ω)).card : ℝ) ≤ M / 2)
      ≤ expect (fun ω => (1 / 2 : ℝ) ^ (Finset.univ.filter (fun i => P i ω)).card) /
          Real.exp (-(Real.log 2) * (M / 2)) := le_trans hmono hmk
    _ ≤ Real.exp (-μ / 2) / Real.exp (-(Real.log 2) * (M / 2)) :=
        div_le_div_of_nonneg_right hdiv (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-μ / 2 - (-(Real.log 2) * (M / 2))) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-M / 8) := by
        apply Real.exp_le_exp.mpr
        have hlog2 : Real.log 2 < 3 / 4 := by
          have := Real.log_two_lt_d9
          linarith
        nlinarith

/-! ### Independence on product spaces -/

lemma card_filter_pi {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)]
    (Q : ∀ a, β a → Prop) [∀ a, DecidablePred (Q a)] :
    (Finset.univ.filter (fun f : (∀ a, β a) => ∀ a, Q a (f a))).card =
      ∏ a : α, (Finset.univ.filter (Q a)).card := by
  classical
  have hEq : (Finset.univ.filter (fun f : (∀ a, β a) => ∀ a, Q a (f a))) =
      Fintype.piFinset (fun a => Finset.univ.filter (Q a)) := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset]

lemma prob_pi_forall {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    (S : Finset α) (Q : ∀ a, β a → Prop) [∀ a, DecidablePred (Q a)] :
    prob (fun f : (∀ a, β a) => ∀ a ∈ S, Q a (f a)) =
      ∏ a ∈ S, (((Finset.univ.filter (Q a)).card : ℝ) / (Fintype.card (β a) : ℝ)) := by
  classical
  let Q' : ∀ a, β a → Prop := fun a b => if a ∈ S then Q a b else True
  have h1 : prob (fun f : (∀ a, β a) => ∀ a ∈ S, Q a (f a)) =
      prob (fun f : (∀ a, β a) => ∀ a, Q' a (f a)) := by
    apply prob_congr
    intro f
    simp [Q']
  rw [h1, prob_eq_card_div, card_filter_pi Q', Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  have hsub : ∏ a ∈ S, (((Finset.univ.filter (Q' a)).card : ℝ) / (Fintype.card (β a) : ℝ)) =
      ∏ a : α, (((Finset.univ.filter (Q' a)).card : ℝ) / (Fintype.card (β a) : ℝ)) := by
    apply Finset.prod_subset (Finset.subset_univ S)
    intro a _ haS
    have hfilt : (Finset.univ.filter (Q' a)) = Finset.univ := by
      ext b; simp [Q', haS]
    rw [hfilt, Finset.card_univ]
    have hpos : (0 : ℝ) < (Fintype.card (β a) : ℝ) := card_pos_real
    exact div_self (ne_of_gt hpos)
  rw [← hsub]
  apply Finset.prod_congr rfl
  intro a haS
  congr 3
  ext b
  simp [Q', haS]

lemma prob_pi_single {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    (a : α) (Qa : β a → Prop) [DecidablePred Qa] :
    prob (fun f : (∀ x, β x) => Qa (f a)) =
      ((Finset.univ.filter Qa).card : ℝ) / (Fintype.card (β a) : ℝ) := by
  classical
  let Q : ∀ x, β x → Prop := fun x b => if h : x = a then Qa (h ▸ b) else True
  have h := prob_pi_forall ({a} : Finset α) Q
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at h
  have h1 : prob (fun f : (∀ x, β x) => Q a (f a)) = prob (fun f : (∀ x, β x) => Qa (f a)) := by
    apply prob_congr
    intro f
    simp [Q]
  rw [h1] at h
  rw [h]
  congr 3
  ext b
  simp [Q]

lemma prob_pi_indep {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    (S : Finset α) (Q : ∀ a, β a → Prop) [∀ a, DecidablePred (Q a)] :
    prob (fun f : (∀ a, β a) => ∀ a ∈ S, Q a (f a)) =
      ∏ a ∈ S, prob (fun f : (∀ x, β x) => Q a (f a)) := by
  rw [prob_pi_forall]
  apply Finset.prod_congr rfl
  intro a _
  exact (prob_pi_single a (Q a)).symm

/-- Two events on a product space that depend on disjoint coordinate sets are independent. -/
lemma prob_pi_indep_sets {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    (A : Finset α)
    (P Q : (∀ a, β a) → Prop)
    (hP : ∀ f g : (∀ a, β a), (∀ a ∈ A, f a = g a) → (P f ↔ P g))
    (hQ : ∀ f g : (∀ a, β a), (∀ a ∉ A, f a = g a) → (Q f ↔ Q g)) :
    prob (fun f => P f ∧ Q f) = prob P * prob Q := by
  classical
  let ΩA := ∀ a : {a // a ∈ A}, β a.val
  let ΩB := ∀ a : {a // a ∉ A}, β a.val
  let e : (∀ a, β a) ≃ ΩA × ΩB :=
    { toFun := fun f => (fun a => f a.val, fun a => f a.val)
      invFun := fun p a => if h : a ∈ A then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩
      left_inv := fun f => by ext a; by_cases h : a ∈ A <;> simp [h]
      right_inv := fun ⟨p1, p2⟩ => by
        ext ⟨a, ha⟩
        · simp [ha]
        · simp [ha] }
  let P' : ΩA → Prop := fun p1 => P (e.symm (p1, Classical.arbitrary ΩB))
  let Q' : ΩB → Prop := fun p2 => Q (e.symm (Classical.arbitrary ΩA, p2))
  have hP' : ∀ f : (∀ a, β a), P f ↔ P' (e f).1 := by
    intro f
    apply hP
    intro a ha
    simp [e, ha]
  have hQ' : ∀ f : (∀ a, β a), Q f ↔ Q' (e f).2 := by
    intro f
    apply hQ
    intro a ha
    simp [e, ha]
  have hcard_eq : ∀ (R : (∀ a, β a) → Prop) [DecidablePred R]
      (R' : ΩA × ΩB → Prop) [DecidablePred R'],
      (∀ f, R f ↔ R' (e f)) →
      (Finset.univ.filter R).card = (Finset.univ.filter R').card := by
    intro R _ R' _ hR
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact (hR f).mp hf
    · intro f1 _ f2 _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨e.symm p, by simp [(hR (e.symm p)).mpr (by simpa using hp)], by simp⟩
  have hPQ_card : (Finset.univ.filter (fun f => P f ∧ Q f)).card =
      (Finset.univ.filter P').card * (Finset.univ.filter Q').card := by
    rw [hcard_eq (fun f => P f ∧ Q f) (fun p => P' p.1 ∧ Q' p.2) (fun f => by simp [hP', hQ'])]
    rw [← Finset.card_product]
    congr 1
    ext ⟨p1, p2⟩
    simp
  have hP_card : (Finset.univ.filter P).card =
      (Finset.univ.filter P').card * Fintype.card ΩB := by
    rw [hcard_eq P (fun p => P' p.1) hP']
    have hEq : Finset.univ.filter (fun p : ΩA × ΩB => P' p.1) =
        (Finset.univ.filter P') ×ˢ (Finset.univ : Finset ΩB) := by
      ext ⟨p1, p2⟩; simp
    rw [hEq, Finset.card_product, Finset.card_univ]
  have hQ_card : (Finset.univ.filter Q).card =
      Fintype.card ΩA * (Finset.univ.filter Q').card := by
    rw [hcard_eq Q (fun p => Q' p.2) hQ']
    have hEq : Finset.univ.filter (fun p : ΩA × ΩB => Q' p.2) =
        (Finset.univ : Finset ΩA) ×ˢ (Finset.univ.filter Q') := by
      ext ⟨p1, p2⟩; simp
    rw [hEq, Finset.card_product, Finset.card_univ]
  have htot : Fintype.card (∀ a, β a) = Fintype.card ΩA * Fintype.card ΩB := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, hPQ_card, hP_card, hQ_card, htot]
  push_cast
  have hApos : (Fintype.card ΩA : ℝ) ≠ 0 := ne_of_gt card_pos_real
  have hBpos : (Fintype.card ΩB : ℝ) ≠ 0 := ne_of_gt card_pos_real
  have hAB : (Fintype.card ΩA : ℝ) * (Fintype.card ΩB : ℝ) ≠ 0 := mul_ne_zero hApos hBpos
  rw [div_mul_div_comm]
  have hnum : ((Finset.univ.filter P').card : ℝ) * (Fintype.card ΩB : ℝ) *
      ((Fintype.card ΩA : ℝ) * ((Finset.univ.filter Q').card : ℝ)) =
      (((Finset.univ.filter P').card : ℝ) * ((Finset.univ.filter Q').card : ℝ)) *
      ((Fintype.card ΩA : ℝ) * (Fintype.card ΩB : ℝ)) := by ring
  rw [hnum, mul_div_mul_right _ _ hAB]

end Chernoff

/-!
# Graph coloring utilities, triangle trace identity, and weak list-coloring completion

Provides:
1. `cubedTrace_eq_card_orderedTriangles` and triangle-free equivalence.
2. `greedy_colorable`, `colorable_of_union`, `colorable_of_partition`.
3. `list_color_of_small_deg`: Bernshteyn's Appendix weak Aharoni–Haxell list-coloring lemma
   via symmetric LLL (`|L(u)| ≥ ℓ` and `deg*(u, c) ≤ ℓ / 8`).
-/


section TraceAndDegree

lemma degreeBound_iff {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    degreeBound G d ↔ ∀ v, (G.neighborFinset v).card ≤ d := by
  unfold degreeBound
  constructor <;> intro h v
  · have h1 := h v
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card] at h1
    simpa [SimpleGraph.neighborFinset] using h1
  · have h1 := h v
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    simpa [SimpleGraph.neighborFinset] using h1

def orderedTriangles {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1)

lemma cubedTrace_eq_card_orderedTriangles {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cubedTrace G = ((orderedTriangles G).card : ℤ) := by
  trans ((G.adjMatrix ℤ) ^ 3).trace
  · unfold cubedTrace
    congr 2
    ext u v
    by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h]
  · unfold orderedTriangles
    have hpow : (G.adjMatrix ℤ) ^ 3 = G.adjMatrix ℤ * (G.adjMatrix ℤ * G.adjMatrix ℤ) := by
      rw [pow_succ', pow_two]
    rw [hpow]
    simp only [Matrix.trace, Matrix.diag]
    have hsum : ∀ u : Fin n,
        (G.adjMatrix ℤ * (G.adjMatrix ℤ * G.adjMatrix ℤ)) u u =
          ∑ v : Fin n, ∑ w : Fin n,
            if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then (1 : ℤ) else 0 := by
      intro u
      simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj w u <;>
        simp [h1, h2, h3]
    simp_rw [hsum]
    have hcard : ((Finset.univ.filter
        (fun t : Fin n × Fin n × Fin n => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1)).card : ℤ) =
        ∑ t : Fin n × Fin n × Fin n,
          if G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1 then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
    rw [hcard]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [Fintype.sum_prod_type]

lemma triangleFree_of_cubedTrace_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (h : cubedTrace G = 0) :
    ∀ u v w : Fin n, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
  classical
  rw [cubedTrace_eq_card_orderedTriangles] at h
  have h0 : (orderedTriangles G).card = 0 := by exact_mod_cast h
  intro u v w huv hvw huw
  have hmem : (u, v, w) ∈ orderedTriangles G := by
    simp [orderedTriangles, huv, hvw, huw.symm]
  have hpos : 0 < (orderedTriangles G).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

end TraceAndDegree

section BasicColoring

/-- Greedy coloring: any graph on `Fin n` with max degree `≤ d` is `(d + 1)`-colorable. -/
theorem greedy_colorable {n d : ℕ} (G : SimpleGraph (Fin n)) (hd : degreeBound G d) :
    G.Colorable (d + 1) := by
  classical
  have hd' : ∀ v, (G.neighborFinset v).card ≤ d := (degreeBound_iff G).mp hd
  have hsub : ∀ S : Finset (Fin n),
      ∃ f : Fin n → Fin (d + 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ⟨0, Nat.succ_pos d⟩, fun _ hu => (Finset.notMem_empty _ hu).elim⟩
    | insert a S ha ih =>
      obtain ⟨f, hf⟩ := ih
      let used : Finset (Fin (d + 1)) := (G.neighborFinset a ∩ S).image f
      have hcard : used.card < (Finset.univ : Finset (Fin (d + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc used.card ≤ (G.neighborFinset a ∩ S).card := Finset.card_image_le
          _ ≤ (G.neighborFinset a).card := Finset.card_le_card Finset.inter_subset_left
          _ ≤ d := hd' a
          _ < d + 1 := Nat.lt_succ_self d
      have hne : (Finset.univ \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub_u : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub_u
        omega
      obtain ⟨c, hc⟩ := hne
      have hcnot : c ∉ used := (Finset.mem_sdiff.mp hc).2
      refine ⟨Function.update f a c, ?_⟩
      intro u hu v hv huv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | huS <;> rcases hv with rfl | hvS
      · exact (G.ne_of_adj huv rfl).elim
      · have hne_uv : v ≠ u := G.ne_of_adj huv.symm
        simp only [Function.update_self, Function.update_of_ne hne_uv]
        intro heq
        apply hcnot
        exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huv, hvS⟩,
          heq.symm⟩
      · have hne_uv : u ≠ v := G.ne_of_adj huv
        simp only [Function.update_self, Function.update_of_ne hne_uv]
        intro heq
        apply hcnot
        exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huv.symm, huS⟩,
          heq⟩
      · have hne_ua : u ≠ a := fun h => ha (h ▸ huS)
        have hne_va : v ≠ a := fun h => ha (h ▸ hvS)
        simp only [Function.update_of_ne hne_ua, Function.update_of_ne hne_va]
        exact hf u huS v hvS huv
  obtain ⟨f, hf⟩ := hsub Finset.univ
  exact ⟨SimpleGraph.Coloring.mk f (fun {u v} huv => hf u (Finset.mem_univ _) v (Finset.mem_univ _) huv)⟩

/-- Coloring from two complementary subsets. -/
lemma colorable_of_union {n k₁ k₂ : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (h₁ : ∃ f : Fin n → Fin k₁, ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u ≠ f v)
    (h₂ : ∃ f : Fin n → Fin k₂, ∀ u ∉ U, ∀ v ∉ U, G.Adj u v → f u ≠ f v) :
    G.Colorable (k₁ + k₂) := by
  classical
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  let g : Fin n → Fin (k₁ + k₂) := fun v =>
    if v ∈ U then Fin.castAdd k₂ (f₁ v) else Fin.natAdd k₁ (f₂ v)
  refine ⟨SimpleGraph.Coloring.mk g ?_⟩
  intro u v huv
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp only [g, hu, hv, ↓reduceIte]
  · intro heq
    have := Fin.castAdd_injective k₁ k₂ heq
    exact hf₁ u hu v hv huv this
  · intro heq
    have hlt : (Fin.castAdd k₂ (f₁ u)).val < k₁ := (f₁ u).isLt
    have hge : k₁ ≤ (Fin.natAdd k₁ (f₂ v)).val := Nat.le_add_right k₁ _
    rw [heq] at hlt
    omega
  · intro heq
    have hlt : (Fin.castAdd k₂ (f₁ v)).val < k₁ := (f₁ v).isLt
    have hge : k₁ ≤ (Fin.natAdd k₁ (f₂ u)).val := Nat.le_add_right k₁ _
    rw [← heq] at hlt
    omega
  · intro heq
    have := Fin.natAdd_injective k₂ k₁ heq
    exact hf₂ u hu v hv huv this

/-- Coloring a graph from a coloring of each induced piece of a `q`-partition. -/
lemma colorable_of_partition {n q k : ℕ} (G : SimpleGraph (Fin n)) (part : Fin n → Fin q)
    (h : ∀ i : Fin q, ∃ f : Fin n → Fin k,
      ∀ u v, part u = i → part v = i → G.Adj u v → f u ≠ f v) :
    G.Colorable (q * k) := by
  classical
  choose f hf using h
  let e : Fin q × Fin k ≃ Fin (q * k) := finProdFinEquiv
  let g : Fin n → Fin (q * k) := fun v => e (part v, f (part v) v)
  refine ⟨SimpleGraph.Coloring.mk g ?_⟩
  intro u v huv heq
  have hp := e.injective heq
  have hpart : part u = part v := congrArg Prod.fst hp
  have hcol : f (part u) u = f (part v) v := congrArg Prod.snd hp
  rw [← hpart] at hcol
  exact hf (part u) u v rfl hpart.symm huv hcol

/-- Re-indexing an induced subgraph on a `Finset` into `SimpleGraph (Fin m)` preserves
degree bound, triangle count, and colorability. -/
lemma colorable_subset_of_equiv {n m k : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hk : 0 < k)
    (e : Fin m ≃ {v : Fin n // v ∈ S})
    (hcol : (G.comap (fun x : Fin m => (e x).val)).Colorable k) :
    ∃ f : Fin n → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v := by
  classical
  obtain ⟨c⟩ := hcol
  let f : Fin n → Fin k := fun v =>
    if hv : v ∈ S then c (e.symm ⟨v, hv⟩) else ⟨0, hk⟩
  refine ⟨f, ?_⟩
  intro u hu v hv huv
  simp only [f, hu, hv, ↓reduceDIte]
  have hadj : (G.comap (fun x : Fin m => (e x).val)).Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
    simpa [SimpleGraph.comap] using huv
  exact c.valid hadj

end BasicColoring

section WeakListColoring

private theorem list_color_exact {n k ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (L L' : Fin n → Finset (Fin k))
    (E : Finset (Fin n × Fin n × Fin k))
    (hE : ∀ e, e ∈ E ↔ e.1 ∈ U ∧ e.2.1 ∈ U ∧ G.Adj e.1 e.2.1 ∧ e.1 < e.2.1 ∧
      e.2.2 ∈ L' e.1 ∧ e.2.2 ∈ L' e.2.1)
    (hℓ8 : 8 ≤ ℓ)
    (hL'sub : ∀ u ∈ U, L' u ⊆ L u)
    (hL'card : ∀ u ∈ U, (L' u).card = ℓ)
    [hL'ne : ∀ u : Fin n, Nonempty {c : Fin k // c ∈ L' u}]
    (hdeg : ∀ u ∈ U, ∀ c ∈ L u,
      ((G.neighborFinset u).filter (fun v => v ∈ U ∧ c ∈ L v)).card ≤ ℓ / 8) :
    ∃ f : Fin n → Fin k, (∀ u ∈ U, f u ∈ L u) ∧ (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u ≠ f v) := by
  let B : E → (∀ u : Fin n, {c : Fin k // c ∈ L' u}) → Prop := fun e ω =>
    (ω e.val.1).val = e.val.2.2 ∧ (ω e.val.2.1).val = e.val.2.2
  let Γ : E → Finset E := fun e =>
    Finset.univ.filter (fun e' =>
      e'.val.1 = e.val.1 ∨ e'.val.2.1 = e.val.1 ∨
      e'.val.1 = e.val.2.1 ∨ e'.val.2.1 = e.val.2.1)
  let p : ℝ := 1 / (ℓ : ℝ) ^ 2
  let D : ℕ := 2 * (ℓ * (ℓ / 8))
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hp0 : 0 ≤ p := by positivity
  have hp2 : 2 * p < 1 := by
    dsimp [p]
    have hℓr : (8 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ8
    rw [mul_one_div, div_lt_one (by positivity)]
    nlinarith
  have h4pD : 4 * p * (D : ℝ) ≤ 1 := by
    dsimp [p, D]
    have hdiv : ((ℓ / 8 : ℕ) : ℝ) ≤ (ℓ : ℝ) / 8 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      exact_mod_cast Nat.div_mul_le_self ℓ 8
    push_cast
    have hℓ2 : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
    rw [mul_one_div, div_mul_eq_mul_div, div_le_one hℓ2]
    nlinarith
  have htouch : ∀ u ∈ U,
      (Finset.univ.filter (fun e' : E => e'.val.1 = u ∨ e'.val.2.1 = u)).card ≤ ℓ * (ℓ / 8) := by
    intro u hu
    let tgt : Finset (Fin k × Fin n) :=
      (L' u).biUnion (fun c =>
        ((G.neighborFinset u).filter (fun w => w ∈ U ∧ c ∈ L w)).image (fun w => (c, w)))
    have hcard_tgt : tgt.card ≤ ℓ * (ℓ / 8) := by
      calc tgt.card
          ≤ ∑ c ∈ L' u, (((G.neighborFinset u).filter (fun w => w ∈ U ∧ c ∈ L w)).image
              (fun w => (c, w))).card := Finset.card_biUnion_le
        _ ≤ ∑ c ∈ L' u, ((G.neighborFinset u).filter (fun w => w ∈ U ∧ c ∈ L w)).card := by
            apply Finset.sum_le_sum; intro c _; exact Finset.card_image_le
        _ ≤ ∑ _c ∈ L' u, (ℓ / 8) := by
            apply Finset.sum_le_sum; intro c hc; exact hdeg u hu c (hL'sub u hu hc)
        _ = ℓ * (ℓ / 8) := by rw [Finset.sum_const, hL'card u hu, smul_eq_mul]
    refine le_trans ?_ hcard_tgt
    let φ : E → Fin k × Fin n := fun e' =>
      (e'.val.2.2, if e'.val.1 = u then e'.val.2.1 else e'.val.1)
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro e' he'
      have hcond := (Finset.mem_filter.mp he').2
      have hep := (hE e'.val).mp e'.property
      rcases hcond with h1 | h2
      · change (e'.val.2.2, if e'.val.1 = u then e'.val.2.1 else e'.val.1) ∈ tgt
        rw [if_pos h1]
        exact Finset.mem_biUnion.mpr ⟨e'.val.2.2, h1 ▸ hep.2.2.2.2.1,
          Finset.mem_image.mpr ⟨e'.val.2.1,
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (h1 ▸ hep.2.2.1),
              hep.2.1, hL'sub e'.val.2.1 hep.2.1 hep.2.2.2.2.2⟩, rfl⟩⟩
      · have hne1 : e'.val.1 ≠ u := by
          intro h1
          have hlt := hep.2.2.2.1
          rw [h1, h2] at hlt
          exact lt_irrefl _ hlt
        change (e'.val.2.2, if e'.val.1 = u then e'.val.2.1 else e'.val.1) ∈ tgt
        rw [if_neg hne1]
        exact Finset.mem_biUnion.mpr ⟨e'.val.2.2, h2 ▸ hep.2.2.2.2.2,
          Finset.mem_image.mpr ⟨e'.val.1,
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (h2 ▸ hep.2.2.1).symm,
              hep.1, hL'sub e'.val.1 hep.1 hep.2.2.2.2.1⟩, rfl⟩⟩
    · intro e1 he1 e2 he2 hφ
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      have hep1 := (hE e1.val).mp e1.property
      have hep2 := (hE e2.val).mp e2.property
      have hc : e1.val.2.2 = e2.val.2.2 := congrArg Prod.fst hφ
      have hw : (if e1.val.1 = u then e1.val.2.1 else e1.val.1) =
          (if e2.val.1 = u then e2.val.2.1 else e2.val.1) :=
        congrArg Prod.snd hφ
      apply Subtype.ext
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · simp only [h1a, h2a, ↓reduceIte] at hw
        exact Prod.ext (h1a.trans h2a.symm) (Prod.ext hw hc)
      · have h2ne : e2.val.1 ≠ u := by
          intro h; have hlt := hep2.2.2.2.1; rw [h, h2b] at hlt; exact lt_irrefl _ hlt
        simp only [h1a, h2ne, ↓reduceIte] at hw
        have hlt1 := hep1.2.2.2.1
        have hlt2 := hep2.2.2.2.1
        rw [h1a] at hlt1
        rw [h2b, ← hw] at hlt2
        exact (lt_asymm hlt1 hlt2).elim
      · have h1ne : e1.val.1 ≠ u := by
          intro h; have hlt := hep1.2.2.2.1; rw [h, h1b] at hlt; exact lt_irrefl _ hlt
        simp only [h1ne, h2a, ↓reduceIte] at hw
        have hlt1 := hep1.2.2.2.1
        have hlt2 := hep2.2.2.2.1
        rw [h1b, hw] at hlt1
        rw [h2a] at hlt2
        exact (lt_asymm hlt1 hlt2).elim
      · have h1ne : e1.val.1 ≠ u := by
          intro h; have hlt := hep1.2.2.2.1; rw [h, h1b] at hlt; exact lt_irrefl _ hlt
        have h2ne : e2.val.1 ≠ u := by
          intro h; have hlt := hep2.2.2.2.1; rw [h, h2b] at hlt; exact lt_irrefl _ hlt
        simp only [h1ne, h2ne, ↓reduceIte] at hw
        exact Prod.ext hw (Prod.ext (h1b.trans h2b.symm) hc)
  have hΓ : ∀ e, (Γ e).card ≤ D := by
    intro e
    have hep := (hE e.val).mp e.property
    have hsub : Γ e ⊆
        Finset.univ.filter (fun e' : E => e'.val.1 = e.val.1 ∨ e'.val.2.1 = e.val.1) ∪
        Finset.univ.filter (fun e' : E => e'.val.1 = e.val.2.1 ∨ e'.val.2.1 = e.val.2.1) := by
      intro e' he'
      simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he' ⊢
      tauto
    calc (Γ e).card
        ≤ (Finset.univ.filter (fun e' : E => e'.val.1 = e.val.1 ∨ e'.val.2.1 = e.val.1)).card +
          (Finset.univ.filter (fun e' : E => e'.val.1 = e.val.2.1 ∨ e'.val.2.1 = e.val.2.1)).card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      _ ≤ ℓ * (ℓ / 8) + ℓ * (ℓ / 8) :=
          Nat.add_le_add (htouch e.val.1 hep.1) (htouch e.val.2.1 hep.2.1)
      _ = D := by dsimp [D]; omega
  have hprobB : ∀ e, prob (B e) = p := by
    intro e
    have hep := (hE e.val).mp e.property
    have hne : e.val.1 ≠ e.val.2.1 := ne_of_lt hep.2.2.2.1
    let Q : ∀ u : Fin n, {c : Fin k // c ∈ L' u} → Prop := fun _ c => c.val = e.val.2.2
    have hpi := prob_pi_forall (α := Fin n) (β := fun u => {c : Fin k // c ∈ L' u})
      ({e.val.1, e.val.2.1} : Finset (Fin n)) Q
    have hB_eq : prob (B e) =
        ∏ a ∈ ({e.val.1, e.val.2.1} : Finset (Fin n)),
          (((Finset.univ.filter (Q a)).card : ℝ) / (Fintype.card {c : Fin k // c ∈ L' a} : ℝ)) := by
      rw [← hpi]
      apply prob_congr
      intro ω
      simp [B, Q]
    rw [hB_eq, Finset.prod_pair hne]
    have hcard1 : (Finset.univ.filter (Q e.val.1)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨e.val.2.2, hep.2.2.2.2.1⟩, ?_⟩
      ext ⟨c, hc⟩
      simp [Q]
    have hcard2 : (Finset.univ.filter (Q e.val.2.1)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨e.val.2.2, hep.2.2.2.2.2⟩, ?_⟩
      ext ⟨c, hc⟩
      simp [Q]
    have htot1 : Fintype.card {c : Fin k // c ∈ L' e.val.1} = ℓ := by
      rw [Fintype.card_coe, hL'card e.val.1 hep.1]
    have htot2 : Fintype.card {c : Fin k // c ∈ L' e.val.2.1} = ℓ := by
      rw [Fintype.card_coe, hL'card e.val.2.1 hep.2.1]
    rw [hcard1, hcard2, htot1, htot2]
    dsimp [p]
    ring
  have hcond : ∀ e Z, Disjoint Z (insert e (Γ e)) →
      prob (fun ω => B e ω ∧ ∀ e' ∈ Z, ¬ B e' ω) ≤
        p * prob (fun ω => ∀ e' ∈ Z, ¬ B e' ω) := by
    intro e Z hdisj
    have hind := prob_pi_indep_sets
      (A := ({e.val.1, e.val.2.1} : Finset (Fin n)))
      (P := B e)
      (Q := fun ω => ∀ e' ∈ Z, ¬ B e' ω)
      (by
        intro f g hfg
        have h1 := hfg e.val.1 (by simp)
        have h2 := hfg e.val.2.1 (by simp)
        simp [B, h1, h2])
      (by
        intro f g hfg
        have hsub : ∀ e' ∈ Z,
            e'.val.1 ∉ ({e.val.1, e.val.2.1} : Finset (Fin n)) ∧
            e'.val.2.1 ∉ ({e.val.1, e.val.2.1} : Finset (Fin n)) := by
          intro e' he'
          have hnot : e' ∉ Γ e := by
            have := Finset.disjoint_left.mp hdisj he'
            exact fun h => this (Finset.mem_insert_of_mem h)
          simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          push Not at hnot
          simp [hnot]
        constructor <;> intro h e' he'
        · have ⟨h1, h2⟩ := hsub e' he'
          have hf1 := hfg e'.val.1 h1
          have hf2 := hfg e'.val.2.1 h2
          simpa [B, hf1, hf2] using h e' he'
        · have ⟨h1, h2⟩ := hsub e' he'
          have hf1 := hfg e'.val.1 h1
          have hf2 := hfg e'.val.2.1 h2
          simpa [B, hf1, hf2] using h e' he')
    rw [hind, hprobB e]
  have hpos := lopsided_lll B Γ p D hp0 hp2 h4pD hΓ hcond
  obtain ⟨ω, hω⟩ := exists_of_prob_pos hpos
  refine ⟨fun v => (ω v).val, fun u hu => hL'sub u hu (ω u).property, ?_⟩
  intro u hu v hv huv heq
  dsimp only at heq
  have hne : u ≠ v := G.ne_of_adj huv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hω ⟨(u, v, (ω u).val),
      (hE _).mpr ⟨hu, hv, huv, hlt, (ω u).property, by dsimp; rw [heq]; exact (ω v).property⟩⟩
      ⟨rfl, heq.symm⟩
  · exact hω ⟨(v, u, (ω v).val),
      (hE _).mpr ⟨hv, hu, huv.symm, hgt, (ω v).property, by dsimp; rw [← heq]; exact (ω u).property⟩⟩
      ⟨rfl, heq⟩

/-- Weak Aharoni–Haxell list-coloring completion (Bernshteyn Appendix):
if every `u ∈ U` has a list `L u ⊆ Fin k` of size `≥ ℓ` (`ℓ ≥ 1`), and for every `u ∈ U` and
`c ∈ L u`, at most `ℓ / 8` neighbors `v ∈ N_G(u) ∩ U` contain `c` in `L v`, then `U` admits
a proper `L`-coloring. -/
theorem list_color_of_small_deg {n k ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (L : Fin n → Finset (Fin k))
    (hk : 0 < k) (hℓ : 1 ≤ ℓ)
    (hL : ∀ u ∈ U, ℓ ≤ (L u).card)
    (hdeg : ∀ u ∈ U, ∀ c ∈ L u,
      ((G.neighborFinset u).filter (fun v => v ∈ U ∧ c ∈ L v)).card ≤ ℓ / 8) :
    ∃ f : Fin n → Fin k, (∀ u ∈ U, f u ∈ L u) ∧ (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u ≠ f v) := by
  let c₀ : Fin k := ⟨0, hk⟩
  have htrim : ∀ u : Fin n,
      ∃ s : Finset (Fin k), (u ∈ U → s ⊆ L u ∧ s.card = ℓ) ∧ s.Nonempty := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (hL u hu)
      exact ⟨s, fun _ => ⟨hsub, hcard⟩, Finset.card_pos.mp (by omega)⟩
    · exact ⟨{c₀}, fun h => (hu h).elim, Finset.singleton_nonempty c₀⟩
  choose L' hL'U hL'ne_set using htrim
  have hL'sub : ∀ u ∈ U, L' u ⊆ L u := fun u hu => (hL'U u hu).1
  have hL'card : ∀ u ∈ U, (L' u).card = ℓ := fun u hu => (hL'U u hu).2
  have hL'ne : ∀ u : Fin n, Nonempty {c : Fin k // c ∈ L' u} := fun u =>
    let ⟨c, hc⟩ := hL'ne_set u
    ⟨⟨c, hc⟩⟩
  by_cases hℓ8 : ℓ < 8
  · let f : Fin n → Fin k := fun u => (Classical.arbitrary {c : Fin k // c ∈ L' u}).val
    refine ⟨f, fun u hu => hL'sub u hu (Classical.arbitrary {c : Fin k // c ∈ L' u}).property, ?_⟩
    intro u hu v hv huv heq
    have hcu : f u ∈ L u := hL'sub u hu (Classical.arbitrary {c : Fin k // c ∈ L' u}).property
    have hcv : f u ∈ L v := heq ▸ hL'sub v hv (Classical.arbitrary {c : Fin k // c ∈ L' v}).property
    have h0 := hdeg u hu (f u) hcu
    have hdiv0 : ℓ / 8 = 0 := Nat.div_eq_of_lt hℓ8
    rw [hdiv0] at h0
    have hmem : v ∈ (G.neighborFinset u).filter (fun w => w ∈ U ∧ f u ∈ L w) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr huv, hv, hcv⟩
    have hpos : 0 < ((G.neighborFinset u).filter (fun w => w ∈ U ∧ f u ∈ L w)).card :=
      Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  · push Not at hℓ8
    let E : Finset (Fin n × Fin n × Fin k) := Finset.univ.filter (fun e =>
      e.1 ∈ U ∧ e.2.1 ∈ U ∧ G.Adj e.1 e.2.1 ∧ e.1 < e.2.1 ∧ e.2.2 ∈ L' e.1 ∧ e.2.2 ∈ L' e.2.1)
    have hE : ∀ e, e ∈ E ↔ e.1 ∈ U ∧ e.2.1 ∈ U ∧ G.Adj e.1 e.2.1 ∧ e.1 < e.2.1 ∧
        e.2.2 ∈ L' e.1 ∧ e.2.2 ∈ L' e.2.1 := fun e => by simp [E]
    exact @list_color_exact n k ℓ G _ U L L' E hE hℓ8 hL'sub hL'card hL'ne hdeg

end WeakListColoring

/-!
# Clause 1 of mo-368061: Molloy's triangle-free chromatic number bound

Proves:
`∀ ε > 0, ∃ D ≥ 2, ∀ n d G, D ≤ d → degreeBound G d → cubedTrace G = 0 →`
`  ∃ k, G.Colorable k ∧ (k : ℝ) ≤ (1 + ε) * d / Real.log d`

Following Bernshteyn (2019, arXiv:1708.03843) via uniform random partial proper colorings,
lopsided symmetric Lovász Local Lemma, negative correlation of missed colors, and weak
list-coloring completion (`list_color_of_small_deg`).
-/


section PartialColoringDefs

/-- A partial proper `k`-coloring of `G`. -/
abbrev IsProperPartial {n k : ℕ} (G : SimpleGraph (Fin n)) (φ : Fin n → Option (Fin k)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → ∀ c : Fin k, φ u = some c → φ v ≠ some c

/-- Finset of all proper partial `k`-colorings of `G`. -/
def partialSet {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n → Option (Fin k)) :=
  Finset.univ.filter (IsProperPartial G)

lemma none_mem_partialSet {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (fun _ : Fin n => (none : Option (Fin k))) ∈ partialSet G := by
  simp only [partialSet, Finset.mem_filter, Finset.mem_univ, true_and, IsProperPartial]
  intro u v _ c h
  simp at h

instance nonempty_partialSet {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Nonempty (partialSet G (k := k)) :=
  ⟨⟨fun _ => none, none_mem_partialSet G⟩⟩

/-- Colors available at vertex `u` under partial coloring `φ`. -/
def availList {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (φ : Fin n → Option (Fin k)) (u : Fin n) : Finset (Fin k) :=
  Finset.univ.filter (fun c => ∀ v ∈ G.neighborFinset u, φ v ≠ some c)

/-- Number of uncolored neighbors of `u` that still have `c` available. -/
def colorDeg {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (φ : Fin n → Option (Fin k)) (u : Fin n) (c : Fin k) : ℕ :=
  ((G.neighborFinset u).filter (fun v => φ v = none ∧ c ∈ availList G φ v)).card

/-- Bad event at vertex `u`: `u` is uncolored and either has `< ℓ` available colors or some
available color has color-degree `> ℓ / 8`. -/
abbrev badEvent {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (u : Fin n) (φ : Fin n → Option (Fin k)) : Prop :=
  φ u = none ∧ ((availList G φ u).card < ℓ ∨ ∃ c ∈ availList G φ u, ℓ / 8 < colorDeg G φ u c)

/-- If a proper partial `k`-coloring avoids all `badEvent G ℓ u`, then `G` is `k`-colorable. -/
lemma colorable_of_good_partial {n k ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : 0 < k) (hℓ : 1 ≤ ℓ)
    (φ : Fin n → Option (Fin k)) (hprop : IsProperPartial G φ)
    (hgood : ∀ u : Fin n, ¬ badEvent G ℓ u φ) :
    G.Colorable k := by
  let U : Finset (Fin n) := Finset.univ.filter (fun u => φ u = none)
  let L : Fin n → Finset (Fin k) := availList G φ
  have hL : ∀ u ∈ U, ℓ ≤ (L u).card := by
    intro u hu
    have hnone : φ u = none := (Finset.mem_filter.mp hu).2
    have hng := hgood u
    unfold badEvent at hng
    by_contra hlt
    push Not at hlt
    exact hng ⟨hnone, Or.inl hlt⟩
  have hdeg : ∀ u ∈ U, ∀ c ∈ L u,
      ((G.neighborFinset u).filter (fun v => v ∈ U ∧ c ∈ L v)).card ≤ ℓ / 8 := by
    intro u hu c hc
    have hnone : φ u = none := (Finset.mem_filter.mp hu).2
    have hng := hgood u
    unfold badEvent at hng
    have hEq : (G.neighborFinset u).filter (fun v => v ∈ U ∧ c ∈ L v) =
        (G.neighborFinset u).filter (fun v => φ v = none ∧ c ∈ availList G φ v) := by
      ext v; simp [U, L]
    rw [hEq]
    by_contra hgt
    push Not at hgt
    exact hng ⟨hnone, Or.inr ⟨c, hc, hgt⟩⟩
  obtain ⟨f, hfL, hfadj⟩ := list_color_of_small_deg G U L hk hℓ hL hdeg
  let col : Fin n → Fin k := fun u =>
    match φ u with
    | some c => c
    | none => f u
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv
  cases hφu : φ u with
  | none =>
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφu⟩
    cases hφv : φ v with
    | none =>
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφv⟩
      simpa [col, hφu, hφv] using hfadj u huU v hvU huv
    | some cv =>
      simp only [col, hφu, hφv]
      have hfu := (Finset.mem_filter.mp (hfL u huU)).2 v ((G.mem_neighborFinset _ _).mpr huv)
      intro heq
      rw [heq] at hfu
      exact hfu hφv
  | some cu =>
    cases hφv : φ v with
    | none =>
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφv⟩
      simp only [col, hφu, hφv]
      have hfv := (Finset.mem_filter.mp (hfL v hvU)).2 u ((G.mem_neighborFinset _ _).mpr huv.symm)
      intro heq
      rw [← heq] at hfv
      exact hfv hφu
    | some cv =>
      simp only [col, hφu, hφv]
      intro heq
      rw [← heq] at hφv
      exact hprop u v huv cu hφu hφv

end PartialColoringDefs

/-! ### Balls of radius 1, 2, 3 and locality of `badEvent` -/

section BallsAndLocality

def ball1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : Finset (Fin n) :=
  insert u (G.neighborFinset u)

def ball2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : Finset (Fin n) :=
  ball1 G u ∪ (G.neighborFinset u).biUnion (fun v => G.neighborFinset v)

def ball3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : Finset (Fin n) :=
  ball2 G u ∪ ((G.neighborFinset u).biUnion (fun v => G.neighborFinset v)).biUnion
    (fun v => G.neighborFinset v)

lemma self_mem_ball3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    u ∈ ball3 G u := by
  simp [ball3, ball2, ball1]

lemma card_ball3_le {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, (G.neighborFinset v).card ≤ d) (hd2 : 2 ≤ d) (u : Fin n) :
    (ball3 G u).card ≤ 2 * d ^ 3 := by
  have hb1 : (ball1 G u).card ≤ 1 + d := by
    have h1 : (ball1 G u).card ≤ (G.neighborFinset u).card + 1 :=
      Finset.card_insert_le u (G.neighborFinset u)
    have h2 : (G.neighborFinset u).card ≤ d := hd u
    omega
  have hn2 : ((G.neighborFinset u).biUnion (fun v => G.neighborFinset v)).card ≤ d ^ 2 := by
    calc ((G.neighborFinset u).biUnion (fun v => G.neighborFinset v)).card
        ≤ ∑ v ∈ G.neighborFinset u, (G.neighborFinset v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ G.neighborFinset u, d := Finset.sum_le_sum fun v _ => hd v
      _ = (G.neighborFinset u).card * d := by simp
      _ ≤ d * d := Nat.mul_le_mul_right d (hd u)
      _ = d ^ 2 := by ring
  have hb2 : (ball2 G u).card ≤ 1 + d + d ^ 2 := by
    calc (ball2 G u).card ≤ (ball1 G u).card +
          ((G.neighborFinset u).biUnion (fun v => G.neighborFinset v)).card :=
          Finset.card_union_le _ _
      _ ≤ (1 + d) + d ^ 2 := Nat.add_le_add hb1 hn2
  have hn3 : (((G.neighborFinset u).biUnion (fun v => G.neighborFinset v)).biUnion
      (fun v => G.neighborFinset v)).card ≤ d ^ 3 := by
    calc (((G.neighborFinset u).biUnion (fun v => G.neighborFinset v)).biUnion
          (fun v => G.neighborFinset v)).card
        ≤ ∑ v ∈ (G.neighborFinset u).biUnion (fun v => G.neighborFinset v),
            (G.neighborFinset v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ (G.neighborFinset u).biUnion (fun v => G.neighborFinset v), d :=
          Finset.sum_le_sum fun v _ => hd v
      _ = ((G.neighborFinset u).biUnion (fun v => G.neighborFinset v)).card * d := by simp
      _ ≤ d ^ 2 * d := Nat.mul_le_mul_right d hn2
      _ = d ^ 3 := by ring
  have hsum : (ball3 G u).card ≤ 1 + d + d ^ 2 + d ^ 3 := by
    calc (ball3 G u).card
        ≤ (ball2 G u).card +
          (((G.neighborFinset u).biUnion (fun v => G.neighborFinset v)).biUnion
            (fun v => G.neighborFinset v)).card := Finset.card_union_le _ _
      _ ≤ (1 + d + d ^ 2) + d ^ 3 := Nat.add_le_add hb2 hn3
  have hd_cube : 1 + d + d ^ 2 ≤ d ^ 3 := by
    nlinarith
  omega

/-- If `v ∉ ball3 G u`, then no vertex of `ball2 G v` lies in `G.neighborFinset u`. -/
lemma not_mem_neighbor_of_not_mem_ball3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v w : Fin n} (hv : v ∉ ball3 G u) (hw : w ∈ ball2 G v) :
    w ∉ G.neighborFinset u := by
  intro hwu
  apply hv
  have huw : G.Adj u w := (G.mem_neighborFinset _ _).mp hwu
  simp only [ball2, ball1, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset] at hw
  simp only [ball3, ball2, ball1, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset]
  rcases hw with (rfl | hvw) | ⟨x, hvx, hxw⟩
  · exact Or.inl (Or.inl (Or.inr huw))
  · exact Or.inl (Or.inr ⟨w, huw, hvw.symm⟩)
  · exact Or.inr ⟨x, ⟨w, huw, hxw.symm⟩, hvx.symm⟩

/-- `badEvent G ℓ v φ` depends only on the values of `φ` on `ball2 G v`. -/
lemma badEvent_congr_ball2 {n k ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v : Fin n} {φ ψ : Fin n → Option (Fin k)}
    (h : ∀ w ∈ ball2 G v, φ w = ψ w) :
    badEvent G ℓ v φ ↔ badEvent G ℓ v ψ := by
  have hv_mem : v ∈ ball2 G v := by simp [ball2, ball1]
  have hN_mem : ∀ w ∈ G.neighborFinset v, w ∈ ball2 G v := fun w hw => by
    simp [ball2, ball1, hw]
  have hN2_mem : ∀ w ∈ G.neighborFinset v, ∀ z ∈ G.neighborFinset w, z ∈ ball2 G v :=
    fun w hw z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hz⟩)
  have hav_v : availList G φ v = availList G ψ v := by
    ext c
    simp only [availList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hc w hw
    · rw [← h w (hN_mem w hw)]; exact hc w hw
    · rw [h w (hN_mem w hw)]; exact hc w hw
  have hav_w : ∀ w ∈ G.neighborFinset v, availList G φ w = availList G ψ w := by
    intro w hw
    ext c
    simp only [availList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hc z hz
    · rw [← h z (hN2_mem w hw z hz)]; exact hc z hz
    · rw [h z (hN2_mem w hw z hz)]; exact hc z hz
  have hcdeg : ∀ c, colorDeg G φ v c = colorDeg G ψ v c := by
    intro c
    unfold colorDeg
    congr 1
    apply Finset.filter_congr
    intro w hw
    rw [h w (hN_mem w hw), hav_w w hw]
  unfold badEvent
  rw [h v hv_mem, hav_v]
  simp_rw [hcdeg]

end BallsAndLocality

/-! ### Negative correlation of missed colors on a product space -/

section NegCorr

/-- One-coordinate step: erasing `some c₀` from `S v₀` can only increase the probability
of hitting all colors in `Y` (when `c₀ ∉ Y`). -/
private lemma prob_erase_step {n k : ℕ} (N : Finset (Fin n)) (v₀ : Fin n) (c₀ : Fin k)
    (S S' : Fin n → Finset (Option (Fin k)))
    (hS' : S' = Function.update S v₀ ((S v₀).erase (some c₀)))
    (hnone0 : none ∈ S v₀)
    [hSne : ∀ v, Nonempty {x : Option (Fin k) // x ∈ S v}]
    [_hSne' : ∀ v, Nonempty {x : Option (Fin k) // x ∈ S' v}]
    (Y : Finset (Fin k)) (hc₀Y : c₀ ∉ Y) (hc₀S : some c₀ ∈ S v₀) :
    prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y) ≤
      prob (fun ω : (∀ v : Fin n, {x // x ∈ S' v}) =>
        ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y) := by
  let Rest := ∀ v : {v : Fin n // v ≠ v₀}, {x : Option (Fin k) // x ∈ S v.val}
  have : Nonempty Rest := ⟨fun v => Classical.arbitrary _⟩
  let hitR : Option (Fin k) → Rest → Prop := fun x r =>
    ∀ y ∈ Y, (v₀ ∈ N ∧ x = some y) ∨ ∃ v : {v : Fin n // v ≠ v₀}, v.val ∈ N ∧ (r v).val = some y
  have hS'_ne : ∀ v : Fin n, v ≠ v₀ → S' v = S v := fun v hv => by
    have := congrFun hS' v
    rwa [Function.update_of_ne hv] at this
  -- Equivalence splitting coordinate v₀ from the rest for S and S'
  let splitS : (∀ v : Fin n, {x // x ∈ S v}) ≃ {x // x ∈ S v₀} × Rest :=
    { toFun := fun ω => (ω v₀, fun v => ω v.val)
      invFun := fun p v => if hv : v = v₀ then hv ▸ p.1 else p.2 ⟨v, hv⟩
      left_inv := fun ω => by
        funext v
        by_cases hv : v = v₀
        · subst hv; simp
        · simp [hv]
      right_inv := fun ⟨x, r⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨v, hv⟩
          simp [hv] }
  let splitS' : (∀ v : Fin n, {x // x ∈ S' v}) ≃ {x // x ∈ S' v₀} × Rest :=
    { toFun := fun ω =>
        (ω v₀, fun v => ⟨(ω v.val).val, (hS'_ne v.val v.property) ▸ (ω v.val).property⟩)
      invFun := fun p v =>
        if hv : v = v₀ then hv ▸ p.1
        else ⟨(p.2 ⟨v, hv⟩).val, (hS'_ne v hv).symm ▸ (p.2 ⟨v, hv⟩).property⟩
      left_inv := fun ω => by
        funext v
        by_cases hv : v = v₀
        · subst hv; simp
        · apply Subtype.ext; simp [hv]
      right_inv := fun ⟨x, r⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨v, hv⟩
          apply Subtype.ext; simp [hv] }
  have hhitS : ∀ ω : (∀ v : Fin n, {x // x ∈ S v}),
      (∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y) ↔ hitR (splitS ω).1.val (splitS ω).2 := by
    intro ω
    simp only [hitR, splitS, Equiv.coe_fn_mk]
    constructor <;> intro h y hy
    · obtain ⟨v, hvN, hv⟩ := h y hy
      by_cases hvv : v = v₀
      · subst hvv; exact Or.inl ⟨hvN, hv⟩
      · exact Or.inr ⟨⟨v, hvv⟩, hvN, hv⟩
    · rcases h y hy with ⟨hvN, hx⟩ | ⟨⟨v, _⟩, hvN, hv⟩
      · exact ⟨v₀, hvN, hx⟩
      · exact ⟨v, hvN, hv⟩
  have hhitS' : ∀ ω : (∀ v : Fin n, {x // x ∈ S' v}),
      (∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y) ↔ hitR (splitS' ω).1.val (splitS' ω).2 := by
    intro ω
    simp only [hitR, splitS', Equiv.coe_fn_mk]
    constructor <;> intro h y hy
    · obtain ⟨v, hvN, hv⟩ := h y hy
      by_cases hvv : v = v₀
      · subst hvv; exact Or.inl ⟨hvN, hv⟩
      · exact Or.inr ⟨⟨v, hvv⟩, hvN, hv⟩
    · rcases h y hy with ⟨hvN, hx⟩ | ⟨⟨v, _⟩, hvN, hv⟩
      · exact ⟨v₀, hvN, hx⟩
      · exact ⟨v, hvN, hv⟩
  -- Express both probabilities as sums over Rest × S v₀ (resp. S' v₀)
  have hcardS : (Finset.univ.filter (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
      ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y)).card =
      ∑ r : Rest, ∑ x ∈ S v₀, if hitR x r then 1 else 0 := by
    have h1 : (Finset.univ.filter (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y)).card =
        (Finset.univ.filter (fun p : {x // x ∈ S v₀} × Rest => hitR p.1.val p.2)).card := by
      refine Finset.card_bij (fun ω _ => splitS ω) ?_ ?_ ?_
      · intro ω hω; simp [(hhitS ω).mp (Finset.mem_filter.mp hω).2]
      · intro ω1 _ ω2 _ h; exact splitS.injective h
      · intro p hp
        refine ⟨splitS.symm p, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact (hhitS (splitS.symm p)).mpr (by simpa using hp)
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro r _
    exact Finset.sum_coe_sort (S v₀) (fun x => if hitR x r then 1 else 0)
  have hcardS' : (Finset.univ.filter (fun ω : (∀ v : Fin n, {x // x ∈ S' v}) =>
      ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y)).card =
      ∑ r : Rest, ∑ x ∈ (S v₀).erase (some c₀), if hitR x r then 1 else 0 := by
    have h1 : (Finset.univ.filter (fun ω : (∀ v : Fin n, {x // x ∈ S' v}) =>
        ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y)).card =
        (Finset.univ.filter (fun p : {x // x ∈ S' v₀} × Rest => hitR p.1.val p.2)).card := by
      refine Finset.card_bij (fun ω _ => splitS' ω) ?_ ?_ ?_
      · intro ω hω; simp [(hhitS' ω).mp (Finset.mem_filter.mp hω).2]
      · intro ω1 _ ω2 _ h; exact splitS'.injective h
      · intro p hp
        refine ⟨splitS'.symm p, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact (hhitS' (splitS'.symm p)).mpr (by simpa using hp)
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro r _
    have hS'v0 : S' v₀ = (S v₀).erase (some c₀) := by rw [hS', Function.update_self]
    rw [Finset.sum_coe_sort (S' v₀) (fun x => if hitR x r then 1 else 0), hS'v0]
  -- Core monotonicity: for every r and every x, hitR (some c₀) r → hitR x r
  have hmono_r : ∀ (r : Rest) (x : Option (Fin k)), hitR (some c₀) r → hitR x r := by
    intro r x h y hy
    rcases h y hy with ⟨_, heq⟩ | hrest
    · exfalso
      have : c₀ = y := Option.some.inj heq
      exact hc₀Y (this ▸ hy)
    · exact Or.inr hrest
  let m := ((S v₀).erase (some c₀)).card
  have hm_pos : 0 < m := by
    apply Finset.card_pos.mpr
    refine ⟨none, Finset.mem_erase.mpr ⟨by simp, hnone0⟩⟩
  have hSv0_card : (S v₀).card = m + 1 := by
    have := Finset.card_erase_add_one hc₀S
    omega
  have hS'v0_card : (S' v₀).card = m := by
    rw [hS', Function.update_self]
  have htotS : Fintype.card (∀ v : Fin n, {x // x ∈ S v}) = (m + 1) * Fintype.card Rest := by
    rw [Fintype.card_congr splitS, Fintype.card_prod, Fintype.card_coe, hSv0_card]
  have htotS' : Fintype.card (∀ v : Fin n, {x // x ∈ S' v}) = m * Fintype.card Rest := by
    rw [Fintype.card_congr splitS', Fintype.card_prod, Fintype.card_coe, hS'v0_card]
  -- Pointwise inequality for each r
  have hrow : ∀ r : Rest,
      m * (∑ x ∈ S v₀, if hitR x r then 1 else 0) ≤
        (m + 1) * (∑ x ∈ (S v₀).erase (some c₀), if hitR x r then 1 else 0) := by
    intro r
    have hsplit_sum : (∑ x ∈ S v₀, if hitR x r then 1 else 0) =
        (if hitR (some c₀) r then 1 else 0) +
        ∑ x ∈ (S v₀).erase (some c₀), if hitR x r then 1 else 0 := by
      rw [← Finset.add_sum_erase (S v₀) (fun x => if hitR x r then 1 else 0) hc₀S]
    rw [hsplit_sum]
    have hle : m * (if hitR (some c₀) r then 1 else 0) ≤
        ∑ x ∈ (S v₀).erase (some c₀), if hitR x r then 1 else 0 := by
      calc m * (if hitR (some c₀) r then 1 else 0)
          = ∑ _x ∈ (S v₀).erase (some c₀), (if hitR (some c₀) r then 1 else 0) := by
            simp [m]
        _ ≤ ∑ x ∈ (S v₀).erase (some c₀), (if hitR x r then 1 else 0) := by
            apply Finset.sum_le_sum
            intro x _
            by_cases h : hitR (some c₀) r
            · simp [h, hmono_r r x h]
            · simp [h]
    linarith
  have hsum_ineq : m * (∑ r : Rest, ∑ x ∈ S v₀, if hitR x r then 1 else 0) ≤
      (m + 1) * (∑ r : Rest, ∑ x ∈ (S v₀).erase (some c₀), if hitR x r then 1 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => hrow r
  rw [prob_eq_card_div, prob_eq_card_div, hcardS, hcardS', htotS, htotS']
  have hRpos : (0 : ℝ) < (Fintype.card Rest : ℝ) := card_pos_real
  have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm1posR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsumR : (m : ℝ) * ((∑ r : Rest, ∑ x ∈ S v₀, if hitR x r then 1 else 0 : ℕ) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) *
        ((∑ r : Rest, ∑ x ∈ (S v₀).erase (some c₀), if hitR x r then 1 else 0 : ℕ) : ℝ) := by
    exact_mod_cast hsum_ineq
  push_cast at hsumR ⊢
  nlinarith

/-- Erasing `some c₀` from `S v` for all `v ∈ T` increases the probability of hitting `Y`. -/
private lemma prob_erase_finset {n k : ℕ} (N : Finset (Fin n)) (T : Finset (Fin n))
    (c₀ : Fin k) (Y : Finset (Fin k)) (hc₀Y : c₀ ∉ Y)
    (S S' : Fin n → Finset (Option (Fin k)))
    (hS' : ∀ v, S' v = if v ∈ T then (S v).erase (some c₀) else S v)
    (hnone : ∀ v ∈ T, none ∈ S v)
    [hSne : ∀ v, Nonempty {x : Option (Fin k) // x ∈ S v}]
    [hSne' : ∀ v, Nonempty {x : Option (Fin k) // x ∈ S' v}] :
    prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y) ≤
      prob (fun ω : (∀ v : Fin n, {x // x ∈ S' v}) =>
        ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y) := by
  induction T using Finset.induction_on generalizing S S' with
  | empty =>
    have hEq : S' = S := by
      ext v x
      simp [hS' v]
    subst hEq
    exact le_rfl
  | insert a T ha ih =>
    let S1 : Fin n → Finset (Option (Fin k)) := fun v =>
      if v ∈ T then (S v).erase (some c₀) else S v
    have hnone_T : ∀ v ∈ T, none ∈ S v := fun v hv => hnone v (Finset.mem_insert_of_mem hv)
    have hnone1a : none ∈ S1 a := by
      simp only [S1, ha, ↓reduceIte]
      exact hnone a (Finset.mem_insert_self a T)
    have hSne1 : ∀ v, Nonempty {x : Option (Fin k) // x ∈ S1 v} := fun v => by
      by_cases hv : v ∈ T
      · exact ⟨⟨none, by simp only [S1, hv, ↓reduceIte, Finset.mem_erase]; exact ⟨by simp, hnone_T v hv⟩⟩⟩
      · simp only [S1, hv, ↓reduceIte]; exact hSne v
    have h1 := @ih S S1 (fun v => rfl) hnone_T hSne hSne1
    have hS'_eq : S' = Function.update S1 a ((S1 a).erase (some c₀)) := by
      ext v x
      rw [hS' v]
      by_cases hva : v = a
      · subst hva; simp [S1, ha]
      · simp [S1, hva]
    by_cases hc₀a : some c₀ ∈ S1 a
    · have h2 := @prob_erase_step n k N a c₀ S1 S' hS'_eq hnone1a hSne1 hSne' Y hc₀Y hc₀a
      exact le_trans h1 h2
    · have hS'_eq1 : S' = S1 := by
        rw [hS'_eq]
        ext v x
        by_cases hva : v = a
        · subst hva
          simp only [Function.update_self, Finset.erase_eq_of_notMem hc₀a]
        · simp [Function.update_of_ne hva]
      subst hS'_eq1
      exact h1

/-- Negative correlation of the events `∃ v ∈ N, (ω v).val = some y` (`y ∈ Y`) on a product space
where `none ∈ S v` for every vertex `v ∈ N`. -/
lemma neg_corr_hit {n k : ℕ} (N : Finset (Fin n))
    (S : Fin n → Finset (Option (Fin k)))
    (hnone : ∀ v ∈ N, none ∈ S v)
    [hS : ∀ v, Nonempty {x : Option (Fin k) // x ∈ S v}]
    (Y : Finset (Fin k)) :
    prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y) ≤
      ∏ y ∈ Y, prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        ∃ v ∈ N, (ω v).val = some y) := by
  induction Y using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have htr : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        ∀ y ∈ (∅ : Finset (Fin k)), ∃ v ∈ N, (ω v).val = some y) = 1 := by
      rw [prob_congr (Q := fun _ => True) (fun _ => by simp), prob_true]
    linarith
  | insert c₀ Y hc₀Y ih =>
    rw [Finset.prod_insert hc₀Y]
    let S' : Fin n → Finset (Option (Fin k)) := fun v =>
      if v ∈ N then (S v).erase (some c₀) else S v
    have hSne' : ∀ v, Nonempty {x : Option (Fin k) // x ∈ S' v} := fun v => by
      by_cases hv : v ∈ N
      · exact ⟨⟨none, by simp only [S', hv, ↓reduceIte, Finset.mem_erase]; exact ⟨by simp, hnone v hv⟩⟩⟩
      · simp only [S', hv, ↓reduceIte]; exact hS v
    have herase := @prob_erase_finset n k N N c₀ Y hc₀Y S S' (fun _ => rfl) hnone hS hSne'
    let P_hitY : (∀ v : Fin n, {x // x ∈ S v}) → Prop :=
      fun ω => ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y
    let P_hitc : (∀ v : Fin n, {x // x ∈ S v}) → Prop :=
      fun ω => ∃ v ∈ N, (ω v).val = some c₀
    have hcard_no : (Finset.univ.filter (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ¬ P_hitc ω)).card =
        Fintype.card (∀ v : Fin n, {x // x ∈ S' v}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun ω hω v => ⟨(ω v).val, by
          have hnc : ∀ w ∈ N, (ω w).val ≠ some c₀ := by
            have := (Finset.mem_filter.mp hω).2
            simpa [P_hitc] using this
          by_cases hv : v ∈ N
          · simp only [S', hv, ↓reduceIte, Finset.mem_erase]
            exact ⟨hnc v hv, (ω v).property⟩
          · simp only [S', hv, ↓reduceIte]
            exact (ω v).property⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω1 _ ω2 _ h
        funext v
        have hv := congrArg Subtype.val (congrFun h v)
        exact Subtype.ext hv
      · intro ω' _
        refine ⟨fun v => ⟨(ω' v).val, by
          have hv := (ω' v).property
          by_cases hN : v ∈ N
          · simp only [S', hN, ↓reduceIte, Finset.mem_erase] at hv; exact hv.2
          · simp only [S', hN, ↓reduceIte] at hv; exact hv⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_hitc]
          push Not
          intro v hvN
          have hv := (ω' v).property
          simp only [S', hvN, ↓reduceIte, Finset.mem_erase] at hv
          exact hv.1
        · funext v; rfl
    have hcard_both : (Finset.univ.filter (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        P_hitY ω ∧ ¬ P_hitc ω)).card =
        (Finset.univ.filter (fun ω' : (∀ v : Fin n, {x // x ∈ S' v}) =>
          ∀ y ∈ Y, ∃ v ∈ N, (ω' v).val = some y)).card := by
      refine Finset.card_bij
        (fun ω hω v => ⟨(ω v).val, by
          have hnc : ∀ w ∈ N, (ω w).val ≠ some c₀ := by
            have := (Finset.mem_filter.mp hω).2.2
            simpa [P_hitc] using this
          by_cases hv : v ∈ N
          · simp only [S', hv, ↓reduceIte, Finset.mem_erase]
            exact ⟨hnc v hv, (ω v).property⟩
          · simp only [S', hv, ↓reduceIte]
            exact (ω v).property⟩) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact hω.1
      · intro ω1 _ ω2 _ h
        funext v
        have hv := congrArg Subtype.val (congrFun h v)
        exact Subtype.ext hv
      · intro ω' hω'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω'
        refine ⟨fun v => ⟨(ω' v).val, by
          have hv := (ω' v).property
          by_cases hN : v ∈ N
          · simp only [S', hN, ↓reduceIte, Finset.mem_erase] at hv; exact hv.2
          · simp only [S', hN, ↓reduceIte] at hv; exact hv⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_hitY, P_hitc]
          refine ⟨hω', ?_⟩
          push Not
          intro v hvN
          have hv := (ω' v).property
          simp only [S', hvN, ↓reduceIte, Finset.mem_erase] at hv
          exact hv.1
        · funext v; rfl
    have hprod_eq : prob (fun ω : (∀ v : Fin n, {x // x ∈ S' v}) =>
          ∀ y ∈ Y, ∃ v ∈ N, (ω v).val = some y) *
        prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ¬ P_hitc ω) =
        prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => P_hitY ω ∧ ¬ P_hitc ω) := by
      rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, hcard_no, hcard_both]
      have hpos' : (Fintype.card (∀ v : Fin n, {x // x ∈ S' v}) : ℝ) ≠ 0 :=
        ne_of_gt (@card_pos_real _ _ ⟨fun v => (hSne' v).some⟩)
      field_simp [hpos']
    have hge : prob P_hitY * prob (fun ω => ¬ P_hitc ω) ≤
        prob (fun ω => P_hitY ω ∧ ¬ P_hitc ω) := by
      rw [← hprod_eq]
      exact mul_le_mul_of_nonneg_right herase (prob_nonneg _)
    have hsplit := prob_and_add_prob_and_not P_hitc P_hitY
    have hcompl := prob_compl P_hitc
    have hle_and : prob (fun ω => P_hitc ω ∧ P_hitY ω) ≤ prob P_hitc * prob P_hitY := by
      have h1 : prob (fun ω => ¬ P_hitc ω ∧ P_hitY ω) =
          prob (fun ω => P_hitY ω ∧ ¬ P_hitc ω) :=
        prob_congr (fun _ => and_comm)
      rw [h1] at hsplit
      rw [hcompl] at hge
      nlinarith
    have hEq_ins : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
          ∀ y ∈ insert c₀ Y, ∃ v ∈ N, (ω v).val = some y) =
        prob (fun ω => P_hitc ω ∧ P_hitY ω) :=
      prob_congr (fun ω => by simp [P_hitc, P_hitY])
    rw [hEq_ins]
    exact le_trans hle_and (mul_le_mul_of_nonneg_left ih (prob_nonneg P_hitc))

end NegCorr

/-! ### Conditional probability bound on a single vertex `u` -/

section CondBound

/-- Elementary inequality `exp(-1/a) ≤ 1 - 1/(a+1)` for `a > 0`. -/
lemma exp_neg_inv_le_one_sub {a : ℝ} (ha : 0 < a) :
    Real.exp (-1 / a) ≤ 1 - 1 / (a + 1) := by
  have ha1 : 0 < a + 1 := by linarith
  have h1 : 1 - 1 / (a + 1) = (1 + 1 / a)⁻¹ := by
    field_simp [ne_of_gt ha, ne_of_gt ha1]
    ring
  rw [h1, neg_div, Real.exp_neg]
  have hle : 1 + 1 / a ≤ Real.exp (1 / a) := by linarith [Real.add_one_le_exp (1 / a)]
  exact inv_anti₀ (by positivity) hle

/-- Elementary inequality `1 - 1/(a+1) ≤ exp(-1/(a+1))` for `a : ℝ`. -/
lemma one_sub_le_exp_neg (a : ℝ) :
    1 - 1 / (a + 1) ≤ Real.exp (-1 / (a + 1)) := by
  have h := Real.add_one_le_exp (-1 / (a + 1))
  have hneg : -1 / (a + 1) = -(1 / (a + 1)) := by ring
  linarith

/-- Conditional bad-event bound (Bernshteyn Lemma 3.4) for a fixed vertex `u` and fixed
outside partial coloring `J` with `J = none` on `N_G(u)`, on `∏ S_J`. -/
lemma cond_bad_prob_le {n d k ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, (G.neighborFinset v).card ≤ d)
    (u : Fin n) (J : Fin n → Option (Fin k))
    (S : Fin n → Finset (Option (Fin k)))
    (hnone : ∀ v ∈ G.neighborFinset u, none ∈ S v)
    (hSN : ∀ v ∈ G.neighborFinset u, S v = insert none ((availList G J v).image some))
    (hS_out : ∀ v ∉ G.neighborFinset u, S v = {J v})
    (hJN : ∀ w ∈ G.neighborFinset u, J w = none)
    [hSne : ∀ v, Nonempty {x : Option (Fin k) // x ∈ S v}]
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hk_small : (k : ℝ) ≤ (d : ℝ) / 16)
    (hmean : 2 * (ℓ : ℝ) ≤ (k : ℝ) * Real.exp (-(d : ℝ) / (k : ℝ)))
    (hlog : 4 * Real.log (d : ℝ) ≤ (ℓ : ℝ) / 32) :
    prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        badEvent G ℓ u (fun v => (ω v).val)) ≤
      ((d : ℝ) ^ 3)⁻¹ / 8 := by
  let N := G.neighborFinset u
  let L_J : Fin n → Finset (Fin k) := availList G J
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd16 : (16 : ℝ) ≤ (d : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hexp : Real.exp (-(ℓ : ℝ) / 16) ≤ ((d : ℝ) ^ 4)⁻¹ := by
    calc Real.exp (-(ℓ : ℝ) / 16)
        ≤ Real.exp (-(4 * Real.log (d : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
          linarith
      _ = ((d : ℝ) ^ 4)⁻¹ := by
          rw [Real.exp_neg]
          have h4 : (4 : ℝ) * Real.log (d : ℝ) = ((4 : ℕ) : ℝ) * Real.log (d : ℝ) := by norm_num
          rw [h4, Real.exp_nat_mul, Real.exp_log hd_pos]
  -- For each color c, define Ntilde c = {v ∈ N | c ∈ L_J v}
  let Ntilde : Fin k → Finset (Fin n) := fun c => N.filter (fun v => c ∈ L_J v)
  -- Exact probability that c is available at u under ω
  have hprob_avail : ∀ c : Fin k,
      prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
          c ∈ availList G (fun v => (ω v).val) u) =
        ∏ v ∈ Ntilde c, (1 - 1 / (((L_J v).card : ℝ) + 1)) := by
    intro c
    let Q : ∀ v : Fin n, {x : Option (Fin k) // x ∈ S v} → Prop := fun _ x => x.val ≠ some c
    have hpi := prob_pi_forall (α := Fin n) (β := fun v => {x // x ∈ S v}) (Ntilde c) Q
    have hEq : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
          c ∈ availList G (fun v => (ω v).val) u) =
        ∏ a ∈ Ntilde c, (((Finset.univ.filter (Q a)).card : ℝ) /
          (Fintype.card {x // x ∈ S a} : ℝ)) := by
      rw [← hpi]
      apply prob_congr
      intro ω
      simp only [availList, Finset.mem_filter, Finset.mem_univ, true_and, Ntilde, Q]
      constructor
      · intro h v hv; exact h v hv.1
      · intro h v hvN
        by_cases hcL : c ∈ L_J v
        · exact h v ⟨hvN, hcL⟩
        · intro heq
          have hmem := (ω v).property
          rw [heq] at hmem
          rw [hSN v hvN] at hmem
          simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or] at hmem
          obtain ⟨c', hc', hcc'⟩ := hmem
          exact hcL (Option.some.inj hcc' ▸ hc')
    rw [hEq]
    apply Finset.prod_congr rfl
    intro v hv
    have hvN : v ∈ N := (Finset.mem_filter.mp hv).1
    have hcL : c ∈ L_J v := (Finset.mem_filter.mp hv).2
    have hcardS : Fintype.card {x : Option (Fin k) // x ∈ S v} = (L_J v).card + 1 := by
      rw [Fintype.card_coe, hSN v hvN, Finset.card_insert_of_notMem,
          Finset.card_image_of_injective _ (Option.some_injective (Fin k))]
      simp
    have hmem_c : some c ∈ S v := by
      rw [hSN v hvN]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hcL, rfl⟩)
    have hcardQ : (Finset.univ.filter (Q v)).card = (L_J v).card := by
      have hcompl_card : (Finset.univ.filter (Q v)).card +
          (Finset.univ.filter (fun x : {x // x ∈ S v} => ¬ Q v x)).card =
          Fintype.card {x // x ∈ S v} := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : Finset.univ.filter (Q v) ∪ Finset.univ.filter (fun x => ¬ Q v x) =
              Finset.univ := by ext x; by_cases h : Q v x <;> simp [h]
          rw [hun, Finset.card_univ]
        · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
      have hone : (Finset.univ.filter (fun x : {x // x ∈ S v} => ¬ Q v x)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨some c, hmem_c⟩, ?_⟩
        ext ⟨x, hx⟩
        simp [Q]
      omega
    rw [hcardQ, hcardS]
    push_cast
    have hpos : (0 : ℝ) < ((L_J v).card : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hpos]
    ring
  -- Part (a): prob (|availList| < ℓ) ≤ d^{-3} / 16
  have hpartA : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
      (availList G (fun v => (ω v).val) u).card < ℓ) ≤ ((d : ℝ) ^ 3)⁻¹ / 16 := by
    let P : Fin k → (∀ v : Fin n, {x // x ∈ S v}) → Prop :=
      fun c ω => c ∈ availList G (fun v => (ω v).val) u
    -- Lower bound ∑_c prob (P c) ≥ 2 * ℓ
    have hsum_ge : 2 * (ℓ : ℝ) ≤ ∑ c : Fin k, prob (P c) := by
      let x : Fin k → ℝ := fun c => - ∑ v ∈ Ntilde c, (1 : ℝ) / ((L_J v).card : ℝ)
      have hterm : ∀ c : Fin k, Real.exp (x c) ≤ prob (P c) := by
        intro c
        rw [hprob_avail c]
        dsimp [x]
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        apply Finset.prod_le_prod
        · intro v _; exact le_of_lt (Real.exp_pos _)
        · intro v hv
          have hcL : c ∈ L_J v := (Finset.mem_filter.mp hv).2
          have hposL : (0 : ℝ) < ((L_J v).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨c, hcL⟩
          have h := exp_neg_inv_le_one_sub hposL
          simpa [neg_div] using h
      have hsum_x : -(d : ℝ) ≤ ∑ c : Fin k, x c := by
        have hpos_sum : ∑ c : Fin k, ∑ v ∈ Ntilde c, (1 : ℝ) / ((L_J v).card : ℝ) ≤ (d : ℝ) := by
          have hswap : ∑ c : Fin k, ∑ v ∈ Ntilde c, (1 : ℝ) / ((L_J v).card : ℝ) =
              ∑ v ∈ N, ∑ c ∈ L_J v, (1 : ℝ) / ((L_J v).card : ℝ) := by
            have h1 : ∀ c : Fin k,
                ∑ v ∈ Ntilde c, (1 : ℝ) / ((L_J v).card : ℝ) =
                ∑ v ∈ N, if c ∈ L_J v then (1 : ℝ) / ((L_J v).card : ℝ) else 0 := by
              intro c; rw [← Finset.sum_filter]
            simp_rw [h1]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro v _
            rw [← Finset.sum_filter]
            congr 1
            ext c; simp
          rw [hswap]
          calc ∑ v ∈ N, ∑ _c ∈ L_J v, (1 : ℝ) / ((L_J v).card : ℝ)
              ≤ ∑ _v ∈ N, (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro v _
                by_cases h0 : (L_J v).card = 0
                · simp [Finset.card_eq_zero.mp h0]
                · rw [Finset.sum_const, nsmul_eq_mul]
                  have hne : ((L_J v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
                  field_simp [hne]
                  exact le_rfl
            _ = (N.card : ℝ) := by simp
            _ ≤ (d : ℝ) := by exact_mod_cast hd u
        dsimp [x]
        rw [Finset.sum_neg_distrib]
        linarith
      -- 3-line Jensen for exp via `exp(x_c) ≥ exp(m) * (1 + (x_c - m))`
      let m : ℝ := -(d : ℝ) / (k : ℝ)
      have hjensen : (k : ℝ) * Real.exp m ≤ ∑ c : Fin k, Real.exp (x c) := by
        have hpt : ∀ c : Fin k, Real.exp m * (1 + (x c - m)) ≤ Real.exp (x c) := by
          intro c
          calc Real.exp m * (1 + (x c - m))
              ≤ Real.exp m * Real.exp (x c - m) :=
                mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x c - m)])
                  (le_of_lt (Real.exp_pos m))
            _ = Real.exp (x c) := by rw [← Real.exp_add]; congr 1; ring
        calc (k : ℝ) * Real.exp m
            = Real.exp m * (k : ℝ) := mul_comm _ _
          _ ≤ Real.exp m * ((k : ℝ) + ((∑ c : Fin k, x c) - (k : ℝ) * m)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos m))
              have hkm : (k : ℝ) * m = -(d : ℝ) := by dsimp [m]; field_simp [ne_of_gt hk_pos]
              linarith
          _ = Real.exp m * ∑ c : Fin k, (1 + (x c - m)) := by
              congr 1
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp [nsmul_eq_mul]
          _ = ∑ c : Fin k, Real.exp m * (1 + (x c - m)) := Finset.mul_sum _ _ _
          _ ≤ ∑ c : Fin k, Real.exp (x c) := Finset.sum_le_sum fun c _ => hpt c
      exact le_trans hmean (le_trans hjensen (Finset.sum_le_sum fun c _ => hterm c))
    -- Negative correlation of ¬ P c
    have hnc : ∀ Y : Finset (Fin k),
        prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ∀ c ∈ Y, ¬ P c ω) ≤
          ∏ c ∈ Y, prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ¬ P c ω) := by
      intro Y
      have h1 : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ∀ c ∈ Y, ¬ P c ω) =
          prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ∀ c ∈ Y, ∃ v ∈ N, (ω v).val = some c) := by
        apply prob_congr
        intro ω
        simp only [P, availList, Finset.mem_filter, Finset.mem_univ, true_and, N]
        push Not
        rfl
      have h2 : ∏ c ∈ Y, prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ¬ P c ω) =
          ∏ c ∈ Y, prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ∃ v ∈ N, (ω v).val = some c) := by
        apply Finset.prod_congr rfl
        intro c _
        apply prob_congr
        intro ω
        simp only [P, availList, Finset.mem_filter, Finset.mem_univ, true_and, N]
        push Not
        rfl
      rw [h1, h2]
      exact neg_corr_hit N S hnone Y
    have hch := chernoff_lower_half P hnc hsum_ge (by positivity)
    have hmono : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
          (availList G (fun v => (ω v).val) u).card < ℓ) ≤
        prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
          ((Finset.univ.filter (fun c => P c ω)).card : ℝ) ≤ (2 * (ℓ : ℝ)) / 2) := by
      apply prob_mono
      intro ω hω
      have hEq : (Finset.univ.filter (fun c => P c ω)) = availList G (fun v => (ω v).val) u := by
        ext c; simp [P]
      rw [hEq]
      have hlt : ((availList G (fun v => (ω v).val) u).card : ℝ) < (ℓ : ℝ) := by exact_mod_cast hω
      linarith
    have htail : Real.exp (-(2 * (ℓ : ℝ)) / 8) ≤ ((d : ℝ) ^ 3)⁻¹ / 16 := by
      have h1 : Real.exp (-(2 * (ℓ : ℝ)) / 8) ≤ Real.exp (-(ℓ : ℝ) / 16) := by
        apply Real.exp_le_exp.mpr
        have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
        linarith
      have h2 : ((d : ℝ) ^ 4)⁻¹ ≤ ((d : ℝ) ^ 3)⁻¹ / 16 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
        have hpos3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
        have hpos4 : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
        rw [inv_mul_eq_div, div_le_iff₀ hpos4, inv_mul_eq_div, le_div_iff₀ hpos3]
        have : (d : ℝ) ^ 4 = (d : ℝ) ^ 3 * (d : ℝ) := by ring
        nlinarith
      exact le_trans (le_trans h1 hexp) h2
    exact le_trans (le_trans hmono hch) htail
  -- Part (b): prob (∃ c ∈ availList, ℓ / 8 < colorDeg c) ≤ d^{-3} / 16
  have hpartB : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
      ∃ c ∈ availList G (fun v => (ω v).val) u,
        ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) ≤ ((d : ℝ) ^ 3)⁻¹ / 16 := by
    have hunion : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
          ∃ c ∈ availList G (fun v => (ω v).val) u,
            ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) ≤
        ∑ c : Fin k, prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
          c ∈ availList G (fun v => (ω v).val) u ∧
            ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) := by
      have hEq : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
            ∃ c ∈ availList G (fun v => (ω v).val) u,
              ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) =
          prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
            ∃ c ∈ (Finset.univ : Finset (Fin k)),
              c ∈ availList G (fun v => (ω v).val) u ∧
                ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) := by
        exact prob_congr (fun _ => by simp)
      rw [hEq]
      exact prob_exists_le Finset.univ _
    have hper_c : ∀ c : Fin k,
        prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
          c ∈ availList G (fun v => (ω v).val) u ∧
            ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) ≤ ((d : ℝ) ^ 4)⁻¹ := by
      intro c
      let Sc : ℝ := ∑ v ∈ Ntilde c, (1 : ℝ) / (((L_J v).card : ℝ) + 1)
      by_cases hSc : 4 * Real.log (d : ℝ) < Sc
      · -- Case 1: probability that c stays available is already ≤ d^{-4}
        calc prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
              c ∈ availList G (fun v => (ω v).val) u ∧
                ℓ / 8 < colorDeg G (fun v => (ω v).val) u c)
            ≤ prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
                c ∈ availList G (fun v => (ω v).val) u) := prob_mono (fun _ h => h.1)
          _ = ∏ v ∈ Ntilde c, (1 - 1 / (((L_J v).card : ℝ) + 1)) := hprob_avail c
          _ ≤ ∏ v ∈ Ntilde c, Real.exp (-1 / (((L_J v).card : ℝ) + 1)) := by
              apply Finset.prod_le_prod
              · intro v _
                have hpos : (1 : ℝ) ≤ ((L_J v).card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (L_J v).card]
                have : 1 / (((L_J v).card : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hpos (by linarith)
                linarith
              · intro v _
                exact one_sub_le_exp_neg _
          _ = Real.exp (-Sc) := by
              rw [← Real.exp_sum]
              congr 1
              dsimp [Sc]
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro v _; ring
          _ ≤ Real.exp (-(4 * Real.log (d : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = ((d : ℝ) ^ 4)⁻¹ := by
              have h4 : (4 : ℝ) * Real.log (d : ℝ) = ((4 : ℕ) : ℝ) * Real.log (d : ℝ) := by norm_num
              rw [Real.exp_neg, h4, Real.exp_nat_mul, Real.exp_log hd_pos]
      · -- Case 2: Sc ≤ 4 log d ≤ ℓ / 32; apply upper-tail Chernoff at t = 1
        push Not at hSc
        -- Define independent events Z_v := (ω v).val = none for v ∈ Ntilde c
        let Z : {v : Fin n // v ∈ Ntilde c} → (∀ v : Fin n, {x // x ∈ S v}) → Prop :=
          fun v ω => (ω v.val).val = none
        have hZ_prob : ∀ v : {v : Fin n // v ∈ Ntilde c},
            prob (Z v) = (1 : ℝ) / (((L_J v.val).card : ℝ) + 1) := by
          intro v
          have hvN : v.val ∈ N := (Finset.mem_filter.mp v.property).1
          have hpi := prob_pi_single (α := Fin n) (β := fun w => {x // x ∈ S w}) v.val
            (fun x => x.val = none)
          have hEq : prob (Z v) =
              ((Finset.univ.filter (fun x : {x // x ∈ S v.val} => x.val = none)).card : ℝ) /
                (Fintype.card {x // x ∈ S v.val} : ℝ) := hpi
          rw [hEq]
          have hone : (Finset.univ.filter (fun x : {x // x ∈ S v.val} => x.val = none)).card = 1 := by
            rw [Finset.card_eq_one]
            refine ⟨⟨none, hnone v.val hvN⟩, ?_⟩
            ext ⟨x, hx⟩; simp
          have hcardS : Fintype.card {x : Option (Fin k) // x ∈ S v.val} = (L_J v.val).card + 1 := by
            rw [Fintype.card_coe, hSN v.val hvN, Finset.card_insert_of_notMem,
                Finset.card_image_of_injective _ (Option.some_injective (Fin k))]
            simp
          rw [hone, hcardS]
          push_cast
          rfl
        have hZ_indep : ∀ T : Finset {v : Fin n // v ∈ Ntilde c},
            prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ∀ v ∈ T, Z v ω) ≤
              ∏ v ∈ T, prob (Z v) := by
          intro T
          let T' : Finset (Fin n) := T.map ⟨Subtype.val, Subtype.val_injective⟩
          let Q : ∀ w : Fin n, {x // x ∈ S w} → Prop := fun _ x => x.val = none
          have hpi := prob_pi_indep (α := Fin n) (β := fun w => {x // x ∈ S w}) T' Q
          have h1 : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) => ∀ v ∈ T, Z v ω) =
              ∏ w ∈ T', prob (fun ω : (∀ x : Fin n, {y // y ∈ S x}) => Q w (ω w)) := by
            rw [← hpi]
            apply prob_congr
            intro ω
            simp [Z, T', Q]
          rw [h1, Finset.prod_map]
          apply le_of_eq
          apply Finset.prod_congr rfl
          intro v _
          exact prob_congr (fun _ => Iff.rfl)
        -- For every ω, colorDeg G (fun v => (ω v).val) u c ≤ #{v ∈ Ntilde c | Z v ω}
        have hcdeg_le : ∀ ω : (∀ v : Fin n, {x // x ∈ S v}),
            colorDeg G (fun v => (ω v).val) u c ≤
              (Finset.univ.filter (fun v : {v : Fin n // v ∈ Ntilde c} => Z v ω)).card := by
          intro ω
          unfold colorDeg
          have hsub : (G.neighborFinset u).filter
                (fun v => (ω v).val = none ∧ c ∈ availList G (fun w => (ω w).val) v) ⊆
              (Ntilde c).filter (fun v => (ω v).val = none) := by
            intro v hv
            simp only [Finset.mem_filter] at hv ⊢
            refine ⟨Finset.mem_filter.mpr ⟨hv.1, ?_⟩, hv.2.1⟩
            simp only [L_J, availList, Finset.mem_filter, Finset.mem_univ, true_and]
            intro w hw
            by_cases hwN : w ∈ G.neighborFinset u
            · rw [hJN w hwN]; simp
            · have hωw : (ω w).val = J w := by
                have hmem : (ω w).val ∈ ({J w} : Finset (Option (Fin k))) :=
                  (hS_out w hwN) ▸ (ω w).property
                exact Finset.mem_singleton.mp hmem
              rw [← hωw]
              exact (Finset.mem_filter.mp hv.2.2).2 w hw
          have hcard_eq : ((Ntilde c).filter (fun v => (ω v).val = none)).card =
              (Finset.univ.filter (fun v : {v : Fin n // v ∈ Ntilde c} => Z v ω)).card := by
            refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
              exact (Finset.mem_filter.mp hv).2
            · intro v1 _ v2 _ h; exact congrArg Subtype.val h
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z] at hv
              exact ⟨v.val, Finset.mem_filter.mpr ⟨v.property, hv⟩, rfl⟩
          rw [← hcard_eq]
          exact Finset.card_le_card hsub
        have hsumZ : ∑ v : {v : Fin n // v ∈ Ntilde c}, prob (Z v) = Sc := by
          simp_rw [hZ_prob]
          exact Finset.sum_coe_sort (Ntilde c) (fun v => (1 : ℝ) / (((L_J v).card : ℝ) + 1))
        have hch := chernoff_upper_exp Z hZ_indep (t := (1 : ℝ)) (M := (ℓ : ℝ) / 8) (by norm_num)
        rw [hsumZ] at hch
        have hmono : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
              c ∈ availList G (fun v => (ω v).val) u ∧
                ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) ≤
            prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
              (ℓ : ℝ) / 8 ≤
                ((Finset.univ.filter (fun v : {v : Fin n // v ∈ Ntilde c} => Z v ω)).card : ℝ)) := by
          apply prob_mono
          intro ω hω
          have h1 : ℓ / 8 + 1 ≤ colorDeg G (fun v => (ω v).val) u c := hω.2
          have h2 : (ℓ : ℝ) / 8 ≤ ((ℓ / 8 + 1 : ℕ) : ℝ) := by
            have hmod : ℓ < 8 * (ℓ / 8 + 1) := by omega
            have hmodR : (ℓ : ℝ) < 8 * ((ℓ / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast hmod
            linarith
          have h3 : ((ℓ / 8 + 1 : ℕ) : ℝ) ≤
              ((Finset.univ.filter (fun v : {v : Fin n // v ∈ Ntilde c} => Z v ω)).card : ℝ) := by
            exact_mod_cast le_trans h1 (hcdeg_le ω)
          exact le_trans h2 h3
        have he_bound : Real.exp 1 - 1 ≤ 2 := by
          have := Real.exp_one_lt_d9
          linarith
        have hSc_nonneg : 0 ≤ Sc :=
          Finset.sum_nonneg fun v _ => by positivity
        have hexp_step : Real.exp ((Real.exp 1 - 1) * Sc - 1 * ((ℓ : ℝ) / 8)) ≤
            Real.exp (-(ℓ : ℝ) / 16) := by
          apply Real.exp_le_exp.mpr
          have hmul : (Real.exp 1 - 1) * Sc ≤ 2 * Sc :=
            mul_le_mul_of_nonneg_right he_bound hSc_nonneg
          linarith
        exact le_trans (le_trans hmono hch) (le_trans hexp_step hexp)
    calc prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
          ∃ c ∈ availList G (fun v => (ω v).val) u,
            ℓ / 8 < colorDeg G (fun v => (ω v).val) u c)
        ≤ ∑ c : Fin k, prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
            c ∈ availList G (fun v => (ω v).val) u ∧
              ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) := hunion
      _ ≤ ∑ _c : Fin k, ((d : ℝ) ^ 4)⁻¹ := Finset.sum_le_sum fun c _ => hper_c c
      _ = (k : ℝ) * ((d : ℝ) ^ 4)⁻¹ := by simp
      _ ≤ ((d : ℝ) / 16) * ((d : ℝ) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right hk_small (by positivity)
      _ = ((d : ℝ) ^ 3)⁻¹ / 16 := by
          have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
          field_simp [hdne]
  -- Combine Part (a) and Part (b)
  have hbad_le : prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        badEvent G ℓ u (fun v => (ω v).val)) ≤
      prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        (availList G (fun v => (ω v).val) u).card < ℓ) +
      prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
        ∃ c ∈ availList G (fun v => (ω v).val) u,
          ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) := by
    calc prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
            badEvent G ℓ u (fun v => (ω v).val))
        ≤ prob (fun ω : (∀ v : Fin n, {x // x ∈ S v}) =>
            (availList G (fun v => (ω v).val) u).card < ℓ ∨
            ∃ c ∈ availList G (fun v => (ω v).val) u,
              ℓ / 8 < colorDeg G (fun v => (ω v).val) u c) :=
          prob_mono (fun _ h => h.2)
      _ ≤ _ := prob_or_le _ _
  linarith

end CondBound

/-! ### Disintegration over `V \ N_G(u)`, Lopsided LLL, and Clause 1 -/

section Clause1

/-- Core Molloy theorem given valid integer parameters `k, ℓ`. -/
theorem molloy_colorable_of_params {n d k ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, (G.neighborFinset v).card ≤ d)
    (htf : ∀ u v w : Fin n, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    (hd2 : 2 ≤ d) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hk_small : (k : ℝ) ≤ (d : ℝ) / 16)
    (hmean : 2 * (ℓ : ℝ) ≤ (k : ℝ) * Real.exp (-(d : ℝ) / (k : ℝ)))
    (hlog : 4 * Real.log (d : ℝ) ≤ (ℓ : ℝ) / 32) :
    G.Colorable k := by
  let B : Fin n → partialSet G (k := k) → Prop := fun u φ => badEvent G ℓ u φ.val
  let Γ : Fin n → Finset (Fin n) := ball3 G
  let p : ℝ := ((d : ℝ) ^ 3)⁻¹ / 8
  let D : ℕ := 2 * d ^ 3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hp0 : 0 ≤ p := by positivity
  have hp2 : 2 * p < 1 := by
    dsimp [p]
    have h8 : (8 : ℝ) ≤ (d : ℝ) ^ 3 := by
      have : (2 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hd_r 3
      linarith
    have hinv : ((d : ℝ) ^ 3)⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by positivity) h8
    linarith
  have h4pD : 4 * p * (D : ℝ) ≤ 1 := by
    dsimp [p, D]
    push_cast
    have hne : (d : ℝ) ^ 3 ≠ 0 := by positivity
    field_simp [hne]
    norm_num
  have hΓ : ∀ u : Fin n, (Γ u).card ≤ D := fun u => card_ball3_le G hd hd2 u
  have hcond : ∀ u (Z : Finset (Fin n)), Disjoint Z (insert u (Γ u)) →
      prob (fun φ : partialSet G (k := k) => B u φ ∧ ∀ v ∈ Z, ¬ B v φ) ≤
        p * prob (fun φ : partialSet G (k := k) => ∀ v ∈ Z, ¬ B v φ) := by
    intro u Z hdisj
    -- Restriction of φ outside N_G(u)
    let restr : partialSet G (k := k) → (Fin n → Option (Fin k)) := fun φ v =>
      if v ∈ G.neighborFinset u then none else φ.val v
    -- Event `∀ v ∈ Z, ¬ B v φ` depends only on `restr φ`
    have hZ_congr : ∀ (φ : partialSet G (k := k)),
        (∀ v ∈ Z, ¬ B v φ) ↔ (∀ v ∈ Z, ¬ badEvent G ℓ v (restr φ)) := by
      intro φ
      apply forall₂_congr
      intro v hvZ
      have hv_not : v ∉ ball3 G u := fun h =>
        Finset.disjoint_left.mp hdisj hvZ (Finset.mem_insert_of_mem h)
      have hagree : ∀ w ∈ ball2 G v, φ.val w = restr φ w := by
        intro w hw
        have hwN : w ∉ G.neighborFinset u := not_mem_neighbor_of_not_mem_ball3 G hv_not hw
        dsimp only [restr]; rw [if_neg hwN]
      exact not_congr (badEvent_congr_ball2 G hagree)
    -- Fiber bound for each J : Fin n → Option (Fin k)
    let goodJ : Finset (Fin n → Option (Fin k)) :=
      (Finset.univ.image restr).filter (fun J => ∀ v ∈ Z, ¬ badEvent G ℓ v J)
    have hfiber_bound : ∀ J ∈ goodJ,
        ((Finset.univ.filter (fun φ : partialSet G (k := k) => restr φ = J ∧ B u φ)).card : ℝ) ≤
          p * ((Finset.univ.filter (fun φ : partialSet G (k := k) => restr φ = J)).card : ℝ) := by
      intro J hJ
      obtain ⟨φ₀, _, hφ₀J⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hJ).1
      have hJN : ∀ w ∈ G.neighborFinset u, J w = none := by
        intro w hw; rw [← hφ₀J]; dsimp only [restr]; rw [if_pos hw]
      have hJprop : IsProperPartial G J := by
        intro a b hab c ha hb
        rw [← hφ₀J] at ha hb
        by_cases haN : a ∈ G.neighborFinset u
        · dsimp only [restr] at ha; rw [if_pos haN] at ha; cases ha
        · by_cases hbN : b ∈ G.neighborFinset u
          · dsimp only [restr] at hb; rw [if_pos hbN] at hb; cases hb
          · dsimp only [restr] at ha hb; rw [if_neg haN] at ha; rw [if_neg hbN] at hb
            exact (Finset.mem_filter.mp φ₀.property).2 a b hab c ha hb
      by_cases hJu : J u = none
      · -- Biject fiber {φ : partialSet G | restr φ = J} with product space ∏ S_J
        let S : Fin n → Finset (Option (Fin k)) := fun v =>
          if v ∈ G.neighborFinset u then insert none ((availList G J v).image some) else {J v}
        have hnone_S : ∀ v ∈ G.neighborFinset u, none ∈ S v := fun v hv => by
          dsimp only [S]; rw [if_pos hv]; exact Finset.mem_insert_self _ _
        have hSne : ∀ v : Fin n, Nonempty {x : Option (Fin k) // x ∈ S v} := fun v => by
          by_cases hv : v ∈ G.neighborFinset u
          · exact ⟨⟨none, hnone_S v hv⟩⟩
          · exact ⟨⟨J v, by dsimp only [S]; rw [if_neg hv]; exact Finset.mem_singleton_self _⟩⟩
        have hS_out_val : ∀ (ω : ∀ v : Fin n, {x : Option (Fin k) // x ∈ S v}) (v : Fin n),
            v ∉ G.neighborFinset u → (ω v).val = J v := by
          intro ω v hv
          have hEq : S v = {J v} := by dsimp only [S]; rw [if_neg hv]
          exact Finset.mem_singleton.mp (hEq ▸ (ω v).property)
        have hproper_of_ω : ∀ ω : (∀ v : Fin n, {x : Option (Fin k) // x ∈ S v}),
            IsProperPartial G (fun v => (ω v).val) := by
          intro ω a b hab c ha hb
          dsimp only at ha hb
          by_cases haN : a ∈ G.neighborFinset u <;> by_cases hbN : b ∈ G.neighborFinset u
          · exact htf u a b ((G.mem_neighborFinset _ _).mp haN) hab
              ((G.mem_neighborFinset _ _).mp hbN)
          · have hma : some c ∈ S a := ha ▸ (ω a).property
            dsimp only [S] at hma; rw [if_pos haN] at hma
            simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or] at hma
            obtain ⟨c', hc', hcc'⟩ := hma
            have hcL : c ∈ availList G J a := Option.some.inj hcc' ▸ hc'
            have hmb : (ω b).val = J b := hS_out_val ω b hbN
            rw [hmb] at hb
            exact (Finset.mem_filter.mp hcL).2 b ((G.mem_neighborFinset _ _).mpr hab) hb
          · have hmb : some c ∈ S b := hb ▸ (ω b).property
            dsimp only [S] at hmb; rw [if_pos hbN] at hmb
            simp only [Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or] at hmb
            obtain ⟨c', hc', hcc'⟩ := hmb
            have hcL : c ∈ availList G J b := Option.some.inj hcc' ▸ hc'
            have hma : (ω a).val = J a := hS_out_val ω a haN
            rw [hma] at ha
            exact (Finset.mem_filter.mp hcL).2 a ((G.mem_neighborFinset _ _).mpr hab.symm) ha
          · have hma : (ω a).val = J a := hS_out_val ω a haN
            have hmb : (ω b).val = J b := hS_out_val ω b hbN
            rw [hma] at ha; rw [hmb] at hb
            exact hJprop a b hab c ha hb
        have hbij_tot : (Finset.univ.filter (fun φ : partialSet G (k := k) => restr φ = J)).card =
            Fintype.card (∀ v : Fin n, {x : Option (Fin k) // x ∈ S v}) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun φ hφ v => ⟨φ.val v, by
              have hreq : restr φ = J := (Finset.mem_filter.mp hφ).2
              by_cases hv : v ∈ G.neighborFinset u
              · dsimp only [S]; rw [if_pos hv]
                simp only [Finset.mem_insert, Finset.mem_image]
                cases hval : φ.val v with
                | none => exact Or.inl rfl
                | some c =>
                  right
                  refine ⟨c, ?_, rfl⟩
                  simp only [availList, Finset.mem_filter, Finset.mem_univ, true_and]
                  intro w hw
                  by_cases hwN : w ∈ G.neighborFinset u
                  · rw [hJN w hwN]; simp
                  · have hJw : J w = φ.val w := by
                      rw [← hreq]; dsimp only [restr]; rw [if_neg hwN]
                    rw [hJw]
                    exact (Finset.mem_filter.mp φ.property).2 v w
                      ((G.mem_neighborFinset _ _).mp hw) c hval
              · dsimp only [S]; rw [if_neg hv, Finset.mem_singleton]
                rw [← hreq]; dsimp only [restr]; rw [if_neg hv]⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro φ1 _ φ2 _ h
            apply Subtype.ext
            funext v
            exact congrArg Subtype.val (congrFun h v)
          · intro ω _
            let φ : partialSet G (k := k) :=
              ⟨fun v => (ω v).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproper_of_ω ω⟩⟩
            refine ⟨φ, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              funext v
              by_cases hv : v ∈ G.neighborFinset u
              · dsimp only [restr]; rw [if_pos hv, hJN v hv]
              · dsimp only [restr, φ]; rw [if_neg hv, hS_out_val ω v hv]
            · funext v; rfl
        have hbij_bad : (Finset.univ.filter (fun φ : partialSet G (k := k) =>
              restr φ = J ∧ B u φ)).card =
            (Finset.univ.filter (fun ω : (∀ v : Fin n, {x : Option (Fin k) // x ∈ S v}) =>
              badEvent G ℓ u (fun v => (ω v).val))).card := by
          refine Finset.card_bij
            (fun φ hφ v => ⟨φ.val v, by
              have hreq : restr φ = J := (Finset.mem_filter.mp hφ).2.1
              by_cases hv : v ∈ G.neighborFinset u
              · dsimp only [S]; rw [if_pos hv]
                simp only [Finset.mem_insert, Finset.mem_image]
                cases hval : φ.val v with
                | none => exact Or.inl rfl
                | some c =>
                  right
                  refine ⟨c, ?_, rfl⟩
                  simp only [availList, Finset.mem_filter, Finset.mem_univ, true_and]
                  intro w hw
                  by_cases hwN : w ∈ G.neighborFinset u
                  · rw [hJN w hwN]; simp
                  · have hJw : J w = φ.val w := by
                      rw [← hreq]; dsimp only [restr]; rw [if_neg hwN]
                    rw [hJw]
                    exact (Finset.mem_filter.mp φ.property).2 v w
                      ((G.mem_neighborFinset _ _).mp hw) c hval
              · dsimp only [S]; rw [if_neg hv, Finset.mem_singleton]
                rw [← hreq]; dsimp only [restr]; rw [if_neg hv]⟩) ?_ ?_ ?_
          · intro φ hφ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
            exact hφ.2
          · intro φ1 _ φ2 _ h
            apply Subtype.ext; funext v; exact congrArg Subtype.val (congrFun h v)
          · intro ω hω
            let φ : partialSet G (k := k) :=
              ⟨fun v => (ω v).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproper_of_ω ω⟩⟩
            refine ⟨φ, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
              refine ⟨?_, hω⟩
              funext v
              by_cases hv : v ∈ G.neighborFinset u
              · dsimp only [restr]; rw [if_pos hv, hJN v hv]
              · dsimp only [restr, φ]; rw [if_neg hv, hS_out_val ω v hv]
            · funext v; rfl
        have hcb := @cond_bad_prob_le n d k ℓ G _ hd u J S hnone_S
          (fun v hv => by dsimp only [S]; rw [if_pos hv])
          (fun v hv => by dsimp only [S]; rw [if_neg hv]) hJN hSne
          hk hℓ hk_small hmean hlog
        rw [prob_eq_card_div] at hcb
        rw [hbij_bad, hbij_tot]
        have htot_pos : (0 : ℝ) < (Fintype.card (∀ v : Fin n, {x : Option (Fin k) // x ∈ S v}) : ℝ) :=
          @card_pos_real _ _ ⟨fun v => (hSne v).some⟩
        exact (div_le_iff₀ htot_pos).mp hcb
      · -- J u ≠ none: badEvent u never holds on this fiber!
        have hemp : (Finset.univ.filter (fun φ : partialSet G (k := k) => restr φ = J ∧ B u φ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro φ _ ⟨hreq, hB⟩
          have huN : u ∉ G.neighborFinset u := by simp
          have hφu : φ.val u = J u := by rw [← hreq]; dsimp only [restr]; rw [if_neg huN]
          exact hJu (hφu ▸ hB.1)
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg hp0 (Nat.cast_nonneg _)
    -- Sum fiber bounds over all J ∈ goodJ
    have hsum_bad : ((Finset.univ.filter (fun φ : partialSet G (k := k) =>
          B u φ ∧ ∀ v ∈ Z, ¬ B v φ)).card : ℝ) =
        ∑ J ∈ goodJ, ((Finset.univ.filter (fun φ : partialSet G (k := k) =>
          restr φ = J ∧ B u φ)).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [← Finset.card_biUnion]
      · congr 1
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, goodJ,
          Finset.mem_image]
        constructor
        · rintro ⟨hBu, hZ⟩
          exact ⟨restr φ, ⟨⟨φ, rfl⟩, (hZ_congr φ).mp hZ⟩, rfl, hBu⟩
        · rintro ⟨J, ⟨_, hZJ⟩, rfl, hBu⟩
          exact ⟨hBu, (hZ_congr φ).mpr hZJ⟩
      · intro J1 _ J2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_filter]
        intro φ _ h1 h2
        exact hne (h1.1.symm.trans h2.1)
    have hsum_Z : ((Finset.univ.filter (fun φ : partialSet G (k := k) =>
          ∀ v ∈ Z, ¬ B v φ)).card : ℝ) =
        ∑ J ∈ goodJ, ((Finset.univ.filter (fun φ : partialSet G (k := k) =>
          restr φ = J)).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [← Finset.card_biUnion]
      · congr 1
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, goodJ,
          Finset.mem_image]
        constructor
        · intro hZ
          exact ⟨restr φ, ⟨⟨φ, rfl⟩, (hZ_congr φ).mp hZ⟩, rfl⟩
        · rintro ⟨J, ⟨_, hZJ⟩, rfl⟩
          exact (hZ_congr φ).mpr hZJ
      · intro J1 _ J2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_filter]
        intro φ _ h1 h2
        exact hne (h1.symm.trans h2)
    rw [prob_eq_card_div, prob_eq_card_div, hsum_bad, hsum_Z, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum hfiber_bound
  have hpos := lopsided_lll B Γ p D hp0 hp2 h4pD hΓ hcond
  obtain ⟨φ, hφ⟩ := exists_of_prob_pos hpos
  exact colorable_of_good_partial G (by omega) hℓ φ.val (Finset.mem_filter.mp φ.property).2 hφ

/-- Asymptotic helper: for any `α > 0` and `C : ℝ`, `C * Real.log d ≤ d ^ α` for all large `d`. -/
lemma eventually_mul_log_le_rpow {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → C * Real.log (d : ℝ) ≤ (d : ℝ) ^ α := by
  have hlim : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ α) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  let M : ℝ := max C 1
  have hMpos : 0 < M := by positivity
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x ^ α < 1 / M := by
    have hlt := hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / M))
    exact hlt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  refine ⟨max (Nat.ceil X) 2, ?_⟩
  intro d hd
  have hXd : X ≤ (d : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_left _ _) hd)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hrpos : (0 : ℝ) < (d : ℝ) ^ α := Real.rpow_pos_of_pos hdpos α
  have h1 := hX (d : ℝ) hXd
  rw [div_lt_iff₀ hrpos] at h1
  have h2 : M * Real.log (d : ℝ) < (d : ℝ) ^ α := by
    have := mul_lt_mul_of_pos_left h1 hMpos
    have hMne : M ≠ 0 := ne_of_gt hMpos
    field_simp [hMne] at this
    linarith
  have hlog_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hCM : C ≤ M := le_max_left _ _
  nlinarith

/-- Clause 1 of `mo-368061` (Molloy 2019). -/
theorem clause1_molloy :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 2 ≤ D ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n)), D ≤ d → degreeBound G d → cubedTrace G = 0 →
        ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ (1 + ε) * (d : ℝ) / Real.log (d : ℝ) := by
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  obtain ⟨D1, hD1⟩ := eventually_mul_log_le_rpow (α := ε' / 6) (by positivity) 200
  obtain ⟨D2, hD2⟩ := eventually_mul_log_le_rpow (α := 1) (by norm_num) (2 / ε')
  obtain ⟨D3, hD3⟩ := eventually_mul_log_le_rpow (α := ε' / 6) (by positivity) 2
  -- Also ensure log d ≥ 32 so (1 + ε') / log d ≤ 2 / 32 = 1 / 16
  let D4 : ℕ := Nat.ceil (Real.exp 32)
  let D : ℕ := max (max (max D1 D2) (max D3 D4)) 100
  refine ⟨D, by omega, ?_⟩
  intro n d G hdD hdeg htr
  classical
  have hd1 : D1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hdD)
  have hd2_D : D2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hdD)
  have hd3 : D3 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hdD)
  have hd4 : D4 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hdD)
  have hd100 : 100 ≤ d := le_trans (le_max_right _ _) hdD
  have hd2 : 2 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog_ge32 : 32 ≤ Real.log (d : ℝ) := by
    have h1 : Real.exp 32 ≤ (d : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hd4)
    have h2 := Real.log_le_log (Real.exp_pos 32) h1
    rwa [Real.log_exp] at h2
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  let k : ℕ := Nat.floor ((1 + ε') * (d : ℝ) / Real.log (d : ℝ))
  let ℓ : ℕ := Nat.floor ((d : ℝ) ^ (ε' / 6))
  have hk_le_eps' : (k : ℝ) ≤ (1 + ε') * (d : ℝ) / Real.log (d : ℝ) :=
    Nat.floor_le (by positivity)
  have hk_le_eps : (k : ℝ) ≤ (1 + ε) * (d : ℝ) / Real.log (d : ℝ) := by
    apply le_trans hk_le_eps'
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog_pos)
    nlinarith
  -- (2 / ε') * log d ≤ d ⇒ 1 ≤ (ε' / 2) * d / log d
  have hD2_bd : (2 / ε') * Real.log (d : ℝ) ≤ (d : ℝ) := by
    simpa [Real.rpow_one] using hD2 d hd2_D
  have hone_le_gap : 1 ≤ (ε' / 2) * (d : ℝ) / Real.log (d : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have := mul_le_mul_of_nonneg_left hD2_bd (by positivity : (0 : ℝ) ≤ ε' / 2)
    have hne : ε' ≠ 0 := ne_of_gt hε'_pos
    have hmul : (ε' / 2) * (2 / ε' * Real.log (d : ℝ)) = Real.log (d : ℝ) := by
      field_simp [hne]
    linarith
  have hk_ge : (1 + ε' / 2) * (d : ℝ) / Real.log (d : ℝ) ≤ (k : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((1 + ε') * (d : ℝ) / Real.log (d : ℝ))
    have hdiff : (1 + ε') * (d : ℝ) / Real.log (d : ℝ) - (1 + ε' / 2) * (d : ℝ) / Real.log (d : ℝ) =
        (ε' / 2) * (d : ℝ) / Real.log (d : ℝ) := by ring
    linarith
  have hk_pos_r : (1 : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℝ) ≤ (1 + ε' / 2) * (d : ℝ) / Real.log (d : ℝ) := by
      calc (1 : ℝ) ≤ (ε' / 2) * (d : ℝ) / Real.log (d : ℝ) := hone_le_gap
        _ ≤ (1 + ε' / 2) * (d : ℝ) / Real.log (d : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hlog_pos)
            nlinarith
    linarith
  have hk1 : 1 ≤ k := by exact_mod_cast hk_pos_r
  have hk_small : (k : ℝ) ≤ (d : ℝ) / 16 := by
    calc (k : ℝ) ≤ (1 + ε') * (d : ℝ) / Real.log (d : ℝ) := hk_le_eps'
      _ ≤ 2 * (d : ℝ) / 32 := by
          rw [div_le_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 32)]
          nlinarith
      _ = (d : ℝ) / 16 := by ring
  -- Bounds on ℓ
  have hD1_bd : 200 * Real.log (d : ℝ) ≤ (d : ℝ) ^ (ε' / 6) := hD1 d hd1
  have hℓ_ge : (d : ℝ) ^ (ε' / 6) - 1 ≤ (ℓ : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
  have hℓ_le : (ℓ : ℝ) ≤ (d : ℝ) ^ (ε' / 6) := Nat.floor_le (by positivity)
  have hlog_ℓ : 4 * Real.log (d : ℝ) ≤ (ℓ : ℝ) / 32 := by
    linarith
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  -- Mean lower bound: 2 * ℓ ≤ k * exp(-d / k)
  have hmean : 2 * (ℓ : ℝ) ≤ (k : ℝ) * Real.exp (-(d : ℝ) / (k : ℝ)) := by
    have hdk : -(Real.log (d : ℝ) / (1 + ε' / 2)) ≤ -(d : ℝ) / (k : ℝ) := by
      have hpos1 : 0 < 1 + ε' / 2 := by linarith
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hkpos hpos1]
      have := (div_le_iff₀ hlog_pos).mp hk_ge
      nlinarith
    have hexp_ge : (d : ℝ) ^ (-(1 / (1 + ε' / 2))) ≤ Real.exp (-(d : ℝ) / (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hdpos]
      apply Real.exp_le_exp.mpr
      have : Real.log (d : ℝ) * -(1 / (1 + ε' / 2)) = -(Real.log (d : ℝ) / (1 + ε' / 2)) := by ring
      linarith
    have hrpow_mul : (d : ℝ) * (d : ℝ) ^ (-(1 / (1 + ε' / 2))) =
        (d : ℝ) ^ (1 - 1 / (1 + ε' / 2)) := by
      calc (d : ℝ) * (d : ℝ) ^ (-(1 / (1 + ε' / 2)))
          = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(1 / (1 + ε' / 2))) := by rw [Real.rpow_one]
        _ = (d : ℝ) ^ (1 + -(1 / (1 + ε' / 2))) := (Real.rpow_add hdpos _ _).symm
        _ = (d : ℝ) ^ (1 - 1 / (1 + ε' / 2)) := by rw [sub_eq_add_neg]
    have hexp_sub : ε' / 3 ≤ 1 - 1 / (1 + ε' / 2) := by
      have hpos1 : 0 < 1 + ε' / 2 := by linarith
      have hdiv : 1 / (1 + ε' / 2) ≤ 1 - ε' / 3 := by
        rw [div_le_iff₀ hpos1]
        nlinarith
      linarith
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by linarith
    have hrpow_mono : (d : ℝ) ^ (ε' / 3) ≤ (d : ℝ) ^ (1 - 1 / (1 + ε' / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 hexp_sub
    have hsplit_rpow : (d : ℝ) ^ (ε' / 3) = (d : ℝ) ^ (ε' / 6) * (d : ℝ) ^ (ε' / 6) := by
      rw [← Real.rpow_add hdpos]
      congr 1; ring
    have hD3_bd : 2 * Real.log (d : ℝ) ≤ (d : ℝ) ^ (ε' / 6) := hD3 d hd3
    calc 2 * (ℓ : ℝ)
        ≤ 2 * (d : ℝ) ^ (ε' / 6) := by linarith
      _ = (2 * Real.log (d : ℝ) * (d : ℝ) ^ (ε' / 6)) / Real.log (d : ℝ) := by
          field_simp [ne_of_gt hlog_pos]
      _ ≤ ((d : ℝ) ^ (ε' / 6) * (d : ℝ) ^ (ε' / 6)) / Real.log (d : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hlog_pos)
          exact mul_le_mul_of_nonneg_right hD3_bd (by positivity)
      _ = (d : ℝ) ^ (ε' / 3) / Real.log (d : ℝ) := by rw [hsplit_rpow]
      _ ≤ (d : ℝ) ^ (1 - 1 / (1 + ε' / 2)) / Real.log (d : ℝ) :=
          div_le_div_of_nonneg_right hrpow_mono (le_of_lt hlog_pos)
      _ = ((d : ℝ) / Real.log (d : ℝ)) * (d : ℝ) ^ (-(1 / (1 + ε' / 2))) := by
          rw [← hrpow_mul, div_mul_eq_mul_div]
      _ ≤ ((1 + ε' / 2) * (d : ℝ) / Real.log (d : ℝ)) * (d : ℝ) ^ (-(1 / (1 + ε' / 2))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ (le_of_lt hlog_pos)
          nlinarith
      _ ≤ (k : ℝ) * Real.exp (-(d : ℝ) / (k : ℝ)) := by
          exact mul_le_mul hk_ge hexp_ge (by positivity) (by positivity)
  have hcol : G.Colorable k :=
    molloy_colorable_of_params G ((degreeBound_iff G).mp hdeg)
      (triangleFree_of_cubedTrace_eq_zero G htr) hd2 hk1 hℓ1 hk_small hmean hlog_ℓ
  exact ⟨k, hcol, hk_le_eps⟩

end Clause1

/-!
# Clause 2 of mo-368061: Alon–Krivelevich–Sudakov sparse-triangle bound

Proves:
`∃ C > 0, ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ), 2 ≤ d → degreeBound G d →`
`  2 ≤ f → f ≤ d ^ 2 → (cubedTrace G : ℝ) ≤ 6 * d ^ 2 / f →`
`  ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ C * d / Real.log f`

Via a direct super-step strong-induction reduction to Clause 1 (`clause1_molloy`):
at each step, strip triangle-free vertices (colored by Clause 1), leaving a subgraph `H`
with `|V(H)| ≤ 6 d^2 / f ≤ 6 d^2` vertices; partition `V(H)` uniformly at random into `q`
parts (1-shot union bound + conditional expectation — no LLL or Azuma needed!).
-/


section RandomQPartition

/-- Elementary inequality `Real.exp t - 1 ≤ t + 2 * t ^ 2` for `t ≤ 1 / 2`. -/
lemma exp_sub_one_le_quad {t : ℝ} (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ t + 2 * t ^ 2 := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hpos : 0 < 1 - t := by linarith
  have hexp_le : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [← inv_inv (Real.exp t), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hinv_le : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith [sq_nonneg t]
  linarith

/-- Probability that three distinct vertices get the same color in a uniform `Fin m → Fin q`. -/
lemma prob_three_eq {m q : ℕ} (hq : 1 ≤ q) {u v w : Fin m}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    prob (fun c : Fin m → Fin q => c u = c v ∧ c v = c w) = 1 / (q : ℝ) ^ 2 := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcard : (Finset.univ.filter (fun c : Fin m → Fin q => c u = c v ∧ c v = c w)).card =
      ∑ i : Fin q, (Finset.univ.filter (fun c : Fin m → Fin q => c u = i ∧ c v = i ∧ c w = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨c u, rfl, h1.symm, (h1.trans h2).symm⟩
      · rintro ⟨i, hu, hv, hw⟩; exact ⟨hu.trans hv.symm, hv.trans hw.symm⟩
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro c _ h1 h2
      exact hij (h1.1.symm.trans h2.1)
  have hper : ∀ i : Fin q,
      prob (fun c : Fin m → Fin q => c u = i ∧ c v = i ∧ c w = i) = 1 / (q : ℝ) ^ 3 := by
    intro i
    let S : Finset (Fin m) := {u, v, w}
    let Q : ∀ _x : Fin m, Fin q → Prop := fun _ a => a = i
    have hpi := prob_pi_forall (α := Fin m) (β := fun _ => Fin q) S Q
    have hEq : prob (fun c : Fin m → Fin q => c u = i ∧ c v = i ∧ c w = i) =
        ∏ a ∈ S, (((Finset.univ.filter (Q a)).card : ℝ) / (Fintype.card (Fin q) : ℝ)) := by
      rw [← hpi]
      apply prob_congr
      intro c
      simp [S, Q]
    rw [hEq]
    have hcardS : S.card = 3 := by
      have h1 : u ∉ ({v, w} : Finset (Fin m)) := by simp [huv, hwu.symm]
      have h2 : v ∉ ({w} : Finset (Fin m)) := by simp [hvw]
      simp [S, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
    have hone : ∀ a : Fin m, (Finset.univ.filter (Q a)).card = 1 := fun _ => by
      rw [Finset.card_eq_one]
      exact ⟨i, by ext a; simp [Q]⟩
    calc ∏ a ∈ S, (((Finset.univ.filter (Q a)).card : ℝ) / (Fintype.card (Fin q) : ℝ))
        = ∏ _a ∈ S, (1 / (q : ℝ)) := by
          apply Finset.prod_congr rfl
          intro a _
          rw [hone a, Fintype.card_fin]
          norm_num
      _ = (1 / (q : ℝ)) ^ S.card := by simp
      _ = 1 / (q : ℝ) ^ 3 := by rw [hcardS, one_div_pow]
  rw [prob_eq_card_div, hcard, Nat.cast_sum, Finset.sum_div]
  have hterm : ∀ i : Fin q,
      ((Finset.univ.filter (fun c : Fin m → Fin q => c u = i ∧ c v = i ∧ c w = i)).card : ℝ) /
        (Fintype.card (Fin m → Fin q) : ℝ) = 1 / (q : ℝ) ^ 3 := by
    intro i
    rw [← prob_eq_card_div, hper i]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [ne_of_gt hqpos]

/-- Expected number of monochromatic ordered triangles in a uniform `q`-coloring of `H`. -/
lemma expect_mono_orderedTriangles {m q : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hq : 1 ≤ q) :
    expect (fun c : Fin m → Fin q =>
        (((orderedTriangles H).filter (fun t => c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)).card : ℝ)) =
      ((orderedTriangles H).card : ℝ) / (q : ℝ) ^ 2 := by
  have hpt : ∀ c : Fin m → Fin q,
      (((orderedTriangles H).filter (fun t => c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)).card : ℝ) =
        ∑ t ∈ orderedTriangles H, if c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2 then (1 : ℝ) else 0 := by
    intro c
    rw [Finset.sum_boole]
  have h1 : expect (fun c : Fin m → Fin q =>
        (((orderedTriangles H).filter (fun t => c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)).card : ℝ)) =
      expect (fun c : Fin m → Fin q =>
        ∑ t ∈ orderedTriangles H, if c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2 then (1 : ℝ) else 0) := by
    unfold expect; congr 1; exact Finset.sum_congr rfl fun c _ => hpt c
  rw [h1, expect_sum]
  have hterm : ∀ t ∈ orderedTriangles H,
      expect (fun c : Fin m → Fin q =>
        if c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2 then (1 : ℝ) else 0) = 1 / (q : ℝ) ^ 2 := by
    intro t ht
    rw [expect_indicator]
    have ht' := (Finset.mem_filter.mp ht).2
    exact prob_three_eq hq (H.ne_of_adj ht'.1) (H.ne_of_adj ht'.2.1) (H.ne_of_adj ht'.2.2)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Upper tail bound on the monochromatic degree of a fixed vertex `v` in a uniform `q`-coloring. -/
lemma prob_same_color_deg_ge {m d q : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hd : ∀ v, (H.neighborFinset v).card ≤ d) (hq : 1 ≤ q)
    (v : Fin m) {t M : ℝ} (ht : 0 < t) :
    prob (fun c : Fin m → Fin q =>
        M ≤ (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) ≤
      Real.exp ((Real.exp t - 1) * ((d : ℝ) / (q : ℝ)) - t * M) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hunion : prob (fun c : Fin m → Fin q =>
        M ≤ (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) ≤
      ∑ i : Fin q, prob (fun c : Fin m → Fin q =>
        c v = i ∧ M ≤ (((H.neighborFinset v).filter (fun w => c w = i)).card : ℝ)) := by
    have hEq : prob (fun c : Fin m → Fin q =>
          M ≤ (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) =
        prob (fun c : Fin m → Fin q =>
          ∃ i ∈ (Finset.univ : Finset (Fin q)),
            c v = i ∧ M ≤ (((H.neighborFinset v).filter (fun w => c w = i)).card : ℝ)) := by
      apply prob_congr
      intro c
      constructor
      · intro h; exact ⟨c v, Finset.mem_univ _, rfl, h⟩
      · rintro ⟨i, _, rfl, h⟩; exact h
    rw [hEq]
    exact prob_exists_le Finset.univ _
  have hper : ∀ i : Fin q,
      prob (fun c : Fin m → Fin q =>
        c v = i ∧ M ≤ (((H.neighborFinset v).filter (fun w => c w = i)).card : ℝ)) ≤
        (1 / (q : ℝ)) * Real.exp ((Real.exp t - 1) * ((d : ℝ) / (q : ℝ)) - t * M) := by
    intro i
    have hind := prob_pi_indep_sets (α := Fin m) (β := fun _ => Fin q)
      (A := {v})
      (P := fun c : Fin m → Fin q => c v = i)
      (Q := fun c : Fin m → Fin q => M ≤ (((H.neighborFinset v).filter (fun w => c w = i)).card : ℝ))
      (fun f g hfg => by have := hfg v (by simp); simp [this])
      (fun f g hfg => by
        have hfilt : (H.neighborFinset v).filter (fun w => f w = i) =
            (H.neighborFinset v).filter (fun w => g w = i) := by
          apply Finset.filter_congr
          intro w hw
          have hne : w ≠ v := H.ne_of_adj ((H.mem_neighborFinset _ _).mp hw).symm
          have := hfg w (by simp [hne])
          rw [this]
        rw [hfilt])
    rw [hind]
    have hcv : prob (fun c : Fin m → Fin q => c v = i) = 1 / (q : ℝ) := by
      rw [prob_pi_single (α := Fin m) (β := fun _ => Fin q) v (fun a => a = i)]
      have hone : (Finset.univ.filter (fun a : Fin q => a = i)).card = 1 := by
        rw [Finset.card_eq_one]; exact ⟨i, by ext a; simp⟩
      rw [hone, Fintype.card_fin]; norm_num
    rw [hcv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let P : {w : Fin m // w ∈ H.neighborFinset v} → (Fin m → Fin q) → Prop :=
      fun w c => c w.val = i
    have hP_prob : ∀ w : {w : Fin m // w ∈ H.neighborFinset v}, prob (P w) = 1 / (q : ℝ) := by
      intro w
      rw [prob_pi_single (α := Fin m) (β := fun _ => Fin q) w.val (fun a => a = i)]
      have hone : (Finset.univ.filter (fun a : Fin q => a = i)).card = 1 := by
        rw [Finset.card_eq_one]; exact ⟨i, by ext a; simp⟩
      rw [hone, Fintype.card_fin]; norm_num
    have hP_indep : ∀ T : Finset {w : Fin m // w ∈ H.neighborFinset v},
        prob (fun c : Fin m → Fin q => ∀ w ∈ T, P w c) ≤ ∏ w ∈ T, prob (P w) := by
      intro T
      let T' : Finset (Fin m) := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hpi := prob_pi_indep (α := Fin m) (β := fun _ => Fin q) T' (fun _ a => a = i)
      have h1 : prob (fun c : Fin m → Fin q => ∀ w ∈ T, P w c) =
          ∏ x ∈ T', prob (fun c : Fin m → Fin q => c x = i) := by
        rw [← hpi]
        apply prob_congr
        intro c
        simp [P, T']
      rw [h1, Finset.prod_map]
      exact le_rfl
    have hch := chernoff_upper_exp P hP_indep (M := M) ht
    have hcard_eq : ∀ c : Fin m → Fin q,
        ((H.neighborFinset v).filter (fun w => c w = i)).card =
          (Finset.univ.filter (fun w : {w : Fin m // w ∈ H.neighborFinset v} => P w c)).card := by
      intro c
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        exact (Finset.mem_filter.mp hw).2
      · intro w1 _ w2 _ h; exact congrArg Subtype.val h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hw
        exact ⟨w.val, Finset.mem_filter.mpr ⟨w.property, hw⟩, rfl⟩
    have hEqQ : prob (fun c : Fin m → Fin q =>
          M ≤ (((H.neighborFinset v).filter (fun w => c w = i)).card : ℝ)) =
        prob (fun c : Fin m → Fin q =>
          M ≤ ((Finset.univ.filter (fun w : {w : Fin m // w ∈ H.neighborFinset v} => P w c)).card : ℝ)) :=
      prob_congr (fun c => by rw [hcard_eq c])
    rw [hEqQ]
    refine le_trans hch ?_
    apply Real.exp_le_exp.mpr
    have hsumP : ∑ w : {w : Fin m // w ∈ H.neighborFinset v}, prob (P w) ≤ (d : ℝ) / (q : ℝ) := by
      simp_rw [hP_prob]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hd v) (le_of_lt hqpos)
    have het : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp (le_of_lt ht)]
    have := mul_le_mul_of_nonneg_left hsumP het
    linarith
  calc prob (fun c : Fin m → Fin q =>
        M ≤ (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ))
      ≤ ∑ i : Fin q, prob (fun c : Fin m → Fin q =>
          c v = i ∧ M ≤ (((H.neighborFinset v).filter (fun w => c w = i)).card : ℝ)) := hunion
    _ ≤ ∑ _i : Fin q, (1 / (q : ℝ)) * Real.exp ((Real.exp t - 1) * ((d : ℝ) / (q : ℝ)) - t * M) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = Real.exp ((Real.exp t - 1) * ((d : ℝ) / (q : ℝ)) - t * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hqpos]

end RandomQPartition

/-! ### Subgraph helpers for triangle-vertex stripping and `q`-partition pieces -/

section SubgraphHelpers

/-- Vertices of `G` participating in at least one triangle. -/
def triVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∃ a b : Fin n, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v)

lemma card_triVerts_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (triVerts G).card ≤ (orderedTriangles G).card := by
  have hsub : triVerts G ⊆ (orderedTriangles G).image Prod.fst := by
    intro v hv
    obtain ⟨a, b, h1, h2, h3⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_image.mpr ⟨(v, a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩, rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

lemma degreeBound_comap_subset {n m d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (e : Fin m ≃ {v : Fin n // v ∈ S})
    (hdeg : ∀ v ∈ S, ((G.neighborFinset v).filter (· ∈ S)).card ≤ d) :
    degreeBound (G.comap (fun x : Fin m => (e x).val)) d := by
  classical
  rw [degreeBound_iff]
  intro x
  let H := G.comap (fun y : Fin m => (e y).val)
  have hle : (H.neighborFinset x).card ≤ ((G.neighborFinset (e x).val).filter (· ∈ S)).card := by
    refine Finset.card_le_card_of_injOn (fun y => (e y).val) ?_ ?_
    · intro y hy
      have hadj : G.Adj (e x).val (e y).val := (H.mem_neighborFinset _ _).mp hy
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, (e y).property⟩
    · intro y1 _ y2 _ h
      exact e.injective (Subtype.ext h)
  exact le_trans hle (hdeg (e x).val (e x).property)

lemma orderedTriangles_comap_le {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (e : Fin m ≃ {v : Fin n // v ∈ S})
    [DecidableRel (G.comap (fun x : Fin m => (e x).val)).Adj] :
    (orderedTriangles (G.comap (fun x : Fin m => (e x).val))).card ≤
      ((orderedTriangles G).filter (fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S)).card := by
  refine Finset.card_le_card_of_injOn
    (fun t : Fin m × Fin m × Fin m => ((e t.1).val, (e t.2.1).val, (e t.2.2).val)) ?_ ?_
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩,
      (e t.1).property, (e t.2.1).property, (e t.2.2).property⟩
  · intro t1 _ t2 _ h
    have h1 : t1.1 = t2.1 := e.injective (Subtype.ext (congrArg Prod.fst h))
    have h2 : t1.2.1 = t2.2.1 := e.injective (Subtype.ext (congrArg (fun p => p.2.1) h))
    have h3 : t1.2.2 = t2.2.2 := e.injective (Subtype.ext (congrArg (fun p => p.2.2) h))
    exact Prod.ext h1 (Prod.ext h2 h3)

/-- Color a triangle-free subset `S` using Clause 1 (`ε = 1`) with `1 ≤ k ≤ 2 d / log d`. -/
lemma color_tf_subset {n d D₁ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n))
    (hmolloy : ∀ (m d' : ℕ) (H : SimpleGraph (Fin m)), D₁ ≤ d' → degreeBound H d' →
      cubedTrace H = 0 → ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ 2 * (d' : ℝ) / Real.log (d' : ℝ))
    (hdD : D₁ ≤ d) (hd2 : 2 ≤ d)
    (hdeg : ∀ v ∈ S, ((G.neighborFinset v).filter (· ∈ S)).card ≤ d)
    (htf : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj u w) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 2 * (d : ℝ) / Real.log (d : ℝ) ∧
      ∃ f : Fin n → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v := by
  classical
  let m := S.card
  let e : Fin m ≃ {v : Fin n // v ∈ S} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let H : SimpleGraph (Fin m) := G.comap (fun x : Fin m => (e x).val)
  have hHdeg : degreeBound H d := degreeBound_comap_subset G S e hdeg
  have hHtr : cubedTrace H = 0 := by
    rw [cubedTrace_eq_card_orderedTriangles]
    have h0 : (orderedTriangles H).card = 0 := by
      unfold orderedTriangles
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ⟨h1, h2, h3⟩
      exact htf (e t.1).val (e t.1).property (e t.2.1).val (e t.2.1).property
        (e t.2.2).val (e t.2.2).property h1 h2 h3.symm
    simp [h0]
  obtain ⟨k, hcol, hk_le⟩ := hmolloy m d H hdD hHdeg hHtr
  by_cases hk0 : k = 0
  · subst hk0
    have hcol1 : H.Colorable 1 := hcol.mono (Nat.zero_le 1)
    have h1le : ((1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) / Real.log (d : ℝ) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hlogpos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      rw [Nat.cast_one, le_div_iff₀ hlogpos]
      have := Real.log_le_sub_one_of_pos hdpos
      linarith
    exact ⟨1, le_rfl, h1le, colorable_subset_of_equiv G S (by omega) e hcol1⟩
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    exact ⟨k, hk1, hk_le, colorable_subset_of_equiv G S hk1 e hcol⟩

end SubgraphHelpers

/-! ### Super-step strong-induction proof of Clause 2 -/

section Clause2

/-- Elementary `log` upper bound via fourth root: `Real.log x ≤ 4 * √(√x)` for `x > 0`. -/
lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  let u := Real.sqrt (Real.sqrt x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hu4 : u ^ 4 = x := by
    have h1 : u ^ 2 = Real.sqrt x := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mpr hx))
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [h1]
      _ = x := Real.sq_sqrt (le_of_lt hx)
  have hlog : Real.log x = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; norm_num
  have hle : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  linarith

/-- Elementary polynomial-vs-exponential bound: `x ^ 5 / 120 ≤ Real.exp x` for `0 ≤ x`. -/
lemma pow_five_div_120_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 5 / 120 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 5
  have hfac : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rwa [hfac] at h

/-- Base case (`(log d)^4 ≤ f`): 1-shot `q = ⌈4 d / √f⌉` partition of `H` gives
triangle-free parts of max degree `≤ ⌊2 √f⌋`, colored via Clause 1. -/
private lemma aks_base_case {D₁ m d : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hmolloy : ∀ (m' d' : ℕ) (H' : SimpleGraph (Fin m')), D₁ ≤ d' → degreeBound H' d' →
      cubedTrace H' = 0 → ∃ k : ℕ, H'.Colorable k ∧ (k : ℝ) ≤ 2 * (d' : ℝ) / Real.log (d' : ℝ))
    (f : ℝ)
    (hf_D1 : ((max D₁ 100 : ℕ) : ℝ) ^ 2 ≤ f)
    (hf_exp : Real.exp 4000 ≤ f)
    (hfd : f ≤ (d : ℝ) ^ 2)
    (hbase : (Real.log (d : ℝ)) ^ 4 ≤ f)
    (hHdeg : ∀ v : Fin m, (H.neighborFinset v).card ≤ d)
    (hHtri : ((orderedTriangles H).card : ℝ) ≤ 6 * (d : ℝ) ^ 2 / f)
    (hm_le : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2) :
    ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ 40 * (d : ℝ) / Real.log f := by
  have hlogf_ge : (4000 : ℝ) ≤ Real.log f := by
    have := Real.log_le_log (Real.exp_pos 4000) hf_exp
    rwa [Real.log_exp] at this
  have hlogf_pos : 0 < Real.log f := by linarith
  have hf_pos : 0 < f := lt_of_lt_of_le (Real.exp_pos 4000) hf_exp
  have hsqrtf_ge_D1 : (max D₁ 100 : ℝ) ≤ Real.sqrt f := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hf_pos)]
    exact_mod_cast hf_D1
  have hsqrtf_ge_100 : (100 : ℝ) ≤ Real.sqrt f := by
    have : (100 : ℝ) ≤ (max D₁ 100 : ℝ) := by exact_mod_cast le_max_right D₁ 100
    linarith
  have hsqrtf_pos : 0 < Real.sqrt f := by linarith
  have hd_ge_sqrtf : Real.sqrt f ≤ (d : ℝ) := by
    have := Real.sqrt_le_sqrt hfd
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
  have hd100 : (100 : ℝ) ≤ (d : ℝ) := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_ge_2000 : (2000 : ℝ) ≤ Real.log (d : ℝ) := by
    have h1 : Real.log f ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log hf_pos hfd
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  let q : ℕ := Nat.ceil (4 * (d : ℝ) / Real.sqrt f)
  have hq_ge : 4 * (d : ℝ) / Real.sqrt f ≤ (q : ℝ) := Nat.le_ceil _
  have hq_ge4 : (4 : ℝ) ≤ (q : ℝ) := by
    have : (4 : ℝ) ≤ 4 * (d : ℝ) / Real.sqrt f := by
      rw [le_div_iff₀ hsqrtf_pos]; linarith
    linarith
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have : Nonempty (Fin m → Fin q) := ⟨fun _ => ⟨0, hq1⟩⟩
  have hq_le : (q : ℝ) ≤ 5 * (d : ℝ) / Real.sqrt f := by
    have hlt : (q : ℝ) < 4 * (d : ℝ) / Real.sqrt f + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1le : (1 : ℝ) ≤ (d : ℝ) / Real.sqrt f := by
      rw [le_div_iff₀ hsqrtf_pos]; linarith
    have hadd : 4 * (d : ℝ) / Real.sqrt f + (d : ℝ) / Real.sqrt f = 5 * (d : ℝ) / Real.sqrt f := by
      ring
    linarith
  have hdq : (d : ℝ) / (q : ℝ) ≤ Real.sqrt f / 4 := by
    rw [div_le_iff₀ hqpos]
    have := (div_le_iff₀ hsqrtf_pos).mp hq_ge
    linarith
  have hprob_tri : prob (fun c : Fin m → Fin q =>
      ∃ t ∈ orderedTriangles H, c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2) ≤ 3 / 8 := by
    have hmono : prob (fun c : Fin m → Fin q =>
          ∃ t ∈ orderedTriangles H, c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2) ≤
        prob (fun c : Fin m → Fin q =>
          (1 : ℝ) ≤ (((orderedTriangles H).filter
            (fun t => c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)).card : ℝ)) := by
      apply prob_mono
      intro c ⟨t, ht, hct⟩
      have hpos : 0 < ((orderedTriangles H).filter
          (fun t => c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hct⟩⟩
      exact_mod_cast hpos
    have hmk := markov_le
      (f := fun c : Fin m → Fin q =>
        (((orderedTriangles H).filter
          (fun t => c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)).card : ℝ))
      (t := 1) (fun _ => Nat.cast_nonneg _) (by norm_num)
    rw [div_one, expect_mono_orderedTriangles H hq1] at hmk
    have hq2_ge : 16 * (d : ℝ) ^ 2 / f ≤ (q : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) / Real.sqrt f) hq_ge 2
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hf_pos)] at hsq
      linarith
    have hfrac : ((orderedTriangles H).card : ℝ) / (q : ℝ) ^ 2 ≤ 3 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      calc ((orderedTriangles H).card : ℝ)
          ≤ 6 * (d : ℝ) ^ 2 / f := hHtri
        _ = (3 / 8) * (16 * (d : ℝ) ^ 2 / f) := by ring
        _ ≤ (3 / 8) * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq2_ge (by norm_num)
    exact le_trans (le_trans hmono hmk) hfrac
  have hprob_deg : prob (fun c : Fin m → Fin q =>
      ∃ v : Fin m, 2 * Real.sqrt f ≤
        (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) ≤ 1 / 8 := by
    have hun : prob (fun c : Fin m → Fin q =>
          ∃ v : Fin m, 2 * Real.sqrt f ≤
            (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) ≤
        ∑ v : Fin m, prob (fun c : Fin m → Fin q =>
          2 * Real.sqrt f ≤ (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) := by
      have hEq : prob (fun c : Fin m → Fin q =>
            ∃ v : Fin m, 2 * Real.sqrt f ≤
              (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) =
          prob (fun c : Fin m → Fin q =>
            ∃ v ∈ (Finset.univ : Finset (Fin m)), 2 * Real.sqrt f ≤
              (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) :=
        prob_congr (fun _ => by simp)
      rw [hEq]
      exact prob_exists_le Finset.univ _
    have hsqrtf_ge_4logd : 4 * Real.log (d : ℝ) ≤ Real.sqrt f := by
      have hsq : (Real.log (d : ℝ)) ^ 2 ≤ Real.sqrt f := by
        rw [Real.le_sqrt (by positivity) (le_of_lt hf_pos)]
        have : ((Real.log (d : ℝ)) ^ 2) ^ 2 = (Real.log (d : ℝ)) ^ 4 := by ring
        linarith
      nlinarith
    have hper_v : ∀ v : Fin m,
        prob (fun c : Fin m → Fin q =>
          2 * Real.sqrt f ≤ (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) ≤
        ((d : ℝ) ^ 4)⁻¹ := by
      intro v
      have hch := prob_same_color_deg_ge H hHdeg hq1 v (t := 1) (M := 2 * Real.sqrt f) (by norm_num)
      have he : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
      have hmul : (Real.exp 1 - 1) * ((d : ℝ) / (q : ℝ)) ≤ 2 * (Real.sqrt f / 4) :=
        mul_le_mul he hdq (by positivity) (by norm_num)
      calc prob (fun c : Fin m → Fin q =>
            2 * Real.sqrt f ≤ (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ))
          ≤ Real.exp ((Real.exp 1 - 1) * ((d : ℝ) / (q : ℝ)) - 1 * (2 * Real.sqrt f)) := hch
        _ ≤ Real.exp (-(4 * Real.log (d : ℝ))) := by
            apply Real.exp_le_exp.mpr; linarith
        _ = ((d : ℝ) ^ 4)⁻¹ := by
            have h4 : (4 : ℝ) * Real.log (d : ℝ) = ((4 : ℕ) : ℝ) * Real.log (d : ℝ) := by norm_num
            rw [Real.exp_neg, h4, Real.exp_nat_mul, Real.exp_log hdpos]
    calc prob (fun c : Fin m → Fin q =>
          ∃ v : Fin m, 2 * Real.sqrt f ≤
            (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ))
        ≤ ∑ _v : Fin m, ((d : ℝ) ^ 4)⁻¹ := le_trans hun (Finset.sum_le_sum fun v _ => hper_v v)
      _ = (m : ℝ) * ((d : ℝ) ^ 4)⁻¹ := by simp
      _ ≤ (6 * (d : ℝ) ^ 2) * ((d : ℝ) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ ≤ 1 / 8 := by
          have hd2_ge : (10000 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
          have hd4 : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
          rw [← div_eq_mul_inv, div_le_iff₀ hd4]
          have : (d : ℝ) ^ 4 = (d : ℝ) ^ 2 * (d : ℝ) ^ 2 := by ring
          nlinarith
  have hgood_pos : 0 < prob (fun c : Fin m → Fin q =>
      (¬ ∃ t ∈ orderedTriangles H, c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2) ∧
      (¬ ∃ v : Fin m, 2 * Real.sqrt f ≤
        (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ))) := by
    have hcompl := prob_compl (fun c : Fin m → Fin q =>
      (∃ t ∈ orderedTriangles H, c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2) ∨
      (∃ v : Fin m, 2 * Real.sqrt f ≤
        (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)))
    have hor := prob_or_le
      (fun c : Fin m → Fin q => ∃ t ∈ orderedTriangles H, c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)
      (fun c : Fin m → Fin q => ∃ v : Fin m, 2 * Real.sqrt f ≤
        (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ))
    have hEq : prob (fun c : Fin m → Fin q =>
          (¬ ∃ t ∈ orderedTriangles H, c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2) ∧
          (¬ ∃ v : Fin m, 2 * Real.sqrt f ≤
            (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ))) =
        prob (fun c : Fin m → Fin q =>
          ¬ ((∃ t ∈ orderedTriangles H, c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2) ∨
            (∃ v : Fin m, 2 * Real.sqrt f ≤
              (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)))) :=
      prob_congr (fun _ => not_or.symm)
    rw [hEq, hcompl]
    linarith
  obtain ⟨c, hc_notri, hc_deg⟩ := exists_of_prob_pos hgood_pos
  push Not at hc_notri hc_deg
  let d_p : ℕ := Nat.floor (2 * Real.sqrt f)
  have hdp_le : (d_p : ℝ) ≤ 2 * Real.sqrt f := Nat.floor_le (by positivity)
  have hdp_ge_sqrt : Real.sqrt f ≤ (d_p : ℝ) := by
    have := Nat.sub_one_lt_floor (2 * Real.sqrt f)
    linarith
  have hdp_D1 : D₁ ≤ d_p := by
    have : (D₁ : ℝ) ≤ (max D₁ 100 : ℝ) := by exact_mod_cast le_max_left D₁ 100
    have : (D₁ : ℝ) ≤ (d_p : ℝ) := by linarith
    exact_mod_cast this
  have hdp2 : 2 ≤ d_p := by
    have : (2 : ℝ) ≤ (d_p : ℝ) := by linarith
    exact_mod_cast this
  have hlogdp : Real.log f / 2 ≤ Real.log (d_p : ℝ) := by
    have h1 : Real.log (Real.sqrt f) ≤ Real.log (d_p : ℝ) :=
      Real.log_le_log hsqrtf_pos hdp_ge_sqrt
    rw [Real.log_sqrt (le_of_lt hf_pos)] at h1
    exact h1
  let k2 : ℕ := Nat.floor (8 * Real.sqrt f / Real.log f)
  have hk2_le : (k2 : ℝ) ≤ 8 * Real.sqrt f / Real.log f := Nat.floor_le (by positivity)
  have hpiece : ∀ i : Fin q, ∃ fcol : Fin m → Fin k2,
      ∀ u v, c u = i → c v = i → H.Adj u v → fcol u ≠ fcol v := by
    intro i
    let Si : Finset (Fin m) := Finset.univ.filter (fun v => c v = i)
    have hSi_deg : ∀ v ∈ Si, ((H.neighborFinset v).filter (· ∈ Si)).card ≤ d_p := by
      intro v hv
      have hcv : c v = i := (Finset.mem_filter.mp hv).2
      have hEq : (H.neighborFinset v).filter (· ∈ Si) =
          (H.neighborFinset v).filter (fun w => c w = c v) := by
        ext w; simp [Si, hcv]
      rw [hEq]
      exact Nat.le_floor (le_of_lt (hc_deg v))
    have hSi_tf : ∀ u ∈ Si, ∀ v ∈ Si, ∀ w ∈ Si, H.Adj u v → H.Adj v w → ¬ H.Adj u w := by
      intro u hu v hv w hw huv hvw huw
      have hmem : (u, v, w) ∈ orderedTriangles H :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hvw, huw.symm⟩
      have hcu : c u = i := (Finset.mem_filter.mp hu).2
      have hcv : c v = i := (Finset.mem_filter.mp hv).2
      have hcw : c w = i := (Finset.mem_filter.mp hw).2
      exact hc_notri (u, v, w) hmem (hcu.trans hcv.symm) (hcv.trans hcw.symm)
    obtain ⟨ki, _, hki_le, fi, hfi⟩ :=
      color_tf_subset H Si hmolloy hdp_D1 hdp2 hSi_deg hSi_tf
    have hki_le_k2 : ki ≤ k2 := by
      apply Nat.le_floor
      calc (ki : ℝ) ≤ 2 * (d_p : ℝ) / Real.log (d_p : ℝ) := hki_le
        _ ≤ 2 * (2 * Real.sqrt f) / (Real.log f / 2) := by
            have hdp_log_pos : 0 < Real.log (d_p : ℝ) := by linarith
            rw [div_le_div_iff₀ hdp_log_pos (by positivity)]
            nlinarith
        _ = 8 * Real.sqrt f / Real.log f := by ring
    refine ⟨fun v => Fin.castLE hki_le_k2 (fi v), ?_⟩
    intro u v hu hv huv heq
    have := Fin.castLE_injective hki_le_k2 heq
    exact hfi u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) huv this
  refine ⟨q * k2, colorable_of_partition H c hpiece, ?_⟩
  push_cast
  calc (q : ℝ) * (k2 : ℝ)
      ≤ (5 * (d : ℝ) / Real.sqrt f) * (8 * Real.sqrt f / Real.log f) :=
        mul_le_mul hq_le hk2_le (Nat.cast_nonneg _) (by positivity)
    _ = 40 * (d : ℝ) / Real.log f := by
        field_simp [ne_of_gt hsqrtf_pos, ne_of_gt hlogf_pos]
        ring

/-- Probabilistic core of the inductive step: finds a `q`-partition of `H` where every
vertex has monochromatic degree `< (1 + 1 / log d) * d'` and total monochromatic ordered
triangles are `≤ 6 * d₁^2 / f`. -/
private lemma aks_inductive_partition {m d q d' d1 : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj]
    (f : ℝ) (hf_pos : 0 < f)
    (hd_ge_100 : (100 : ℝ) ≤ (d : ℝ))
    (hx_gt : (500000 : ℝ) < Real.log (d : ℝ))
    (hHdeg : ∀ v : Fin m, (H.neighborFinset v).card ≤ d)
    (hHtri : ((orderedTriangles H).card : ℝ) ≤ 6 * (d : ℝ) ^ 2 / f)
    (hm_le : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2)
    (hd'_ge : 32 * (Real.log (d : ℝ)) ^ 3 ≤ (d' : ℝ))
    (hq_ge : (d : ℝ) / (d' : ℝ) ≤ (q : ℝ)) (hq1 : 1 ≤ q)
    (hd1_ge : (1 + 1 / Real.log (d : ℝ)) * (d' : ℝ) ≤ (d1 : ℝ)) :
    ∃ c : Fin m → Fin q,
      (∀ v : Fin m, (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ) <
        (1 + 1 / Real.log (d : ℝ)) * (d' : ℝ)) ∧
      (((orderedTriangles H).filter (fun t => c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)).card : ℝ) ≤
        6 * (d1 : ℝ) ^ 2 / f := by
  let x : ℝ := Real.log (d : ℝ)
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_pos : 0 < x := by linarith
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by
    have : (0 : ℝ) < 32 * x ^ 3 := by positivity
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have : Nonempty (Fin m → Fin q) := ⟨fun _ => ⟨0, hq1⟩⟩
  let goodDeg : (Fin m → Fin q) → Prop := fun c =>
    ∀ v : Fin m, (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ) < (1 + 1 / x) * (d' : ℝ)
  have hprob_bad : prob (fun c : Fin m → Fin q => ¬ goodDeg c) ≤ 6 / (d : ℝ) ^ 2 := by
    have hun : prob (fun c : Fin m → Fin q => ¬ goodDeg c) ≤
        ∑ v : Fin m, prob (fun c : Fin m → Fin q =>
          (1 + 1 / x) * (d' : ℝ) ≤
            (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) := by
      have hEq : prob (fun c : Fin m → Fin q => ¬ goodDeg c) =
          prob (fun c : Fin m → Fin q =>
            ∃ v ∈ (Finset.univ : Finset (Fin m)), (1 + 1 / x) * (d' : ℝ) ≤
              (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) := by
        apply prob_congr; intro c; simp [goodDeg]
      rw [hEq]
      exact prob_exists_le Finset.univ _
    have hper_v : ∀ v : Fin m,
        prob (fun c : Fin m → Fin q =>
          (1 + 1 / x) * (d' : ℝ) ≤
            (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ)) ≤
        ((d : ℝ) ^ 4)⁻¹ := by
      intro v
      let δ : ℝ := 1 / x
      let t : ℝ := δ / 4
      have htpos : 0 < t := by positivity
      have ht_le : t ≤ 1 / 2 := by
        dsimp [t, δ]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), div_le_iff₀ hlogd_pos]; linarith
      have hch := prob_same_color_deg_ge H hHdeg hq1 v (M := (1 + δ) * (d' : ℝ)) htpos
      have hdq : (d : ℝ) / (q : ℝ) ≤ (d' : ℝ) := by
        rw [div_le_iff₀ hqpos]
        have := (div_le_iff₀ hd'_pos).mp hq_ge
        linarith
      have hquad := exp_sub_one_le_quad ht_le
      have hmul1 : (Real.exp t - 1) * ((d : ℝ) / (q : ℝ)) ≤ (t + 2 * t ^ 2) * (d' : ℝ) :=
        mul_le_mul hquad hdq (by positivity) (by positivity)
      have hdiff : (t + 2 * t ^ 2) * (d' : ℝ) - t * ((1 + δ) * (d' : ℝ)) =
          -(δ ^ 2 * (d' : ℝ) / 8) := by
        dsimp [t]; ring
      have h8 : 4 * x ≤ δ ^ 2 * (d' : ℝ) / 8 := by
        dsimp [δ]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), one_div_pow, one_div_mul_eq_div,
            le_div_iff₀ (by positivity)]
        have hx3 : x * x ^ 2 = x ^ 3 := by ring
        nlinarith only [hd'_ge, hx3]
      calc prob (fun c : Fin m → Fin q =>
            (1 + 1 / x) * (d' : ℝ) ≤
              (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ))
          ≤ Real.exp ((Real.exp t - 1) * ((d : ℝ) / (q : ℝ)) - t * ((1 + δ) * (d' : ℝ))) := hch
        _ ≤ Real.exp (-(4 * x)) := by
            apply Real.exp_le_exp.mpr; linarith
        _ = ((d : ℝ) ^ 4)⁻¹ := by
            have h4 : (4 : ℝ) * x = ((4 : ℕ) : ℝ) * Real.log (d : ℝ) := by norm_num [x]
            rw [Real.exp_neg, h4, Real.exp_nat_mul, Real.exp_log hdpos]
    calc prob (fun c : Fin m → Fin q => ¬ goodDeg c)
        ≤ ∑ _v : Fin m, ((d : ℝ) ^ 4)⁻¹ := le_trans hun (Finset.sum_le_sum fun v _ => hper_v v)
      _ = (m : ℝ) * ((d : ℝ) ^ 4)⁻¹ := by simp
      _ ≤ (6 * (d : ℝ) ^ 2) * ((d : ℝ) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = 6 / (d : ℝ) ^ 2 := by
          have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
          field_simp [hdne]
  have hprob_good : 1 - 6 / (d : ℝ) ^ 2 ≤ prob goodDeg := by
    have hcompl := prob_compl goodDeg
    linarith
  have hprob_good_pos : 0 < prob goodDeg := by
    have : 6 / (d : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hexp_cond : expect (fun c : Fin m → Fin q =>
      (((orderedTriangles H).filter (fun t => c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)).card : ℝ)) ≤
      (6 * (d1 : ℝ) ^ 2 / f) * prob goodDeg := by
    rw [expect_mono_orderedTriangles H hq1]
    have hq2_ge : (d : ℝ) ^ 2 / (d' : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (d : ℝ) / (d' : ℝ)) hq_ge 2
      rwa [div_pow] at this
    have htri_le : ((orderedTriangles H).card : ℝ) / (q : ℝ) ^ 2 ≤ 6 * (d' : ℝ) ^ 2 / f := by
      rw [div_le_iff₀ (by positivity)]
      calc ((orderedTriangles H).card : ℝ)
          ≤ 6 * (d : ℝ) ^ 2 / f := hHtri
        _ = (6 * (d' : ℝ) ^ 2 / f) * ((d : ℝ) ^ 2 / (d' : ℝ) ^ 2) := by
            field_simp [ne_of_gt hf_pos, ne_of_gt hd'_pos]
        _ ≤ (6 * (d' : ℝ) ^ 2 / f) * (q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hq2_ge (by positivity)
    have hfactor : (d' : ℝ) ^ 2 ≤ (d1 : ℝ) ^ 2 * (1 - 6 / (d : ℝ) ^ 2) := by
      have hd1_sq : (1 + 1 / x) ^ 2 * (d' : ℝ) ^ 2 ≤ (d1 : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hd1_ge 2
        rwa [mul_pow] at this
      have h1_le : 1 / x ≤ 1 / 2 := by
        rw [div_le_iff₀ hlogd_pos]; linarith
      have h6 : 6 / (d : ℝ) ^ 2 ≤ 1 / x := by
        have hx_le_d : x ≤ (d : ℝ) := by linarith [Real.log_le_sub_one_of_pos hdpos]
        rw [div_le_div_iff₀ (by positivity) hlogd_pos]
        nlinarith only [hd_ge_100, hx_le_d]
      have hprod1 : (1 : ℝ) ≤ (1 + 1 / x) ^ 2 * (1 - 6 / (d : ℝ) ^ 2) := by
        have h1x : 0 ≤ 1 / x := by positivity
        have hsq : 1 + 2 * (1 / x) ≤ (1 + 1 / x) ^ 2 := by nlinarith only [sq_nonneg (1 / x)]
        have h1m' : 0 ≤ 1 - 6 / (d : ℝ) ^ 2 := by linarith only [h6, h1_le]
        have hmul := mul_le_mul_of_nonneg_right hsq h1m'
        have hlin : 1 ≤ (1 + 2 * (1 / x)) * (1 - 6 / (d : ℝ) ^ 2) := by
          nlinarith only [h6, h1x, h1_le]
        linarith only [hmul, hlin]
      have h1m : 0 ≤ 1 - 6 / (d : ℝ) ^ 2 := by linarith only [h6, h1_le]
      calc (d' : ℝ) ^ 2 = 1 * (d' : ℝ) ^ 2 := (one_mul _).symm
        _ ≤ ((1 + 1 / x) ^ 2 * (1 - 6 / (d : ℝ) ^ 2)) * (d' : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hprod1 (by positivity)
        _ = ((1 + 1 / x) ^ 2 * (d' : ℝ) ^ 2) * (1 - 6 / (d : ℝ) ^ 2) := by ring
        _ ≤ (d1 : ℝ) ^ 2 * (1 - 6 / (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hd1_sq h1m
    calc ((orderedTriangles H).card : ℝ) / (q : ℝ) ^ 2
        ≤ 6 * (d' : ℝ) ^ 2 / f := htri_le
      _ ≤ 6 * ((d1 : ℝ) ^ 2 * (1 - 6 / (d : ℝ) ^ 2)) / f := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hf_pos)
          linarith
      _ = (6 * (d1 : ℝ) ^ 2 / f) * (1 - 6 / (d : ℝ) ^ 2) := by ring
      _ ≤ (6 * (d1 : ℝ) ^ 2 / f) * prob goodDeg :=
          mul_le_mul_of_nonneg_left hprob_good (by positivity)
  exact exists_of_expect_le_cond
    (G := goodDeg) (B := 6 * (d1 : ℝ) ^ 2 / f) (fun _ => Nat.cast_nonneg _)
    hprob_good_pos hexp_cond

/-- Pure real-algebra closing bound for the inductive step. -/
private lemma aks_step_final_bound {d q d' d1 k2 : ℕ} {f : ℝ}
    (hf_pos : 0 < f) (hlogf_pos : 0 < Real.log f)
    (hdpos : (0 : ℝ) < (d : ℝ)) (hd'_pos : (0 : ℝ) < (d' : ℝ))
    (hx_gt : (500000 : ℝ) < Real.log (d : ℝ))
    (hstep : f < (Real.log (d : ℝ)) ^ 4)
    (hd'_ge : 32 * (Real.log (d : ℝ)) ^ 3 ≤ (d' : ℝ))
    (hq_le_add1 : (q : ℝ) ≤ (d : ℝ) / (d' : ℝ) + 1)
    (hd'x_le_d : (d' : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ))
    (hd1_ge : (1 + 1 / Real.log (d : ℝ)) * (d' : ℝ) ≤ (d1 : ℝ))
    (hd1_le_34 : (d1 : ℝ) ≤ 34 * (Real.log (d : ℝ)) ^ 3)
    (hqd1_le : (q : ℝ) * (d1 : ℝ) ≤ (d : ℝ) * (1 + 4 / Real.log (d : ℝ)))
    (hlogd1_ge : (2000 : ℝ) ≤ Real.log (d1 : ℝ))
    (hk2_le : (k2 : ℝ) ≤ 100 * (1 - 20 / Real.log (d1 : ℝ)) * (d1 : ℝ) / Real.log f) :
    ((q * (k2 + 1) : ℕ) : ℝ) + 1 + 2 * (d : ℝ) / Real.log (d : ℝ) ≤
      100 * (1 - 20 / Real.log (d : ℝ)) * (d : ℝ) / Real.log f := by
  let x : ℝ := Real.log (d : ℝ)
  have hlogd_pos : 0 < x := by linarith
  have hlogd1_pos : 0 < Real.log (d1 : ℝ) := by linarith
  have hx2_ge : x ≤ x ^ 2 := by nlinarith only [hx_gt]
  have hx3_ge_x : x ≤ x ^ 3 := by
    have : x ^ 3 = x * x ^ 2 := by ring
    nlinarith only [hx_gt, hx2_ge, this]
  have hx3_ge1 : (1 : ℝ) ≤ x ^ 3 := by linarith only [hx_gt, hx3_ge_x]
  have hlogd1_le : Real.log (d1 : ℝ) ≤ 4 * Real.log x := by
    have h1 : (d1 : ℝ) ≤ x ^ 4 := by
      have h34 : (34 : ℝ) ≤ x := by linarith only [hx_gt]
      have hx4 : x ^ 4 = x * x ^ 3 := by ring
      nlinarith only [hd1_le_34, h34, hx3_ge1, hx4]
    have hd1_pos : (0 : ℝ) < (d1 : ℝ) := by
      have : 0 ≤ (1 / x) * (d' : ℝ) := by positivity
      linarith only [hd1_ge, hd'_pos, this]
    have h2 : Real.log (d1 : ℝ) ≤ Real.log (x ^ 4) := Real.log_le_log hd1_pos h1
    rw [Real.log_pow] at h2; norm_num at h2; exact h2
  have hlogf_le : Real.log f ≤ 4 * Real.log x := by
    have h1 : Real.log f ≤ Real.log (x ^ 4) := Real.log_le_log hf_pos (le_of_lt hstep)
    rw [Real.log_pow] at h1; norm_num at h1; exact h1
  have hq_plus1_le : (q : ℝ) + 1 ≤ (d : ℝ) / x := by
    have h1 : (q : ℝ) + 1 ≤ 2 * (d : ℝ) / (d' : ℝ) := by
      have hge2 : (2 : ℝ) ≤ (d : ℝ) / (d' : ℝ) := by
        rw [le_div_iff₀ hd'_pos]
        nlinarith only [hd'x_le_d, hx_gt, hd'_pos]
      have h2eq : (d : ℝ) / (d' : ℝ) + (d : ℝ) / (d' : ℝ) = 2 * (d : ℝ) / (d' : ℝ) := by ring
      linarith only [hq_le_add1, hge2, h2eq]
    have h2 : 2 * x ≤ (d' : ℝ) := by linarith only [hd'_ge, hx3_ge_x, hx_gt]
    calc (q : ℝ) + 1 ≤ 2 * (d : ℝ) / (d' : ℝ) := h1
      _ ≤ (d : ℝ) / x := by
          rw [div_le_div_iff₀ hd'_pos hlogd_pos]
          nlinarith only [h2, hdpos]
  have hkey : (3 * Real.log f + 2400) * Real.log (d1 : ℝ) ≤ 2000 * x := by
    let u := Real.sqrt (Real.sqrt x)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlogd_pos)
    have hu4 : u ^ 4 = x := by
      have h1 : u ^ 2 = Real.sqrt x := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mpr hlogd_pos))
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (Real.sqrt x) ^ 2 := by rw [h1]
        _ = x := Real.sq_sqrt (le_of_lt hlogd_pos)
    have hu_ge : (25 : ℝ) ≤ u := by
      by_contra hlt; push Not at hlt
      have hpow := pow_lt_pow_left₀ hlt (le_of_lt hu_pos) (by norm_num : 4 ≠ 0)
      linarith
    have hlogx_u : Real.log x ≤ 4 * u := log_le_four_sqrt_sqrt hlogd_pos
    have h1 : 3 * Real.log f + 2400 ≤ 48 * u + 2400 := by linarith only [hlogf_le, hlogx_u]
    have h2 : Real.log (d1 : ℝ) ≤ 16 * u := by linarith only [hlogd1_le, hlogx_u]
    have h3 : (3 * Real.log f + 2400) * Real.log (d1 : ℝ) ≤ (48 * u + 2400) * (16 * u) :=
      mul_le_mul h1 h2 (le_of_lt hlogd1_pos) (by positivity)
    have h4 : (48 * u + 2400) * (16 * u) ≤ 2000 * u ^ 4 := by
      have hu2 : 625 ≤ u ^ 2 := by nlinarith only [hu_ge]
      have hu3 : 15625 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        nlinarith only [hu_ge, hu2, this]
      have hu4' : u ^ 4 = u ^ 2 * u ^ 2 := by ring
      nlinarith only [hu_ge, hu2, hu3, hu4']
    linarith only [h3, h4, hu4]
  push_cast
  have hqk2_part : (q : ℝ) * (k2 : ℝ) ≤
      100 * (1 + 4 / x) * (1 - 20 / Real.log (d1 : ℝ)) * (d : ℝ) / Real.log f := by
    have h1m : 0 ≤ 1 - 20 / Real.log (d1 : ℝ) := by
      have : 20 / Real.log (d1 : ℝ) ≤ 1 := by rw [div_le_iff₀ hlogd1_pos]; linarith
      linarith
    have hfac_nn : 0 ≤ 100 * (1 - 20 / Real.log (d1 : ℝ)) / Real.log f := by positivity
    calc (q : ℝ) * (k2 : ℝ)
        ≤ (q : ℝ) * (100 * (1 - 20 / Real.log (d1 : ℝ)) * (d1 : ℝ) / Real.log f) :=
          mul_le_mul_of_nonneg_left hk2_le (Nat.cast_nonneg _)
      _ = ((q : ℝ) * (d1 : ℝ)) * (100 * (1 - 20 / Real.log (d1 : ℝ)) / Real.log f) := by ring
      _ ≤ ((d : ℝ) * (1 + 4 / x)) * (100 * (1 - 20 / Real.log (d1 : ℝ)) / Real.log f) :=
          mul_le_mul_of_nonneg_right hqd1_le hfac_nn
      _ = 100 * (1 + 4 / x) * (1 - 20 / Real.log (d1 : ℝ)) * (d : ℝ) / Real.log f := by ring
  have hbrack : 3 * Real.log f / x + 100 * (1 + 4 / x) * (1 - 20 / Real.log (d1 : ℝ)) ≤
      100 * (1 - 20 / x) := by
    have hdiv : (3 * Real.log f + 2400) / x ≤ 2000 / Real.log (d1 : ℝ) := by
      rw [div_le_div_iff₀ hlogd_pos hlogd1_pos]; linarith only [hkey]
    have h8000 : 0 ≤ 8000 / (x * Real.log (d1 : ℝ)) := by positivity
    have hexp : 100 * (1 + 4 / x) * (1 - 20 / Real.log (d1 : ℝ)) =
        100 + 400 / x - 2000 / Real.log (d1 : ℝ) - 8000 / (x * Real.log (d1 : ℝ)) := by
      field_simp [ne_of_gt hlogd_pos, ne_of_gt hlogd1_pos]; ring
    have hsum : 3 * Real.log f / x + 400 / x + 2000 / x = (3 * Real.log f + 2400) / x := by ring
    have hrhs : 100 * (1 - 20 / x) = 100 - 2000 / x := by ring
    linarith only [hdiv, h8000, hexp, hsum, hrhs]
  have htot_k : (q : ℝ) * ((k2 : ℝ) + 1) + 1 + 2 * (d : ℝ) / x ≤
      (3 * Real.log f / x + 100 * (1 + 4 / x) * (1 - 20 / Real.log (d1 : ℝ))) *
        ((d : ℝ) / Real.log f) := by
    have h2 : 3 * Real.log f / x * ((d : ℝ) / Real.log f) = 3 * ((d : ℝ) / x) := by
      field_simp [ne_of_gt hlogf_pos, ne_of_gt hlogd_pos]
    have h3 : 2 * (d : ℝ) / x + (d : ℝ) / x = 3 * ((d : ℝ) / x) := by ring
    have hleft : (q : ℝ) * ((k2 : ℝ) + 1) + 1 + 2 * (d : ℝ) / x =
        (q : ℝ) * (k2 : ℝ) + ((q : ℝ) + 1 + 2 * (d : ℝ) / x) := by ring
    have hright : (3 * Real.log f / x + 100 * (1 + 4 / x) * (1 - 20 / Real.log (d1 : ℝ))) *
        ((d : ℝ) / Real.log f) =
        100 * (1 + 4 / x) * (1 - 20 / Real.log (d1 : ℝ)) * (d : ℝ) / Real.log f +
        3 * Real.log f / x * ((d : ℝ) / Real.log f) := by ring
    linarith only [hqk2_part, hq_plus1_le, h2, h3, hleft, hright]
  calc (q : ℝ) * ((k2 : ℝ) + 1) + 1 + 2 * (d : ℝ) / x
      ≤ (3 * Real.log f / x + 100 * (1 + 4 / x) * (1 - 20 / Real.log (d1 : ℝ))) *
          ((d : ℝ) / Real.log f) := htot_k
    _ ≤ 100 * (1 - 20 / x) * ((d : ℝ) / Real.log f) :=
        mul_le_mul_of_nonneg_right hbrack (by positivity)
    _ = 100 * (1 - 20 / x) * (d : ℝ) / Real.log f := by ring

/-- Inductive step (`f < (log d)^4`): 1-shot `q = ⌈d / d'⌉` partition of `H` with
`d' = ⌈32 (log d)^3⌉` yields `q` subgraphs of max degree `≤ d₁ < d` and `cubedTrace ≤ 6 d₁^2 / f`. -/
private lemma aks_inductive_step {m d : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (f : ℝ) (hf_exp : Real.exp 4000 ≤ f) (hfd : f ≤ (d : ℝ) ^ 2)
    (hstep : f < (Real.log (d : ℝ)) ^ 4)
    (hHdeg : ∀ v : Fin m, (H.neighborFinset v).card ≤ d)
    (hHtri : ((orderedTriangles H).card : ℝ) ≤ 6 * (d : ℝ) ^ 2 / f)
    (hm_le : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2)
    (ih : ∀ d1 < d, f ≤ (d1 : ℝ) ^ 2 → ∀ (m1 : ℕ) (H1 : SimpleGraph (Fin m1)),
      degreeBound H1 d1 → (cubedTrace H1 : ℝ) ≤ 6 * (d1 : ℝ) ^ 2 / f →
      ∃ k : ℕ, H1.Colorable k ∧
        (k : ℝ) ≤ 100 * (1 - 20 / Real.log (d1 : ℝ)) * (d1 : ℝ) / Real.log f) :
    ∃ k : ℕ, H.Colorable k ∧
      (k : ℝ) + 1 + 2 * (d : ℝ) / Real.log (d : ℝ) ≤
        100 * (1 - 20 / Real.log (d : ℝ)) * (d : ℝ) / Real.log f := by
  classical
  have hlogf_ge : (4000 : ℝ) ≤ Real.log f := by
    have := Real.log_le_log (Real.exp_pos 4000) hf_exp
    rwa [Real.log_exp] at this
  have hlogf_pos : 0 < Real.log f := by linarith
  have hf_pos : 0 < f := lt_of_lt_of_le (Real.exp_pos 4000) hf_exp
  have hd_ge_100 : (100 : ℝ) ≤ (d : ℝ) := by
    have h100 : (100 : ℝ) ^ 2 ≤ Real.exp 4000 := by
      have := Real.pow_div_factorial_le_exp (4000 : ℝ) (by norm_num) 2
      have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac] at this; linarith
    have hsq : (100 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by linarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)] at this
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  let x : ℝ := Real.log (d : ℝ)
  have hlogd_pos : 0 < x := by
    have h1 : Real.log f ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log hf_pos hfd
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  have hx_gt : (500000 : ℝ) < x := by
    by_contra hle
    push Not at hle
    have h1 : x ^ 4 ≤ (500000 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hlogd_pos) hle 4
    have h1000 : (500000 : ℝ) < Real.exp 1000 := by
      have := Real.pow_div_factorial_le_exp (1000 : ℝ) (by norm_num) 3
      have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac] at this; linarith
    have hpow4 : (500000 : ℝ) ^ 4 < (Real.exp 1000) ^ 4 :=
      pow_lt_pow_left₀ h1000 (by norm_num) (by norm_num)
    have hexp4 : (Real.exp 1000) ^ 4 = Real.exp 4000 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hx2_ge : x ≤ x ^ 2 := by nlinarith
  have hx3_ge_x : x ≤ x ^ 3 := by
    have : x ^ 3 = x * x ^ 2 := by ring
    nlinarith
  have hx3_ge1 : (1 : ℝ) ≤ x ^ 3 := by linarith
  have hpow5_d : x ^ 5 / 120 ≤ (d : ℝ) := by
    have := pow_five_div_120_le_exp (x := x) (le_of_lt hlogd_pos)
    rwa [Real.exp_log hdpos] at this
  let d' : ℕ := Nat.ceil (32 * x ^ 3)
  have hd'_ge : 32 * x ^ 3 ≤ (d' : ℝ) := Nat.le_ceil _
  have hd'_le : (d' : ℝ) ≤ 33 * x ^ 3 := by
    have hlt : (d' : ℝ) < 32 * x ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by positivity
  let q : ℕ := Nat.ceil ((d : ℝ) / (d' : ℝ))
  have hq_ge : (d : ℝ) / (d' : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_le_add1 : (q : ℝ) ≤ (d : ℝ) / (d' : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hd'x_le_d : (d' : ℝ) * x ≤ (d : ℝ) := by
    have h1 : (d' : ℝ) * x ≤ 33 * x ^ 4 := by
      have : x ^ 3 * x = x ^ 4 := by ring
      nlinarith
    have h2 : 33 * x ^ 4 * 120 ≤ x ^ 5 := by
      have : 33 * 120 ≤ x := by linarith
      have hx5 : x * x ^ 4 = x ^ 5 := by ring
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ x ^ 4)
      linarith
    linarith
  have hq1 : 1 ≤ q := by
    have hge1 : (1 : ℝ) ≤ (d : ℝ) / (d' : ℝ) := by
      rw [le_div_iff₀ hd'_pos]; nlinarith
    have : (1 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  let d1 : ℕ := Nat.ceil ((1 + 1 / x) * (d' : ℝ))
  have hd1_ge : (1 + 1 / x) * (d' : ℝ) ≤ (d1 : ℝ) := Nat.le_ceil _
  have hd1_le_add1 : (d1 : ℝ) ≤ (1 + 1 / x) * (d' : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hd1_le_34 : (d1 : ℝ) ≤ 34 * x ^ 3 := by
    have h1 : (1 / x) * (d' : ℝ) ≤ 33 * x ^ 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hlogd_pos]
      have : x ^ 2 * x = x ^ 3 := by ring
      nlinarith
    have h2 : 33 * x ^ 2 + 1 ≤ x ^ 3 := by
      have : x ^ 3 = x * x ^ 2 := by ring
      nlinarith
    have hexp : (1 + 1 / x) * (d' : ℝ) = (d' : ℝ) + (1 / x) * (d' : ℝ) := by ring
    linarith
  have hd1_lt_d : d1 < d := by
    have hlt : (d1 : ℝ) < (d : ℝ) := by
      have h1 : 34 * x ^ 3 < 34 * x ^ 4 := by
        have : x ^ 4 = x * x ^ 3 := by ring
        nlinarith
      have h2 : 34 * x ^ 4 * 120 ≤ x ^ 5 := by
        have : 34 * 120 ≤ x := by linarith
        have hx5 : x * x ^ 4 = x ^ 5 := by ring
        have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ x ^ 4)
        linarith
      linarith
    exact_mod_cast hlt
  have hf_le_d1sq : f ≤ (d1 : ℝ) ^ 2 := by
    have h1 : x ^ 2 ≤ (d1 : ℝ) := by
      have : (d' : ℝ) ≤ (d1 : ℝ) := by
        have : 0 ≤ (1 / x) * (d' : ℝ) := by positivity
        linarith
      have : x ^ 3 = x * x ^ 2 := by ring
      nlinarith
    have h2 : x ^ 4 ≤ (d1 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      have hx4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
      linarith
    linarith
  have hqd1_le : (q : ℝ) * (d1 : ℝ) ≤ (d : ℝ) * (1 + 4 / x) := by
    have hq_fac : (q : ℝ) ≤ ((d : ℝ) / (d' : ℝ)) * (1 + 1 / x) := by
      have h1 : (1 : ℝ) ≤ ((d : ℝ) / (d' : ℝ)) * (1 / x) := by
        rw [mul_one_div, le_div_iff₀ hlogd_pos, le_div_iff₀ hd'_pos]
        linarith
      have hmul : ((d : ℝ) / (d' : ℝ)) * (1 + 1 / x) =
          (d : ℝ) / (d' : ℝ) + ((d : ℝ) / (d' : ℝ)) * (1 / x) := by ring
      linarith
    have hd1_fac : (d1 : ℝ) ≤ (d' : ℝ) * (1 + 2 / x) := by
      have h1 : (1 : ℝ) ≤ (d' : ℝ) * (1 / x) := by
        rw [mul_one_div, le_div_iff₀ hlogd_pos]
        linarith
      have hmul : (1 + 1 / x) * (d' : ℝ) + (d' : ℝ) * (1 / x) = (d' : ℝ) * (1 + 2 / x) := by ring
      linarith
    have hmul := mul_le_mul hq_fac hd1_fac (by positivity) (by positivity)
    have hsimp : ((d : ℝ) / (d' : ℝ)) * (1 + 1 / x) * ((d' : ℝ) * (1 + 2 / x)) =
        (d : ℝ) * (1 + 3 / x + 2 / x ^ 2) := by
      field_simp [ne_of_gt hd'_pos, ne_of_gt hlogd_pos]
      ring
    rw [hsimp] at hmul
    have h2x2 : 2 / x ^ 2 ≤ 1 / x := by
      rw [div_le_div_iff₀ (by positivity) hlogd_pos]
      have hxsq : x ^ 2 = x * x := by ring
      nlinarith only [hx_gt, hxsq]
    have h14 : 1 + 3 / x + 2 / x ^ 2 ≤ 1 + 4 / x := by
      have : 3 / x + 1 / x = 4 / x := by ring
      linarith only [h2x2, this]
    exact le_trans hmul (mul_le_mul_of_nonneg_left h14 (le_of_lt hdpos))
  obtain ⟨c, hc_good, hc_tri⟩ :=
    aks_inductive_partition H f hf_pos hd_ge_100 hx_gt hHdeg hHtri hm_le hd'_ge hq_ge hq1 hd1_ge
  let B_ih : ℝ := 100 * (1 - 20 / Real.log (d1 : ℝ)) * (d1 : ℝ) / Real.log f
  have hlogd1_ge : (2000 : ℝ) ≤ Real.log (d1 : ℝ) := by
    have h1 : Real.log f ≤ Real.log ((d1 : ℝ) ^ 2) := Real.log_le_log hf_pos hf_le_d1sq
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  have hlogd1_pos : 0 < Real.log (d1 : ℝ) := by linarith
  have hBih_nonneg : 0 ≤ B_ih := by
    have : 20 / Real.log (d1 : ℝ) ≤ 1 := by rw [div_le_iff₀ hlogd1_pos]; linarith
    have : 0 ≤ 1 - 20 / Real.log (d1 : ℝ) := by linarith
    positivity
  let k2 : ℕ := Nat.floor B_ih
  have hk2_le : (k2 : ℝ) ≤ B_ih := Nat.floor_le hBih_nonneg
  have hpiece : ∀ i : Fin q, ∃ fcol : Fin m → Fin (k2 + 1),
      ∀ u v, c u = i → c v = i → H.Adj u v → fcol u ≠ fcol v := by
    intro i
    let Si : Finset (Fin m) := Finset.univ.filter (fun v => c v = i)
    let mi : ℕ := Si.card
    let ei : Fin mi ≃ {v : Fin m // v ∈ Si} := (Fintype.equivFinOfCardEq (by simp [mi])).symm
    let Hi : SimpleGraph (Fin mi) := H.comap (fun y : Fin mi => (ei y).val)
    have hHi_deg : degreeBound Hi d1 := by
      apply degreeBound_comap_subset H Si ei
      intro v hv
      have hcv : c v = i := (Finset.mem_filter.mp hv).2
      have hEq : (H.neighborFinset v).filter (· ∈ Si) =
          (H.neighborFinset v).filter (fun w => c w = c v) := by
        ext w; simp [Si, hcv]
      rw [hEq]
      have hlt := hc_good v
      have : (((H.neighborFinset v).filter (fun w => c w = c v)).card : ℝ) ≤ (d1 : ℝ) :=
        le_trans (le_of_lt hlt) hd1_ge
      exact_mod_cast this
    have hHi_tr : (cubedTrace Hi : ℝ) ≤ 6 * (d1 : ℝ) ^ 2 / f := by
      rw [cubedTrace_eq_card_orderedTriangles]
      have h1 : (orderedTriangles Hi).card ≤
          ((orderedTriangles H).filter (fun t => t.1 ∈ Si ∧ t.2.1 ∈ Si ∧ t.2.2 ∈ Si)).card :=
        orderedTriangles_comap_le H Si ei
      have h2 : ((orderedTriangles H).filter (fun t => t.1 ∈ Si ∧ t.2.1 ∈ Si ∧ t.2.2 ∈ Si)).card ≤
          ((orderedTriangles H).filter (fun t => c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2)).card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, Si, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.1, ht.2.1.trans ht.2.2.1.symm, ht.2.2.1.trans ht.2.2.2.symm⟩
      exact le_trans (by exact_mod_cast le_trans h1 h2) hc_tri
    obtain ⟨ki, hki_col, hki_le⟩ := ih d1 hd1_lt_d hf_le_d1sq mi Hi hHi_deg hHi_tr
    have hki_le_k2 : ki ≤ k2 + 1 := le_trans (Nat.le_floor hki_le) (Nat.le_succ _)
    obtain ⟨fcol, hfcol⟩ :=
      colorable_subset_of_equiv H Si (Nat.succ_pos _) ei (hki_col.mono hki_le_k2)
    exact ⟨fcol, fun u v hu hv huv =>
      hfcol u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) huv⟩
  refine ⟨q * (k2 + 1), colorable_of_partition H c hpiece, ?_⟩
  exact aks_step_final_bound hf_pos hlogf_pos hdpos hd'_pos hx_gt hstep hd'_ge
    hq_le_add1 hd'x_le_d hd1_ge hd1_le_34 hqd1_le hlogd1_ge hk2_le

/-- Core strong-induction theorem for large `f ≥ f₀`. -/
private theorem aks_large_f {D₁ : ℕ}
    (hmolloy : ∀ (m d' : ℕ) (H : SimpleGraph (Fin m)), D₁ ≤ d' → degreeBound H d' →
      cubedTrace H = 0 → ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ 2 * (d' : ℝ) / Real.log (d' : ℝ))
    (f : ℝ)
    (hf_D1 : ((max D₁ 100 : ℕ) : ℝ) ^ 2 ≤ f)
    (hf_exp : Real.exp 4000 ≤ f) :
    ∀ d : ℕ, f ≤ (d : ℝ) ^ 2 →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        degreeBound G d → (cubedTrace G : ℝ) ≤ 6 * (d : ℝ) ^ 2 / f →
        ∃ k : ℕ, G.Colorable k ∧
          (k : ℝ) ≤ 100 * (1 - 20 / Real.log (d : ℝ)) * (d : ℝ) / Real.log f := by
  have hlogf_ge : (4000 : ℝ) ≤ Real.log f := by
    have := Real.log_le_log (Real.exp_pos 4000) hf_exp
    rwa [Real.log_exp] at this
  have hlogf_pos : 0 < Real.log f := by linarith
  have hf_pos : 0 < f := lt_of_lt_of_le (Real.exp_pos 4000) hf_exp
  have hsqrtf_ge_D1 : (max D₁ 100 : ℝ) ≤ Real.sqrt f := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hf_pos)]
    exact_mod_cast hf_D1
  have hsqrtf_ge_100 : (100 : ℝ) ≤ Real.sqrt f := by
    have : (100 : ℝ) ≤ (max D₁ 100 : ℝ) := by exact_mod_cast le_max_right D₁ 100
    linarith
  have hsqrtf_pos : 0 < Real.sqrt f := by linarith
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hfd n G hdeg htr
    classical
    have hdeg' : ∀ v, (G.neighborFinset v).card ≤ d := (degreeBound_iff G).mp hdeg
    have htr' : ((orderedTriangles G).card : ℝ) ≤ 6 * (d : ℝ) ^ 2 / f := by
      rw [cubedTrace_eq_card_orderedTriangles] at htr
      exact_mod_cast htr
    have hd_ge_sqrtf : Real.sqrt f ≤ (d : ℝ) := by
      have := Real.sqrt_le_sqrt hfd
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
    have hdD1 : D₁ ≤ d := by
      have : (D₁ : ℝ) ≤ (max D₁ 100 : ℝ) := by exact_mod_cast le_max_left D₁ 100
      have : (D₁ : ℝ) ≤ (d : ℝ) := by linarith
      exact_mod_cast this
    have hd2 : 2 ≤ d := by
      have : (2 : ℝ) ≤ (d : ℝ) := by linarith
      exact_mod_cast this
    have hlogd_ge_half : Real.log f / 2 ≤ Real.log (d : ℝ) := by
      have h1 : Real.log f ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log hf_pos hfd
      rw [Real.log_pow] at h1; norm_num at h1; linarith
    have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
    -- Strip triangle-free vertices: U = triVerts G, Uc = univ \ U
    let U : Finset (Fin n) := triVerts G
    let Uc : Finset (Fin n) := Finset.univ \ U
    have hUc_deg : ∀ v ∈ Uc, ((G.neighborFinset v).filter (· ∈ Uc)).card ≤ d := fun v _ =>
      le_trans (Finset.card_filter_le _ _) (hdeg' v)
    have hUc_tf : ∀ u ∈ Uc, ∀ v ∈ Uc, ∀ w ∈ Uc, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
      intro u hu v _ w _ huv hvw huw
      exact (Finset.mem_sdiff.mp hu).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, w, huv, hvw, huw.symm⟩)
    obtain ⟨k1, _, hk1_le, f1, hf1⟩ := color_tf_subset G Uc hmolloy hdD1 hd2 hUc_deg hUc_tf
    have hUc_col : ∃ fUc : Fin n → Fin k1, ∀ u ∉ U, ∀ v ∉ U, G.Adj u v → fUc u ≠ fUc v :=
      ⟨f1, fun u hu v hv huv =>
        hf1 u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)
          v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩) huv⟩
    -- Re-index H = G[U] onto Fin m with m ≤ 6 d^2
    let m : ℕ := U.card
    let eU : Fin m ≃ {v : Fin n // v ∈ U} := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let H : SimpleGraph (Fin m) := G.comap (fun x : Fin m => (eU x).val)
    have hHdeg : ∀ v : Fin m, (H.neighborFinset v).card ≤ d :=
      (degreeBound_iff H).mp (degreeBound_comap_subset G U eU fun v _ =>
        le_trans (Finset.card_filter_le _ _) (hdeg' v))
    have hHtri : ((orderedTriangles H).card : ℝ) ≤ 6 * (d : ℝ) ^ 2 / f := by
      have h1 : (orderedTriangles H).card ≤ (orderedTriangles G).card :=
        le_trans (orderedTriangles_comap_le G U eU) (Finset.card_filter_le _ _)
      exact le_trans (by exact_mod_cast h1) htr'
    have hm_le : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by
      have h1 : (m : ℝ) ≤ ((orderedTriangles G).card : ℝ) := by exact_mod_cast card_triVerts_le G
      have hf1 : (1 : ℝ) ≤ f := by linarith [Real.add_one_le_exp (4000 : ℝ)]
      have hdiv : 6 * (d : ℝ) ^ 2 / f ≤ 6 * (d : ℝ) ^ 2 := div_le_self (by positivity) hf1
      linarith
    by_cases hbase : (Real.log (d : ℝ)) ^ 4 ≤ f
    · obtain ⟨kH, hHcol, hkH_le⟩ :=
        aks_base_case H hmolloy f hf_D1 hf_exp hfd hbase hHdeg hHtri hm_le
      have hU_col : ∃ fU : Fin n → Fin (kH + 1), ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → fU u ≠ fU v :=
        colorable_subset_of_equiv G U (Nat.succ_pos _) eU (hHcol.mono (Nat.le_succ _))
      refine ⟨(kH + 1) + k1, colorable_of_union G U hU_col hUc_col, ?_⟩
      have hk1_le_f : (k1 : ℝ) ≤ 4 * (d : ℝ) / Real.log f := by
        calc (k1 : ℝ) ≤ 2 * (d : ℝ) / Real.log (d : ℝ) := hk1_le
          _ ≤ 2 * (d : ℝ) / (Real.log f / 2) := by
              rw [div_le_div_iff₀ hlogd_pos (by positivity)]; nlinarith
          _ = 4 * (d : ℝ) / Real.log f := by ring
      have hone_le : (1 : ℝ) ≤ (d : ℝ) / Real.log f := by
        rw [le_div_iff₀ hlogf_pos]
        have h3 := log_le_four_sqrt_sqrt hf_pos
        have h4 : 4 * Real.sqrt (Real.sqrt f) ≤ Real.sqrt f := by
          have hs : 4 ≤ Real.sqrt (Real.sqrt f) := by
            rw [Real.le_sqrt (by norm_num) (le_of_lt hsqrtf_pos)]; linarith
          have hsq : Real.sqrt (Real.sqrt f) * Real.sqrt (Real.sqrt f) = Real.sqrt f :=
            Real.mul_self_sqrt (le_of_lt hsqrtf_pos)
          nlinarith
        linarith
      have hphi_ge : (99 : ℝ) ≤ 100 * (1 - 20 / Real.log (d : ℝ)) := by
        have : 20 / Real.log (d : ℝ) ≤ 1 / 100 := by rw [div_le_iff₀ hlogd_pos]; linarith
        linarith
      push_cast
      have hsum45 : 40 * (d : ℝ) / Real.log f + 4 * (d : ℝ) / Real.log f + (d : ℝ) / Real.log f =
          45 * ((d : ℝ) / Real.log f) := by ring
      have htot : (kH : ℝ) + 1 + (k1 : ℝ) ≤ 45 * ((d : ℝ) / Real.log f) := by linarith
      calc (kH : ℝ) + 1 + (k1 : ℝ)
          ≤ 45 * ((d : ℝ) / Real.log f) := htot
        _ ≤ 100 * (1 - 20 / Real.log (d : ℝ)) * ((d : ℝ) / Real.log f) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 100 * (1 - 20 / Real.log (d : ℝ)) * (d : ℝ) / Real.log f := by ring
    · push Not at hbase
      obtain ⟨kH, hHcol, hkH_bd⟩ :=
        aks_inductive_step H f hf_exp hfd hbase hHdeg hHtri hm_le ih
      have hU_col : ∃ fU : Fin n → Fin (kH + 1), ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → fU u ≠ fU v :=
        colorable_subset_of_equiv G U (Nat.succ_pos _) eU (hHcol.mono (Nat.le_succ _))
      refine ⟨(kH + 1) + k1, colorable_of_union G U hU_col hUc_col, ?_⟩
      push_cast
      linarith

/-- Clause 2 of `mo-368061` (Alon–Krivelevich–Sudakov 1999). -/
theorem clause2_aks :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ), 2 ≤ d →
        degreeBound G d → 2 ≤ f → f ≤ (d : ℝ) ^ 2 →
        (cubedTrace G : ℝ) ≤ 6 * (d : ℝ) ^ 2 / f →
        ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ C * (d : ℝ) / Real.log f := by
  obtain ⟨D1, _, hD1⟩ := clause1_molloy 1 (by norm_num)
  have hmolloy : ∀ (m d' : ℕ) (H : SimpleGraph (Fin m)), D1 ≤ d' → degreeBound H d' →
      cubedTrace H = 0 → ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ 2 * (d' : ℝ) / Real.log (d' : ℝ) := by
    intro m d' H hd hdeg htr
    obtain ⟨k, hcol, hk⟩ := hD1 m d' H hd hdeg htr
    exact ⟨k, hcol, by linarith⟩
  let f₀ : ℝ := max (((max D1 100 : ℕ) : ℝ) ^ 2) (Real.exp 4000)
  let C : ℝ := max 100 (2 * Real.log f₀)
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro n d G f hd2 hdeg hf2 hfd htr
  have hlogf_pos : 0 < Real.log f := Real.log_pos (by linarith)
  by_cases hflarge : f₀ ≤ f
  · obtain ⟨k, hcol, hk_le⟩ := aks_large_f hmolloy f
      (le_trans (le_max_left _ _) hflarge) (le_trans (le_max_right _ _) hflarge) d hfd n G hdeg htr
    refine ⟨k, hcol, ?_⟩
    have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have h20 : 0 ≤ 20 / Real.log (d : ℝ) := by positivity
    have hC100 : (100 : ℝ) ≤ C := le_max_left _ _
    have hnum : 100 * (1 - 20 / Real.log (d : ℝ)) * (d : ℝ) ≤ C * (d : ℝ) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans hk_le (div_le_div_of_nonneg_right hnum (le_of_lt hlogf_pos))
  · push Not at hflarge
    refine ⟨d + 1, greedy_colorable G hdeg, ?_⟩
    have hlog_le : Real.log f ≤ Real.log f₀ := Real.log_le_log (by linarith) (le_of_lt hflarge)
    have hC_ge : 2 * Real.log f₀ ≤ C := le_max_right _ _
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    rw [le_div_iff₀ hlogf_pos]
    push_cast
    nlinarith

end Clause2

theorem main_proof :
    (∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 2 ≤ D ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n)), D ≤ d → degreeBound G d → cubedTrace G = 0 →
        ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ (1 + ε) * (d : ℝ) / Real.log (d : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ), 2 ≤ d →
        degreeBound G d → 2 ≤ f → f ≤ (d : ℝ) ^ 2 →
        (cubedTrace G : ℝ) ≤ 6 * (d : ℝ) ^ 2 / f →
        ∃ k : ℕ, G.Colorable k ∧ (k : ℝ) ≤ C * (d : ℝ) / Real.log f :=
  ⟨clause1_molloy, clause2_aks⟩

end MO368061

theorem OMA.solution : type_of% @OMA.S_mo_368061.main :=
  MO368061.main_proof
