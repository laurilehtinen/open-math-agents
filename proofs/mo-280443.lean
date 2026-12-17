import OMAStatements.S_mo_280443

section

open scoped BigOperators
open Finset Polynomial

namespace MO280443

open TwoTreePacking KalaiTuple

/-! ### Part 1: Base-`B` `edgePolynomial` coefficient theorem -/

lemma digitExpr_inj {k B : ℕ} (hB : 0 < B) :
    ∀ {m₁ m₂ : Fin k → ℕ}, (∀ i, m₁ i < B) → (∀ i, m₂ i < B) →
      digitExpr B m₁ = digitExpr B m₂ → m₁ = m₂ := by
  induction k with
  | zero =>
    intro m₁ m₂ _ _ _
    funext i; exact Fin.elim0 i
  | succ k ih =>
    intro m₁ m₂ h₁ h₂ heq
    have hsplit : ∀ m : Fin (k + 1) → ℕ,
        digitExpr B m = m 0 + B * digitExpr B (fun i : Fin k => m i.succ) := by
      intro m
      unfold digitExpr
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ]
      simp [Nat.mul_comm, Nat.mul_left_comm]
    rw [hsplit m₁, hsplit m₂] at heq
    have h0 : m₁ 0 = m₂ 0 := by
      have hm1 : (m₁ 0 + B * digitExpr B (fun i => m₁ i.succ)) % B = m₁ 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h₁ 0)]
      have hm2 : (m₂ 0 + B * digitExpr B (fun i => m₂ i.succ)) % B = m₂ 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h₂ 0)]
      rw [← hm1, heq, hm2]
    have hrest : digitExpr B (fun i => m₁ i.succ) = digitExpr B (fun i => m₂ i.succ) := by
      rw [h0] at heq
      have hmul : B * digitExpr B (fun i => m₁ i.succ) = B * digitExpr B (fun i => m₂ i.succ) :=
        Nat.add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_left hB hmul
    have htail := ih (fun i => h₁ i.succ) (fun i => h₂ i.succ) hrest
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

lemma sum_edgeStep_eq_digitExpr {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (B : ℕ) (col : E → Option (Fin k)) :
    ∑ e : E, edgeStep B (col e) = digitExpr B (numEdges col) := by
  unfold digitExpr numEdges
  have h1 : ∀ e : E, edgeStep B (col e) =
      ∑ i : Fin k, if col e = some i then B ^ i.val else 0 := by
    intro e
    cases hc : col e with
    | none => simp [edgeStep]
    | some j =>
      simp only [edgeStep, Option.some.injEq]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · intro h; exact (h (mem_univ j)).elim
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

lemma prod_localFactor {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (allow : E → Fin k → Prop) (B : ℕ) (col : E → Option (Fin k)) :
    ∏ e : E, localFactor allow B e (col e) =
      if admissible allow col then (X : ℤ[X]) ^ (digitExpr B (numEdges col)) else 0 := by
  classical
  by_cases hadm : admissible allow col
  · rw [if_pos hadm]
    have hterm : ∀ e : E, localFactor allow B e (col e) = (X : ℤ[X]) ^ (edgeStep B (col e)) := by
      intro e
      cases hc : col e with
      | none => simp [localFactor, edgeStep]
      | some i => simp [localFactor, edgeStep, hadm e i hc]
    simp_rw [hterm]
    rw [Finset.prod_pow_eq_pow_sum, sum_edgeStep_eq_digitExpr]
  · rw [if_neg hadm]
    unfold admissible at hadm
    push Not at hadm
    rcases hadm with ⟨e, i, hce, hnot⟩
    refine Finset.prod_eq_zero (mem_univ e) ?_
    simp [localFactor, hce, hnot]

lemma edgePolynomial_eq_sum {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (allow : E → Fin k → Prop) :
    edgePolynomial allow =
      ∑ col : E → Option (Fin k),
        if admissible allow col then
          (X : ℤ[X]) ^ (digitExpr (Fintype.card E + 1) (numEdges col))
        else 0 := by
  classical
  have hfac : ∀ e : E,
      (1 + ∑ i : Fin k, if allow e i then (X : ℤ[X]) ^ ((Fintype.card E + 1) ^ i.val) else 0) =
      ∑ c : Option (Fin k), localFactor allow (Fintype.card E + 1) e c := by
    intro e
    rw [Fintype.sum_option]
    simp [localFactor]
  unfold edgePolynomial
  simp_rw [hfac]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun col _ => prod_localFactor allow (Fintype.card E + 1) col

lemma edgePolynomial_coeff {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (allow : E → Fin k → Prop) (q : Fin k → ℕ) (hq : ∀ i, q i ≤ Fintype.card E) :
    (edgePolynomial allow).coeff (digitExpr (Fintype.card E + 1) q) =
      ((univ.filter fun col : E → Option (Fin k) =>
        admissible allow col ∧ ∀ i, numEdges col i = q i).card : ℤ) := by
  classical
  rw [edgePolynomial_eq_sum, finsetSum_coeff]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  by_cases hadm : admissible allow col
  · simp only [hadm, ↓reduceIte, true_and, coeff_X_pow]
    have hiff : digitExpr (Fintype.card E + 1) q = digitExpr (Fintype.card E + 1) (numEdges col) ↔
        ∀ i, numEdges col i = q i := by
      constructor
      · intro h
        have hlt1 : ∀ i, q i < Fintype.card E + 1 := fun i => Nat.lt_succ_of_le (hq i)
        have hlt2 : ∀ i, numEdges col i < Fintype.card E + 1 := fun i =>
          Nat.lt_succ_of_le (Finset.card_le_univ _)
        have heq := digitExpr_inj (Nat.succ_pos _) hlt1 hlt2 h
        intro i; exact (congrFun heq i).symm
      · intro h
        have heq : numEdges col = q := funext h
        rw [heq]
    by_cases he : ∀ i, numEdges col i = q i
    · rw [if_pos (hiff.mpr he), if_pos he]; simp
    · rw [if_neg (fun h => he (hiff.mp h)), if_neg he]; simp
  · simp [hadm]

/-! ### Part 2: Inclusion–exclusion over cuts -/

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ D ∈ S.powerset, (-1 : ℤ) ^ D.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hterm : ∀ D ∈ s.powerset, (-1 : ℤ) ^ (insert a D).card = -((-1 : ℤ) ^ D.card) := by
          intro D hD
          have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
          rw [Finset.card_insert_of_notMem haD, pow_succ]
          simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel,
          if_neg (Finset.insert_ne_empty a s)]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro D hD1 hD2
      rcases Finset.mem_image.mp hD2 with ⟨D', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a D'))

lemma admissible_afterCuts_iff {E C : Type*} [DecidableEq C] {k : ℕ}
    (base : E → Fin k → Prop) (blocks : C → E → Fin k → Prop) (D : Finset C)
    (col : E → Option (Fin k)) :
    admissible (afterCuts base blocks D) col ↔
      admissible base col ∧ ∀ cut ∈ D, ¬ crossed blocks cut col := by
  constructor
  · intro h
    refine ⟨fun e i hce => (h e i hce).1, fun cut hcut ⟨e, i, hce, hblk⟩ => (h e i hce).2 cut hcut hblk⟩
  · rintro ⟨hbase, hnc⟩ e i hce
    exact ⟨hbase e i hce, fun cut hcut hblk => hnc cut hcut ⟨e, i, hce, hblk⟩⟩

lemma inclusion_exclusion_cuts {E C : Type*} [Fintype E] [DecidableEq E] [DecidableEq C] {k : ℕ}
    (base : E → Fin k → Prop) (blocks : C → E → Fin k → Prop) (cuts : Finset C)
    (q : Fin k → ℕ) (hq : ∀ i, q i ≤ Fintype.card E) :
    ∑ D ∈ cuts.powerset, (-1 : ℤ) ^ D.card *
        (edgePolynomial (afterCuts base blocks D)).coeff (digitExpr (Fintype.card E + 1) q) =
      ((univ.filter fun col : E → Option (Fin k) =>
        admissible base col ∧ (∀ i, numEdges col i = q i) ∧
        ∀ cut ∈ cuts, crossed blocks cut col).card : ℤ) := by
  classical
  simp_rw [edgePolynomial_coeff _ q hq, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  by_cases hbq : admissible base col ∧ ∀ i, numEdges col i = q i
  · let bad : Finset C := cuts.filter (fun cut => ¬ crossed blocks cut col)
    have hsum : ∑ D ∈ cuts.powerset, (-1 : ℤ) ^ D.card *
        (if admissible (afterCuts base blocks D) col ∧ ∀ i, numEdges col i = q i then (1 : ℤ) else 0) =
        ∑ D ∈ bad.powerset, (-1 : ℤ) ^ D.card := by
      have hterm : ∀ D ∈ cuts.powerset,
          (-1 : ℤ) ^ D.card *
            (if admissible (afterCuts base blocks D) col ∧ ∀ i, numEdges col i = q i then (1 : ℤ) else 0) =
          if D ∈ bad.powerset then (-1 : ℤ) ^ D.card else 0 := by
        intro D hD
        have hmem : D ∈ bad.powerset ↔ ∀ cut ∈ D, ¬ crossed blocks cut col := by
          rw [Finset.mem_powerset]
          constructor
          · intro h cut hcut; exact (Finset.mem_filter.mp (h hcut)).2
          · intro h cut hcut
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hD hcut, h cut hcut⟩
        by_cases hc : ∀ cut ∈ D, ¬ crossed blocks cut col
        · have hadmD : admissible (afterCuts base blocks D) col :=
            (admissible_afterCuts_iff ..).mpr ⟨hbq.1, hc⟩
          simp [hadmD, hbq.2, hmem.mpr hc]
        · have hnD : ¬ admissible (afterCuts base blocks D) col :=
            fun h => hc ((admissible_afterCuts_iff ..).mp h).2
          simp [hnD, show D ∉ bad.powerset from fun h => hc (hmem.mp h)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
    rw [hsum, sum_powerset_neg_one_pow]
    have hbad : bad = ∅ ↔ ∀ cut ∈ cuts, crossed blocks cut col := by
      rw [Finset.eq_empty_iff_forall_notMem]
      simp [bad]
    by_cases hall : ∀ cut ∈ cuts, crossed blocks cut col
    · simp [hbq.1, hbq.2, hbad.mpr hall]; exact hall
    · simp [hbq.1, hbq.2, hall, show bad ≠ ∅ from fun h => hall (hbad.mp h)]
  · have hzero : ∀ D ∈ cuts.powerset,
        (-1 : ℤ) ^ D.card *
          (if admissible (afterCuts base blocks D) col ∧ ∀ i, numEdges col i = q i then (1 : ℤ) else 0) = 0 := by
      intro D _
      have hn : ¬ (admissible (afterCuts base blocks D) col ∧ ∀ i, numEdges col i = q i) := by
        rintro ⟨ha, hq'⟩
        exact hbq ⟨(admissible_afterCuts_iff ..).mp ha |>.1, hq'⟩
      simp [hn]
    rw [Finset.sum_eq_zero hzero]
    have hn : ¬ (admissible base col ∧ (∀ i, numEdges col i = q i) ∧ ∀ cut ∈ cuts, crossed blocks cut col) :=
      fun ⟨ha, hq', _⟩ => hbq ⟨ha, hq'⟩
    simp [hn]

/-! ### Part 3: Finite graph theory for `TwoTreePacking` -/

lemma joins_symm {V E : Type*} {ab : E → V × V} {e : E} {x y : V}
    (h : Joins ab e x y) : Joins ab e y x :=
  h.elim Or.inr Or.inl

lemma reach_trans {V E : Type*} [DecidableEq V] [DecidableEq E] {ab : E → V × V} {F : Finset E}
    {x y z : V} (h1 : Reach ab F x y) (h2 : Reach ab F y z) : Reach ab F x z := by
  induction h2 with
  | nil => exact h1
  | tail _ he hj ih => exact Reach.tail ih he hj

lemma reach_symm {V E : Type*} [DecidableEq V] [DecidableEq E] {ab : E → V × V} {F : Finset E}
    {x y : V} (h : Reach ab F x y) : Reach ab F y x := by
  induction h with
  | nil => exact Reach.nil
  | tail _ he hj ih =>
    exact reach_trans (Reach.tail Reach.nil he (joins_symm hj)) ih

lemma reach_mono {V E : Type*} [DecidableEq V] [DecidableEq E] {ab : E → V × V}
    {F F' : Finset E} (hsub : F ⊆ F') {x y : V} (h : Reach ab F x y) : Reach ab F' x y := by
  induction h with
  | nil => exact Reach.nil
  | tail _ he hj ih => exact Reach.tail ih (hsub he) hj

lemma reach_of_mem {V E : Type*} [DecidableEq V] [DecidableEq E] {ab : E → V × V}
    {F : Finset E} {e : E} (he : e ∈ F) : Reach ab F (ab e).1 (ab e).2 :=
  Reach.tail Reach.nil he (Or.inl rfl)

lemma reach_insert_iff {V E : Type*} [DecidableEq V] [DecidableEq E] {ab : E → V × V}
    {F : Finset E} {e : E} {x y : V} :
    Reach ab (insert e F) x y ↔
      Reach ab F x y ∨
      (Reach ab F x (ab e).1 ∧ Reach ab F (ab e).2 y) ∨
      (Reach ab F x (ab e).2 ∧ Reach ab F (ab e).1 y) := by
  constructor
  · intro h
    induction h with
    | nil => exact Or.inl Reach.nil
    | @tail a b f _ hf hj ih =>
      rcases mem_insert.mp hf with hfe | hfF
      · rw [hfe] at hj
        rcases hj with hj1 | hj2
        · have ha : a = (ab e).1 := by rw [hj1]
          have hb : b = (ab e).2 := by rw [hj1]
          subst ha; subst hb
          rcases ih with h0 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h0, Reach.nil⟩)
          · exact Or.inr (Or.inl ⟨h1, Reach.nil⟩)
          · exact Or.inl h1
        · have ha : a = (ab e).2 := by rw [hj2]
          have hb : b = (ab e).1 := by rw [hj2]
          subst ha; subst hb
          rcases ih with h0 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h0, Reach.nil⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, Reach.nil⟩)
      · rcases ih with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Reach.tail h0 hfF hj)
        · exact Or.inr (Or.inl ⟨h1, Reach.tail h2 hfF hj⟩)
        · exact Or.inr (Or.inr ⟨h1, Reach.tail h2 hfF hj⟩)
  · rintro (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reach_mono (subset_insert e F) h0
    · exact reach_trans (reach_mono (subset_insert e F) h1)
        (reach_trans (reach_of_mem (mem_insert_self e F)) (reach_mono (subset_insert e F) h2))
    · exact reach_trans (reach_mono (subset_insert e F) h1)
        (reach_trans (reach_symm (reach_of_mem (mem_insert_self e F))) (reach_mono (subset_insert e F) h2))

lemma reach_insert_of_reach {V E : Type*} [DecidableEq V] [DecidableEq E] {ab : E → V × V}
    {F : Finset E} {e : E} (huv : Reach ab F (ab e).1 (ab e).2) (x y : V) :
    Reach ab (insert e F) x y ↔ Reach ab F x y := by
  rw [reach_insert_iff]
  constructor
  · rintro (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h0
    · exact reach_trans h1 (reach_trans huv h2)
    · exact reach_trans h1 (reach_trans (reach_symm huv) h2)
  · exact Or.inl

lemma component_eq_of_reach {V E : Type*} [DecidableEq V] [DecidableEq E] {ab : E → V × V}
    {F : Finset E} {U : Finset V} {x y : V} (h : Reach ab F x y) :
    component ab F U x = component ab F U y := by
  ext z
  simp only [component, mem_filter]
  exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, reach_trans (reach_symm h) hxz⟩,
         fun ⟨hz, hyz⟩ => ⟨hz, reach_trans h hyz⟩⟩

lemma isParts_partsOf {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ab : E → V × V) (F : Finset E) (U : Finset V) :
    IsParts (partsOf ab F U) U := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases mem_image.mp hB with ⟨x, hx, rfl⟩
    exact ⟨x, mem_filter.mpr ⟨hx, Reach.nil⟩⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases mem_image.mp hB₁ with ⟨x, _, rfl⟩
    rcases mem_image.mp hB₂ with ⟨y, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro z hz₁ hz₂
    have hxz := (mem_filter.mp hz₁).2
    have hyz := (mem_filter.mp hz₂).2
    exact hne (component_eq_of_reach (reach_trans hxz (reach_symm hyz)))
  · ext x
    simp only [mem_biUnion, id_eq, partsOf, mem_image]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, hx⟩; exact (mem_filter.mp hx).1
    · intro hx; exact ⟨component ab F U x, ⟨x, hx, rfl⟩, mem_filter.mpr ⟨hx, Reach.nil⟩⟩

lemma partsOf_empty_card {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ab : E → V × V) (U : Finset V) :
    (partsOf ab (∅ : Finset E) U).card = U.card := by
  classical
  unfold partsOf
  rw [Finset.card_image_of_injOn]
  intro x hx y hy hxy
  have h1 : x ∈ component ab (∅ : Finset E) U y := hxy ▸ mem_filter.mpr ⟨hx, Reach.nil⟩
  have hr : Reach ab (∅ : Finset E) y x := (mem_filter.mp h1).2
  cases hr with
  | nil => rfl
  | tail _ he _ => simp at he

lemma partsOf_insert_of_reach {V E : Type*} [DecidableEq V] [DecidableEq E]
    {ab : E → V × V} {F : Finset E} {U : Finset V} {e : E}
    (huv : Reach ab F (ab e).1 (ab e).2) :
    partsOf ab (insert e F) U = partsOf ab F U := by
  classical
  unfold partsOf
  refine Finset.image_congr fun x _ => ?_
  ext z
  simp only [component, mem_filter, reach_insert_of_reach huv]

lemma partsOf_insert_of_not_reach {V E : Type*} [DecidableEq V] [DecidableEq E]
    {ab : E → V × V} {F : Finset E} {U : Finset V} {e : E}
    (heU : Inside ab U e) (hn : ¬ Reach ab F (ab e).1 (ab e).2) :
    (partsOf ab (insert e F) U).card + 1 = (partsOf ab F U).card := by
  classical
  let Cu := component ab F U (ab e).1
  let Cv := component ab F U (ab e).2
  have hCu_mem : Cu ∈ partsOf ab F U := mem_image.mpr ⟨(ab e).1, heU.1, rfl⟩
  have hCv_mem : Cv ∈ partsOf ab F U := mem_image.mpr ⟨(ab e).2, heU.2, rfl⟩
  have hne : Cu ≠ Cv := by
    intro heq
    have hmem : (ab e).2 ∈ Cu := heq ▸ mem_filter.mpr ⟨heU.2, Reach.nil⟩
    exact hn (mem_filter.mp hmem).2
  have hcomp_eq : ∀ x ∈ U,
      component ab (insert e F) U x =
        if component ab F U x = Cu ∨ component ab F U x = Cv then Cu ∪ Cv
        else component ab F U x := by
    intro x hx
    ext z
    by_cases hxc : component ab F U x = Cu ∨ component ab F U x = Cv
    · rw [if_pos hxc, mem_union]
      simp only [Cu, Cv, component, mem_filter, reach_insert_iff]
      have hxu_or_v : Reach ab F x (ab e).1 ∨ Reach ab F x (ab e).2 := by
        rcases hxc with h1 | h2
        · left
          have hm : x ∈ Cu := h1 ▸ mem_filter.mpr ⟨hx, Reach.nil⟩
          exact reach_symm (mem_filter.mp hm).2
        · right
          have hm : x ∈ Cv := h2 ▸ mem_filter.mpr ⟨hx, Reach.nil⟩
          exact reach_symm (mem_filter.mp hm).2
      constructor
      · rintro ⟨hz, hr | ⟨_, h2⟩ | ⟨_, h2⟩⟩
        · rcases hxu_or_v with hxu | hxv
          · exact Or.inl ⟨hz, reach_trans (reach_symm hxu) hr⟩
          · exact Or.inr ⟨hz, reach_trans (reach_symm hxv) hr⟩
        · exact Or.inr ⟨hz, h2⟩
        · exact Or.inl ⟨hz, h2⟩
      · rintro (⟨hz, huz⟩ | ⟨hz, hvz⟩)
        · refine ⟨hz, ?_⟩
          rcases hxu_or_v with hxu | hxv
          · exact Or.inl (reach_trans hxu huz)
          · exact Or.inr (Or.inr ⟨hxv, huz⟩)
        · refine ⟨hz, ?_⟩
          rcases hxu_or_v with hxu | hxv
          · exact Or.inr (Or.inl ⟨hxu, hvz⟩)
          · exact Or.inl (reach_trans hxv hvz)
    · rw [if_neg hxc]
      simp only [component, mem_filter, reach_insert_iff]
      have hnxu : ¬ Reach ab F x (ab e).1 := fun hr => hxc (Or.inl (component_eq_of_reach hr))
      have hnxv : ¬ Reach ab F x (ab e).2 := fun hr => hxc (Or.inr (component_eq_of_reach hr))
      simp [hnxu, hnxv]
  have hparts : partsOf ab (insert e F) U =
      insert (Cu ∪ Cv) ((partsOf ab F U).erase Cu |>.erase Cv) := by
    ext B
    simp only [partsOf, mem_image, mem_insert, mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hcomp_eq x hx]
      by_cases hxc : component ab F U x = Cu ∨ component ab F U x = Cv
      · rw [if_pos hxc]; exact Or.inl rfl
      · rw [if_neg hxc]
        push Not at hxc
        exact Or.inr ⟨hxc.2, hxc.1, x, hx, rfl⟩
    · rintro (rfl | ⟨hne2, hne1, x, hx, rfl⟩)
      · refine ⟨(ab e).1, heU.1, ?_⟩
        rw [hcomp_eq _ heU.1, if_pos (Or.inl rfl)]
      · refine ⟨x, hx, ?_⟩
        rw [hcomp_eq x hx, if_neg (by tauto)]
  have hnotmem : Cu ∪ Cv ∉ ((partsOf ab F U).erase Cu).erase Cv := by
    intro hm
    have hm' := mem_erase.mp (mem_erase.mp hm).2
    rcases mem_image.mp hm'.2 with ⟨x, hx, hBx⟩
    have hu_in : (ab e).1 ∈ component ab F U x := hBx.symm ▸ mem_union_left Cv (mem_filter.mpr ⟨heU.1, Reach.nil⟩)
    have hux : component ab F U x = Cu := component_eq_of_reach (mem_filter.mp hu_in).2
    have hv_in : (ab e).2 ∈ component ab F U x := hBx.symm ▸ mem_union_right Cu (mem_filter.mpr ⟨heU.2, Reach.nil⟩)
    have hvx : component ab F U x = Cv := component_eq_of_reach (mem_filter.mp hv_in).2
    exact hne (hux.symm.trans hvx)
  rw [hparts, card_insert_of_notMem hnotmem]
  have hCv_in : Cv ∈ (partsOf ab F U).erase Cu := mem_erase.mpr ⟨hne.symm, hCv_mem⟩
  have hc1 := card_erase_add_one hCv_in
  have hc2 := card_erase_add_one hCu_mem
  omega

lemma card_le_add_partsOf {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ab : E → V × V) {U : Finset V} :
    ∀ F : Finset E, AllEnds ab F U → U.card ≤ F.card + (partsOf ab F U).card := by
  intro F
  induction F using Finset.induction_on with
  | empty => intro _; rw [card_empty, zero_add, partsOf_empty_card]
  | @insert e F he ih =>
    intro hAll
    have hF : AllEnds ab F U := fun f hf => hAll f (mem_insert_of_mem hf)
    have heU : Inside ab U e := hAll e (mem_insert_self e F)
    have hih := ih hF
    rw [card_insert_of_notMem he]
    by_cases huv : Reach ab F (ab e).1 (ab e).2
    · rw [partsOf_insert_of_reach huv]; omega
    · have hc := partsOf_insert_of_not_reach (U := U) heU huv; omega

lemma cycleFree_iff_card_add_partsOf {V E : Type*} [DecidableEq V] [DecidableEq E]
    {ab : E → V × V} {U : Finset V} {F : Finset E} (hAll : AllEnds ab F U) :
    CycleFree ab F ↔ F.card + (partsOf ab F U).card = U.card := by
  constructor
  · revert hAll
    induction F using Finset.induction_on with
    | empty => intro _ _; rw [card_empty, zero_add, partsOf_empty_card]
    | @insert e F he ih =>
      intro hAll hcf
      have hF : AllEnds ab F U := fun f hf => hAll f (mem_insert_of_mem hf)
      have heU : Inside ab U e := hAll e (mem_insert_self e F)
      have hcfF : CycleFree ab F := fun f hf hr =>
        hcf f (mem_insert_of_mem hf) (reach_mono (erase_subset_erase f (subset_insert e F)) hr)
      have hnr : ¬ Reach ab F (ab e).1 (ab e).2 := by
        have := hcf e (mem_insert_self e F)
        rwa [erase_insert he] at this
      have hih := ih hF hcfF
      have hc := partsOf_insert_of_not_reach (U := U) heU hnr
      rw [card_insert_of_notMem he]
      omega
  · intro heq e he hr
    have hFe : AllEnds ab (F.erase e) U := fun f hf => hAll f (erase_subset e F hf)
    have hle := card_le_add_partsOf ab (F.erase e) hFe
    have hins : insert e (F.erase e) = F := insert_erase he
    have hp : partsOf ab F U = partsOf ab (F.erase e) U := by
      conv_lhs => rw [← hins]
      exact partsOf_insert_of_reach hr
    have hc : (F.erase e).card + 1 = F.card := card_erase_add_one he
    rw [hp] at heq
    omega

lemma connected_iff_partsOf_card_one {V E : Type*} [DecidableEq V] [DecidableEq E]
    {ab : E → V × V} {F : Finset E} {U : Finset V} (hU : U.Nonempty) :
    Connected ab F U ↔ (partsOf ab F U).card = 1 := by
  classical
  constructor
  · rintro ⟨_, hconn⟩
    rcases hU with ⟨x₀, hx₀⟩
    have hp : partsOf ab F U = {U} := by
      ext B
      simp only [partsOf, mem_image, mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        ext y; simp only [component, mem_filter]
        exact ⟨fun h => h.1, fun hy => ⟨hy, hconn x hx y hy⟩⟩
      · rintro rfl
        refine ⟨x₀, hx₀, ?_⟩
        ext y; simp only [component, mem_filter]
        exact ⟨fun h => h.1, fun hy => ⟨hy, hconn x₀ hx₀ y hy⟩⟩
    rw [hp, card_singleton]
  · intro hcard
    rcases card_eq_one.mp hcard with ⟨B, hB⟩
    refine ⟨hU, fun x hx y hy => ?_⟩
    have hxB : component ab F U x = B := mem_singleton.mp (hB ▸ mem_image.mpr ⟨x, hx, rfl⟩)
    have hyB : component ab F U y = B := mem_singleton.mp (hB ▸ mem_image.mpr ⟨y, hy, rfl⟩)
    have hy_in : y ∈ component ab F U x := by
      rw [hxB, ← hyB]; exact mem_filter.mpr ⟨hy, Reach.nil⟩
    exact (mem_filter.mp hy_in).2

lemma spanningTree_iff_connected_card {V E : Type*} [DecidableEq V] [DecidableEq E]
    {ab : E → V × V} {F : Finset E} {U : Finset V} (hAll : AllEnds ab F U) (hU : U.Nonempty) :
    SpanningTree ab F U ↔ Connected ab F U ∧ F.card = U.card - 1 := by
  have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hU
  constructor
  · rintro ⟨_, hconn, hcf⟩
    refine ⟨hconn, ?_⟩
    have hc := (connected_iff_partsOf_card_one hU).mp hconn
    have hsum := (cycleFree_iff_card_add_partsOf hAll).mp hcf
    omega
  · rintro ⟨hconn, hcard⟩
    refine ⟨hAll, hconn, (cycleFree_iff_card_add_partsOf hAll).mpr ?_⟩
    have hc := (connected_iff_partsOf_card_one hU).mp hconn
    omega

lemma connected_iff_all_cuts_crossed {V E : Type*} [DecidableEq V] [DecidableEq E]
    {ab : E → V × V} {F : Finset E} {U : Finset V}
    (hAll : AllEnds ab F U) (hU : U.Nonempty) :
    Connected ab F U ↔
      ∀ S : Finset V, S ⊆ U → S.Nonempty → S ≠ U → ∃ e ∈ F, cutCross ab S e := by
  classical
  constructor
  · rintro ⟨_, hconn⟩ S hSU hSne hSneU
    rcases hSne with ⟨x, hxS⟩
    have hdiff : (U \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hUS; exact hSneU (Subset.antisymm hSU hUS)
    rcases hdiff with ⟨y, hy⟩
    rcases mem_sdiff.mp hy with ⟨hyU, hyS⟩
    have hr := hconn x (hSU hxS) y hyU
    clear hconn hSU hSneU hyU hy
    induction hr with
    | nil => exact (hyS hxS).elim
    | @tail a b e hab he hj ih =>
      by_cases haS : a ∈ S
      · refine ⟨e, he, ?_⟩
        rcases hj with hj1 | hj2
        · left; rw [hj1]; exact ⟨haS, hyS⟩
        · right; rw [hj2]; exact ⟨haS, hyS⟩
      · exact ih haS
  · intro hcut
    rcases hU with ⟨x₀, hx₀⟩
    let S := component ab F U x₀
    have hSU : S ⊆ U := filter_subset _ _
    have hSne : S.Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, Reach.nil⟩⟩
    have hS_eq : S = U := by
      by_contra hne
      rcases hcut S hSU hSne hne with ⟨e, he, hcross⟩
      have heU := hAll e he
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1r := (mem_filter.mp h1).2
        exact h2 (mem_filter.mpr ⟨heU.2, reach_trans h1r (reach_of_mem he)⟩)
      · have h1r := (mem_filter.mp h1).2
        exact h2 (mem_filter.mpr ⟨heU.1, reach_trans h1r (reach_symm (reach_of_mem he))⟩)
    refine ⟨⟨x₀, hx₀⟩, fun x hx y hy => ?_⟩
    have hxS : x ∈ S := hS_eq ▸ hx
    have hyS : y ∈ S := hS_eq ▸ hy
    exact reach_trans (reach_symm (mem_filter.mp hxS).2) (mem_filter.mp hyS).2

/-! ### Part 4: Tree tuples, `T(n, k)` (Clause 1), and `R(n, k)` (Clause 3) -/

lemma treeColorCount_eq_treeCoefficient {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {k : ℕ} (ab : E → V × V) (W : Fin k → Finset V) :
    (treeColorCount ab W : ℤ) = treeCoefficient ab W := by
  classical
  unfold treeColorCount treeCoefficient
  set q : Fin k → ℕ := fun i => (W i).card - 1
  by_cases hcond : (∀ i, (W i).Nonempty) ∧ (∀ i, q i ≤ Fintype.card E)
  · rw [if_pos hcond]
    rcases hcond with ⟨hWne, hqle⟩
    rw [inclusion_exclusion_cuts (treeBase ab W) (treeBlock ab) (treeCuts W) q hqle]
    congr 1
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hst
      refine ⟨fun e i hci => (hst i).1 e (mem_filter.mpr ⟨mem_univ _, hci⟩),
        fun i => ?_, fun cut hcut => ?_⟩
      · have hcard := ((spanningTree_iff_connected_card (hst i).1 (hWne i)).mp (hst i)).2
        simpa [numEdges, selected] using hcard
      · rcases mem_filter.mp hcut with ⟨_, hsub, hne, hneW⟩
        have hconn := (hst cut.1).2.1
        rcases (connected_iff_all_cuts_crossed (hst cut.1).1 (hWne cut.1)).mp hconn
          cut.2 hsub hne hneW with ⟨e, he, hcross⟩
        exact ⟨e, cut.1, (mem_filter.mp he).2, rfl, hcross⟩
    · rintro ⟨hadm, hnum, hcross⟩ i
      have hAll : AllEnds ab (selected c i) (W i) := fun e he =>
        hadm e i (mem_filter.mp he).2
      rw [spanningTree_iff_connected_card hAll (hWne i)]
      refine ⟨(connected_iff_all_cuts_crossed hAll (hWne i)).mpr ?_, ?_⟩
      · intro S hSU hSne hSneW
        have hcut_mem : (i, S) ∈ treeCuts W :=
          mem_filter.mpr ⟨mem_univ _, hSU, hSne, hSneW⟩
        rcases hcross (i, S) hcut_mem with ⟨e, j, hcj, hji, hcr⟩
        subst hji
        exact ⟨e, mem_filter.mpr ⟨mem_univ _, hcj⟩, hcr⟩
      · simpa [numEdges, selected] using hnum i
  · rw [if_neg hcond]
    have hempty : (univ.filter (fun c : E → Option (Fin k) =>
        ∀ i, SpanningTree ab (selected c i) (W i))) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro c hc
      have hst := (mem_filter.mp hc).2
      apply hcond
      refine ⟨fun i => (hst i).2.1.1, fun i => ?_⟩
      have hcard := ((spanningTree_iff_connected_card (hst i).1 (hst i).2.1.1).mp (hst i)).2
      dsimp only [q]
      rw [← hcard]
      exact Finset.card_le_univ _
    rw [hempty, card_empty, Nat.cast_zero]

lemma selected_paint {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    {F : Fin k → Finset E} (hdisj : disjointLayers F) (i : Fin k) :
    selected (paint F) i = F i := by
  classical
  ext e
  dsimp only [selected]
  rw [Finset.mem_filter]
  simp only [mem_univ, true_and]
  unfold paint
  constructor
  · intro h
    split_ifs at h with hex
    have hj : Classical.choose hex = i := Option.some.inj h
    exact hj ▸ Classical.choose_spec hex
  · intro he
    have hex : ∃ j, e ∈ F j := ⟨i, he⟩
    rw [dif_pos hex]
    congr 1
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) he

lemma paint_selected {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (c : E → Option (Fin k)) :
    paint (selected c) = c := by
  classical
  funext e
  unfold paint
  cases hce : c e with
  | none =>
    rw [dif_neg]
    rintro ⟨i, hi⟩
    have hci : c e = some i := (mem_filter.mp hi).2
    rw [hce] at hci
    cases hci
  | some i =>
    have hex : ∃ j, e ∈ selected c j := ⟨i, mem_filter.mpr ⟨mem_univ _, hce⟩⟩
    rw [dif_pos hex]
    have hspec : c e = some (Classical.choose hex) := (mem_filter.mp (Classical.choose_spec hex)).2
    rw [hce] at hspec
    exact Option.some.inj hspec ▸ rfl

lemma disjointLayers_selected {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (c : E → Option (Fin k)) :
    disjointLayers (selected c) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro e hi hj
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  exact hij (Option.some.inj (h1.symm.trans h2))

lemma orderedTreeTupleCount_eq_treeColorCount {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {k : ℕ} (ab : E → V × V) (W : Fin k → Finset V) :
    orderedTreeTupleCount ab W = treeColorCount ab W := by
  classical
  unfold orderedTreeTupleCount treeColorCount
  refine Finset.card_bij (fun F _ => paint F) ?_ ?_ ?_
  · intro F hF
    rcases (mem_filter.mp hF).2 with ⟨hdisj, hst⟩
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    rw [selected_paint hdisj i]
    exact hst i
  · intro F₁ hF₁ F₂ hF₂ heq
    have hd1 := (mem_filter.mp hF₁).2.1
    have hd2 := (mem_filter.mp hF₂).2.1
    funext i
    rw [← selected_paint hd1 i, ← selected_paint hd2 i, heq]
  · intro c hc
    refine ⟨selected c, ?_, paint_selected c⟩
    exact mem_filter.mpr ⟨mem_univ _, disjointLayers_selected c, (mem_filter.mp hc).2⟩

lemma orderedTreeTupleCount_eq_treeCoefficient {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {k : ℕ} (ab : E → V × V) (W : Fin k → Finset V) :
    (orderedTreeTupleCount ab W : ℤ) = treeCoefficient ab W := by
  rw [orderedTreeTupleCount_eq_treeColorCount, treeColorCount_eq_treeCoefficient]

theorem clause1 (n k : ℕ) :
    (KalaiTuple.T n k : ℤ) =
      KalaiTuple.treeCoefficient (KalaiTuple.ends (n := n))
        (fun _ : Fin k => (univ : Finset (Fin n))) :=
  orderedTreeTupleCount_eq_treeCoefficient _ _

lemma q3Count_eq_sum {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {k : ℕ} (ab : E → V × V) :
    q3Count (k := k) ab =
      ∑ W ∈ (univ : Finset (Fin k → Finset V)).filter Q3Sizes, orderedTreeTupleCount ab W := by
  classical
  unfold q3Count orderedTreeTupleCount
  have hcard :
      (univ.filter (fun p : (Fin k → Finset V) × (Fin k → Finset E) =>
        Q3Sizes p.1 ∧ disjointLayers p.2 ∧ ∀ i, SpanningTree ab (p.2 i) (p.1 i))).card =
      (((univ : Finset (Fin k → Finset V)).filter Q3Sizes).sigma
        (fun W => univ.filter (fun F : Fin k → Finset E =>
          disjointLayers F ∧ ∀ i, SpanningTree ab (F i) (W i)))).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      rcases (mem_filter.mp hp).2 with ⟨hQ, hdisj, hst⟩
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hQ⟩,
        mem_filter.mpr ⟨mem_univ _, hdisj, hst⟩⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      have h1 : _ := congrArg Sigma.fst heq
      have h2 : _ := congrArg Sigma.snd heq
      simp only at h1 h2
      subst h1; subst h2; rfl
    · intro s hs
      rcases mem_sigma.mp hs with ⟨h1, h2⟩
      exact ⟨(s.1, s.2), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1).2,
        (mem_filter.mp h2).2⟩, rfl⟩
  rw [hcard, Finset.card_sigma]

theorem clause3 (n k : ℕ) :
    (KalaiTuple.R n k : ℤ) =
      ∑ W ∈ (univ : Finset (Fin k → Finset (Fin n))).filter KalaiTuple.Q3Sizes,
        KalaiTuple.treeCoefficient (KalaiTuple.ends (n := n)) W := by
  unfold KalaiTuple.R
  rw [q3Count_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun W _ => orderedTreeTupleCount_eq_treeCoefficient _ W

/-! ### Part 5: Forest tuples `F(n, k)` (Clause 5) and rooted forests (Clauses 6 & 7) -/

lemma validParts_componentFamily {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {k : ℕ} {ab : E → V × V} {F : Fin k → Finset E}
    (hF : validForests ab F) :
    validParts (componentFamily ab F) := by
  intro i
  rcases hF.2 i with ⟨hlt, hcard, hcf⟩
  have hAll : AllEnds ab (F i) univ := fun _ _ => ⟨mem_univ _, mem_univ _⟩
  have hsum := (cycleFree_iff_card_add_partsOf hAll).mp hcf
  have hcardV : (univ : Finset V).card = Fintype.card V := Finset.card_univ
  refine ⟨hlt, ?_, isParts_partsOf ab (F i) univ⟩
  dsimp [componentFamily]
  omega

lemma reach_edgesInside_component {E V : Type*} [Fintype V] [DecidableEq E] [DecidableEq V]
    {ab : E → V × V} {G : Finset E} {x₀ x y : V}
    (hx : x ∈ component ab G univ x₀) (hr : Reach ab G x y) :
    Reach ab (edgesInside ab G (component ab G univ x₀)) x y := by
  classical
  induction hr with
  | nil => exact Reach.nil
  | @tail a b e hab he hj ih =>
    have ha_in : a ∈ component ab G univ x₀ :=
      mem_filter.mpr ⟨mem_univ _, reach_trans (mem_filter.mp hx).2 hab⟩
    have hb_in : b ∈ component ab G univ x₀ :=
      mem_filter.mpr ⟨mem_univ _, reach_trans (mem_filter.mp ha_in).2 (Reach.tail Reach.nil he hj)⟩
    have he_in : e ∈ edgesInside ab G (component ab G univ x₀) := by
      refine mem_filter.mpr ⟨he, ?_⟩
      unfold Inside
      rcases hj with hj1 | hj2
      · rw [hj1]; exact ⟨ha_in, hb_in⟩
      · rw [hj2]; exact ⟨hb_in, ha_in⟩
    exact Reach.tail ih he_in hj

lemma forestFiber_card_eq_orderedTreeTupleCount {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {k : ℕ} (ab : E → V × V)
    {P : Fin k → Finset (Finset V)} (hP : validParts P) :
    (forestFiber ab P).card = orderedTreeTupleCount ab (flat P) := by
  classical
  unfold forestFiber orderedTreeTupleCount
  refine Finset.card_bij (fun F _ => splitLayers ab P F) ?_ ?_ ?_
  · intro F hF
    rcases (mem_filter.mp hF).2 with ⟨hvalid, hcomp⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      set p₁ := (blockIndex P).symm j₁
      set p₂ := (blockIndex P).symm j₂
      have hpne : p₁ ≠ p₂ := fun h => hne ((blockIndex P).symm.injective h)
      rcases mem_filter.mp he₁ with ⟨heF₁, heB₁⟩
      rcases mem_filter.mp he₂ with ⟨heF₂, heB₂⟩
      by_cases hi : p₁.val.1 = p₂.val.1
      · have hBne : p₁.val.2 ≠ p₂.val.2 := by
          intro hB
          apply hpne
          apply Subtype.ext
          exact Prod.ext hi hB
        have hB2_mem : p₂.val.2 ∈ P p₁.val.1 := hi ▸ p₂.property
        have hdisj := (hP p₁.val.1).2.2.disjoint p₁.property hB2_mem hBne
        exact Finset.disjoint_left.mp hdisj heB₁.1 heB₂.1
      · exact Finset.disjoint_left.mp (hvalid.1 hi) heF₁ heF₂
    · intro j
      set p := (blockIndex P).symm j
      set i := p.val.1
      set B := p.val.2
      have hBi : B ∈ partsOf ab (F i) univ := by
        have h := congrFun hcomp i
        dsimp only [componentFamily] at h
        rw [h]
        exact p.property
      rcases mem_image.mp hBi with ⟨x₀, _, hx₀B⟩
      refine ⟨fun e he => (mem_filter.mp he).2, ?_, ?_⟩
      · refine ⟨(hP i).2.2.nonempty B p.property, fun x hx y hy => ?_⟩
        change x ∈ B at hx
        change y ∈ B at hy
        change Reach ab (edgesInside ab (F i) B) x y
        rw [← hx₀B] at hx hy ⊢
        have hxy : Reach ab (F i) x y :=
          reach_trans (reach_symm (mem_filter.mp hx).2) (mem_filter.mp hy).2
        exact reach_edgesInside_component hx hxy
      · intro e he hr
        have hsub : (edgesInside ab (F i) B).erase e ⊆ (F i).erase e :=
          erase_subset_erase e (filter_subset _ _)
        exact (hvalid.2 i).2.2 e (mem_filter.mp he).1 (reach_mono hsub hr)
  · intro F₁ hF₁ F₂ hF₂ heq
    have hcomp1 := (mem_filter.mp hF₁).2.2
    have hcomp2 := (mem_filter.mp hF₂).2.2
    have hrecon : ∀ F : Fin k → Finset E, componentFamily ab F = P →
        joinLayers P (splitLayers ab P F) = F := by
      intro F hcomp
      funext i
      ext e
      simp only [joinLayers, mem_biUnion, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨B, hB, he⟩
        have hidx : (blockIndex P).symm (blockAt P i ⟨B, hB⟩) = ⟨(i, B), hB⟩ :=
          (blockIndex P).symm_apply_apply _
        dsimp [splitLayers, flat] at he
        rw [hidx] at he
        exact (mem_filter.mp he).1
      · intro he
        let B := component ab (F i) univ (ab e).1
        have hB : B ∈ P i := by
          rw [← hcomp]; exact mem_image.mpr ⟨(ab e).1, mem_univ _, rfl⟩
        refine ⟨B, hB, ?_⟩
        have hidx : (blockIndex P).symm (blockAt P i ⟨B, hB⟩) = ⟨(i, B), hB⟩ :=
          (blockIndex P).symm_apply_apply _
        dsimp [splitLayers, flat]
        rw [hidx]
        exact mem_filter.mpr ⟨he, mem_filter.mpr ⟨mem_univ _, Reach.nil⟩,
          mem_filter.mpr ⟨mem_univ _, reach_of_mem he⟩⟩
    rw [← hrecon F₁ hcomp1, ← hrecon F₂ hcomp2, heq]
  · intro T hT
    rcases (mem_filter.mp hT).2 with ⟨hdisjT, hstT⟩
    let F := joinLayers P T
    have hB_reach : ∀ (i : Fin k) (B : Finset V) (hB : B ∈ P i) (x : V),
        x ∈ B → component ab (F i) univ x = B := by
      intro i B hB x hx
      ext y
      simp only [component, mem_filter, mem_univ, true_and]
      constructor
      · intro hr
        induction hr with
        | nil => exact hx
        | @tail a b e hab he hj ih =>
          rcases mem_biUnion.mp he with ⟨B', _, heB'⟩
          have hAllB' := (hstT (blockAt P i B')).1 e heB'
          have hflatB' : flat P (blockAt P i B') = B'.val := by
            dsimp [flat, blockAt]
            rw [(blockIndex P).symm_apply_apply]
          rw [hflatB'] at hAllB'
          have haB' : a ∈ B'.val := by
            rcases hj with hj1 | hj2
            · have := hAllB'.1; rw [hj1] at this; exact this
            · have := hAllB'.2; rw [hj2] at this; exact this
          have hBeq : B'.val = B := by
            by_contra hne
            exact Finset.disjoint_left.mp ((hP i).2.2.disjoint B'.property hB hne) haB' ih
          rcases hj with hj1 | hj2
          · have := hAllB'.2; rw [hj1, hBeq] at this; exact this
          · have := hAllB'.1; rw [hj2, hBeq] at this; exact this
      · intro hy
        have hconn := (hstT (blockAt P i ⟨B, hB⟩)).2.1
        have hflatB : flat P (blockAt P i ⟨B, hB⟩) = B := by
          dsimp [flat, blockAt]
          rw [(blockIndex P).symm_apply_apply]
        rw [hflatB] at hconn
        have hsub : T (blockAt P i ⟨B, hB⟩) ⊆ F i :=
          Finset.subset_biUnion_of_mem (fun B' : P i => T (blockAt P i B')) (mem_attach _ ⟨B, hB⟩)
        exact reach_mono hsub (hconn.2 x hx y hy)
    have hcompF : componentFamily ab F = P := by
      funext i
      ext B
      simp only [componentFamily, partsOf, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        have hxU : x ∈ (P i).biUnion id := by rw [(hP i).2.2.cover]; exact mem_univ x
        rcases mem_biUnion.mp hxU with ⟨B', hB', hxB'⟩
        rw [hB_reach i B' hB' x hxB']
        exact hB'
      · intro hB
        rcases (hP i).2.2.nonempty B hB with ⟨x, hx⟩
        exact ⟨x, hB_reach i B hB x hx⟩
    have hvalidF : validForests ab F := by
      refine ⟨?_, fun i => ?_⟩
      · intro i₁ i₂ hne
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases mem_biUnion.mp he₁ with ⟨B₁, _, h1⟩
        rcases mem_biUnion.mp he₂ with ⟨B₂, _, h2⟩
        have hidx_ne : blockAt P i₁ B₁ ≠ blockAt P i₂ B₂ := by
          intro heq
          have := (blockIndex P).injective heq
          have := congrArg (fun p : BlockIndex P => p.val.1) this
          exact hne this
        exact Finset.disjoint_left.mp (hdisjT hidx_ne) h1 h2
      · have hcardF : (F i).card = ∑ B ∈ (P i).attach, (T (blockAt P i B)).card := by
          refine Finset.card_biUnion fun B₁ _ B₂ _ hne => ?_
          apply hdisjT
          intro heq
          have := (blockIndex P).injective heq
          apply hne
          apply Subtype.ext
          exact congrArg (fun p : BlockIndex P => p.val.2) this
        have hcard_sum : (F i).card + (P i).card = Fintype.card V := by
          have h1 : ∑ B ∈ (P i).attach, (T (blockAt P i B)).card =
              ∑ B ∈ (P i).attach, (B.val.card - 1) := by
            refine Finset.sum_congr rfl fun B _ => ?_
            have hflatB : flat P (blockAt P i B) = B.val := by
              dsimp [flat, blockAt]; rw [(blockIndex P).symm_apply_apply]
            have hstB := hstT (blockAt P i B)
            rw [hflatB] at hstB
            exact ((spanningTree_iff_connected_card hstB.1 ((hP i).2.2.nonempty B.val B.property)).mp hstB).2
          have h2 : ∑ B ∈ (P i).attach, (B.val.card - 1) + (P i).attach.card =
              ∑ B ∈ (P i).attach, B.val.card := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun B _ => ?_
            have hpos : 1 ≤ B.val.card := Finset.card_pos.mpr ((hP i).2.2.nonempty B.val B.property)
            omega
          have h3 : ∑ B ∈ (P i).attach, B.val.card = ∑ B ∈ P i, B.card :=
            Finset.sum_attach (P i) (fun B => B.card)
          have h4 : ∑ B ∈ P i, B.card = ((P i).biUnion id).card := by
            symm
            exact Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne => (hP i).2.2.disjoint hB₁ hB₂ hne
          rw [hcardF, h1, ← Finset.card_attach (s := P i), h2, h3, h4, (hP i).2.2.cover,
            Finset.card_univ]
        have hPi_card : (P i).card = i.val + 1 := (hP i).2.1
        have hlt : i.val < Fintype.card V := (hP i).1
        refine ⟨hlt, by omega, ?_⟩
        have hAll : AllEnds ab (F i) univ := fun _ _ => ⟨mem_univ _, mem_univ _⟩
        rw [cycleFree_iff_card_add_partsOf hAll]
        have hp_eq : partsOf ab (F i) univ = P i := congrFun hcompF i
        rw [hp_eq, Finset.card_univ]
        exact hcard_sum
    refine ⟨F, mem_filter.mpr ⟨mem_univ _, hvalidF, hcompF⟩, ?_⟩
    funext j
    set p := (blockIndex P).symm j
    set i := p.val.1
    set B := p.val.2
    have hbat : blockAt P i ⟨B, p.property⟩ = j := by
      dsimp [blockAt, i, B, p]; exact (blockIndex P).apply_symm_apply j
    ext e
    dsimp only [splitLayers, edgesInside]
    rw [Finset.mem_filter]
    dsimp only [flat]
    constructor
    · rintro ⟨heF, heB⟩
      rcases mem_biUnion.mp heF with ⟨B', _, heB'⟩
      have hAllB' := (hstT (blockAt P i B')).1 e heB'
      have hflatB' : flat P (blockAt P i B') = B'.val := by
        dsimp [flat, blockAt]; rw [(blockIndex P).symm_apply_apply]
      rw [hflatB'] at hAllB'
      have hBeq : B'.val = B := by
        by_contra hne
        exact Finset.disjoint_left.mp ((hP i).2.2.disjoint B'.property p.property hne)
          hAllB'.1 heB.1
      have hB'eq : B' = ⟨B, p.property⟩ := Subtype.ext hBeq
      rw [hB'eq, hbat] at heB'
      exact heB'
    · intro heT
      have hAllj := (hstT j).1 e heT
      refine ⟨mem_biUnion.mpr ⟨⟨B, p.property⟩, mem_attach _ _, hbat.symm ▸ heT⟩, hAllj⟩

lemma forestFiber_card_eq_treeCoefficient {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {k : ℕ} (ab : E → V × V)
    {P : Fin k → Finset (Finset V)} (hP : validParts P) :
    ((forestFiber ab P).card : ℤ) = treeCoefficient ab (flat P) := by
  rw [forestFiber_card_eq_orderedTreeTupleCount ab hP, orderedTreeTupleCount_eq_treeCoefficient]

lemma sum_forestTuples_eq_sum_partsTuples {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {k : ℕ} (ab : E → V × V)
    (w : (Fin k → Finset (Finset V)) → ℕ) :
    ∑ F ∈ forestTuples (k := k) ab, w (componentFamily ab F) =
      ∑ P ∈ partsTuples V k, (forestFiber ab P).card * w P := by
  classical
  have h1 := Finset.sum_fiberwise_of_maps_to (s := forestTuples (k := k) ab)
    (t := partsTuples V k) (g := componentFamily ab)
    (f := fun F => w (componentFamily ab F))
    (fun F hF => mem_filter.mpr ⟨mem_univ _, validParts_componentFamily (mem_filter.mp hF).2⟩)
  rw [← h1]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hfilt : (forestTuples (k := k) ab).filter (fun F => componentFamily ab F = P) =
      forestFiber ab P := by
    ext F
    simp only [forestTuples, forestFiber, mem_filter, mem_univ, true_and]
  rw [hfilt]
  calc ∑ F ∈ forestFiber ab P, w (componentFamily ab F)
      = ∑ _F ∈ forestFiber ab P, w P :=
          Finset.sum_congr rfl fun F hF => by rw [(mem_filter.mp hF).2.2]
    _ = (forestFiber ab P).card * w P := by rw [Finset.sum_const, smul_eq_mul]

theorem clause5 (n k : ℕ) :
    (KalaiTuple.F n k : ℤ) =
      ∑ P ∈ KalaiTuple.partsTuples (Fin n) k,
        KalaiTuple.treeCoefficient (KalaiTuple.ends (n := n)) (KalaiTuple.flat P) := by
  unfold KalaiTuple.F
  have h := sum_forestTuples_eq_sum_partsTuples (k := k) (KalaiTuple.ends (n := n)) (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P hP =>
    forestFiber_card_eq_treeCoefficient _ (mem_filter.mp hP).2

theorem clause6 (n k : ℕ) :
    (KalaiTuple.Gfree n k : ℤ) =
      ∑ P ∈ KalaiTuple.partsTuples (Fin n) k,
        ((∏ p : KalaiTuple.BlockIndex P, p.val.2.card : ℕ) : ℤ) *
        KalaiTuple.treeCoefficient (KalaiTuple.ends (n := n)) (KalaiTuple.flat P) := by
  unfold KalaiTuple.Gfree
  rw [Fintype.card_sigma]
  let w : (Fin k → Finset (Finset (Fin n))) → ℕ := fun P => ∏ p : BlockIndex P, p.val.2.card
  have hpi : ∀ F : forestTuples (k := k) (KalaiTuple.ends (n := n)),
      Fintype.card (RootAssignments (componentFamily (KalaiTuple.ends (n := n)) F.val)) =
      w (componentFamily (KalaiTuple.ends (n := n)) F.val) := by
    intro F
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun p _ => Fintype.card_coe p.val.2
  simp_rw [hpi]
  rw [Finset.univ_eq_attach,
    Finset.sum_attach (forestTuples (k := k) (KalaiTuple.ends (n := n)))
      (fun F => w (componentFamily (KalaiTuple.ends (n := n)) F)),
    sum_forestTuples_eq_sum_partsTuples _ w, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Nat.cast_mul, mul_comm, forestFiber_card_eq_treeCoefficient _ (mem_filter.mp hP).2]

theorem clause7 (n k : ℕ) :
    (KalaiTuple.GfirstUnmarked n k : ℤ) =
      ∑ P ∈ KalaiTuple.partsTuples (Fin n) k,
        ((∏ p : KalaiTuple.BlockIndex P, if p.val.1.val = 0 then 1 else p.val.2.card : ℕ) : ℤ) *
        KalaiTuple.treeCoefficient (KalaiTuple.ends (n := n)) (KalaiTuple.flat P) := by
  unfold KalaiTuple.GfirstUnmarked
  rw [Fintype.card_sigma]
  let w : (Fin k → Finset (Finset (Fin n))) → ℕ :=
    fun P => ∏ p : BlockIndex P, if p.val.1.val = 0 then 1 else p.val.2.card
  have hpi : ∀ F : forestTuples (k := k) (KalaiTuple.ends (n := n)),
      Fintype.card (FixedRootAssignments (componentFamily (KalaiTuple.ends (n := n)) F.val)) =
      w (componentFamily (KalaiTuple.ends (n := n)) F.val) := by
    intro F
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases h0 : p.val.1.val = 0
    · simp only [h0, ↓reduceIte]
      have hty : FirstUnmarked p = PUnit := if_pos h0
      exact (Fintype.card_congr (Equiv.cast hty)).trans Fintype.card_punit
    · simp only [h0, ↓reduceIte]
      have hty : FirstUnmarked p = ↥p.val.2 := if_neg h0
      exact (Fintype.card_congr (Equiv.cast hty)).trans (Fintype.card_coe p.val.2)
  simp_rw [hpi]
  rw [Finset.univ_eq_attach,
    Finset.sum_attach (forestTuples (k := k) (KalaiTuple.ends (n := n)))
      (fun F => w (componentFamily (KalaiTuple.ends (n := n)) F)),
    sum_forestTuples_eq_sum_partsTuples _ w, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Nat.cast_mul, mul_comm, forestFiber_card_eq_treeCoefficient _ (mem_filter.mp hP).2]

end MO280443
end

section

open scoped BigOperators
open Finset SimpleGraph Function

namespace MO280443

/-! ### Part 1: Acyclic graphs, edge exchange, and component edge-count identity -/

lemma not_adj_of_disjoint {V : Type*} {G₁ G₂ : SimpleGraph V} (h : Disjoint G₁ G₂)
    {a b : V} (h1 : G₁.Adj a b) : ¬ G₂.Adj a b := by
  intro h2
  have hbot : G₁ ⊓ G₂ = ⊥ := disjoint_iff.mp h
  have hadj : (G₁ ⊓ G₂).Adj a b := ⟨h1, h2⟩
  rw [hbot] at hadj
  exact hadj

lemma disjoint_of_not_adj {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : ∀ a b, G₁.Adj a b → ¬ G₂.Adj a b) : Disjoint G₁ G₂ := by
  rw [disjoint_iff]
  ext a b
  exact ⟨fun ⟨h1, h2⟩ => h a b h1 h2, False.elim⟩

lemma reach_sup_edge_iff {V : Type*} (H : SimpleGraph V) (u v a b : V) :
    (H ⊔ edge u v).Reachable a b ↔
      H.Reachable a b ∨
      (H.Reachable a u ∧ H.Reachable v b) ∨
      (H.Reachable a v ∧ H.Reachable u b) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons x y z hxy _ ih =>
      rcases hxy with hH | hedge
      · have hx : H.Reachable x y := SimpleGraph.Adj.reachable hH
        rcases ih with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hx.trans h0)
        · exact Or.inr (Or.inl ⟨hx.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hx.trans h1, h2⟩)
      · rw [SimpleGraph.edge_adj] at hedge
        rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h0⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h0⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
  · rintro (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h0.mono le_sup_left
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono le_sup_left
      · have he : (H ⊔ edge u v).Adj u v :=
          Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
        exact (h1.mono le_sup_left).trans (he.reachable.trans (h2.mono le_sup_left))
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono le_sup_left
      · have he : (H ⊔ edge u v).Adj v u :=
          Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm huv⟩)
        exact (h1.mono le_sup_left).trans (he.reachable.trans (h2.mono le_sup_left))

lemma deleteEdges_sup_edge_self {V : Type*} (H : SimpleGraph V) {u v : V} (hn : ¬ H.Adj u v) :
    (H ⊔ edge u v).deleteEdges {s(u, v)} = H := by
  ext a b
  simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨hH | ⟨heq, _⟩, hne⟩
    · exact hH
    · exact (hne heq).elim
  · intro hH
    refine ⟨Or.inl hH, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hn hH
    · exact hn hH.symm

lemma isAcyclic_sup_edge_iff {V : Type*} {H : SimpleGraph V} (hH : H.IsAcyclic)
    {u v : V} (hne : u ≠ v) (hn : ¬ H.Adj u v) :
    (H ⊔ edge u v).IsAcyclic ↔ ¬ H.Reachable u v := by
  constructor
  · intro hAc hr
    have he : s(u, v) ∈ (H ⊔ edge u v).edgeSet := by
      change (H ⊔ edge u v).Adj u v
      exact Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    have hbr := (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hAc) he
    rw [SimpleGraph.isBridge_iff, deleteEdges_sup_edge_self H hn] at hbr
    exact hbr hr
  · intro hnr
    rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.isBridge_iff]
      by_cases heuv : s(a, b) = s(u, v)
      · rw [heuv, deleteEdges_sup_edge_self H hn]
        rw [Sym2.eq_iff] at heuv
        rcases heuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnr
        · exact fun hr => hnr hr.symm
      · have habH : H.Adj a b := by
          rcases he with h1 | h2
          · exact h1
          · rw [SimpleGraph.edge_adj] at h2
            exact (heuv (Sym2.eq_iff.mpr h2.1)).elim
        have hdel : (H ⊔ edge u v).deleteEdges {s(a, b)} = H.deleteEdges {s(a, b)} ⊔ edge u v := by
          ext x y
          simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1 | h2, hne'⟩
            · exact Or.inl ⟨h1, hne'⟩
            · exact Or.inr h2
          · rintro (⟨h1, hne'⟩ | h2)
            · exact ⟨Or.inl h1, hne'⟩
            · refine ⟨Or.inr h2, ?_⟩
              intro heq
              apply heuv
              rw [← heq]
              exact Sym2.eq_iff.mpr h2.1
        rw [hdel, reach_sup_edge_iff]
        have hbrH : ¬ (H.deleteEdges {s(a, b)}).Reachable a b :=
          SimpleGraph.isBridge_iff.mp ((SimpleGraph.isAcyclic_iff_forall_isBridge.mp hH) habH)
        rintro (h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hbrH h0
        · exact hnr ((h1.mono (SimpleGraph.deleteEdges_le _)).symm.trans
            (habH.reachable.trans (h2.mono (SimpleGraph.deleteEdges_le _)).symm))
        · exact hnr ((h2.mono (SimpleGraph.deleteEdges_le _)).trans
            (habH.symm.reachable.trans (h1.mono (SimpleGraph.deleteEdges_le _))))

lemma sup_deleteEdges_eq {V : Type*} (H : SimpleGraph V) {x y : V} (hxy : H.Adj x y) :
    H.deleteEdges {s(x, y)} ⊔ edge x y = H := by
  ext a b
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨hH, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact hH
    · exact hxy
    · exact hxy.symm
  · intro hH
    by_cases h : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
    · exact Or.inr ⟨h, hH.ne⟩
    · exact Or.inl ⟨hH, h⟩

lemma exchange_preserves_reach {V : Type*} {H : SimpleGraph V} {u v x y : V}
    (hxy : H.Adj x y) (huv_reach : H.Reachable u v)
    (huv_not : ¬ (H.deleteEdges {s(x, y)}).Reachable u v) :
    ∀ a b, (H.deleteEdges {s(x, y)} ⊔ edge u v).Reachable a b ↔ H.Reachable a b := by
  set H' := H.deleteEdges {s(x, y)}
  have hH_eq : H' ⊔ edge x y = H := sup_deleteEdges_eq H hxy
  have huv_cases : (H'.Reachable u x ∧ H'.Reachable y v) ∨ (H'.Reachable u y ∧ H'.Reachable x v) := by
    have hr := huv_reach
    rw [← hH_eq, reach_sup_edge_iff] at hr
    rcases hr with h0 | h1 | h2
    · exact (huv_not h0).elim
    · exact Or.inl h1
    · exact Or.inr h2
  have huv_ne : u ≠ v := fun h => huv_not (h ▸ SimpleGraph.Reachable.refl _)
  have hedge_uv : (H' ⊔ edge u v).Adj u v :=
    Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv_ne⟩)
  have hxy_new : (H' ⊔ edge u v).Reachable x y := by
    rcases huv_cases with ⟨hux, hyv⟩ | ⟨huy, hxv⟩
    · exact (hux.mono le_sup_left).symm.trans (hedge_uv.reachable.trans (hyv.mono le_sup_left).symm)
    · exact (hxv.mono le_sup_left).trans (hedge_uv.symm.reachable.trans (huy.mono le_sup_left))
  intro a b
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p q r hpq _ ih =>
      have hpqH : H.Reachable p q := by
        rcases hpq with h1 | h2
        · exact h1.1.reachable
        · rw [SimpleGraph.edge_adj] at h2
          rcases h2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv_reach
          · exact huv_reach.symm
      exact hpqH.trans ih
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p q r hpq _ ih =>
      have hpq_new : (H' ⊔ edge u v).Reachable p q := by
        by_cases h : s(p, q) = s(x, y)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy_new
          · exact hxy_new.symm
        · exact SimpleGraph.Adj.reachable
            (show (H' ⊔ edge u v).Adj p q from Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hpq, h⟩))
      exact hpq_new.trans ih

lemma not_reachable_deleteEdges_of_mem_path {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) {u v x y : V} {p : H.Walk u v} (hp : p.IsPath)
    (he : s(x, y) ∈ p.edges) :
    ¬ (H.deleteEdges {s(x, y)}).Reachable u v := by
  rintro ⟨w⟩
  let w' : H.Walk u v := w.mapLe (SimpleGraph.deleteEdges_le _)
  let q := w'.toPath
  have hsub : q.val.edges ⊆ w'.edges := by
    intro e he'
    exact SimpleGraph.Walk.edges_bypass_subset_edges w' he'
  have hnotmem : s(x, y) ∉ w'.edges := by
    intro hmem
    have hmem_w : s(x, y) ∈ w.edges := by
      simpa [w'] using hmem
    have hadj := SimpleGraph.deleteEdges_adj.mp (w.adj_of_mem_edges hmem_w)
    exact hadj.2 (Set.mem_singleton _)
  have hqeq : q = ⟨p, hp⟩ := (SimpleGraph.IsAcyclic.subsingleton_path hH u v).elim q ⟨p, hp⟩
  have hmem_q : s(x, y) ∈ q.val.edges := by rw [hqeq]; exact he
  exact hnotmem (hsub hmem_q)

lemma acyclic_edgeSet_ncard_add_comp {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hH : H.IsAcyclic) :
    H.edgeSet.ncard + Nat.card H.ConnectedComponent = Fintype.card V := by
  classical
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have htree : ∀ c : H.ConnectedComponent,
      c.toSimpleGraph.edgeFinset.card + 1 = Fintype.card c :=
    fun c => (hH.isTree_connectedComponent c).card_edgeFinset
  have hsum : ∑ c : H.ConnectedComponent, (c.toSimpleGraph.edgeFinset.card + 1) =
      ∑ c : H.ConnectedComponent, Fintype.card c :=
    Finset.sum_congr rfl fun c _ => htree c
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  have hV : ∑ c : H.ConnectedComponent, Fintype.card c = Fintype.card V := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun p => p.2.val
        invFun := fun v => ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := by
          rintro ⟨c, ⟨v, hv⟩⟩
          subst hv; rfl
        right_inv := fun _ => rfl }
  have hE : ∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeFinset.card = H.edgeSet.ncard := by
    let img : H.ConnectedComponent → Finset (Sym2 V) :=
      fun c => c.toSimpleGraph.edgeFinset.image (Sym2.map Subtype.val)
    have hdisj : ∀ c₁ ∈ (univ : Finset H.ConnectedComponent),
        ∀ c₂ ∈ (univ : Finset H.ConnectedComponent), c₁ ≠ c₂ → Disjoint (img c₁) (img c₂) := by
      intro c₁ _ c₂ _ hne
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases mem_image.mp h1 with ⟨e₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨e₂, _, h2eq⟩
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at h2eq
          rcases h2eq with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact hne (a₁.property.symm.trans (ha ▸ a₂.property))
          · exact hne (b₁.property.symm.trans (ha ▸ a₂.property))
    have hunion : (univ : Finset H.ConnectedComponent).biUnion img = H.edgeSet.toFinset := by
      ext e
      simp only [mem_biUnion, mem_univ, true_and, img, mem_image, SimpleGraph.mem_edgeFinset,
        Set.mem_toFinset]
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨c, e', he', heq⟩
          induction e' using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
        · intro hab
          have hb : H.connectedComponentMk b = H.connectedComponentMk a :=
            SimpleGraph.ConnectedComponent.eq.mpr hab.symm.reachable
          refine ⟨H.connectedComponentMk a, s(⟨a, rfl⟩, ⟨b, hb⟩), hab, rfl⟩
    rw [Set.ncard_eq_toFinset_card', ← hunion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  rw [hE, hV] at hsum
  exact hsum

lemma acyclic_edgeSet_ncard_le_of_const_on_adj {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hH : H.IsAcyclic) (f : V → V)
    (hf : ∀ a b, H.Adj a b → f a = f b) :
    H.edgeSet.ncard ≤ Nat.card V - (univ.image f).card := by
  classical
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hlift : ∀ a b, H.Reachable a b → f a = f b := by
    intro a b ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hf _ _ hadj).trans ih
  let g : H.ConnectedComponent → V := fun c => f (Quot.out c)
  have hsub : univ.image f ⊆ univ.image g := by
    intro y hy
    rcases mem_image.mp hy with ⟨v, _, rfl⟩
    refine mem_image.mpr ⟨H.connectedComponentMk v, mem_univ _, ?_⟩
    exact hlift _ _ (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v)))
  have hle : (univ.image f).card ≤ Fintype.card H.ConnectedComponent :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  have hsum := acyclic_edgeSet_ncard_add_comp H hH
  rw [Nat.card_eq_fintype_card] at hsum ⊢
  omega

lemma acyclic_edgeSet_ncard_eq_rep {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hH : H.IsAcyclic) :
    let f : V → V := fun v => Quot.out (H.connectedComponentMk v)
    (∀ a b, f a = f b ↔ H.Reachable a b) ∧
    H.edgeSet.ncard = Nat.card V - (univ.image f).card := by
  classical
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  intro f
  have hiff : ∀ a b, f a = f b ↔ H.Reachable a b := by
    intro a b
    constructor
    · intro heq
      have h1 : H.Reachable a (f a) :=
        SimpleGraph.ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk a)).symm
      have h2 : H.Reachable b (f b) :=
        SimpleGraph.ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk b)).symm
      exact h1.trans (heq ▸ h2.symm)
    · intro hr
      have hmk : H.connectedComponentMk a = H.connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.sound hr
      dsimp only [f]
      rw [hmk]
  refine ⟨hiff, ?_⟩
  have hcard : (univ.image f).card = Fintype.card H.ConnectedComponent := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun c _ => Quot.out c) ?_ ?_ ?_
    · intro c _
      refine mem_image.mpr ⟨Quot.out c, mem_univ _, ?_⟩
      change Quot.out (Quot.mk H.Reachable (Quot.out c)) = Quot.out c
      rw [Quot.out_eq c]
    · intro c₁ _ c₂ _ heq
      have h1 : Quot.mk H.Reachable (Quot.out c₁) = c₁ := Quot.out_eq c₁
      have h2 : Quot.mk H.Reachable (Quot.out c₂) = c₂ := Quot.out_eq c₂
      rw [← h1, ← h2, heq]
    · intro y hy
      rcases mem_image.mp hy with ⟨v, _, rfl⟩
      exact ⟨H.connectedComponentMk v, mem_univ _, rfl⟩
  have hsum := acyclic_edgeSet_ncard_add_comp H hH
  rw [Nat.card_eq_fintype_card] at hsum ⊢
  rw [hcard]
  omega

/-! ### Part 2: Color-Capped Nash–Williams–Tutte Packing Theorem -/

section ColorCapped

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable {G : SimpleGraph V} {C : Fin k → SimpleGraph V}

omit [DecidableEq V] in
lemma exchangeStep_valid {F F' : Fin k → SimpleGraph V}
    (hF : ColorCappedForests.ValidForests G C F)
    (hstep : ColorCappedForests.ExchangeStep G C F F') :
    ColorCappedForests.ValidForests G C F' ∧
    ColorCappedForests.totalEdges F' = ColorCappedForests.totalEdges F := by
  classical
  rcases hstep with ⟨i, u, v, x, y, huv, hCuv, hFxy, hAc', rfl⟩
  have hsub : (F i).deleteEdges {s(x, y)} ⊔ edge u v ≤ G ⊓ C i := by
    refine sup_le ((SimpleGraph.deleteEdges_le _).trans (hF.1 i).1) ?_
    intro a b hab
    rw [SimpleGraph.edge_adj] at hab
    rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨huv.1, hCuv⟩
    · exact ⟨huv.1.symm, hCuv.symm⟩
  have hvalid : ColorCappedForests.ValidForests G C
      (update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)) := by
    refine ⟨fun j => ?_, fun j₁ j₂ hne => disjoint_of_not_adj fun a b h1 h2 => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp only [update_self]; exact ⟨hsub, hAc'⟩
      · simp only [update_of_ne hj]; exact hF.1 j
    · by_cases h1i : j₁ = i
      · subst h1i
        rw [update_self] at h1
        rw [update_of_ne hne.symm] at h2
        rcases h1 with h1del | h1e
        · exact not_adj_of_disjoint (hF.2 hne) h1del.1 h2
        · rw [SimpleGraph.edge_adj] at h1e
          rcases h1e.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv.2 j₂ h2
          · exact huv.2 j₂ h2.symm
      · by_cases h2i : j₂ = i
        · subst h2i
          rw [update_of_ne h1i] at h1
          rw [update_self] at h2
          rcases h2 with h2del | h2e
          · exact not_adj_of_disjoint (hF.2 hne) h1 h2del.1
          · rw [SimpleGraph.edge_adj] at h2e
            rcases h2e.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv.2 j₁ h1
            · exact huv.2 j₁ h1.symm
        · rw [update_of_ne h1i] at h1
          rw [update_of_ne h2i] at h2
          exact not_adj_of_disjoint (hF.2 hne) h1 h2
  refine ⟨hvalid, ?_⟩
  unfold ColorCappedForests.totalEdges
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    have hmem_xy : s(x, y) ∈ (F j).edgeSet := hFxy
    have hnot_uv : s(u, v) ∉ (F j).edgeSet \ {s(x, y)} :=
      fun h => huv.2 j h.1
    have hne_uv : u ≠ v := huv.1.ne
    have hedge_set : ((F j).deleteEdges {s(x, y)} ⊔ edge u v).edgeSet =
        insert s(u, v) ((F j).edgeSet \ {s(x, y)}) := by
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges, SimpleGraph.edgeSet_edge]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (h1 | ⟨rfl, _⟩)
        · exact Or.inr h1
        · exact Or.inl rfl
      · rintro (rfl | h1)
        · refine Or.inr ⟨rfl, ?_⟩
          simp [hne_uv]
        · exact Or.inl h1
    rw [hedge_set, Set.ncard_insert_of_notMem hnot_uv (Set.toFinite _)]
    have hdel_card := Set.ncard_sdiff_singleton_add_one hmem_xy (Set.toFinite (F j).edgeSet)
    omega
  · simp only [update_of_ne hj]

omit [DecidableEq V] in
lemma reflTransGen_exchangeStep_valid {F₀ F : Fin k → SimpleGraph V}
    (hF₀ : ColorCappedForests.ValidForests G C F₀)
    (hreach : Relation.ReflTransGen (ColorCappedForests.ExchangeStep G C) F₀ F) :
    ColorCappedForests.ValidForests G C F ∧
    ColorCappedForests.totalEdges F = ColorCappedForests.totalEdges F₀ := by
  induction hreach with
  | refl => exact ⟨hF₀, rfl⟩
  | tail _ hstep ih =>
    have h := exchangeStep_valid ih.1 hstep
    exact ⟨h.1, h.2.trans ih.2⟩

omit [DecidableEq V] in
lemma reachable_of_uncovered {F₀ F : Fin k → SimpleGraph V}
    (hF₀ : ColorCappedForests.ValidForests G C F₀)
    (hmax : ∀ F', ColorCappedForests.ValidForests G C F' →
      ColorCappedForests.totalEdges F' ≤ ColorCappedForests.totalEdges F₀)
    (hreach : Relation.ReflTransGen (ColorCappedForests.ExchangeStep G C) F₀ F)
    {u v : V} (huv : ColorCappedForests.Uncovered G F u v)
    {i : Fin k} (hCuv : (C i).Adj u v) :
    (F i).Reachable u v := by
  classical
  have hF := reflTransGen_exchangeStep_valid hF₀ hreach
  by_contra hnr
  let F' := update F i (F i ⊔ edge u v)
  have hAc' : (F i ⊔ edge u v).IsAcyclic :=
    (isAcyclic_sup_edge_iff (hF.1.1 i).2 huv.1.ne (huv.2 i)).mpr hnr
  have hvalid' : ColorCappedForests.ValidForests G C F' := by
    refine ⟨fun j => ?_, fun j₁ j₂ hne => disjoint_of_not_adj fun a b h1 h2 => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp only [F', update_self]
        refine ⟨sup_le (hF.1.1 j).1 ?_, hAc'⟩
        intro a b hab
        rw [SimpleGraph.edge_adj] at hab
        rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨huv.1, hCuv⟩
        · exact ⟨huv.1.symm, hCuv.symm⟩
      · simp only [F', update_of_ne hj]; exact hF.1.1 j
    · by_cases h1i : j₁ = i
      · subst h1i
        simp only [F', update_self, update_of_ne hne.symm] at h1 h2
        rcases h1 with h1F | h1e
        · exact not_adj_of_disjoint (hF.1.2 hne) h1F h2
        · rw [SimpleGraph.edge_adj] at h1e
          rcases h1e.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv.2 j₂ h2
          · exact huv.2 j₂ h2.symm
      · by_cases h2i : j₂ = i
        · subst h2i
          simp only [F', update_of_ne h1i, update_self] at h1 h2
          rcases h2 with h2F | h2e
          · exact not_adj_of_disjoint (hF.1.2 hne) h1 h2F
          · rw [SimpleGraph.edge_adj] at h2e
            rcases h2e.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv.2 j₁ h1
            · exact huv.2 j₁ h1.symm
        · simp only [F', update_of_ne h1i, update_of_ne h2i] at h1 h2
          exact not_adj_of_disjoint (hF.1.2 hne) h1 h2
  have htot : ColorCappedForests.totalEdges F' = ColorCappedForests.totalEdges F + 1 := by
    unfold ColorCappedForests.totalEdges
    rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
    have hrest : ∑ j ∈ univ.erase i, (F' j).edgeSet.ncard = ∑ j ∈ univ.erase i, (F j).edgeSet.ncard :=
      Finset.sum_congr rfl fun j hj => by simp only [F', update_of_ne (mem_erase.mp hj).1]
    rw [hrest]
    have hi_set : (F' i).edgeSet = insert s(u, v) (F i).edgeSet := by
      simp only [F', update_self, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (h1 | ⟨rfl, _⟩)
        · exact Or.inr h1
        · exact Or.inl rfl
      · rintro (rfl | h1)
        · refine Or.inr ⟨rfl, ?_⟩; simp [huv.1.ne]
        · exact Or.inl h1
    have hnot_uv : s(u, v) ∉ (F i).edgeSet := huv.2 i
    rw [hi_set, Set.ncard_insert_of_notMem hnot_uv (Set.toFinite _)]
    omega
  have hle := hmax F' hvalid'
  omega

lemma reachable_inf_exchangeGraph_of_uncovered {F₀ F : Fin k → SimpleGraph V}
    (hF₀ : ColorCappedForests.ValidForests G C F₀)
    (hmax : ∀ F', ColorCappedForests.ValidForests G C F' →
      ColorCappedForests.totalEdges F' ≤ ColorCappedForests.totalEdges F₀)
    (hreach : Relation.ReflTransGen (ColorCappedForests.ExchangeStep G C) F₀ F)
    {u v : V} (huv : ColorCappedForests.Uncovered G F u v)
    {i : Fin k} (hCuv : (C i).Adj u v) :
    (F i ⊓ ColorCappedForests.exchangeGraph G C F₀).Reachable u v := by
  classical
  have hF := (reflTransGen_exchangeStep_valid hF₀ hreach).1
  have hr : (F i).Reachable u v := reachable_of_uncovered hF₀ hmax hreach huv hCuv
  rcases hr.exists_isPath with ⟨p, hp⟩
  refine ⟨p.transfer (F i ⊓ ColorCappedForests.exchangeGraph G C F₀) ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hFxy : (F i).Adj x y := p.adj_of_mem_edges he
    refine ⟨hFxy, ?_⟩
    have hnot : ¬ ((F i).deleteEdges {s(x, y)}).Reachable u v :=
      not_reachable_deleteEdges_of_mem_path (hF.1 i).2 hp he
    have hAc' : ((F i).deleteEdges {s(x, y)} ⊔ edge u v).IsAcyclic :=
      (isAcyclic_sup_edge_iff ((hF.1 i).2.anti (SimpleGraph.deleteEdges_le _))
        huv.1.ne (fun h => huv.2 i h.1)).mpr hnot
    let F' := update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)
    have hstep : ColorCappedForests.ExchangeStep G C F F' :=
      ⟨i, u, v, x, y, huv, hCuv, hFxy, hAc', rfl⟩
    have hunc : ColorCappedForests.Uncovered G F' x y := by
      refine ⟨((hF.1 i).1 hFxy).1, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp only [F', update_self, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, not_true_eq_false, and_false, false_or, SimpleGraph.edge_adj]
        rintro ⟨heq, _⟩
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv.2 j hFxy
        · exact huv.2 j hFxy.symm
      · simp only [F', update_of_ne hj]
        exact not_adj_of_disjoint (hF.2 (Ne.symm hj)) hFxy
    exact ⟨F', hreach.tail hstep, hunc⟩

lemma reach_inf_exchangeGraph_invariant {F₀ F : Fin k → SimpleGraph V}
    (hF₀ : ColorCappedForests.ValidForests G C F₀)
    (hmax : ∀ F', ColorCappedForests.ValidForests G C F' →
      ColorCappedForests.totalEdges F' ≤ ColorCappedForests.totalEdges F₀)
    (hreach : Relation.ReflTransGen (ColorCappedForests.ExchangeStep G C) F₀ F) :
    ∀ i a b, (F i ⊓ ColorCappedForests.exchangeGraph G C F₀).Reachable a b ↔
      (F₀ i ⊓ ColorCappedForests.exchangeGraph G C F₀).Reachable a b := by
  set E := ColorCappedForests.exchangeGraph G C F₀
  induction hreach with
  | refl => intro _ _ _; exact Iff.rfl
  | @tail F₁ F₂ h1 hstep ih =>
    have hF₁ := (reflTransGen_exchangeStep_valid hF₀ h1).1
    rcases hstep with ⟨i₀, u, v, x, y, huv, hCuv, hFxy, hAc', hF₂_eq⟩
    have hstep' : ColorCappedForests.ExchangeStep G C F₁ F₂ :=
      ⟨i₀, u, v, x, y, huv, hCuv, hFxy, hAc', hF₂_eq⟩
    have hEuv : E.Adj u v := ⟨F₁, h1, huv⟩
    have hunc2 : ColorCappedForests.Uncovered G F₂ x y := by
      refine ⟨((hF₁.1 i₀).1 hFxy).1, fun j => ?_⟩
      rw [hF₂_eq]
      by_cases hj : j = i₀
      · subst hj
        simp only [update_self, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, not_true_eq_false, and_false, false_or, SimpleGraph.edge_adj]
        rintro ⟨heq, _⟩
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv.2 j hFxy
        · exact huv.2 j hFxy.symm
      · simp only [update_of_ne hj]
        exact not_adj_of_disjoint (hF₁.2 (Ne.symm hj)) hFxy
    have hExy : E.Adj x y := ⟨F₂, h1.tail hstep', hunc2⟩
    intro i a b
    rw [← ih i a b]
    by_cases hi : i = i₀
    · subst hi
      have hH2_eq : F₂ i ⊓ E = (F₁ i ⊓ E).deleteEdges {s(x, y)} ⊔ edge u v := by
        rw [hF₂_eq, update_self]
        ext p q
        simp only [SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
          SimpleGraph.edge_adj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1p, hne⟩ | ⟨heq, hne⟩, hEpq⟩
          · exact Or.inl ⟨⟨h1p, hEpq⟩, hne⟩
          · exact Or.inr ⟨heq, hne⟩
        · rintro (⟨⟨h1p, hEpq⟩, hne⟩ | ⟨heq, hne⟩)
          · exact ⟨Or.inl ⟨h1p, hne⟩, hEpq⟩
          · refine ⟨Or.inr ⟨heq, hne⟩, ?_⟩
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hEuv
            · exact hEuv.symm
      rw [hH2_eq]
      have hAc2 : ((F₁ i ⊓ E).deleteEdges {s(x, y)} ⊔ edge u v).IsAcyclic := by
        rw [← hH2_eq]
        have hF₂ := (reflTransGen_exchangeStep_valid hF₀ (h1.tail hstep')).1
        exact (hF₂.1 i).2.anti inf_le_left
      have hnot : ¬ ((F₁ i ⊓ E).deleteEdges {s(x, y)}).Reachable u v :=
        (isAcyclic_sup_edge_iff
          (((hF₁.1 i).2.anti inf_le_left).anti (SimpleGraph.deleteEdges_le _))
          huv.1.ne (fun h => huv.2 i h.1.1)).mp hAc2
      have huv_r : (F₁ i ⊓ E).Reachable u v :=
        reachable_inf_exchangeGraph_of_uncovered hF₀ hmax h1 huv hCuv
      have hxy_inf : (F₁ i ⊓ E).Adj x y := ⟨hFxy, hExy⟩
      exact exchange_preserves_reach hxy_inf huv_r hnot a b
    · rw [hF₂_eq, update_of_ne hi]

lemma exists_max_validForests (G : SimpleGraph V) (C : Fin k → SimpleGraph V) :
    ∃ F₀ : Fin k → SimpleGraph V,
      ColorCappedForests.ValidForests G C F₀ ∧
      ∀ F, ColorCappedForests.ValidForests G C F →
        ColorCappedForests.totalEdges F ≤ ColorCappedForests.totalEdges F₀ := by
  classical
  let S : Finset (Fin k → SimpleGraph V) :=
    univ.filter (ColorCappedForests.ValidForests G C)
  have hbot : (fun _ : Fin k => (⊥ : SimpleGraph V)) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, fun i => ⟨bot_le, ?_⟩, fun _ _ _ => disjoint_bot_left⟩
    intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons hadj _ => exact hadj
  rcases Finset.exists_max_image S ColorCappedForests.totalEdges ⟨_, hbot⟩ with ⟨F₀, hF₀S, hmax⟩
  exact ⟨F₀, (mem_filter.mp hF₀S).2, fun F hF => hmax F (mem_filter.mpr ⟨mem_univ _, hF⟩)⟩

theorem colorCapped_packing_iff (G : SimpleGraph V) (C : Fin k → SimpleGraph V) :
    (∃ F : Fin k → SimpleGraph V, ColorCappedForests.ValidForests G C F ∧ G = ⨆ i, F i) ↔
      ∀ f : Fin k → V → V,
        (ColorCappedForests.profiled G C f).edgeSet.ncard ≤ ColorCappedForests.budget f := by
  classical
  constructor
  · rintro ⟨F, hF, hGeq⟩ f
    let H : Fin k → SimpleGraph V := fun i =>
      { Adj := fun a b => (F i).Adj a b ∧ f i a = f i b
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    have hsub : (ColorCappedForests.profiled G C f).edgeSet ⊆ ⋃ i, (H i).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases he with ⟨hGab, hfab⟩
        rw [hGeq, SimpleGraph.iSup_adj] at hGab
        rcases hGab with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, hi, hfab i ((hF.1 i).1 hi).2⟩
    have hle1 : (ColorCappedForests.profiled G C f).edgeSet.ncard ≤
        ∑ i : Fin k, (H i).edgeSet.ncard := by
      have hcard_u : (⋃ i : Fin k, (H i).edgeSet).ncard ≤ ∑ i : Fin k, (H i).edgeSet.ncard := by
        have hfin : (⋃ i : Fin k, (H i).edgeSet).toFinset =
            (univ : Finset (Fin k)).biUnion (fun i => (H i).edgeSet.toFinset) := by
          ext e; simp
        rw [Set.ncard_eq_toFinset_card', hfin]
        calc ((univ : Finset (Fin k)).biUnion (fun i => (H i).edgeSet.toFinset)).card
            ≤ ∑ i : Fin k, (H i).edgeSet.toFinset.card := Finset.card_biUnion_le
          _ = ∑ i : Fin k, (H i).edgeSet.ncard :=
              Finset.sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card' _).symm
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard_u
    refine hle1.trans ?_
    unfold ColorCappedForests.budget
    refine Finset.sum_le_sum fun i _ => ?_
    exact acyclic_edgeSet_ncard_le_of_const_on_adj (H i)
      ((hF.1 i).2.anti (fun _ _ h => h.1)) (f i) (fun _ _ h => h.2)
  · intro hprof
    rcases exists_max_validForests G C with ⟨F₀, hF₀, hmax⟩
    refine ⟨F₀, hF₀, ?_⟩
    apply le_antisymm
    · intro u₀ v₀ huv₀
      rw [SimpleGraph.iSup_adj]
      by_contra hnone
      push Not at hnone
      have hunc₀ : ColorCappedForests.Uncovered G F₀ u₀ v₀ := ⟨huv₀, hnone⟩
      set E := ColorCappedForests.exchangeGraph G C F₀
      let H : Fin k → SimpleGraph V := fun i => F₀ i ⊓ E
      let f : Fin k → V → V := fun i v => Quot.out ((H i).connectedComponentMk v)
      have hE_le : E ≤ ColorCappedForests.profiled G C f := by
        intro a b hab
        rcases hab with ⟨F, hreach, hunc⟩
        refine ⟨hunc.1, fun i hCi => ?_⟩
        have hrF : (F i ⊓ E).Reachable a b :=
          reachable_inf_exchangeGraph_of_uncovered hF₀ hmax hreach hunc hCi
        have hr0 : (H i).Reachable a b :=
          (reach_inf_exchangeGraph_invariant hF₀ hmax hreach i a b).mp hrF
        exact ((acyclic_edgeSet_ncard_eq_rep (H i) ((hF₀.1 i).2.anti inf_le_left)).1 a b).mpr hr0
      have hbud : ColorCappedForests.budget f = ∑ i : Fin k, (H i).edgeSet.ncard := by
        unfold ColorCappedForests.budget
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (acyclic_edgeSet_ncard_eq_rep (H i) ((hF₀.1 i).2.anti inf_le_left)).2.symm
      have hE_ge : 1 + ∑ i : Fin k, (H i).edgeSet.ncard ≤ E.edgeSet.ncard := by
        have hdisj : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ (univ : Finset (Fin k)), i ≠ j →
            Disjoint (H i).edgeSet.toFinset (H j).edgeSet.toFinset := by
          intro i _ j _ hij
          rw [Finset.disjoint_left]
          intro e hi hj
          rw [Set.mem_toFinset] at hi hj
          induction e using Sym2.ind with
          | _ a b => exact not_adj_of_disjoint (hF₀.2 hij) hi.1 hj.1
        have hnotmem : s(u₀, v₀) ∉
            (univ : Finset (Fin k)).biUnion (fun i => (H i).edgeSet.toFinset) := by
          rw [Finset.mem_biUnion]
          rintro ⟨i, _, hi⟩
          rw [Set.mem_toFinset] at hi
          exact hnone i hi.1
        have hsub : insert s(u₀, v₀)
            ((univ : Finset (Fin k)).biUnion (fun i => (H i).edgeSet.toFinset)) ⊆
            E.edgeSet.toFinset := by
          intro e he
          rw [Set.mem_toFinset]
          rcases mem_insert.mp he with rfl | heu
          · exact ⟨F₀, Relation.ReflTransGen.refl, hunc₀⟩
          · rcases mem_biUnion.mp heu with ⟨i, _, hi⟩
            rw [Set.mem_toFinset] at hi
            induction e using Sym2.ind with
            | _ a b => exact hi.2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_biUnion hdisj,
          ← Set.ncard_eq_toFinset_card'] at hcard
        have hsum_eq : ∑ i : Fin k, (H i).edgeSet.toFinset.card =
            ∑ i : Fin k, (H i).edgeSet.ncard :=
          Finset.sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card' _).symm
        omega
      have hleE : E.edgeSet.ncard ≤ (ColorCappedForests.profiled G C f).edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hE_le) (Set.toFinite _)
      have hpf := hprof f
      omega
    · exact iSup_le fun i => (hF₀.1 i).1.trans inf_le_left

end ColorCapped

/-! ### Part 3: Edge-count bridge between `Finset (V × V)` and `pairGraph` -/

lemma edgeSet_ncard_induce_of_le_permitted {V : Type*} [Fintype V]
    (T : SimpleGraph V) (S : Finset V) (hle : T ≤ KalaiDistinct.permitted S) :
    (T.induce (S : Set V)).edgeSet.ncard = T.edgeSet.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [Set.mem_toFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b => exact he
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hperm := hle he
      exact ⟨s(⟨a, hperm.2.1⟩, ⟨b, hperm.2.2⟩), Set.mem_toFinset.mpr he, rfl⟩

lemma isAcyclic_iff_induce_isAcyclic_of_le_permitted {V : Type*}
    (T : SimpleGraph V) (S : Finset V) (hle : T ≤ KalaiDistinct.permitted S) :
    T.IsAcyclic ↔ (T.induce (S : Set V)).IsAcyclic := by
  constructor
  · intro hAc v p hp
    let emb : T.induce (S : Set V) ↪g T := SimpleGraph.Embedding.induce (S : Set V)
    exact hAc (p.map emb.toHom) (hp.map emb.injective)
  · intro hAc v p hp
    have hsupp_pos : ∀ {x y : V} (q : T.Walk x y), 0 < q.length →
        ∀ w ∈ q.support, w ∈ S := by
      intro x y q
      induction q with
      | nil => intro h; cases h
      | @cons a b c hab r ih =>
        intro _ w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact (hle hab).2.1
        · cases r with
          | nil =>
            rcases List.mem_singleton.mp hr with rfl
            exact (hle hab).2.2
          | cons hbc r' =>
            exact ih (Nat.succ_pos _) w hr
    have hp_pos : 0 < p.length := by
      cases p with
      | nil => exact (hp.ne_nil rfl).elim
      | cons _ _ => exact Nat.succ_pos _
    have hsupp : ∀ w ∈ p.support, w ∈ S := hsupp_pos p hp_pos
    have hv_in : v ∈ S := hsupp v (SimpleGraph.Walk.start_mem_support p)
    have hlift : ∀ {x y : V} (q : T.Walk x y) (hx : x ∈ S) (hy : y ∈ S),
        (∀ w ∈ q.support, w ∈ S) →
        ∃ q' : (T.induce (S : Set V)).Walk ⟨x, hx⟩ ⟨y, hy⟩,
          q'.map (SimpleGraph.Embedding.induce (S : Set V)).toHom = q := by
      intro x y q
      induction q with
      | nil =>
        intro hx hy _
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons a b c hab r ih =>
        intro ha hc hall
        have hb : b ∈ S := (hle hab).2.2
        rcases ih hb hc (fun w hw => hall w (List.mem_cons_of_mem a hw)) with ⟨r', hr'⟩
        refine ⟨SimpleGraph.Walk.cons (show (T.induce (S : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) r', ?_⟩
        simp only [SimpleGraph.Walk.map_cons, hr']
        rfl
    rcases hlift p hv_in hv_in hsupp with ⟨p', hp'⟩
    have hp'_cyc : p'.IsCycle := by
      have hne : p' ≠ SimpleGraph.Walk.nil := by
        intro h; rw [h] at hp'; exact hp.ne_nil hp'.symm
      have hsupp_eq : p'.support.map Subtype.val = p.support := by
        calc p'.support.map Subtype.val
            = (p'.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).support :=
                (SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce (S : Set V)).toHom p').symm
          _ = p.support := congrArg SimpleGraph.Walk.support hp'
      have hedges_eq : p'.edges.map (Sym2.map Subtype.val) = p.edges := by
        calc p'.edges.map (Sym2.map Subtype.val)
            = (p'.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).edges :=
                (SimpleGraph.Walk.edges_map (SimpleGraph.Embedding.induce (S : Set V)).toHom p').symm
          _ = p.edges := congrArg SimpleGraph.Walk.edges hp'
      have hnodup : p'.support.tail.Nodup := by
        have h := hp.support_nodup
        rw [← hsupp_eq, ← List.map_tail] at h
        exact List.Nodup.of_map _ h
      have htrail : p'.IsTrail := by
        refine ⟨?_⟩
        have h := hp.edges_nodup
        rw [← hedges_eq] at h
        exact List.Nodup.of_map _ h
      exact ⟨⟨htrail, hne⟩, hnodup⟩
    exact hAc p' hp'_cyc

section GraphBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma pairGraph_edgeSet_ncard (F : Finset (V × V)) (hF : F ⊆ EdgeDisjointUnion.graphUniverse V) :
    (EdgeDisjointUnion.pairGraph F hF).edgeSet.ncard = F.card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine Finset.card_bij (fun e _ => s(e.1, e.2)) ?_ ?_ ?_
  · intro e he
    rw [Set.mem_toFinset]
    exact Or.inl he
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁.1 < e₁.2 := (mem_filter.mp (hF he₁)).2
    have h2 : e₂.1 < e₂.2 := (mem_filter.mp (hF he₂)).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact (lt_asymm h1 (ha ▸ hb ▸ h2)).elim
  · intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases he with hab | hba
      · exact ⟨(a, b), hab, rfl⟩
      · exact ⟨(b, a), hba, Sym2.eq_swap⟩

lemma profiled_pairGraph_edgeSet_ncard {k : ℕ} (F : Finset (V × V))
    (hF : F ⊆ EdgeDisjointUnion.graphUniverse V)
    (S : KalaiDistinct.Plan V k) (f : KalaiDistinct.Labeling V k) :
    (ColorCappedForests.profiled (EdgeDisjointUnion.pairGraph F hF)
      (fun i => KalaiDistinct.permitted (S i)) f).edgeSet.ncard =
      (F ∩ KalaiDistinct.profileMask S f).card := by
  classical
  have hsub : F ∩ KalaiDistinct.profileMask S f ⊆ EdgeDisjointUnion.graphUniverse V :=
    inter_subset_left.trans hF
  have hG : ColorCappedForests.profiled (EdgeDisjointUnion.pairGraph F hF)
      (fun i => KalaiDistinct.permitted (S i)) f =
      EdgeDisjointUnion.pairGraph (F ∩ KalaiDistinct.profileMask S f) hsub := by
    ext a b
    simp only [ColorCappedForests.profiled, EdgeDisjointUnion.pairGraph, KalaiDistinct.permitted,
      KalaiDistinct.profileMask, mem_inter, mem_filter]
    constructor
    · rintro ⟨hab | hba, hcond⟩
      · left
        have hlt := (mem_filter.mp (hF hab)).2
        exact ⟨hab, hF hab, fun i ha hb => hcond i ⟨hlt.ne, ha, hb⟩⟩
      · right
        have hlt := (mem_filter.mp (hF hba)).2
        exact ⟨hba, hF hba, fun i hb ha => (hcond i ⟨hlt.ne.symm, ha, hb⟩).symm⟩
    · rintro (⟨hab, _, hcond⟩ | ⟨hba, _, hcond⟩)
      · exact ⟨Or.inl hab, fun i ⟨_, ha, hb⟩ => hcond i ha hb⟩
      · exact ⟨Or.inr hba, fun i ⟨_, ha, hb⟩ => (hcond i hb ha).symm⟩
  rw [hG, pairGraph_edgeSet_ncard]

/-! ### Part 4: Clause 4 bridge (`Combined ↔ F.card = TotalEdges ∧ ProfilePass`) -/

theorem combined_iff_card_and_profilePass {k : ℕ} (hk : k ≤ Fintype.card V)
    (F : Finset (V × V)) (hF : F ⊆ EdgeDisjointUnion.graphUniverse V)
    {S : KalaiDistinct.Plan V k} (hS : S ∈ KalaiDistinct.plans V k) :
    KalaiDistinct.Combined (EdgeDisjointUnion.pairGraph F hF) S ↔
      F.card = KalaiDistinct.TotalEdges V k ∧ KalaiDistinct.ProfilePass F S := by
  classical
  have hScard : ∀ i : Fin k, (S i).card = Fintype.card V - i.val := (mem_filter.mp hS).2
  have hSne : ∀ i : Fin k, (S i).Nonempty := fun i =>
    Finset.card_pos.mp (by have := hScard i; have := i.isLt; omega)
  set G := EdgeDisjointUnion.pairGraph F hF
  set C : Fin k → SimpleGraph V := fun i => KalaiDistinct.permitted (S i)
  have hprof_iff : KalaiDistinct.ProfilePass F S ↔
      ∀ f : Fin k → V → V,
        (ColorCappedForests.profiled G C f).edgeSet.ncard ≤ ColorCappedForests.budget f := by
    unfold KalaiDistinct.ProfilePass
    refine forall_congr' fun f => ?_
    rw [profiled_pairGraph_edgeSet_ncard F hF S f]
  constructor
  · rintro ⟨T, hT, hdisj, hGeq⟩
    have hvalid : ColorCappedForests.ValidForests G C T :=
      ⟨fun i => ⟨(hT i).1,
        (isAcyclic_iff_induce_isAcyclic_of_le_permitted (T i) (S i)
          ((hT i).1.trans inf_le_right)).mpr (hT i).2.isAcyclic⟩, hdisj⟩
    refine ⟨?_, hprof_iff.mpr ((colorCapped_packing_iff G C).mp ⟨T, hvalid, hGeq⟩)⟩
    have hdisj_e : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ (univ : Finset (Fin k)), i ≠ j →
        Disjoint (T i).edgeSet.toFinset (T j).edgeSet.toFinset := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro e hi hj
      rw [Set.mem_toFinset] at hi hj
      induction e using Sym2.ind with
      | _ a b => exact not_adj_of_disjoint (hdisj hij) hi hj
    have hG_edges : G.edgeSet.toFinset =
        (univ : Finset (Fin k)).biUnion (fun i => (T i).edgeSet.toFinset) := by
      ext e
      simp only [Set.mem_toFinset, mem_biUnion, mem_univ, true_and]
      induction e using Sym2.ind with
      | _ a b => rw [hGeq]; exact SimpleGraph.iSup_adj
    rw [← pairGraph_edgeSet_ncard F hF, Set.ncard_eq_toFinset_card', hG_edges,
      Finset.card_biUnion hdisj_e]
    unfold KalaiDistinct.TotalEdges
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (T i).edgeSet.toFinset.card = ((T i).induce (S i : Set V)).edgeFinset.card := by
      rw [← Set.ncard_eq_toFinset_card',
        ← edgeSet_ncard_induce_of_le_permitted (T i) (S i) ((hT i).1.trans inf_le_right),
        Set.ncard_eq_toFinset_card']
      rfl
    rw [h1]
    have ht := (hT i).2.card_edgeFinset
    have hcoe : Fintype.card (S i : Set V) = (S i).card := Fintype.card_coe (S i)
    have hsc := hScard i
    omega
  · rintro ⟨hcard, hprof⟩
    rcases (colorCapped_packing_iff G C).mpr (hprof_iff.mp hprof) with ⟨T, hvalid, hGeq⟩
    have hdisj_e : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ (univ : Finset (Fin k)), i ≠ j →
        Disjoint (T i).edgeSet.toFinset (T j).edgeSet.toFinset := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro e hi hj
      rw [Set.mem_toFinset] at hi hj
      induction e using Sym2.ind with
      | _ a b => exact not_adj_of_disjoint (hvalid.2 hij) hi hj
    have hG_edges : G.edgeSet.toFinset =
        (univ : Finset (Fin k)).biUnion (fun i => (T i).edgeSet.toFinset) := by
      ext e
      simp only [Set.mem_toFinset, mem_biUnion, mem_univ, true_and]
      induction e using Sym2.ind with
      | _ a b => rw [hGeq]; exact SimpleGraph.iSup_adj
    have hsum_eq : ∑ i : Fin k, (T i).edgeSet.ncard =
        ∑ i : Fin k, (Fintype.card V - i.val - 1) := by
      have h1 : ∑ i : Fin k, (T i).edgeSet.ncard = F.card := by
        rw [← pairGraph_edgeSet_ncard F hF, Set.ncard_eq_toFinset_card', hG_edges,
          Finset.card_biUnion hdisj_e]
        exact Finset.sum_congr rfl fun i _ => Set.ncard_eq_toFinset_card' _
      rw [h1, hcard]; rfl
    have hle_each : ∀ i : Fin k, (T i).edgeSet.ncard ≤ Fintype.card V - i.val - 1 := by
      intro i
      have hAcI : ((T i).induce (S i : Set V)).IsAcyclic :=
        (isAcyclic_iff_induce_isAcyclic_of_le_permitted (T i) (S i)
          ((hvalid.1 i).1.trans inf_le_right)).mp (hvalid.1 i).2
      have hsumI := acyclic_edgeSet_ncard_add_comp ((T i).induce (S i : Set V)) hAcI
      have hcardS : Fintype.card (S i : Set V) = (S i).card := Fintype.card_coe (S i)
      rw [edgeSet_ncard_induce_of_le_permitted (T i) (S i) ((hvalid.1 i).1.trans inf_le_right),
        hcardS] at hsumI
      have : Finite ((T i).induce (S i : Set V)).ConnectedComponent :=
        Finite.of_surjective _ Quot.exists_rep
      have : Nonempty ((T i).induce (S i : Set V)).ConnectedComponent := by
        rcases hSne i with ⟨v, hv⟩
        exact ⟨((T i).induce (S i : Set V)).connectedComponentMk ⟨v, hv⟩⟩
      have hpos : 1 ≤ Nat.card ((T i).induce (S i : Set V)).ConnectedComponent := Nat.card_pos
      have hsc := hScard i
      omega
    have heq_each : ∀ i : Fin k, (T i).edgeSet.ncard = Fintype.card V - i.val - 1 := by
      intro i
      by_contra hne
      have hlt : (T i).edgeSet.ncard < Fintype.card V - i.val - 1 :=
        lt_of_le_of_ne (hle_each i) hne
      have hstrict : ∑ j : Fin k, (T j).edgeSet.ncard <
          ∑ j : Fin k, (Fintype.card V - j.val - 1) :=
        Finset.sum_lt_sum (fun j _ => hle_each j) ⟨i, mem_univ i, hlt⟩
      omega
    refine ⟨T, fun i => ⟨(hvalid.1 i).1, ?_⟩, hvalid.2, hGeq⟩
    have hAcI : ((T i).induce (S i : Set V)).IsAcyclic :=
      (isAcyclic_iff_induce_isAcyclic_of_le_permitted (T i) (S i)
        ((hvalid.1 i).1.trans inf_le_right)).mp (hvalid.1 i).2
    have hsumI := acyclic_edgeSet_ncard_add_comp ((T i).induce (S i : Set V)) hAcI
    have hcardS : Fintype.card (S i : Set V) = (S i).card := Fintype.card_coe (S i)
    rw [edgeSet_ncard_induce_of_le_permitted (T i) (S i) ((hvalid.1 i).1.trans inf_le_right),
      hcardS, heq_each i, hScard i] at hsumI
    have : Finite ((T i).induce (S i : Set V)).ConnectedComponent :=
      Finite.of_surjective _ Quot.exists_rep
    have hcomp1 : Nat.card ((T i).induce (S i : Set V)).ConnectedComponent = 1 := by
      have := i.isLt; omega
    have hsubsing : Subsingleton ((T i).induce (S i : Set V)).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcomp1)
    have : Nonempty (S i : Set V) := by
      rcases hSne i with ⟨v₀, hv₀⟩; exact ⟨⟨v₀, hv₀⟩⟩
    have hconn : ((T i).induce (S i : Set V)).Connected :=
      SimpleGraph.Connected.mk fun x y => SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
    exact ⟨hconn, hAcI⟩

/-! ### Part 5: Clause 2 bridge (`HasKTrees k F ↔ arboricityTest k (graphUniverse V \ F)`) -/

theorem hasKTrees_iff_arboricityTest {k : ℕ} (hV : 2 ≤ Fintype.card V)
    (F : Finset (V × V)) (hF : F ⊆ EdgeDisjointUnion.graphUniverse V)
    (hcard : F.card = k * (Fintype.card V - 1)) :
    EdgeDisjointUnion.HasKTrees k F ↔
      EdgeDisjointUnion.arboricityTest k (EdgeDisjointUnion.graphUniverse V \ F) := by
  classical
  have hpres : EdgeDisjointUnion.present (EdgeDisjointUnion.graphUniverse V \ F) = F := by
    unfold EdgeDisjointUnion.present
    exact Finset.sdiff_sdiff_eq_self hF
  set G := EdgeDisjointUnion.pairGraph F hF
  set C : Fin k → SimpleGraph V := fun _ => ⊤
  constructor
  · rintro ⟨hF', T, hT, hGeq, hdisj⟩
    unfold EdgeDisjointUnion.arboricityTest
    rw [hpres]
    intro R _ hRpos
    have hRne : R.Nonempty := Finset.card_pos.mp hRpos
    have hsub : EdgeDisjointUnion.internalEdges F R ⊆ EdgeDisjointUnion.graphUniverse V :=
      (filter_subset _ _).trans hF
    have hcard_int : (EdgeDisjointUnion.internalEdges F R).card =
        (G.induce (R : Set V)).edgeSet.ncard := by
      rw [← pairGraph_edgeSet_ncard _ hsub]
      have hGind : (G.induce (R : Set V)).edgeSet.ncard =
          (EdgeDisjointUnion.pairGraph (EdgeDisjointUnion.internalEdges F R) hsub).edgeSet.ncard := by
        rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
        refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
        · intro e he
          rw [Set.mem_toFinset] at he ⊢
          induction e using Sym2.ind with
          | _ a b =>
            rcases he with hab | hba
            · exact Or.inl (mem_filter.mpr ⟨hab, a.property, b.property⟩)
            · exact Or.inr (mem_filter.mpr ⟨hba, b.property, a.property⟩)
        · intro e₁ _ e₂ _ heq
          exact Sym2.map.injective Subtype.val_injective heq
        · intro e he
          rw [Set.mem_toFinset] at he
          induction e using Sym2.ind with
          | _ a b =>
            rcases he with hab | hba
            · rcases mem_filter.mp hab with ⟨h1, ha, hb⟩
              exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), Set.mem_toFinset.mpr (Or.inl h1), rfl⟩
            · rcases mem_filter.mp hba with ⟨h1, hb, ha⟩
              exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), Set.mem_toFinset.mpr (Or.inr h1), rfl⟩
      rw [hGind]
    rw [hcard_int]
    have hsub_u : (G.induce (R : Set V)).edgeSet ⊆
        ⋃ i : Fin k, ((T i).induce (R : Set V)).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : (EdgeDisjointUnion.pairGraph F hF').Adj a.val b.val := he
        rw [hGeq, SimpleGraph.iSup_adj] at hadj
        rcases hadj with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
    have hle1 : (G.induce (R : Set V)).edgeSet.ncard ≤
        ∑ i : Fin k, ((T i).induce (R : Set V)).edgeSet.ncard := by
      have hfin : (⋃ i : Fin k, ((T i).induce (R : Set V)).edgeSet).toFinset =
          (univ : Finset (Fin k)).biUnion (fun i => ((T i).induce (R : Set V)).edgeSet.toFinset) := by
        ext e; simp
      refine (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans ?_
      rw [Set.ncard_eq_toFinset_card', hfin]
      calc ((univ : Finset (Fin k)).biUnion (fun i => ((T i).induce (R : Set V)).edgeSet.toFinset)).card
          ≤ ∑ i : Fin k, ((T i).induce (R : Set V)).edgeSet.toFinset.card := Finset.card_biUnion_le
        _ = ∑ i : Fin k, ((T i).induce (R : Set V)).edgeSet.ncard :=
            Finset.sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card' _).symm
    have hle_each : ∀ i : Fin k, ((T i).induce (R : Set V)).edgeSet.ncard ≤ R.card - 1 := by
      intro i
      have hAcI : ((T i).induce (R : Set V)).IsAcyclic := by
        intro v p hp
        let emb : (T i).induce (R : Set V) ↪g T i := SimpleGraph.Embedding.induce (R : Set V)
        exact (hT i).2.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
      have hsumI := acyclic_edgeSet_ncard_add_comp ((T i).induce (R : Set V)) hAcI
      have hcardR : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
      rw [hcardR] at hsumI
      have : Finite ((T i).induce (R : Set V)).ConnectedComponent :=
        Finite.of_surjective _ Quot.exists_rep
      rcases hRne with ⟨v₀, hv₀⟩
      have : Nonempty ((T i).induce (R : Set V)).ConnectedComponent :=
        ⟨((T i).induce (R : Set V)).connectedComponentMk ⟨v₀, hv₀⟩⟩
      have hpos : 1 ≤ Nat.card ((T i).induce (R : Set V)).ConnectedComponent := Nat.card_pos
      omega
    calc (G.induce (R : Set V)).edgeSet.ncard
        ≤ ∑ i : Fin k, ((T i).induce (R : Set V)).edgeSet.ncard := hle1
      _ ≤ ∑ _i : Fin k, (R.card - 1) := Finset.sum_le_sum fun i _ => hle_each i
      _ = k * (R.card - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro harb
    unfold EdgeDisjointUnion.arboricityTest at harb
    rw [hpres] at harb
    have hprof : ∀ f : Fin k → V → V,
        (ColorCappedForests.profiled G C f).edgeSet.ncard ≤ ColorCappedForests.budget f := by
      intro f
      let phi : V → (Fin k → V) := fun v i => f i v
      let Im := (univ : Finset V).image phi
      have him_le : ∀ i : Fin k, (univ.image (f i)).card ≤ Im.card := by
        intro i
        have heq : univ.image (f i) = Im.image (fun g => g i) := by
          ext y
          simp only [Im, mem_image, mem_univ, true_and, phi]
          constructor
          · rintro ⟨v, rfl⟩; exact ⟨fun j => f j v, ⟨v, rfl⟩, rfl⟩
          · rintro ⟨g, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
        rw [heq]
        exact Finset.card_image_le
      have hbud_ge : k * (Fintype.card V - Im.card) ≤ ColorCappedForests.budget f := by
        unfold ColorCappedForests.budget
        have h1 : k * (Fintype.card V - Im.card) = ∑ _i : Fin k, (Fintype.card V - Im.card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [h1]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Nat.card_eq_fintype_card]
        have := him_le i
        omega
      let fib : (Fin k → V) → Finset V := fun y => univ.filter (fun v => phi v = y)
      have hfib_ne : ∀ y ∈ Im, (fib y).Nonempty := by
        intro y hy
        rcases mem_image.mp hy with ⟨v, _, rfl⟩
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      have hsum_fib : ∑ y ∈ Im, (fib y).card = Fintype.card V := by
        have hdisj : ∀ y₁ ∈ Im, ∀ y₂ ∈ Im, y₁ ≠ y₂ → Disjoint (fib y₁) (fib y₂) := by
          intro y₁ _ y₂ _ hne
          rw [Finset.disjoint_left]
          intro v h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        have hunion : Im.biUnion fib = univ := by
          ext v
          simp only [mem_biUnion, mem_univ, iff_true]
          exact ⟨phi v, mem_image.mpr ⟨v, mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
      have hsum_sub : ∑ y ∈ Im, ((fib y).card - 1) = Fintype.card V - Im.card := by
        have hadd : ∑ y ∈ Im, ((fib y).card - 1) + Im.card = Fintype.card V := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← hsum_fib]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hpos : 1 ≤ (fib y).card := Finset.card_pos.mpr (hfib_ne y hy)
          omega
        omega
      let Eprof : Finset (V × V) := F.filter (fun e => phi e.1 = phi e.2)
      have hEprof_sub : Eprof ⊆ EdgeDisjointUnion.graphUniverse V := (filter_subset _ _).trans hF
      have hGprof : ColorCappedForests.profiled G C f = EdgeDisjointUnion.pairGraph Eprof hEprof_sub := by
        ext a b
        simp only [ColorCappedForests.profiled, G, C, EdgeDisjointUnion.pairGraph, Eprof,
          SimpleGraph.top_adj, mem_filter]
        constructor
        · rintro ⟨hab | hba, hcond⟩
          · left
            have hne := (mem_filter.mp (hF hab)).2.ne
            exact ⟨hab, funext fun i => hcond i hne⟩
          · right
            have hne := (mem_filter.mp (hF hba)).2.ne.symm
            exact ⟨hba, funext fun i => (hcond i hne).symm⟩
        · rintro (⟨hab, hphi⟩ | ⟨hba, hphi⟩)
          · exact ⟨Or.inl hab, fun i _ => congrFun hphi i⟩
          · exact ⟨Or.inr hba, fun i _ => (congrFun hphi i).symm⟩
      have hEprof_le : Eprof.card ≤ ∑ y ∈ Im, (EdgeDisjointUnion.internalEdges F (fib y)).card := by
        have hsub_u : Eprof ⊆ Im.biUnion (fun y => EdgeDisjointUnion.internalEdges F (fib y)) := by
          intro e he
          rcases mem_filter.mp he with ⟨heF, hphi⟩
          refine mem_biUnion.mpr ⟨phi e.1, mem_image.mpr ⟨e.1, mem_univ _, rfl⟩, ?_⟩
          exact mem_filter.mpr ⟨heF, mem_filter.mpr ⟨mem_univ _, rfl⟩,
            mem_filter.mpr ⟨mem_univ _, hphi.symm⟩⟩
        exact (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
      rw [hGprof, pairGraph_edgeSet_ncard]
      calc Eprof.card
          ≤ ∑ y ∈ Im, (EdgeDisjointUnion.internalEdges F (fib y)).card := hEprof_le
        _ ≤ ∑ y ∈ Im, k * ((fib y).card - 1) :=
            Finset.sum_le_sum fun y hy =>
              harb (fib y) (mem_powerset.mpr (subset_univ _)) (Finset.card_pos.mpr (hfib_ne y hy))
        _ = k * ∑ y ∈ Im, ((fib y).card - 1) := (Finset.mul_sum ..).symm
        _ = k * (Fintype.card V - Im.card) := by rw [hsum_sub]
        _ ≤ ColorCappedForests.budget f := hbud_ge
    rcases (colorCapped_packing_iff G C).mpr hprof with ⟨T, hvalid, hGeq⟩
    have hdisj_e : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ (univ : Finset (Fin k)), i ≠ j →
        Disjoint (T i).edgeSet.toFinset (T j).edgeSet.toFinset := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro e hi hj
      rw [Set.mem_toFinset] at hi hj
      induction e using Sym2.ind with
      | _ a b => exact not_adj_of_disjoint (hvalid.2 hij) hi hj
    have hG_edges : G.edgeSet.toFinset =
        (univ : Finset (Fin k)).biUnion (fun i => (T i).edgeSet.toFinset) := by
      ext e
      simp only [Set.mem_toFinset, mem_biUnion, mem_univ, true_and]
      induction e using Sym2.ind with
      | _ a b => rw [hGeq]; exact SimpleGraph.iSup_adj
    have hsum_eq : ∑ i : Fin k, (T i).edgeSet.ncard = ∑ _i : Fin k, (Fintype.card V - 1) := by
      have h1 : ∑ i : Fin k, (T i).edgeSet.ncard = F.card := by
        rw [← pairGraph_edgeSet_ncard F hF, Set.ncard_eq_toFinset_card', hG_edges,
          Finset.card_biUnion hdisj_e]
        exact Finset.sum_congr rfl fun i _ => Set.ncard_eq_toFinset_card' _
      rw [h1, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hle_each : ∀ i : Fin k, (T i).edgeSet.ncard ≤ Fintype.card V - 1 := by
      intro i
      have hsumI := acyclic_edgeSet_ncard_add_comp (T i) (hvalid.1 i).2
      have : Finite (T i).ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
      have : Nonempty (T i).ConnectedComponent :=
        ⟨(T i).connectedComponentMk (Classical.arbitrary V)⟩
      have hpos : 1 ≤ Nat.card (T i).ConnectedComponent := Nat.card_pos
      omega
    have heq_each : ∀ i : Fin k, (T i).edgeSet.ncard = Fintype.card V - 1 := by
      intro i
      by_contra hne
      have hlt : (T i).edgeSet.ncard < Fintype.card V - 1 := lt_of_le_of_ne (hle_each i) hne
      have hstrict : ∑ j : Fin k, (T j).edgeSet.ncard < ∑ _j : Fin k, (Fintype.card V - 1) :=
        Finset.sum_lt_sum (fun j _ => hle_each j) ⟨i, mem_univ i, hlt⟩
      omega
    refine ⟨hF, T, fun i => ⟨(hvalid.1 i).1.trans inf_le_left, ?_⟩, hGeq, hvalid.2⟩
    have hsumI := acyclic_edgeSet_ncard_add_comp (T i) (hvalid.1 i).2
    rw [heq_each i] at hsumI
    have : Finite (T i).ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
    have hcomp1 : Nat.card (T i).ConnectedComponent = 1 := by omega
    have hsubsing : Subsingleton (T i).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcomp1)
    have hconn : (T i).Connected :=
      SimpleGraph.Connected.mk fun x y => SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
    exact ⟨hconn, (hvalid.1 i).2⟩

end GraphBridge

end MO280443
end

section

open scoped BigOperators
open Finset MvPolynomial KalaiDistinct EdgeDisjointUnion

namespace MO280443

/-! ### Part 1: `expVec`, `edgePoly`, `slackPoly`, and `capacityCoeff` -/

lemma expVec_apply_none {J : Type*} [Fintype J] (n : ℕ) (a : J → ℕ) :
    expVec n a none = n := by
  unfold expVec
  simp

lemma expVec_apply_some {J : Type*} [Fintype J] (n : ℕ) (a : J → ℕ) (j : J) :
    expVec n a (some j) = a j := by
  unfold expVec
  simp

lemma expVec_zero {J : Type*} [Fintype J] :
    expVec (J := J) 0 (fun _ => 0) = 0 := by
  ext x
  cases x with
  | none => simp [expVec_apply_none]
  | some j => simp [expVec_apply_some]

lemma expVec_add {J : Type*} [Fintype J] (n₁ n₂ : ℕ) (a₁ a₂ : J → ℕ) :
    expVec n₁ a₁ + expVec n₂ a₂ = expVec (n₁ + n₂) (fun j => a₁ j + a₂ j) := by
  ext x
  cases x with
  | none => simp [expVec_apply_none]
  | some j => simp [expVec_apply_some]

lemma expVec_eq_iff {J : Type*} [Fintype J] {n₁ n₂ : ℕ} {a₁ a₂ : J → ℕ} :
    expVec n₁ a₁ = expVec n₂ a₂ ↔ n₁ = n₂ ∧ ∀ j, a₁ j = a₂ j := by
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · have := congrArg (fun f : Option J →₀ ℕ => f none) h
      simpa [expVec_apply_none] using this
    · have := congrArg (fun f : Option J →₀ ℕ => f (some j)) h
      simpa [expVec_apply_some] using this
  · rintro ⟨rfl, ha⟩
    ext x
    cases x with
    | none => simp [expVec_apply_none]
    | some j => simp [expVec_apply_some, ha j]

lemma prod_edgePoly {E J : Type*} [DecidableEq E] [Fintype J] [DecidableEq J]
    (B : J → Finset E) (F : Finset E) :
    ∏ e ∈ F, edgePoly B e = monomial (expVec F.card (fun j => (F ∩ B j).card)) (1 : ℤ) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty]
    have h0 : (fun j => ((∅ : Finset E) ∩ B j).card) = fun _ => 0 := by
      funext j; simp
    rw [h0, expVec_zero]
    exact MvPolynomial.C_1.symm
  | @insert e F he ih =>
    rw [Finset.prod_insert he, ih, edgePoly, MvPolynomial.monomial_mul, one_mul, expVec_add]
    congr 2
    rw [expVec_eq_iff]
    refine ⟨by rw [Finset.card_insert_of_notMem he]; omega, fun j => ?_⟩
    by_cases hB : e ∈ B j
    · rw [if_pos hB, Finset.insert_inter_of_mem hB,
        Finset.card_insert_of_notMem (fun h => he (Finset.mem_inter.mp h).1)]
      omega
    · rw [if_neg hB, Finset.insert_inter_of_notMem hB, zero_add]

lemma prod_one_add_edgePoly {E J : Type*} [DecidableEq E] [Fintype J] [DecidableEq J]
    (edges : Finset E) (B : J → Finset E) :
    ∏ e ∈ edges, (1 + edgePoly B e) =
      ∑ F ∈ edges.powerset, monomial (expVec F.card (fun j => (F ∩ B j).card)) (1 : ℤ) := by
  induction edges using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      Finset.empty_inter]
    rw [expVec_zero]
    exact MvPolynomial.C_1.symm
  | @insert e s he ih =>
    rw [Finset.prod_insert he, ih, add_mul, one_mul, Finset.mul_sum, Finset.powerset_insert,
      Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun F hF => ?_
        have heF : e ∉ F := fun h => he (Finset.mem_powerset.mp hF h)
        rw [← prod_edgePoly B F, ← Finset.prod_insert heF, prod_edgePoly B (insert e F)]
      · intro F₁ hF₁ F₂ hF₂ heq
        have he1 : e ∉ F₁ := fun h => he (Finset.mem_powerset.mp hF₁ h)
        have he2 : e ∉ F₂ := fun h => he (Finset.mem_powerset.mp hF₂ h)
        have := congrArg (fun t => t.erase e) heq
        simpa [Finset.erase_insert he1, Finset.erase_insert he2] using this
    · rw [Finset.disjoint_left]
      intro F hF1 hF2
      rcases Finset.mem_image.mp hF2 with ⟨F', _, rfl⟩
      exact he (Finset.mem_powerset.mp hF1 (Finset.mem_insert_self e F'))

lemma capacityCoeff_eq_card {E J : Type*} [DecidableEq E] [Fintype J] [DecidableEq J]
    (edges : Finset E) (B : J → Finset E) (b : J → ℕ) (L : ℕ) :
    capacityCoeff edges B b L =
      ((edges.powerset.filter fun F => F.card = L ∧ ∀ j, (F ∩ B j).card ≤ b j).card : ℤ) := by
  classical
  unfold capacityCoeff slackPoly
  rw [prod_one_add_edgePoly, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul, one_mul, expVec_add, add_zero]
  rw [MvPolynomial.coeff_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, expVec_eq_iff]
  by_cases hok : F.card = L ∧ ∀ j, (F ∩ B j).card ≤ b j
  · rw [if_pos hok, Nat.cast_one]
    let w₀ : ∀ j, Fin (b j + 1) := fun j => ⟨b j - (F ∩ B j).card, by have := hok.2 j; omega⟩
    rw [Finset.sum_eq_single w₀]
    · have hcond : F.card = L ∧ ∀ j, (F ∩ B j).card + (w₀ j).val = b j :=
        ⟨hok.1, fun j => by dsimp only [w₀]; have := hok.2 j; omega⟩
      rw [if_pos hcond]
    · intro w _ hne
      rw [if_neg]
      rintro ⟨_, hw⟩
      apply hne
      funext j
      apply Fin.ext
      have := hw j
      have := hok.2 j
      dsimp only [w₀]
      omega
    · intro h; exact (h (mem_univ w₀)).elim
  · rw [if_neg hok, Nat.cast_zero]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [if_neg]
    rintro ⟨hL, hw⟩
    apply hok
    exact ⟨hL, fun j => by have := hw j; omega⟩

lemma intersectionCoeff_eq_card {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (H : Finset (Plan V k)) :
    intersectionCoeff H =
      (((graphUniverse V).powerset.filter fun F =>
        F.card = TotalEdges V k ∧ ∀ S ∈ H, ProfilePass F S).card : ℤ) := by
  classical
  unfold intersectionCoeff
  rw [capacityCoeff_eq_card]
  congr 1
  congr 1
  ext F
  simp only [mem_filter]
  constructor
  · rintro ⟨hF, hL, hC⟩
    refine ⟨hF, hL, fun S hS f => hC (⟨S, hS⟩, f)⟩
  · rintro ⟨hF, hL, hP⟩
    refine ⟨hF, hL, fun j => hP j.1.val j.1.property j.2⟩

/-! ### Part 2: Clause 4 (`Q4Count (Fin n) k`) -/

theorem clause4 (n k : ℕ) :
    (KalaiDistinct.Q4Count (Fin n) k : ℤ) =
      if k = 0 then 1 else if k ≤ n then
        ∑ H ∈ ((KalaiDistinct.plans (Fin n) k).powerset.filter Finset.Nonempty),
          -((-1 : ℤ) ^ H.card) * KalaiDistinct.intersectionCoeff H
      else 0 := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos rfl]
    unfold KalaiDistinct.Q4Count
    have hfilt : (graphUniverse (Fin n)).powerset.filter (IsQ4Union 0) = {∅} := by
      ext F
      simp only [mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨hF, hF', S, _, T, _, _, hGeq⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hadj : (pairGraph F hF').Adj e.1 e.2 := Or.inl he
        rw [hGeq, SimpleGraph.iSup_adj] at hadj
        rcases hadj with ⟨i, _⟩
        exact Fin.elim0 i
      · rintro rfl
        refine ⟨empty_subset _, empty_subset _, Fin.elim0,
          mem_filter.mpr ⟨mem_univ _, fun i => Fin.elim0 i⟩,
          Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
        ext a b
        simp only [pairGraph, notMem_empty, or_self, SimpleGraph.iSup_adj, false_iff, not_exists]
        exact fun i => Fin.elim0 i
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg hk0]
    by_cases hkn : k ≤ n
    · rw [if_pos hkn]
      have hkn' : k ≤ Fintype.card (Fin n) := by simpa using hkn
      have hiff_Q4 : ∀ F ∈ (graphUniverse (Fin n)).powerset,
          IsQ4Union k F ↔ F.card = TotalEdges (Fin n) k ∧ (goodPlans (k := k) F).Nonempty := by
        intro F hF
        have hFsub : F ⊆ graphUniverse (Fin n) := mem_powerset.mp hF
        constructor
        · rintro ⟨hF', S, hS, hcomb⟩
          have h := (combined_iff_card_and_profilePass hkn' F hF' hS).mp hcomb
          exact ⟨h.1, ⟨S, mem_filter.mpr ⟨hS, h.2⟩⟩⟩
        · rintro ⟨hcard, S, hS⟩
          rcases mem_filter.mp hS with ⟨hSp, hprof⟩
          exact ⟨hFsub, S, hSp, (combined_iff_card_and_profilePass hkn' F hFsub hSp).mpr ⟨hcard, hprof⟩⟩
      symm
      simp_rw [intersectionCoeff_eq_card, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
      rw [Finset.sum_comm]
      unfold KalaiDistinct.Q4Count
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      by_cases hcard : F.card = TotalEdges (Fin n) k
      · have hfilt_sub : ∀ H ∈ (plans (Fin n) k).powerset.filter Finset.Nonempty,
            (-((-1 : ℤ) ^ H.card) *
              if F.card = TotalEdges (Fin n) k ∧ ∀ S ∈ H, ProfilePass F S then (1 : ℤ) else 0) =
            if H ∈ (goodPlans F).powerset.filter Finset.Nonempty then -((-1 : ℤ) ^ H.card) else 0 := by
          intro H hH
          rcases mem_filter.mp hH with ⟨hHsub, hHne⟩
          have hmem : H ∈ (goodPlans F).powerset.filter Finset.Nonempty ↔
              ∀ S ∈ H, ProfilePass F S := by
            simp only [mem_filter, mem_powerset, goodPlans]
            constructor
            · rintro ⟨h1, _⟩ S hS; exact (mem_filter.mp (h1 hS)).2
            · intro h1
              refine ⟨fun S hS => mem_filter.mpr ⟨mem_powerset.mp hHsub hS, h1 S hS⟩, hHne⟩
          by_cases hp : ∀ S ∈ H, ProfilePass F S
          · simp [hcard, hmem.mpr hp]; exact hp
          · simp [hcard, hp, show H ∉ (goodPlans F).powerset.filter Finset.Nonempty from
              fun h => hp (hmem.mp h)]
        rw [Finset.sum_congr rfl hfilt_sub, ← Finset.sum_filter]
        have hdom : ((plans (Fin n) k).powerset.filter Finset.Nonempty).filter
            (fun H => H ∈ (goodPlans F).powerset.filter Finset.Nonempty) =
            (goodPlans F).powerset.filter Finset.Nonempty := by
          ext H
          simp only [mem_filter, mem_powerset]
          exact ⟨fun ⟨_, h⟩ => h, fun ⟨h1, h2⟩ => ⟨⟨h1.trans (filter_subset _ _), h2⟩, h1, h2⟩⟩
        rw [hdom]
        have herase : (goodPlans (k := k) F).powerset.filter Finset.Nonempty =
            (goodPlans (k := k) F).powerset.erase ∅ := by
          ext H
          simp only [mem_filter, mem_erase, nonempty_iff_ne_empty, and_comm]
        rw [herase, Finset.sum_neg_distrib]
        have hsum_all := sum_powerset_neg_one_pow (goodPlans (k := k) F)
        have hsplit := Finset.add_sum_erase (goodPlans (k := k) F).powerset
          (fun H => (-1 : ℤ) ^ H.card) (Finset.empty_mem_powerset _)
        simp only [Finset.card_empty, pow_zero] at hsplit
        have hsum_ne : ∑ H ∈ (goodPlans (k := k) F).powerset.erase ∅, (-1 : ℤ) ^ H.card =
            (if goodPlans (k := k) F = ∅ then (1 : ℤ) else 0) - 1 := by
          omega
        rw [hsum_ne]
        by_cases hne : (goodPlans (k := k) F).Nonempty
        · have hne' : goodPlans (k := k) F ≠ ∅ := nonempty_iff_ne_empty.mp hne
          rw [if_neg hne', if_pos ((hiff_Q4 F hF).mpr ⟨hcard, hne⟩)]
          omega
        · have heq' : goodPlans (k := k) F = ∅ := not_nonempty_iff_eq_empty.mp hne
          rw [if_pos heq', if_neg (fun h => hne ((hiff_Q4 F hF).mp h).2)]
          omega
      · have hzero : ∀ H ∈ (plans (Fin n) k).powerset.filter Finset.Nonempty,
            (-((-1 : ℤ) ^ H.card) *
              if F.card = TotalEdges (Fin n) k ∧ ∀ S ∈ H, ProfilePass F S then (1 : ℤ) else 0) = 0 := by
          intro H _
          simp [hcard]
        rw [Finset.sum_eq_zero hzero, if_neg (fun h => hcard ((hiff_Q4 F hF).mp h).1)]
    · rw [if_neg hkn]
      unfold KalaiDistinct.Q4Count
      have hempty : (graphUniverse (Fin n)).powerset.filter (IsQ4Union k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro F hF
        rcases (mem_filter.mp hF).2 with ⟨_, S, hS, T, hT, _, _⟩
        have hScard := (mem_filter.mp hS).2
        let i : Fin k := ⟨n, by omega⟩
        have hSi_card : (S i).card = 0 := by
          have := hScard i
          simp only [Fintype.card_fin] at this
          have hival : (i : ℕ) = n := rfl
          rw [hival] at this
          omega
        have hSi_empty : S i = ∅ := Finset.card_eq_zero.mp hSi_card
        have hne : Nonempty (S i : Set (Fin n)) := (hT i).2.connected.nonempty
        rcases hne with ⟨⟨v, hv⟩⟩
        rw [hSi_empty] at hv
        simp at hv
      rw [hempty, Finset.card_empty, Nat.cast_zero]

end MO280443
end

section

open scoped BigOperators
open Finset Polynomial EdgeDisjointUnion

namespace MO280443

/-! ### Part 1: Basic graph counting identities for `graphUniverse`, `inside`, `incident`, `internalEdges` -/

section GraphCounts

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma graphLink_mem_graphUniverse {v w : V} (hne : v ≠ w) :
    graphLink v w ∈ graphUniverse V := by
  unfold graphLink graphUniverse
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (le_of_not_gt h) hne.symm

omit [Fintype V] in
lemma graphLink_comm (v w : V) : graphLink v w = graphLink w v := by
  unfold graphLink
  rcases lt_trichotomy v w with h | rfl | h
  · rw [if_pos h, if_neg (lt_asymm h)]
  · simp
  · rw [if_neg (lt_asymm h), if_pos h]

lemma card_inside (S : Finset V) : (inside S).card = S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have h : inside (∅ : Finset V) = ∅ := by ext e; simp [inside]
    rw [h, card_empty, card_empty]; rfl
  | @insert v s hv ih =>
    have hsplit : inside (insert v s) = inside s ∪ s.image (graphLink v) := by
      ext e
      simp only [inside, mem_filter, mem_union, mem_insert, mem_image, graphUniverse, mem_univ,
        true_and]
      constructor
      · rintro ⟨hlt, h1 | h1, h2 | h2⟩
        · exact (lt_irrefl _ (h2 ▸ h1 ▸ hlt)).elim
        · exact Or.inr ⟨e.2, h2, by unfold graphLink; rw [← h1, if_pos hlt]⟩
        · exact Or.inr ⟨e.1, h1, by unfold graphLink; rw [← h2, if_neg (lt_asymm hlt)]⟩
        · exact Or.inl ⟨hlt, h1, h2⟩
      · rintro (⟨hlt, h1, h2⟩ | ⟨w, hw, rfl⟩)
        · exact ⟨hlt, Or.inr h1, Or.inr h2⟩
        · have hne : v ≠ w := fun h => hv (h ▸ hw)
          unfold graphLink
          split_ifs with h
          · exact ⟨h, Or.inl rfl, Or.inr hw⟩
          · exact ⟨lt_of_le_of_ne (le_of_not_gt h) hne.symm, Or.inr hw, Or.inl rfl⟩
    have hdisj : Disjoint (inside s) (s.image (graphLink v)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases mem_filter.mp h1 with ⟨_, h1a, h1b⟩
      rcases mem_image.mp h2 with ⟨w, _, rfl⟩
      unfold graphLink at h1a h1b
      split_ifs at h1a h1b
      · exact hv h1a
      · exact hv h1b
    have hinj : Set.InjOn (graphLink v) s := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hne1 : v ≠ w₁ := fun h => hv (h ▸ hw₁)
      have hne2 : v ≠ w₂ := fun h => hv (h ▸ hw₂)
      unfold graphLink at heq
      split_ifs at heq with h1 h2 h2
      · exact (Prod.mk.inj heq).2
      · have h := (Prod.mk.inj heq).1; exact (hne2 h).elim
      · have h := (Prod.mk.inj heq).1; exact (hne1 h.symm).elim
      · exact (Prod.mk.inj heq).1
    rw [hsplit, card_union_of_disjoint hdisj, ih, card_image_of_injOn hinj,
      card_insert_of_notMem hv, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma card_graphUniverse : (graphUniverse V).card = (Fintype.card V).choose 2 := by
  have h : inside (univ : Finset V) = graphUniverse V := by
    ext e; simp [inside]
  rw [← h, card_inside, card_univ]

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have hev : Even (m * (m - 1)) := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r * (m - 1), ?_⟩
      rw [hr, add_mul]
    · refine ⟨m * r, ?_⟩
      have hm1 : m - 1 = r + r := by omega
      rw [hm1, mul_add]
  rcases hev with ⟨t, ht⟩
  omega

lemma card_incident_graphUniverse_singleton (v : V) :
    (incident (graphUniverse V) {v}).card = Fintype.card V - 1 := by
  have heq : incident (graphUniverse V) {v} = (univ.erase v).image (graphLink v) := by
    ext e
    simp only [incident, mem_filter, mem_singleton, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨heG, h1 | h2⟩
      · have hlt := (mem_filter.mp heG).2
        refine ⟨e.2, h1 ▸ hlt.ne.symm, ?_⟩
        unfold graphLink; rw [← h1, if_pos hlt]
      · have hlt := (mem_filter.mp heG).2
        refine ⟨e.1, h2 ▸ hlt.ne, ?_⟩
        unfold graphLink; rw [← h2, if_neg (lt_asymm hlt)]
    · rintro ⟨w, hne, rfl⟩
      refine ⟨graphLink_mem_graphUniverse hne.symm, ?_⟩
      unfold graphLink
      split_ifs <;> simp
  have hinj : Set.InjOn (graphLink v) (univ.erase v) := by
    intro w₁ hw₁ w₂ hw₂ h
    have hne1 : w₁ ≠ v := (mem_erase.mp hw₁).1
    have hne2 : w₂ ≠ v := (mem_erase.mp hw₂).1
    unfold graphLink at h
    split_ifs at h with h1 h2 h2
    · exact (Prod.mk.inj h).2
    · exact (hne2 (Prod.mk.inj h).1.symm).elim
    · exact (hne1 (Prod.mk.inj h).1).elim
    · exact (Prod.mk.inj h).1
  rw [heq, card_image_of_injOn hinj, card_erase_of_mem (mem_univ v), card_univ]

lemma card_incident_present_add_U {U : Finset (V × V)} (hU : U ⊆ graphUniverse V) (v : V) :
    (incident (present U) {v}).card + (incident U {v}).card = Fintype.card V - 1 := by
  have hpart : incident (present U) {v} ∪ incident U {v} = incident (graphUniverse V) {v} := by
    ext e
    simp only [mem_union, incident, present, mem_filter, mem_sdiff]
    constructor
    · rintro (⟨⟨heG, _⟩, hm⟩ | ⟨heU, hm⟩)
      · exact ⟨heG, hm⟩
      · exact ⟨hU heU, hm⟩
    · rintro ⟨heG, hm⟩
      by_cases heU : e ∈ U
      · exact Or.inr ⟨heU, hm⟩
      · exact Or.inl ⟨⟨heG, heU⟩, hm⟩
  have hdisj : Disjoint (incident (present U) {v}) (incident U {v}) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
  rw [← card_union_of_disjoint hdisj, hpart, card_incident_graphUniverse_singleton]

lemma card_internalEdges_add_incident_compl {E : Finset (V × V)} (S : Finset V) :
    (internalEdges E (univ \ S)).card + (incident E S).card = E.card := by
  have hunion : internalEdges E (univ \ S) ∪ incident E S = E := by
    ext e
    simp only [mem_union, internalEdges, incident, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h1 : e.1 ∈ S
      · exact Or.inr ⟨h, Or.inl h1⟩
      · by_cases h2 : e.2 ∈ S
        · exact Or.inr ⟨h, Or.inr h2⟩
        · exact Or.inl ⟨h, h1, h2⟩
  have hdisj : Disjoint (internalEdges E (univ \ S)) (incident E S) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases (mem_filter.mp h1).2 with ⟨h1a, h1b⟩
    rcases (mem_filter.mp h2).2 with h2a | h2b
    · exact (mem_sdiff.mp h1a).2 h2a
    · exact (mem_sdiff.mp h1b).2 h2b
  rw [← card_union_of_disjoint hdisj, hunion]

lemma sum_deg_eq_incident_add_internal {E : Finset (V × V)} (hE : E ⊆ graphUniverse V)
    (S : Finset V) :
    ∑ v ∈ S, (incident E {v}).card = (incident E S).card + (internalEdges E S).card := by
  simp_rw [incident, card_filter]
  rw [Finset.sum_comm, internalEdges, card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have hne : e.1 ≠ e.2 := (mem_filter.mp (hE he)).2.ne
  have h1 : ∀ v : V, (if e.1 = v ∨ e.2 = v then (1 : ℕ) else 0) =
      (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := by
    intro v
    by_cases h1 : e.1 = v
    · have h2 : e.2 ≠ v := fun h => hne (h1.trans h.symm)
      simp [h1, h2]
    · by_cases h2 : e.2 = v <;> simp [h1, h2]
  simp only [mem_singleton]
  simp_rw [h1]
  rw [Finset.sum_add_distrib]
  have hs1 : ∑ v ∈ S, (if e.1 = v then (1 : ℕ) else 0) = if e.1 ∈ S then 1 else 0 := by
    by_cases h : e.1 ∈ S
    · rw [if_pos h, Finset.sum_eq_single e.1]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hn; exact (hn h).elim
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [if_neg]; intro heq; exact h (heq ▸ hb)
  have hs2 : ∑ v ∈ S, (if e.2 = v then (1 : ℕ) else 0) = if e.2 ∈ S then 1 else 0 := by
    by_cases h : e.2 ∈ S
    · rw [if_pos h, Finset.sum_eq_single e.2]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hn; exact (hn h).elim
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [if_neg]; intro heq; exact h (heq ▸ hb)
  rw [hs1, hs2]
  by_cases ha : e.1 ∈ S <;> by_cases hb : e.2 ∈ S <;> simp [ha, hb]

lemma card_incident_inter_le {E : Finset (V × V)} (hE : E ⊆ graphUniverse V)
    (v : V) {S' : Finset V} (hv : v ∉ S') :
    (incident E S' ∩ incident E {v}).card ≤ S'.card := by
  have hsub : incident E S' ∩ incident E {v} ⊆ S'.image (graphLink v) := by
    intro e he
    rcases mem_inter.mp he with ⟨h1, h2⟩
    rcases mem_filter.mp h1 with ⟨heE, hS1 | hS2⟩
    · rcases (mem_filter.mp h2).2 with hv1 | hv2
      · simp only [mem_singleton] at hv1
        exact (hv (hv1 ▸ hS1)).elim
      · simp only [mem_singleton] at hv2
        have hlt := (mem_filter.mp (hE heE)).2
        refine mem_image.mpr ⟨e.1, hS1, ?_⟩
        unfold graphLink; rw [← hv2, if_neg (lt_asymm hlt)]
    · rcases (mem_filter.mp h2).2 with hv1 | hv2
      · simp only [mem_singleton] at hv1
        have hlt := (mem_filter.mp (hE heE)).2
        refine mem_image.mpr ⟨e.2, hS2, ?_⟩
        unfold graphLink; rw [← hv1, if_pos hlt]
      · simp only [mem_singleton] at hv2
        exact (hv (hv2 ▸ hS2)).elim
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-! ### Part 2: Complement equivalence, `mark` reduction, truncation bound, and `localPass` -/

omit [LinearOrder V] in
lemma two_mul_deficiency {k d : ℕ} (hn : Fintype.card V = 2 * k + d) :
    2 * deficiency V d = d * (Fintype.card V - 1) := by
  unfold deficiency
  have hev : Even (d * (Fintype.card V - 1)) := by
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r * (Fintype.card V - 1), ?_⟩
      rw [hr, add_mul]
    · refine ⟨d * (k + r), ?_⟩
      have h1 : Fintype.card V - 1 = (k + r) + (k + r) := by omega
      rw [h1, mul_add]
  rcases hev with ⟨t, ht⟩
  omega

lemma card_present_eq_of_deficiency {k d : ℕ} (hn : Fintype.card V = 2 * k + d)
    {U : Finset (V × V)} (hU : U ⊆ graphUniverse V) (hUcard : U.card = deficiency V d) :
    (present U).card = k * (Fintype.card V - 1) := by
  have h1 : (present U).card + U.card = (graphUniverse V).card := by
    unfold present
    rw [Finset.card_sdiff_of_subset hU, Nat.sub_add_cancel (Finset.card_le_card hU)]
  have h2 := two_mul_choose_two (Fintype.card V)
  have h3 := two_mul_deficiency (V := V) hn
  rw [card_graphUniverse] at h1
  have hmul : 2 * (k * (Fintype.card V - 1)) + d * (Fintype.card V - 1) =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [← Nat.mul_assoc, ← add_mul, hn]
  omega

lemma arboricityTest_iff_passRestricted_univ {k d : ℕ} (hd : 2 ≤ d)
    (hn : Fintype.card V = 2 * k + d)
    {U : Finset (V × V)} (hU : U ⊆ graphUniverse V) (hUcard : U.card = deficiency V d) :
    arboricityTest k U ↔ passRestricted k d U univ := by
  have hEcard : (present U).card = k * (Fintype.card V - 1) :=
    card_present_eq_of_deficiency hn hU hUcard
  have hEsub : present U ⊆ graphUniverse V := sdiff_subset
  constructor
  · intro harb S _ hSpos hSlt
    set R := univ \ S
    have hRcard : R.card = Fintype.card V - S.card := by
      rw [Finset.card_sdiff_of_subset (subset_univ S), card_univ]
    have hRpos : 0 < R.card := by omega
    have h1 := harb R (mem_powerset.mpr (subset_univ R)) hRpos
    have h2 := card_internalEdges_add_incident_compl (E := present U) S
    change (internalEdges (present U) R).card + (incident (present U) S).card = _ at h2
    rw [hEcard] at h2
    have h3 : k * (Fintype.card V - 1) = k * (R.card - 1) + k * S.card := by
      rw [← mul_add]
      congr 1
      omega
    omega
  · intro hpass R _ hRpos
    set S := univ \ R
    have hR_eq : univ \ S = R := Finset.sdiff_sdiff_eq_self (subset_univ R)
    have hScard : S.card = Fintype.card V - R.card := by
      rw [Finset.card_sdiff_of_subset (subset_univ R), card_univ]
    by_cases hS0 : S.card = 0
    · have hR_univ : R = univ := by
        have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
        rw [← hR_eq, hSe, sdiff_empty]
      have hint : internalEdges (present U) univ = present U := by
        ext e; simp [internalEdges]
      rw [hR_univ, hint, hEcard, card_univ]
    · by_cases hSlt : S.card ≤ d - 1
      · have h1 := hpass S (mem_powerset.mpr (subset_univ S)) (Nat.pos_of_ne_zero hS0) hSlt
        have h2 := card_internalEdges_add_incident_compl (E := present U) S
        rw [hR_eq, hEcard] at h2
        have h3 : k * (Fintype.card V - 1) = k * (R.card - 1) + k * S.card := by
          rw [← mul_add]
          congr 1
          have hRle : R.card ≤ Fintype.card V := Finset.card_le_univ R
          omega
        omega
      · have hRle : R.card ≤ 2 * k := by
          have := Finset.card_le_univ R
          omega
        have hsub : internalEdges (present U) R ⊆ inside R := by
          intro e he
          rcases mem_filter.mp he with ⟨heE, h1, h2⟩
          exact mem_filter.mpr ⟨hEsub heE, h1, h2⟩
        have hle1 : (internalEdges (present U) R).card ≤ R.card.choose 2 := by
          rw [← card_inside R]
          exact Finset.card_le_card hsub
        have h2 := two_mul_choose_two R.card
        have h3 : R.card * (R.card - 1) ≤ (2 * k) * (R.card - 1) :=
          Nat.mul_le_mul_right (R.card - 1) hRle
        have h4 : (2 * k) * (R.card - 1) = 2 * (k * (R.card - 1)) := Nat.mul_assoc 2 k _
        omega

lemma passRestricted_univ_iff_mark {k d : ℕ}
    {U : Finset (V × V)} :
    passRestricted k d U univ ↔ passRestricted k d U (mark k d U) := by
  constructor
  · intro h S hS hpos hle
    exact h S (mem_powerset.mpr (subset_univ S)) hpos hle
  · intro hmark
    by_contra hnot
    unfold passRestricted at hnot
    push Not at hnot
    let bad : Finset (Finset V) :=
      (univ : Finset V).powerset.filter fun S =>
        0 < S.card ∧ S.card ≤ d - 1 ∧ (incident (present U) S).card < k * S.card
    have hbad_ne : bad.Nonempty := by
      rcases hnot with ⟨S, hS, hpos, hle, hlt⟩
      exact ⟨S, mem_filter.mpr ⟨hS, hpos, hle, hlt⟩⟩
    rcases Finset.exists_min_image bad Finset.card hbad_ne with ⟨S, hSbad, hmin⟩
    rcases mem_filter.mp hSbad with ⟨_, hSpos, hSle, hSlt⟩
    have hSsub : S ⊆ mark k d U := by
      intro v hv
      refine mem_filter.mpr ⟨mem_univ v, ?_⟩
      set S' := S.erase v
      have hS'card : S'.card + 1 = S.card := card_erase_add_one hv
      have hS'pass : k * S'.card ≤ (incident (present U) S').card := by
        by_cases h0 : S'.card = 0
        · rw [h0, mul_zero]; exact Nat.zero_le _
        · by_contra hlt'
          push Not at hlt'
          have hmem : S' ∈ bad :=
            mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S'), Nat.pos_of_ne_zero h0, by omega, hlt'⟩
          have := hmin S' hmem
          omega
      have hunion : incident (present U) S = incident (present U) S' ∪ incident (present U) {v} := by
        ext e
        simp only [incident, mem_union, mem_filter, mem_erase, mem_singleton, S']
        constructor
        · rintro ⟨he, h1 | h2⟩
          · by_cases hv1 : e.1 = v
            · exact Or.inr ⟨he, Or.inl hv1⟩
            · exact Or.inl ⟨he, Or.inl ⟨hv1, h1⟩⟩
          · by_cases hv2 : e.2 = v
            · exact Or.inr ⟨he, Or.inr hv2⟩
            · exact Or.inl ⟨he, Or.inr ⟨hv2, h2⟩⟩
        · rintro (⟨he, ⟨_, h1⟩ | ⟨_, h2⟩⟩ | ⟨he, rfl | rfl⟩)
          · exact ⟨he, Or.inl h1⟩
          · exact ⟨he, Or.inr h2⟩
          · exact ⟨he, Or.inl hv⟩
          · exact ⟨he, Or.inr hv⟩
      have hinc := Finset.card_union_add_card_inter (incident (present U) S') (incident (present U) {v})
      rw [← hunion] at hinc
      have hinter := card_incident_inter_le (E := present U) sdiff_subset v (notMem_erase v S)
      change (incident (present U) S' ∩ incident (present U) {v}).card ≤ S'.card at hinter
      have hmul : k * S.card = k * S'.card + k := by
        rw [← hS'card, mul_add, mul_one]
      omega
    have hok := hmark S (mem_powerset.mpr hSsub) hSpos hSle
    omega

lemma card_mark_lt_three_mul {k d : ℕ} (hd : 2 ≤ d) (hn : Fintype.card V = 2 * k + d)
    {U : Finset (V × V)} (hU : U ⊆ graphUniverse V) (hUcard : U.card = deficiency V d) :
    (mark k d U).card < 3 * d := by
  by_cases h3d : Fintype.card V < 3 * d
  · exact lt_of_le_of_lt (Finset.card_le_univ _) h3d
  · have hdk : d ≤ k := by omega
    have hdegU : ∀ v ∈ mark k d U, k + 2 ≤ (incident U {v}).card := by
      intro v hv
      have hm := (mem_filter.mp hv).2
      have hsum := card_incident_present_add_U hU v
      omega
    have hlow : (mark k d U).card * (k + 2) ≤ ∑ v ∈ mark k d U, (incident U {v}).card := by
      calc (mark k d U).card * (k + 2)
          = ∑ _v ∈ mark k d U, (k + 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ mark k d U, (incident U {v}).card := Finset.sum_le_sum hdegU
    have hhigh : ∑ v ∈ mark k d U, (incident U {v}).card ≤ 2 * U.card := by
      have hle : ∑ v ∈ mark k d U, (incident U {v}).card ≤ ∑ v ∈ univ, (incident U {v}).card :=
        Finset.sum_le_sum_of_subset (subset_univ _)
      have htot := sum_deg_eq_incident_add_internal hU univ
      have hi1 : incident U univ = U := by
        ext e; simp [incident]
      have hi2 : internalEdges U univ = U := by
        ext e; simp [internalEdges]
      rw [hi1, hi2] at htot
      omega
    have h2D : 2 * U.card = d * (2 * k + d - 1) := by
      rw [hUcard, two_mul_deficiency hn, hn]
    by_contra hge
    have hge' : 3 * d ≤ (mark k d U).card := Nat.le_of_not_lt hge
    have h1 : 3 * d * (k + 2) ≤ (mark k d U).card * (k + 2) :=
      Nat.mul_le_mul_right (k + 2) hge'
    have h2 : d * d ≤ d * k := Nat.mul_le_mul_left d hdk
    have h3 : 3 * d * (k + 2) = 3 * (d * k) + 6 * d := by
      rw [mul_add, Nat.mul_assoc]; omega
    have h4 : d * (2 * k + d - 1) + d = 2 * (d * k) + d * d := by
      have h5 : (2 * k + d - 1) + 1 = 2 * k + d := by omega
      calc d * (2 * k + d - 1) + d
          = d * ((2 * k + d - 1) + 1) := by rw [mul_add, mul_one]
        _ = d * (2 * k + d) := by rw [h5]
        _ = d * (2 * k) + d * d := by rw [mul_add]
        _ = 2 * (d * k) + d * d := by
            congr 1; rw [Nat.mul_left_comm]
    omega

lemma existsUnique_kindMatches_iff {k d deg : ℕ} (hd : 2 ≤ d) :
    (∃! c : Kind d, kindMatches k d c deg) ↔ deg + 3 ≤ k + d := by
  constructor
  · rintro ⟨c, hc, _⟩
    cases c with
    | none =>
      unfold kindMatches at hc; omega
    | some t =>
      unfold kindMatches at hc
      have := t.isLt
      omega
  · intro hle
    by_cases hlt : deg < k
    · refine ⟨none, hlt, fun c hc => ?_⟩
      cases c with
      | none => rfl
      | some t => unfold kindMatches at hc; omega
    · refine ⟨some ⟨deg - k, by omega⟩, ?_, fun c hc => ?_⟩
      · unfold kindMatches; dsimp only; omega
      · cases c with
        | none => unfold kindMatches at hc; omega
        | some t =>
          unfold kindMatches at hc
          congr 1
          apply Fin.ext
          dsimp only
          omega

lemma passRestricted_iff_localPass {k d : ℕ} (hd : 2 ≤ d)
    {U : Finset (V × V)} {T : Finset V} {c : T → Kind d}
    (hc : ∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card)
    {A : Finset V} (hAT : A ⊆ T) :
    passRestricted k d U A ↔ localPass d T (U ∩ inside T) c A := by
  have hint_eq : ∀ S ⊆ T, internalEdges (present U) S = inside S \ (U ∩ inside T) := by
    intro S hST
    ext e
    simp only [internalEdges, present, inside, mem_filter, mem_sdiff, mem_inter]
    constructor
    · rintro ⟨⟨heG, heU⟩, h1, h2⟩
      exact ⟨⟨heG, h1, h2⟩, fun ⟨hU, _⟩ => heU hU⟩
    · rintro ⟨⟨heG, h1, h2⟩, hnot⟩
      refine ⟨⟨heG, fun heU => hnot ⟨heU, heG, hST h1, hST h2⟩⟩, h1, h2⟩
  have hsum_deg : ∀ S ⊆ A, (∀ v : T, v.val ∈ A → c v ≠ none) →
      ∑ v ∈ S, (incident (present U) {v}).card =
        k * S.card + ∑ v : T, if v.val ∈ S then surplus (c v) else 0 := by
    intro S hSA hnone
    have hSsubT : S ⊆ T := hSA.trans hAT
    have hrhs : ∑ v : T, (if v.val ∈ S then surplus (c v) else 0) =
        ∑ v ∈ S, ((incident (present U) {v}).card - k) := by
      have h1 : ∑ v : T, (if v.val ∈ S then surplus (c v) else 0) =
          ∑ v ∈ T.attach, if v.val ∈ S then (incident (present U) {v.val}).card - k else 0 := by
        rw [Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v.val ∈ S
        · rw [if_pos hv, if_pos hv]
          have hne := hnone v (hSA hv)
          have hm := hc v
          cases hcv : c v with
          | none => exact (hne hcv).elim
          | some t =>
            rw [hcv] at hm
            unfold kindMatches at hm
            unfold surplus
            dsimp only
            omega
        · rw [if_neg hv, if_neg hv]
      rw [h1, Finset.sum_attach T (fun x => if x ∈ S then (incident (present U) {x}).card - k else 0),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [mem_filter]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hSsubT hx, hx⟩⟩
    rw [hrhs, mul_comm k S.card, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvA : v ∈ A := hSA hv
    have hvT : v ∈ T := hAT hvA
    have hne := hnone ⟨v, hvT⟩ hvA
    have hm := hc ⟨v, hvT⟩
    cases hcv : c ⟨v, hvT⟩ with
    | none => exact (hne hcv).elim
    | some t =>
      rw [hcv] at hm
      unfold kindMatches at hm
      dsimp only at hm
      omega
  constructor
  · intro hpass
    have hnone : ∀ v : T, v.val ∈ A → c v ≠ none := by
      intro v hv hcv
      have hm := hc v
      rw [hcv] at hm
      unfold kindMatches at hm
      have h1 := hpass {v.val} (mem_powerset.mpr (singleton_subset_iff.mpr hv))
        (by simp) (by simp; omega)
      simp only [card_singleton, mul_one] at h1
      omega
    refine ⟨hnone, fun S hS hSpos hSle => ?_⟩
    have hSA : S ⊆ A := mem_powerset.mp hS
    have h1 := hpass S hS hSpos hSle
    have h2 := sum_deg_eq_incident_add_internal (E := present U) sdiff_subset S
    rw [hint_eq S (hSA.trans hAT)] at h2
    have h3 := hsum_deg S hSA hnone
    omega
  · rintro ⟨hnone, hloc⟩ S hS hSpos hSle
    have hSA : S ⊆ A := mem_powerset.mp hS
    have h1 := hloc S hS hSpos hSle
    have h2 := sum_deg_eq_incident_add_internal (E := present U) sdiff_subset S
    rw [hint_eq S (hSA.trans hAT)] at h2
    have h3 := hsum_deg S hSA hnone
    omega

/-! ### Part 3: Möbius inversion (`delta`) and fiber `binomialBlock` generating function -/

lemma sum_delta_eq {α : Type*} [DecidableEq α] (g : Finset α → ℤ) (M : Finset α) :
    ∑ T ∈ M.powerset, delta g T = g M := by
  unfold delta
  have h1 : ∀ T ∈ M.powerset,
      ∑ A ∈ T.powerset, (-1 : ℤ) ^ (T.card - A.card) * g A =
      ∑ A ∈ M.powerset, if A ⊆ T then (-1 : ℤ) ^ (T.card - A.card) * g A else 0 := by
    intro T hT
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A
    simp only [mem_filter, mem_powerset]
    exact ⟨fun hAT => ⟨hAT.trans (mem_powerset.mp hT), hAT⟩, fun ⟨_, h⟩ => h⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [Finset.sum_eq_single M]
  · have hfilt : (M.powerset.filter fun T => M ⊆ T) = {M} := by
      ext T
      simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Subset.antisymm h1 h2, by rintro rfl; exact ⟨Subset.refl _, Subset.refl _⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
  · intro A hA hne
    have hsum : ∑ T ∈ M.powerset, (if A ⊆ T then (-1 : ℤ) ^ (T.card - A.card) * g A else 0) =
        g A * ∑ B ∈ (M \ A).powerset, (-1 : ℤ) ^ B.card := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun T _ => T \ A) ?_ ?_ ?_ ?_
      · intro T hT
        rcases mem_filter.mp hT with ⟨hTM, _⟩
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hTM) (Subset.refl A))
      · intro T₁ hT₁ T₂ hT₂ heq
        have hA1 : A ⊆ T₁ := (mem_filter.mp hT₁).2
        have hA2 : A ⊆ T₂ := (mem_filter.mp hT₂).2
        rw [← Finset.sdiff_union_of_subset hA1, ← Finset.sdiff_union_of_subset hA2, heq]
      · intro B hB
        have hBsub : B ⊆ M \ A := mem_powerset.mp hB
        refine ⟨B ∪ A, mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_right⟩, ?_⟩
        · exact union_subset (hBsub.trans sdiff_subset) (mem_powerset.mp hA)
        · have hdisj : Disjoint B A := disjoint_of_subset_left hBsub sdiff_disjoint
          rw [union_sdiff_cancel_right hdisj]
      · intro T hT
        have hAT : A ⊆ T := (mem_filter.mp hT).2
        rw [Finset.card_sdiff_of_subset hAT, mul_comm]
    rw [hsum, sum_powerset_neg_one_pow]
    have hne' : M \ A ≠ ∅ := by
      intro he
      have hMA : M ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp he
      exact hne (Subset.antisymm (mem_powerset.mp hA) hMA)
    rw [if_neg hne', mul_zero]
  · intro h; exact (h (mem_powerset.mpr (Subset.refl M))).elim

lemma binomialBlock_eq_sum_locals {α J : Type*} [DecidableEq α] [DecidableEq J]
    (tag : α → J) (F : Finset α) (allow : J → ℕ → Prop) [DecidableRel allow] (j : J) :
    binomialBlock (fiber tag F j).card (allow j) =
      ∑ R ∈ locals tag F allow j, (X : ℤ[X]) ^ R.card := by
  classical
  unfold binomialBlock locals
  let m := (fiber tag F j).card
  have hpart : ∑ R ∈ (fiber tag F j).powerset.filter (fun R => allow j R.card), (X : ℤ[X]) ^ R.card =
      ∑ b ∈ range (m + 1),
        ∑ R ∈ ((fiber tag F j).powerset.filter (fun R => allow j R.card)).filter (fun R => R.card = b),
          (X : ℤ[X]) ^ R.card := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun R hR =>
      mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (mem_powerset.mp (mem_filter.mp hR).1)))) _
  rw [hpart]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hok : allow j b
  · rw [if_pos hok]
    have hfilt : ((fiber tag F j).powerset.filter (fun R => allow j R.card)).filter (fun R => R.card = b) =
        (fiber tag F j).powersetCard b := by
      ext R
      simp only [mem_filter, mem_powerset, mem_powersetCard]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.symm ▸ hok⟩, h2⟩
    rw [hfilt]
    calc C (m.choose b : ℤ) * (X : ℤ[X]) ^ b
        = ∑ _R ∈ (fiber tag F j).powersetCard b, (X : ℤ[X]) ^ b := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
              Polynomial.C_eq_natCast]
      _ = ∑ R ∈ (fiber tag F j).powersetCard b, (X : ℤ[X]) ^ R.card :=
            Finset.sum_congr rfl fun R hR => by rw [(mem_powersetCard.mp hR).2]
  · rw [if_neg hok]
    symm
    refine Finset.sum_eq_zero fun R hR => ?_
    rcases mem_filter.mp hR with ⟨h1, h2⟩
    exact (hok (h2 ▸ (mem_filter.mp h1).2)).elim

lemma prod_binomialBlock_eq_sum_eligible {α J : Type*} [DecidableEq α] [DecidableEq J] [Fintype J]
    (tag : α → J) (F : Finset α) (allow : J → ℕ → Prop) [DecidableRel allow] :
    ∏ j : J, binomialBlock (fiber tag F j).card (allow j) =
      ∑ S ∈ eligible tag F allow, (X : ℤ[X]) ^ S.card := by
  classical
  simp_rw [binomialBlock_eq_sum_locals]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun r _ => (univ : Finset J).biUnion r) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' : ∀ j : J, r j ∈ locals tag F allow j := Fintype.mem_piFinset.mp hr
    have hfib : ∀ j : J, fiber tag ((univ : Finset J).biUnion r) j = r j := by
      intro j
      ext e
      simp only [fiber, mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, hi⟩, htag⟩
        have heF := mem_powerset.mp (mem_filter.mp (hr' i)).1 hi
        have hij : i = j := (mem_filter.mp heF).2.symm.trans htag
        exact hij ▸ hi
      · intro hj
        have heF := mem_powerset.mp (mem_filter.mp (hr' j)).1 hj
        exact ⟨⟨j, hj⟩, (mem_filter.mp heF).2⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun j => ?_⟩
    · intro e he
      rcases mem_biUnion.mp he with ⟨j, _, hj⟩
      exact (mem_filter.mp (mem_powerset.mp (mem_filter.mp (hr' j)).1 hj)).1
    · rw [hfib j]
      exact (mem_filter.mp (hr' j)).2
  · intro r₁ hr₁ r₂ hr₂ heq
    funext j
    have hr1' : ∀ i : J, r₁ i ∈ locals tag F allow i := Fintype.mem_piFinset.mp hr₁
    have hr2' : ∀ i : J, r₂ i ∈ locals tag F allow i := Fintype.mem_piFinset.mp hr₂
    have hfib : ∀ (r : J → Finset α), (∀ i : J, r i ∈ locals tag F allow i) →
        fiber tag ((univ : Finset J).biUnion r) j = r j := by
      intro r hr'
      ext e
      simp only [fiber, mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, hi⟩, htag⟩
        have heF := mem_powerset.mp (mem_filter.mp (hr' i)).1 hi
        have hij : i = j := (mem_filter.mp heF).2.symm.trans htag
        exact hij ▸ hi
      · intro hmem
        have heF := mem_powerset.mp (mem_filter.mp (hr' j)).1 hmem
        exact ⟨⟨j, hmem⟩, (mem_filter.mp heF).2⟩
    rw [← hfib r₁ hr1', ← hfib r₂ hr2', heq]
  · intro S hS
    rcases mem_filter.mp hS with ⟨hSF, hall⟩
    refine ⟨fun j => fiber tag S j, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hall j⟩
      intro e he
      rcases mem_filter.mp he with ⟨heS, htag⟩
      exact mem_filter.mpr ⟨mem_powerset.mp hSF heS, htag⟩
    · ext e
      simp only [mem_biUnion, mem_univ, true_and, fiber, mem_filter]
      exact ⟨fun ⟨_, he, _⟩ => he, fun he => ⟨tag e, he, rfl⟩⟩
  · intro r hr
    have hr' : ∀ j : J, r j ∈ locals tag F allow j := Fintype.mem_piFinset.mp hr
    have hdisj : ∀ i ∈ (univ : Finset J), ∀ j ∈ (univ : Finset J), i ≠ j →
        Disjoint (r i) (r j) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro e hi hj
      have h1 := (mem_filter.mp (mem_powerset.mp (mem_filter.mp (hr' i)).1 hi)).2
      have h2 := (mem_filter.mp (mem_powerset.mp (mem_filter.mp (hr' j)).1 hj)).2
      exact hij (h1.symm.trans h2)
    rw [Finset.prod_pow_eq_pow_sum, Finset.card_biUnion hdisj]

lemma binomialBlock_true_eq_one_add_X_pow (m : ℕ) (ok : ℕ → Prop) [DecidablePred ok]
    (hok : ∀ b, ok b) :
    binomialBlock m ok = (1 + (X : ℤ[X])) ^ m := by
  unfold binomialBlock
  rw [add_comm (1 : ℤ[X]) X, add_pow]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [if_pos (hok b)]
  simp only [one_pow, one_mul, mul_comm, Polynomial.C_eq_natCast]

/-! ### Part 4: `rowTag` fiber identities and `markedCoeffSum` evaluation -/

lemma fiber_rowTag_some_eq_incident {T : Finset V} {R : Finset (V × V)}
    (hR : R ⊆ graphUniverse V \ inside T) (v : T) :
    fiber (rowTag T) R (some v) = incident R {v.val} := by
  ext e
  simp only [fiber, incident, mem_filter, mem_singleton]
  constructor
  · rintro ⟨heR, htag⟩
    refine ⟨heR, ?_⟩
    unfold rowTag at htag
    split_ifs at htag with h1 h2
    · left; exact congrArg Subtype.val (Option.some.inj htag)
    · right; exact congrArg Subtype.val (Option.some.inj htag)
  · rintro ⟨heR, h1 | h2⟩
    · refine ⟨heR, ?_⟩
      unfold rowTag
      have h1T : e.1 ∈ T := h1 ▸ v.property
      rw [dif_pos h1T]
      congr 1; exact Subtype.ext h1
    · refine ⟨heR, ?_⟩
      unfold rowTag
      have h2T : e.2 ∈ T := h2 ▸ v.property
      have h1notT : e.1 ∉ T := by
        intro h1T
        rcases mem_sdiff.mp (hR heR) with ⟨heG, hnot⟩
        exact hnot (mem_filter.mpr ⟨heG, h1T, h2T⟩)
      rw [dif_neg h1notT, dif_pos h2T]
      congr 1; exact Subtype.ext h2

lemma card_fiber_rowTag_none (T : Finset V) :
    (fiber (rowTag T) (graphUniverse V \ inside T) none).card =
      (Fintype.card V - T.card).choose 2 := by
  have heq : fiber (rowTag T) (graphUniverse V \ inside T) none = inside (univ \ T) := by
    ext e
    simp only [fiber, inside, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨⟨heG, _⟩, htag⟩
      unfold rowTag at htag
      split_ifs at htag with h1 h2
      exact ⟨heG, h1, h2⟩
    · rintro ⟨heG, h1, h2⟩
      refine ⟨⟨heG, fun h => h1 h.2.1⟩, ?_⟩
      unfold rowTag
      rw [dif_neg h1, dif_neg h2]
  rw [heq, card_inside, Finset.card_sdiff_of_subset (subset_univ T), card_univ]

lemma card_fiber_rowTag_some (T : Finset V) (v : T) :
    (fiber (rowTag T) (graphUniverse V \ inside T) (some v)).card = Fintype.card V - T.card := by
  rw [fiber_rowTag_some_eq_incident Subset.rfl v]
  have heq : incident (graphUniverse V \ inside T) {v.val} = (univ \ T).image (graphLink v.val) := by
    ext e
    simp only [incident, mem_filter, mem_sdiff, mem_singleton, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨heG, hnot⟩, h1 | h2⟩
      · have h2notT : e.2 ∉ T := fun h2T => hnot (mem_filter.mpr ⟨heG, h1 ▸ v.property, h2T⟩)
        have hlt := (mem_filter.mp heG).2
        refine ⟨e.2, h2notT, ?_⟩
        unfold graphLink; rw [← h1, if_pos hlt]
      · have h1notT : e.1 ∉ T := fun h1T => hnot (mem_filter.mpr ⟨heG, h1T, h2 ▸ v.property⟩)
        have hlt := (mem_filter.mp heG).2
        refine ⟨e.1, h1notT, ?_⟩
        unfold graphLink; rw [← h2, if_neg (lt_asymm hlt)]
    · rintro ⟨w, hwT, rfl⟩
      have hne : v.val ≠ w := fun h => hwT (h ▸ v.property)
      refine ⟨⟨graphLink_mem_graphUniverse hne, ?_⟩, ?_⟩
      · intro hin
        rcases (mem_filter.mp hin).2 with ⟨h1, h2⟩
        unfold graphLink at h1 h2
        split_ifs at h1 h2
        · exact hwT h2
        · exact hwT h1
      · unfold graphLink; split_ifs <;> simp
  have hinj : Set.InjOn (graphLink v.val) ((univ \ T : Finset V) : Set V) := by
    intro w₁ hw₁ w₂ hw₂ h
    have hne1 : v.val ≠ w₁ := fun heq => (mem_sdiff.mp hw₁).2 (heq ▸ v.property)
    have hne2 : v.val ≠ w₂ := fun heq => (mem_sdiff.mp hw₂).2 (heq ▸ v.property)
    unfold graphLink at h
    split_ifs at h with h1 h2 h2
    · exact (Prod.mk.inj h).2
    · exact (hne2 (Prod.mk.inj h).1).elim
    · exact (hne1 (Prod.mk.inj h).1.symm).elim
    · exact (Prod.mk.inj h).1
  rw [heq, card_image_of_injOn hinj, Finset.card_sdiff_of_subset (subset_univ T), card_univ]

lemma inner_term_eq_sum_U {k d D : ℕ} (hd : 2 ≤ d) (T : Finset V) :
    ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d,
      localWeight d T F c *
        ((X : ℤ[X]) ^ F.card *
          ∏ j, binomialBlock (fiber (rowTag T) (graphUniverse V \ inside T) j).card
            (rowAllow k d T F c j)).coeff D =
    ∑ U ∈ (graphUniverse V).powersetCard D,
      if T ⊆ mark k d U then
        delta (fun A => if passRestricted k d U A then (1 : ℤ) else 0) T
      else 0 := by
  classical
  have hcoeff : ∀ F ∈ (inside T).powerset, ∀ c : T → Kind d,
      ((X : ℤ[X]) ^ F.card *
        ∏ j, binomialBlock (fiber (rowTag T) (graphUniverse V \ inside T) j).card
          (rowAllow k d T F c j)).coeff D =
      (((eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c)).filter
        (fun R => F.card + R.card = D)).card : ℤ) := by
    intro F _ c
    rw [prod_binomialBlock_eq_sum_eligible, Finset.mul_sum, finsetSum_coeff]
    simp_rw [← pow_add, coeff_X_pow]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases h : F.card + R.card = D
    · rw [if_pos h.symm, if_pos h, Nat.cast_one]
    · rw [if_neg (Ne.symm h), if_neg h, Nat.cast_zero]
  have hstep1 :
      ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d,
        localWeight d T F c *
          ((X : ℤ[X]) ^ F.card *
            ∏ j, binomialBlock (fiber (rowTag T) (graphUniverse V \ inside T) j).card
              (rowAllow k d T F c j)).coeff D =
      ∑ U ∈ (graphUniverse V).powersetCard D,
        ∑ c : T → Kind d,
          if (∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card) then
            localWeight d T (U ∩ inside T) c
          else 0 := by
    have hstep0 :
        ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d,
          localWeight d T F c *
            ((X : ℤ[X]) ^ F.card *
              ∏ j, binomialBlock (fiber (rowTag T) (graphUniverse V \ inside T) j).card
                (rowAllow k d T F c j)).coeff D =
        ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d,
          localWeight d T F c *
            (((eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c)).filter
              (fun R => F.card + R.card = D)).card : ℤ) :=
      Finset.sum_congr rfl fun F hF => Finset.sum_congr rfl fun c _ => by rw [hcoeff F hF c]
    rw [hstep0]
    have hswap :
        ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d,
          localWeight d T F c *
            (((eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c)).filter
              (fun R => F.card + R.card = D)).card : ℤ) =
        ∑ F ∈ (inside T).powerset, ∑ R ∈ (graphUniverse V \ inside T).powerset,
          if F.card + R.card = D then
            ∑ c : T → Kind d,
              if (∀ v : T, rowAllow k d T F c (some v) (fiber (rowTag T) R (some v)).card) then
                localWeight d T F c
              else 0
          else 0 := by
      refine Finset.sum_congr rfl fun F _ => ?_
      have h1 : ∀ c : T → Kind d,
          localWeight d T F c *
            (((eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c)).filter
              (fun R => F.card + R.card = D)).card : ℤ) =
          ∑ R ∈ (graphUniverse V \ inside T).powerset,
            if F.card + R.card = D ∧
                (∀ v : T, rowAllow k d T F c (some v) (fiber (rowTag T) R (some v)).card) then
              localWeight d T F c
            else 0 := by
        intro c
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        have h2 : ∑ R ∈ eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c),
            localWeight d T F c * ((if F.card + R.card = D then (1 : ℕ) else 0 : ℕ) : ℤ) =
            ∑ R ∈ (graphUniverse V \ inside T).powerset,
              if R ∈ eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c) ∧
                  F.card + R.card = D then localWeight d T F c else 0 := by
          rw [← Finset.sum_filter]
          have hsub : eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c) ⊆
              (graphUniverse V \ inside T).powerset := filter_subset _ _
          have hdom : (graphUniverse V \ inside T).powerset.filter
              (fun R => R ∈ eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c) ∧
                F.card + R.card = D) =
              (eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c)).filter
                (fun R => F.card + R.card = D) := by
            ext R; simp only [mem_filter]
            exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hsub h1, h1, h2⟩⟩
          rw [hdom, Finset.sum_filter]
          refine Finset.sum_congr rfl fun R _ => ?_
          by_cases h : F.card + R.card = D
          · rw [if_pos h, if_pos h, Nat.cast_one, mul_one]
          · rw [if_neg h, if_neg h, Nat.cast_zero, mul_zero]
        rw [h2]
        refine Finset.sum_congr rfl fun R hR => ?_
        have hiff : R ∈ eligible (rowTag T) (graphUniverse V \ inside T) (rowAllow k d T F c) ↔
            ∀ v : T, rowAllow k d T F c (some v) (fiber (rowTag T) R (some v)).card := by
          unfold eligible
          rw [mem_filter]
          simp only [hR, true_and]
          constructor
          · intro h v; exact h (some v)
          · intro h j
            cases j with
            | none => trivial
            | some v => exact h v
        by_cases hcond : F.card + R.card = D ∧
            ∀ v : T, rowAllow k d T F c (some v) (fiber (rowTag T) R (some v)).card
        · rw [if_pos ⟨hiff.mpr hcond.2, hcond.1⟩, if_pos hcond]
        · rw [if_neg (fun ⟨h1, h2⟩ => hcond ⟨h2, hiff.mp h1⟩), if_neg hcond]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ => ?_
      by_cases hD : F.card + R.card = D
      · rw [if_pos hD]
        refine Finset.sum_congr rfl fun c _ => by simp [hD]
      · rw [if_neg hD]
        refine Finset.sum_eq_zero fun c _ => by simp [hD]
    rw [hswap]
    rw [← Finset.sum_product']
    have hsplit_sum :
        ∑ p ∈ (inside T).powerset ×ˢ (graphUniverse V \ inside T).powerset,
          (if p.1.card + p.2.card = D then
            ∑ c : T → Kind d,
              if (∀ v : T, rowAllow k d T p.1 c (some v) (fiber (rowTag T) p.2 (some v)).card) then
                localWeight d T p.1 c
              else 0
          else 0) =
        ∑ p ∈ ((inside T).powerset ×ˢ (graphUniverse V \ inside T).powerset).filter
            (fun p => p.1.card + p.2.card = D),
          ∑ c : T → Kind d,
            if (∀ v : T, rowAllow k d T p.1 c (some v) (fiber (rowTag T) p.2 (some v)).card) then
              localWeight d T p.1 c
            else 0 := by
      rw [Finset.sum_filter]
    rw [hsplit_sum]
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpprod, hcard⟩
      rcases mem_product.mp hpprod with ⟨hF, hR⟩
      have hFsub : p.1 ⊆ inside T := mem_powerset.mp hF
      have hRsub : p.2 ⊆ graphUniverse V \ inside T := mem_powerset.mp hR
      have hdisj : Disjoint p.1 p.2 :=
        Finset.disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (hRsub h2)).2 (hFsub h1)
      refine mem_powersetCard.mpr ⟨union_subset (hFsub.trans (filter_subset _ _))
        (hRsub.trans sdiff_subset), ?_⟩
      rw [card_union_of_disjoint hdisj, hcard]
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases mem_product.mp (mem_filter.mp hp₁).1 with ⟨hF₁, hR₁⟩
      rcases mem_product.mp (mem_filter.mp hp₂).1 with ⟨hF₂, hR₂⟩
      have h1F : (p₁.1 ∪ p₁.2) ∩ inside T = p₁.1 := by
        rw [union_inter_distrib_right, inter_eq_left.mpr (mem_powerset.mp hF₁),
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left (mem_powerset.mp hR₁) sdiff_disjoint),
          union_empty]
      have h2F : (p₂.1 ∪ p₂.2) ∩ inside T = p₂.1 := by
        rw [union_inter_distrib_right, inter_eq_left.mpr (mem_powerset.mp hF₂),
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left (mem_powerset.mp hR₂) sdiff_disjoint),
          union_empty]
      have h1R : (p₁.1 ∪ p₁.2) \ inside T = p₁.2 := by
        rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp hF₁), empty_union,
          sdiff_eq_self_of_disjoint (disjoint_of_subset_left (mem_powerset.mp hR₁) sdiff_disjoint)]
      have h2R : (p₂.1 ∪ p₂.2) \ inside T = p₂.2 := by
        rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp hF₂), empty_union,
          sdiff_eq_self_of_disjoint (disjoint_of_subset_left (mem_powerset.mp hR₂) sdiff_disjoint)]
      exact Prod.ext (by rw [← h1F, ← h2F, heq]) (by rw [← h1R, ← h2R, heq])
    · intro U hU
      rcases mem_powersetCard.mp hU with ⟨hUG, hUcard⟩
      refine ⟨(U ∩ inside T, U \ inside T), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact mem_powerset.mpr inter_subset_right
      · exact mem_powerset.mpr (sdiff_subset_sdiff hUG Subset.rfl)
      · rw [Finset.card_inter_add_card_sdiff, hUcard]
      · ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · intro p hp
      rcases mem_product.mp (mem_filter.mp hp).1 with ⟨hF, hR⟩
      have hFsub : p.1 ⊆ inside T := mem_powerset.mp hF
      have hRsub : p.2 ⊆ graphUniverse V \ inside T := mem_powerset.mp hR
      have hdisj : Disjoint p.1 p.2 :=
        Finset.disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (hRsub h2)).2 (hFsub h1)
      have hUsub : p.1 ∪ p.2 ⊆ graphUniverse V :=
        union_subset (hFsub.trans (filter_subset _ _)) (hRsub.trans sdiff_subset)
      have hUinter : (p.1 ∪ p.2) ∩ inside T = p.1 := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hFsub,
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hRsub sdiff_disjoint), union_empty]
      rw [hUinter]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hdeg_eq : ∀ v : T,
          Fintype.card V - 1 - ((incident p.1 {v.val}).card + (fiber (rowTag T) p.2 (some v)).card) =
          (incident (present (p.1 ∪ p.2)) {v.val}).card := by
        intro v
        rw [fiber_rowTag_some_eq_incident hRsub v]
        have hinc_union : incident (p.1 ∪ p.2) {v.val} = incident p.1 {v.val} ∪ incident p.2 {v.val} := by
          ext e; simp only [incident, mem_filter, mem_union]; tauto
        have hinc_disj : Disjoint (incident p.1 {v.val}) (incident p.2 {v.val}) :=
          Finset.disjoint_left.mpr fun e h1 h2 =>
            Finset.disjoint_left.mp hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1
        have hcard_u : (incident (p.1 ∪ p.2) {v.val}).card =
            (incident p.1 {v.val}).card + (incident p.2 {v.val}).card := by
          rw [hinc_union, card_union_of_disjoint hinc_disj]
        have htot := card_incident_present_add_U hUsub v.val
        omega
      have hcond_iff :
          (∀ v : T, rowAllow k d T p.1 c (some v) (fiber (rowTag T) p.2 (some v)).card) ↔
          (∀ v : T, kindMatches k d (c v) (incident (present (p.1 ∪ p.2)) {v.val}).card) := by
        refine forall_congr' fun v => ?_
        dsimp only [rowAllow]
        rw [hdeg_eq v]
      by_cases hcond : ∀ v : T, kindMatches k d (c v) (incident (present (p.1 ∪ p.2)) {v.val}).card
      · rw [if_pos (hcond_iff.mpr hcond), if_pos hcond]
      · rw [if_neg (fun h => hcond (hcond_iff.mp h)), if_neg hcond]
  rw [hstep1]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hT : T ⊆ mark k d U
  · rw [if_pos hT]
    have hex : ∀ v : T, ∃! cv : Kind d, kindMatches k d cv (incident (present U) {v.val}).card :=
      fun v => (existsUnique_kindMatches_iff hd).mpr (mem_filter.mp (hT v.property)).2
    let c₀ : T → Kind d := fun v => Classical.choose (hex v)
    have hc₀ : ∀ v : T, kindMatches k d (c₀ v) (incident (present U) {v.val}).card :=
      fun v => (Classical.choose_spec (hex v)).1
    have hc₀_uniq : ∀ c : T → Kind d,
        (∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card) → c = c₀ := by
      intro c hc
      funext v
      exact (Classical.choose_spec (hex v)).2 (c v) (hc v)
    rw [Finset.sum_eq_single c₀]
    · rw [if_pos hc₀]
      unfold localWeight delta
      refine Finset.sum_congr rfl fun A hA => ?_
      dsimp only
      have hAT : A ⊆ T := mem_powerset.mp hA
      have hiff := passRestricted_iff_localPass hd hc₀ hAT
      by_cases hp : passRestricted k d U A
      · rw [if_pos (hiff.mp hp), if_pos hp]
      · rw [if_neg (fun h => hp (hiff.mpr h)), if_neg hp]
    · intro c _ hne
      rw [if_neg]
      intro hc
      exact hne (hc₀_uniq c hc)
    · intro h; exact (h (mem_univ c₀)).elim
  · rw [if_neg hT]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    intro hc
    apply hT
    intro v hvT
    have hm : kindMatches k d (c ⟨v, hvT⟩) (incident (present U) {v}).card := hc ⟨v, hvT⟩
    exact mem_filter.mpr ⟨mem_univ v, (existsUnique_kindMatches_iff hd).mp ⟨c ⟨v, hvT⟩, hm, by
      intro cv hcv
      cases h1 : c ⟨v, hvT⟩ with
      | none =>
        rw [h1] at hm; unfold kindMatches at hm
        cases cv with
        | none => rfl
        | some t => unfold kindMatches at hcv; omega
      | some t₁ =>
        rw [h1] at hm; unfold kindMatches at hm
        cases cv with
        | none => unfold kindMatches at hcv; omega
        | some t₂ =>
          unfold kindMatches at hcv
          congr 1; apply Fin.ext; omega⟩⟩

lemma sk_eq_explicitTruncatedSum {k d : ℕ} (hd : 2 ≤ d) (hn : Fintype.card V = 2 * k + d) :
    (sk V k : ℤ) = explicitTruncatedSum V k d := by
  classical
  have hV2 : 2 ≤ Fintype.card V := by omega
  set D := deficiency V d
  have hcard_sum : k * (Fintype.card V - 1) + D = (graphUniverse V).card := by
    have h1 := two_mul_choose_two (Fintype.card V)
    have h2 := two_mul_deficiency (V := V) hn
    have h3 : 2 * (k * (Fintype.card V - 1)) + d * (Fintype.card V - 1) =
        Fintype.card V * (Fintype.card V - 1) := by
      rw [← Nat.mul_assoc, ← add_mul, hn]
    rw [card_graphUniverse]
    omega
  have hsk_compl : (sk V k : ℤ) =
      ∑ U ∈ (graphUniverse V).powersetCard D,
        if passRestricted k d U (mark k d U) then (1 : ℤ) else 0 := by
    unfold sk
    have hbij :
        (((graphUniverse V).powersetCard (k * (Fintype.card V - 1))).filter (HasKTrees k)).card =
        (((graphUniverse V).powersetCard D).filter (fun U => passRestricted k d U (mark k d U))).card := by
      refine Finset.card_bij (fun F _ => graphUniverse V \ F) ?_ ?_ ?_
      · intro F hF
        rcases mem_filter.mp hF with ⟨hFpc, hKT⟩
        rcases mem_powersetCard.mp hFpc with ⟨hFsub, hFcard⟩
        have hUsub : graphUniverse V \ F ⊆ graphUniverse V := sdiff_subset
        have hUcard : (graphUniverse V \ F).card = D := by
          rw [Finset.card_sdiff_of_subset hFsub, hFcard]; omega
        have harb := (hasKTrees_iff_arboricityTest hV2 F hFsub hFcard).mp hKT
        have hpass := passRestricted_univ_iff_mark.mp
          ((arboricityTest_iff_passRestricted_univ hd hn hUsub hUcard).mp harb)
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hUsub, hUcard⟩, hpass⟩
      · intro F₁ hF₁ F₂ hF₂ heq
        have h1 := (mem_powersetCard.mp (mem_filter.mp hF₁).1).1
        have h2 := (mem_powersetCard.mp (mem_filter.mp hF₂).1).1
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
      · intro U hU
        rcases mem_filter.mp hU with ⟨hUpc, hpass⟩
        rcases mem_powersetCard.mp hUpc with ⟨hUsub, hUcard⟩
        let F := graphUniverse V \ U
        have hFsub : F ⊆ graphUniverse V := sdiff_subset
        have hFcard : F.card = k * (Fintype.card V - 1) := by
          rw [Finset.card_sdiff_of_subset hUsub, hUcard]; omega
        have hUeq : graphUniverse V \ F = U := Finset.sdiff_sdiff_eq_self hUsub
        have harb := (arboricityTest_iff_passRestricted_univ hd hn hUsub hUcard).mpr
          (passRestricted_univ_iff_mark.mpr hpass)
        have hKT := (hasKTrees_iff_arboricityTest hV2 F hFsub hFcard).mpr (hUeq.symm ▸ harb)
        exact ⟨F, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hFsub, hFcard⟩, hKT⟩, hUeq⟩
    rw [hbij, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun U _ => by split_ifs <;> simp
  have hmob : (sk V k : ℤ) = markedCoeffSum V k d D := by
    rw [hsk_compl]
    unfold markedCoeffSum
    simp_rw [inner_term_eq_sum_U hd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hfilt : (univ : Finset V).powerset.filter (fun T => T ⊆ mark k d U) =
        (mark k d U).powerset := by
      ext T; simp only [mem_filter, mem_powerset, subset_univ, true_and]
    rw [← Finset.sum_filter, hfilt, sum_delta_eq]
  rw [hmob]
  unfold markedCoeffSum explicitTruncatedSum
  have hdrop :
      ∑ T ∈ (univ : Finset V).powerset,
        ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d,
          localWeight d T F c *
            ((X : ℤ[X]) ^ F.card *
              ∏ j, binomialBlock (fiber (rowTag T) (graphUniverse V \ inside T) j).card
                (rowAllow k d T F c j)).coeff D =
      ∑ T ∈ (univ : Finset V).powerset.filter (fun T => T.card < 3 * d),
        ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d,
          localWeight d T F c *
            ((X : ℤ[X]) ^ F.card *
              ∏ j, binomialBlock (fiber (rowTag T) (graphUniverse V \ inside T) j).card
                (rowAllow k d T F c j)).coeff D := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hlt : T.card < 3 * d
    · rw [if_pos hlt]
    · rw [if_neg hlt, inner_term_eq_sum_U hd]
      refine Finset.sum_eq_zero fun U hU => ?_
      rcases mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
      have hnot : ¬ (T ⊆ mark k d U) := by
        intro hsub
        have h1 := Finset.card_le_card hsub
        have h2 := card_mark_lt_three_mul hd hn hUsub hUcard
        omega
      rw [if_neg hnot]
  rw [hdrop]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun F _ =>
    Finset.sum_congr rfl fun c _ => ?_
  congr 2
  congr 1
  rw [Fintype.prod_option, card_fiber_rowTag_none T,
    binomialBlock_true_eq_one_add_X_pow _ (rowAllow k d T F c none) (fun _ => trivial)]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [card_fiber_rowTag_some T v]

end GraphCounts

/-! ### Part 5: Clause 2 (`sk (Fin n) k`) -/

theorem clause2 (n k : ℕ) (hn : 2 ≤ n) :
    (EdgeDisjointUnion.sk (Fin n) k : ℤ) =
      if n < 2 * k then 0
      else if n ≤ 2 * k + 1 then
        ((n.choose 2).choose (k * (n - 1)) : ℤ)
      else EdgeDisjointUnion.explicitTruncatedSum (Fin n) k (n - 2 * k) := by
  classical
  have hcardU : (graphUniverse (Fin n)).card = n.choose 2 := by
    rw [card_graphUniverse, Fintype.card_fin]
  by_cases hlt : n < 2 * k
  · rw [if_pos hlt]
    unfold EdgeDisjointUnion.sk
    have hgt : (graphUniverse (Fin n)).card < k * (Fintype.card (Fin n) - 1) := by
      rw [hcardU, Fintype.card_fin]
      have h2 := two_mul_choose_two n
      have h3 : n * (n - 1) < (2 * k) * (n - 1) :=
        Nat.mul_lt_mul_of_pos_right hlt (by omega)
      have h4 : (2 * k) * (n - 1) = 2 * (k * (n - 1)) := Nat.mul_assoc 2 k _
      omega
    have hempty : (graphUniverse (Fin n)).powersetCard (k * (Fintype.card (Fin n) - 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro F hF
      rcases mem_powersetCard.mp hF with ⟨hFsub, hFcard⟩
      have := Finset.card_le_card hFsub
      omega
    rw [hempty, filter_empty, card_empty, Nat.cast_zero]
  · rw [if_neg hlt]
    by_cases hle : n ≤ 2 * k + 1
    · rw [if_pos hle]
      unfold EdgeDisjointUnion.sk
      have hall : ∀ F ∈ (graphUniverse (Fin n)).powersetCard (k * (Fintype.card (Fin n) - 1)),
          HasKTrees k F := by
        intro F hF
        rcases mem_powersetCard.mp hF with ⟨hFsub, hFcard⟩
        rw [hasKTrees_iff_arboricityTest (by simpa using hn) F hFsub hFcard]
        unfold arboricityTest
        have hpres : present (graphUniverse (Fin n) \ F) = F :=
          Finset.sdiff_sdiff_eq_self hFsub
        rw [hpres]
        intro R _ hRpos
        by_cases hRn : R.card = n
        · have hRuniv : R = univ :=
            Finset.eq_univ_of_card R (by simpa using hRn)
          have hint : internalEdges F univ = F := by ext e; simp [internalEdges]
          rw [hRuniv, hint, hFcard, Fintype.card_fin, card_univ, Fintype.card_fin]
        · have hRle : R.card ≤ 2 * k := by
            have := Finset.card_le_univ R
            rw [Fintype.card_fin] at this
            omega
          have hsub : internalEdges F R ⊆ inside R := by
            intro e he
            rcases mem_filter.mp he with ⟨heF, h1, h2⟩
            exact mem_filter.mpr ⟨hFsub heF, h1, h2⟩
          have hle1 : (internalEdges F R).card ≤ R.card.choose 2 := by
            rw [← card_inside R]; exact Finset.card_le_card hsub
          have h2 := two_mul_choose_two R.card
          have h3 : R.card * (R.card - 1) ≤ (2 * k) * (R.card - 1) :=
            Nat.mul_le_mul_right (R.card - 1) hRle
          have h4 : (2 * k) * (R.card - 1) = 2 * (k * (R.card - 1)) := Nat.mul_assoc 2 k _
          omega
      rw [Finset.filter_true_of_mem hall, Finset.card_powersetCard, hcardU, Fintype.card_fin]
    · rw [if_neg hle]
      exact sk_eq_explicitTruncatedSum (V := Fin n) (k := k) (d := n - 2 * k)
        (by omega) (by rw [Fintype.card_fin]; omega)

end MO280443
end

theorem OMA.solution : type_of% @OMA.S_mo_280443.main :=
  ⟨MO280443.clause1, MO280443.clause2, MO280443.clause3, MO280443.clause4,
   MO280443.clause5, MO280443.clause6, MO280443.clause7⟩
