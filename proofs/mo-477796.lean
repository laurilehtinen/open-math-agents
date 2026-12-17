import OMAStatements.S_mo_477796

open scoped BigOperators Matrix

namespace MO477796Proof

open OMA.S_mo_477796

private lemma word_append (c : Fin 7 → SpinMatrix) (l₁ l₂ : List (Fin 7)) :
    word c (l₁ ++ l₂) = word c l₁ * word c l₂ := by
  induction l₁ with
  | nil => simp [word]
  | cons i l ih => simp [word, ih, Matrix.mul_assoc]

private lemma word_conjTranspose_mul_self (c : Fin 7 → SpinMatrix)
    (hsq : ∀ i, c i * c i = -1) (hconj : ∀ i, (c i)ᴴ = -(c i))
    (l : List (Fin 7)) :
    (word c l)ᴴ * word c l = 1 := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    simp only [word, Matrix.conjTranspose_mul, hconj]
    calc (word c l)ᴴ * -(c i) * (c i * word c l)
        = (word c l)ᴴ * (-(c i * c i) * word c l) := by
            simp only [Matrix.mul_assoc, neg_mul, Matrix.mul_neg]
      _ = (word c l)ᴴ * word c l := by rw [hsq i, neg_neg, Matrix.one_mul]
      _ = 1 := ih

private lemma c_mul_word (c : Fin 7 → SpinMatrix)
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (j : Fin 7) (l : List (Fin 7)) :
    c j * word c l = (-1 : ℂ) ^ (l.countP (fun i => decide (i ≠ j))) • (word c l * c j) := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    by_cases hij : i = j
    · subst hij
      simp only [word, List.countP_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, add_zero, Matrix.mul_assoc]
      rw [ih, Matrix.mul_smul]
    · have hne : j ≠ i := Ne.symm hij
      simp only [word, List.countP_cons, ne_eq, hij, not_false_eq_true, decide_true, ↓reduceIte]
      calc c j * (c i * word c l)
          = (c j * c i) * word c l := (Matrix.mul_assoc _ _ _).symm
        _ = -(c i * c j) * word c l := by rw [hanti j i hne]
        _ = -(c i * (c j * word c l)) := by rw [neg_mul, Matrix.mul_assoc]
        _ = -(c i * ((-1 : ℂ) ^ l.countP (fun x => decide (x ≠ j)) • (word c l * c j))) := by
              rw [ih]
        _ = (-1 : ℂ) ^ (l.countP (fun x => decide (x ≠ j)) + 1) • (c i * word c l * c j) := by
              rw [Matrix.mul_smul, pow_succ, mul_neg_one, neg_smul, Matrix.mul_assoc]

private lemma word_mul_c_of_notMem (c : Fin 7 → SpinMatrix)
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (j : Fin 7) (l : List (Fin 7)) (hj : j ∉ l) :
    word c l * c j = (-1 : ℂ) ^ l.length • (c j * word c l) := by
  have hcp : l.countP (fun i => decide (i ≠ j)) = l.length := by
    rw [List.countP_eq_length]
    intro x hx
    simp only [decide_eq_true_eq]
    intro hxj
    exact hj (hxj ▸ hx)
  have h := c_mul_word c hanti j l
  rw [hcp] at h
  calc word c l * c j
      = ((-1 : ℂ) ^ l.length * (-1 : ℂ) ^ l.length) • (word c l * c j) := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    _ = (-1 : ℂ) ^ l.length • ((-1 : ℂ) ^ l.length • (word c l * c j)) := by
          rw [mul_smul]
    _ = (-1 : ℂ) ^ l.length • (c j * word c l) := by rw [← h]

private lemma word_conjTranspose (c : Fin 7 → SpinMatrix)
    (hconj : ∀ i, (c i)ᴴ = -(c i))
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (l : List (Fin 7)) (hl : l.Nodup) :
    (word c l)ᴴ = (-1 : ℂ) ^ (l.length * (l.length + 1) / 2) • word c l := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hi, hl'⟩
    simp only [word, Matrix.conjTranspose_mul, hconj, ih hl']
    rw [Matrix.smul_mul, Matrix.mul_neg, word_mul_c_of_notMem c hanti i l hi,
      smul_neg, smul_smul]
    have htri : (l.length + 1) * (l.length + 1 + 1) / 2 =
        l.length * (l.length + 1) / 2 + l.length + 1 := by
      have h1 : (l.length + 1) * (l.length + 1 + 1) =
          l.length * (l.length + 1) + 2 * (l.length + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      omega
    simp only [List.length_cons, htri]
    rw [pow_add, pow_add, pow_one, mul_neg_one, neg_smul]

private lemma even_le_seven (k : ℕ) (he : Even k) (hle : k ≤ 7) :
    k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 := by
  rcases he with ⟨m, rfl⟩
  omega

private lemma spinWord_conjTranspose (c : Fin 7 → SpinMatrix)
    (hconj : ∀ i, (c i)ᴴ = -(c i))
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (s : EvenSets) :
    (spinWord c s)ᴴ = spinWord c s := by
  unfold spinWord
  rw [Matrix.conjTranspose_smul, word_conjTranspose c hconj hanti _ (s.val.sort_nodup (· ≤ ·))]
  rw [Finset.length_sort, smul_smul]
  have hle : s.val.card ≤ 7 := by
    simpa using s.val.card_le_univ
  rcases even_le_seven s.val.card s.property hle with h | h | h | h
  · rw [h]; norm_num [phase]
  · rw [h]; simp only [phase, true_or, ↓reduceIte, Complex.star_def, Complex.conj_I]
    rw [show (-Complex.I) * (-1 : ℂ) ^ (2 * (2 + 1) / 2) = Complex.I by norm_num]
  · rw [h]; norm_num [phase]
  · rw [h]; simp only [phase, or_true, ↓reduceIte, Complex.star_def, Complex.conj_I]
    rw [show (-Complex.I) * (-1 : ℂ) ^ (6 * (6 + 1) / 2) = Complex.I by norm_num]

private lemma phase_conj_mul_self (k : ℕ) : star (phase k) * phase k = 1 := by
  unfold phase
  split_ifs <;> simp

private lemma spinWord_conjTranspose_mul_self (c : Fin 7 → SpinMatrix)
    (hsq : ∀ i, c i * c i = -1) (hconj : ∀ i, (c i)ᴴ = -(c i))
    (s : EvenSets) :
    (spinWord c s)ᴴ * spinWord c s = 1 := by
  unfold spinWord
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    phase_conj_mul_self, one_smul, word_conjTranspose_mul_self c hsq hconj]

private lemma trace_word_eq_zero_of_odd_countP (c : Fin 7 → SpinMatrix)
    (hsq : ∀ i, c i * c i = -1)
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (j : Fin 7) (l : List (Fin 7))
    (hodd : Odd (l.countP (fun i => decide (i ≠ j)))) :
    Matrix.trace (word c l) = 0 := by
  have hcomm : c j * word c l = -(word c l * c j) := by
    rw [c_mul_word c hanti j l, hodd.neg_one_pow, neg_one_smul]
  have hconj_eq : c j * word c l * -(c j) = -(word c l) := by
    rw [hcomm, neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, hsq j,
      Matrix.mul_neg, Matrix.mul_one]
  have htr : Matrix.trace (c j * word c l * -(c j)) = Matrix.trace (word c l) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, neg_mul, hsq j, neg_neg, Matrix.one_mul]
  rw [hconj_eq, Matrix.trace_neg] at htr
  have h2 : (2 : ℂ) * Matrix.trace (word c l) = 0 := by
    linear_combination -htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma countP_eq_of_nodup {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (j : α) :
    l.countP (fun i => decide (i = j)) = if j ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.countP_cons, List.mem_cons]
    by_cases haj : a = j
    · subst haj
      have hnot : a ∉ l := hl.1
      simp [ih hl.2, hnot]
    · have hne : j ≠ a := Ne.symm haj
      simp [haj, hne, ih hl.2]

private lemma trace_spinWord_mul (c : Fin 7 → SpinMatrix)
    (hsq : ∀ i, c i * c i = -1) (hconj : ∀ i, (c i)ᴴ = -(c i))
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (s t : EvenSets) :
    Matrix.trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0 := by
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl, spinWord_conjTranspose_mul_self c hsq hconj]
    simp [Matrix.trace]
  · rw [if_neg hst]
    have hval : s.val ≠ t.val := fun h => hst (Subtype.ext h)
    have hdiff : ∃ j : Fin 7, (j ∈ s.val ∧ j ∉ t.val) ∨ (j ∉ s.val ∧ j ∈ t.val) := by
      by_contra h
      push Not at h
      apply hval
      ext j
      have hj := h j
      tauto
    rcases hdiff with ⟨j, hj⟩
    set ls := s.val.sort (· ≤ ·)
    set lt := t.val.sort (· ≤ ·)
    have hls_nodup : ls.Nodup := s.val.sort_nodup (· ≤ ·)
    have hlt_nodup : lt.Nodup := t.val.sort_nodup (· ≤ ·)
    have hcount_eq : (ls ++ lt).countP (fun i => decide (i = j)) = 1 := by
      rw [List.countP_append, countP_eq_of_nodup ls hls_nodup j,
        countP_eq_of_nodup lt hlt_nodup j]
      simp only [ls, lt, Finset.mem_sort]
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hsum : (ls ++ lt).countP (fun i => decide (i ≠ j)) +
        (ls ++ lt).countP (fun i => decide (i = j)) = (ls ++ lt).length := by
      have := List.length_eq_countP_add_countP (l := ls ++ lt) (fun i => decide (i = j))
      have hne : (fun a : Fin 7 => decide (¬decide (a = j) = true)) =
          (fun i : Fin 7 => decide (i ≠ j)) := by
        ext i; simp
      rw [hne] at this
      omega
    have hlen_even : Even (ls ++ lt).length := by
      rw [List.length_append]
      simp only [ls, lt, Finset.length_sort]
      exact s.property.add t.property
    have hodd : Odd ((ls ++ lt).countP (fun i => decide (i ≠ j))) := by
      rcases hlen_even with ⟨m, hm⟩
      refine ⟨m - 1, ?_⟩
      omega
    have htr0 : Matrix.trace (word c (ls ++ lt)) = 0 :=
      trace_word_eq_zero_of_odd_countP c hsq hanti j (ls ++ lt) hodd
    unfold spinWord
    rw [Matrix.conjTranspose_smul, word_conjTranspose c hconj hanti ls hls_nodup,
      smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← word_append,
      Matrix.trace_smul, htr0, smul_zero]

private lemma coord_of_sum (c : Fin 7 → SpinMatrix)
    (hsq : ∀ i, c i * c i = -1) (hconj : ∀ i, (c i)ᴴ = -(c i))
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (a : EvenSets → ℂ) (s : EvenSets) :
    spinCoord c (∑ t : EvenSets, a t • spinWord c t) s = a s := by
  unfold spinCoord
  rw [Matrix.mul_sum]
  simp only [Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    trace_spinWord_mul c hsq hconj hanti]
  simp

private lemma linearIndependent_spinWord (c : Fin 7 → SpinMatrix)
    (hsq : ∀ i, c i * c i = -1) (hconj : ∀ i, (c i)ᴴ = -(c i))
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i)) :
    LinearIndependent ℂ (spinWord c) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha s
  have h := coord_of_sum c hsq hconj hanti a s
  rw [ha] at h
  simp only [spinCoord, Matrix.mul_zero, Matrix.trace_zero, zero_div] at h
  exact h.symm

private lemma card_evenSets : Fintype.card EvenSets = 64 := by
  have hcast_ne : ∀ i : Fin 6, i.castSucc ≠ (6 : Fin 7) := by
    intro i h
    have hv : i.val = 6 := congrArg Fin.val h
    omega
  let restrict6 : Finset (Fin 7) → Finset (Fin 6) :=
    fun s => Finset.univ.filter (fun i : Fin 6 => i.castSucc ∈ s)
  let lift6 : Finset (Fin 6) → Finset (Fin 7) :=
    fun t => t.map (Fin.castSuccEmb (n := 6))
  have hlast_not_lift : ∀ t : Finset (Fin 6), (6 : Fin 7) ∉ lift6 t := by
    intro t ht
    rcases Finset.mem_map.mp ht with ⟨i, _, hi⟩
    exact hcast_ne i hi
  let e : EvenSets ≃ Finset (Fin 6) :=
    { toFun := fun s => restrict6 s.val
      invFun := fun t =>
        if he : Even t.card then
          ⟨lift6 t, by simpa [lift6] using he⟩
        else
          ⟨insert (6 : Fin 7) (lift6 t), by
            rw [Finset.card_insert_of_notMem (hlast_not_lift t)]
            simp only [lift6, Finset.card_map]
            rcases Nat.even_or_odd t.card with h | ⟨k, hk⟩
            · exact absurd h he
            · exact ⟨k + 1, by omega⟩⟩
      left_inv := by
        intro s
        have hpart : s.val = lift6 (restrict6 s.val) ∪
            (if (6 : Fin 7) ∈ s.val then {(6 : Fin 7)} else ∅) := by
          ext y
          refine Fin.lastCases ?_ ?_ y
          · change (6 : Fin 7) ∈ s.val ↔
              (6 : Fin 7) ∈ lift6 (restrict6 s.val) ∪
                (if (6 : Fin 7) ∈ s.val then {(6 : Fin 7)} else ∅)
            simp only [Finset.mem_union, hlast_not_lift, false_or]
            split_ifs with h6 <;> simp [h6]
          · intro i
            simp only [Finset.mem_union, lift6, restrict6, Finset.mem_map, Finset.mem_filter,
              Finset.mem_univ, true_and, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
            split_ifs with h6
            · simp [hcast_ne i]
            · simp
        have hdisj : Disjoint (lift6 (restrict6 s.val))
            (if (6 : Fin 7) ∈ s.val then {(6 : Fin 7)} else ∅) := by
          split_ifs
          · exact Finset.disjoint_singleton_right.mpr (hlast_not_lift _)
          · exact Finset.disjoint_empty_right _
        have hcard := congrArg Finset.card hpart
        rw [Finset.card_union_of_disjoint hdisj] at hcard
        simp only [lift6, Finset.card_map] at hcard
        have hlast : (6 : Fin 7) ∈ s.val ↔ ¬ Even (restrict6 s.val).card := by
          by_cases h6 : (6 : Fin 7) ∈ s.val
          · simp only [h6, ↓reduceIte, Finset.card_singleton] at hcard
            refine ⟨fun _ he => ?_, fun _ => h6⟩
            rcases s.property with ⟨m, hm⟩
            rcases he with ⟨k, hk⟩
            omega
          · simp only [h6, ↓reduceIte, Finset.card_empty, add_zero] at hcard
            refine ⟨fun h => absurd h h6, fun hne => absurd ?_ hne⟩
            rw [← hcard]
            exact s.property
        ext x
        dsimp only
        split_ifs with he
        · have h6 : (6 : Fin 7) ∉ s.val := fun h => hlast.mp h he
          refine Fin.lastCases ?_ ?_ x
          · exact iff_of_false (hlast_not_lift _) h6
          · intro i
            simp [lift6, restrict6]
        · have h6 : (6 : Fin 7) ∈ s.val := hlast.mpr he
          refine Fin.lastCases ?_ ?_ x
          · change (6 : Fin 7) ∈ insert (6 : Fin 7) (lift6 (restrict6 s.val)) ↔ (6 : Fin 7) ∈ s.val
            simp [h6]
          · intro i
            simp [lift6, restrict6, hcast_ne i]
      right_inv := by
        intro t
        dsimp only
        split_ifs with he
        · ext i
          simp [lift6, restrict6]
        · ext i
          simp [lift6, restrict6, hcast_ne i] }
  rw [Fintype.card_congr e, Fintype.card_finset, Fintype.card_fin]
  norm_num

private lemma span_spinWord_eq_top (c : Fin 7 → SpinMatrix)
    (hsq : ∀ i, c i * c i = -1) (hconj : ∀ i, (c i)ᴴ = -(c i))
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i)) :
    Submodule.span ℂ (Set.range (spinWord c)) = ⊤ := by
  have hli := linearIndependent_spinWord c hsq hconj hanti
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, card_evenSets, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin]

private lemma spinWord_decomp (c : Fin 7 → SpinMatrix)
    (hsq : ∀ i, c i * c i = -1) (hconj : ∀ i, (c i)ᴴ = -(c i))
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (A : SpinMatrix) :
    A = ∑ s : EvenSets, spinCoord c A s • spinWord c s := by
  have hmem : A ∈ Submodule.span ℂ (Set.range (spinWord c)) := by
    rw [span_spinWord_eq_top c hsq hconj hanti]
    trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨a, ha⟩
  have hcoord : a = spinCoord c A := by
    funext s
    rw [← ha, coord_of_sum c hsq hconj hanti a s]
  rw [← hcoord, ha]

private lemma spinCoord_im_eq_zero (c : Fin 7 → SpinMatrix)
    (hconj : ∀ i, (c i)ᴴ = -(c i))
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (A : SpinMatrix) (hA : Aᴴ = A) (s : EvenSets) :
    (spinCoord c A s).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold spinCoord
  rw [map_div₀, map_ofNat]
  congr 1
  change star (Matrix.trace ((spinWord c s)ᴴ * A)) = Matrix.trace ((spinWord c s)ᴴ * A)
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA, Matrix.trace_mul_comm, spinWord_conjTranspose c hconj hanti s]

private lemma spinCoord_emptySet (c : Fin 7 → SpinMatrix) (A : SpinMatrix) :
    spinCoord c A emptySet = Matrix.trace A / 8 := by
  have h1 : spinWord c emptySet = 1 := by
    simp [spinWord, emptySet, phase, word]
  simp [spinCoord, h1]

end MO477796Proof

theorem OMA.solution : type_of% @OMA.S_mo_477796.main := by
  intro c hsq hconj hanti
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact MO477796Proof.spinWord_conjTranspose c hconj hanti
  · exact MO477796Proof.trace_spinWord_mul c hsq hconj hanti
  · exact MO477796Proof.spinWord_decomp c hsq hconj hanti
  · intro A a
    constructor
    · intro hA
      funext s
      rw [hA, MO477796Proof.coord_of_sum c hsq hconj hanti a s]
    · intro ha
      rw [ha]
      exact MO477796Proof.spinWord_decomp c hsq hconj hanti A
  · exact MO477796Proof.spinCoord_im_eq_zero c hconj hanti
  · exact MO477796Proof.spinCoord_emptySet c
