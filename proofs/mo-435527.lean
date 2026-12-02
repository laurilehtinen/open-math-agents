import OMAStatements.S_mo_435527

open OMA.S_mo_435527

open Finset

private lemma choose_weight {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℝ)
    (k : ℕ) (hk : k ≤ s.card) : ∃ t ⊆ s, t.card = k ∧
      (k : ℝ) * (∑ x ∈ s, w x) ≤ s.card * (∑ x ∈ t, w x) := by
  classical
  by_cases h : k = s.card
  · exact ⟨s, Subset.rfl, h.symm, by rw [h]⟩
  have hs : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image w hs
  have sz := card_erase_add_one ha
  have he : k ≤ (s.erase a).card := by omega
  obtain ⟨t, ht, htk, hsum⟩ := choose_weight (s.erase a) w k he
  refine ⟨t, ht.trans (erase_subset _ _), htk, ?_⟩
  have av : (k : ℝ) * w a ≤ ∑ x ∈ t, w x := by
    calc
      _ = ∑ _x ∈ t, w a := by simp [htk, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun x hx => hmin x (mem_of_mem_erase (ht hx)))
  have add := s.sum_erase_add w ha
  have castSz : ((s.erase a).card : ℝ) + 1 = s.card := by exact_mod_cast sz
  rw [← add, ← castSz]
  nlinarith
termination_by s.card
decreasing_by omega

private lemma average_change {α : Type*} [DecidableEq α] (s t : Finset α)
    (ht : t ⊆ s) (hpos : 0 < t.card) (w : α → ℝ) (h0 : ∀ a, 0 ≤ w a)
    (h1 : ∀ a, w a ≤ 1) :
    |(∑ x ∈ t, w x) / t.card - (∑ x ∈ s, w x) / s.card| ≤
      1 - (t.card : ℝ) / s.card := by
  have hcard := card_le_card ht
  have lt0 : (0 : ℝ) < t.card := by exact_mod_cast hpos
  have ls0 : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have lh : (t.card : ℝ) ≤ s.card := by exact_mod_cast hcard
  have lsum : 0 ≤ ∑ x ∈ t, w x := sum_nonneg (fun x _ => h0 x)
  have usum : (∑ x ∈ t, w x) ≤ t.card := calc
    _ ≤ ∑ _x ∈ t, (1 : ℝ) := sum_le_sum (fun x _ => h1 x)
    _ = _ := by simp
  have diff0 : 0 ≤ ∑ x ∈ s \ t, w x := sum_nonneg (fun x _ => h0 x)
  have diff1 : (∑ x ∈ s \ t, w x) ≤ (s.card : ℝ) - t.card := calc
    _ ≤ ∑ _x ∈ s \ t, (1 : ℝ) := sum_le_sum (fun x _ => h1 x)
    _ = _ := by simp [card_sdiff_of_subset ht, Nat.cast_sub hcard]
  have add := sum_sdiff ht (f := w)
  rw [← add]
  apply abs_le.mpr
  constructor <;> field_simp [lt0, ls0] <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr lh) lsum,
      mul_nonneg (sub_nonneg.mpr lh) (sub_nonneg.mpr usum),
      mul_nonneg lt0.le diff0, mul_nonneg lt0.le (sub_nonneg.mpr diff1)]

private lemma absolute_pair (n : ℕ) (hn : 0<n) (ε : ℝ) (hε : 0<ε) (E : Finset (Vert n × Vert n)) : absoluteConclusion n ε E := by
  classical
  intro k hk size
  let m := ⌈ε * n⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (mul_pos hε (by exact_mod_cast hn))
  have hmk : m ≤ k := size.elim (fun h => h.ge) And.left
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hm.trans_le hmk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let w (z : Vert n × Vert n) : ℝ := if z ∈ E then 1 else 0
  let S (X Y : Finset (Vert n)) := ∑ x ∈ X, ∑ y ∈ Y, w (x,y)
  have hku : k ≤ (univ : Finset (Vert n)).card := by simpa [Vert] using hk
  obtain ⟨X, _, hX, r⟩ := choose_weight univ (fun x => ∑ y : Vert n, w (x,y)) k hku
  obtain ⟨Y, _, hY, c⟩ := choose_weight univ (fun y => ∑ x ∈ X, w (x,y)) k hku
  have col (T : Finset (Vert n)) : (∑ y ∈ T, ∑ x ∈ X, w (x,y)) = S X T :=
    Finset.sum_comm
  simp only [card_univ, Fintype.card_fin] at r c
  rw [col, col] at c
  change (k : ℝ) * S univ univ ≤ n * S X univ at r
  have rc : (k : ℝ)^2 * S univ univ ≤ (n : ℝ)^2 * S X Y := calc
    _ = k * (k * S univ univ) := by ring
    _ ≤ k * (n * S X univ) := mul_le_mul_of_nonneg_left r hkpos.le
    _ = n * (k * S X univ) := by ring
    _ ≤ n * (n * S X Y) := mul_le_mul_of_nonneg_left c hnpos.le
    _ = _ := by ring
  refine ⟨X, Y, hX, hY, ?_, ?_⟩
  · have den (U V : Finset (Vert n)) : density E U V = S U V / (U.card * (V.card : ℝ)) := by
      simp only [density, S, w, sum_product]
    rw [den, den, hX, hY]
    simp only [card_univ, Fintype.card_fin]
    apply (div_le_div_iff₀ (mul_pos hnpos hnpos) (mul_pos hkpos hkpos)).mpr
    nlinarith only [rc]
  · intro A hA B hB atLeastA atLeastB
    have ma : m ≤ A.card := Nat.ceil_le.mpr atLeastA
    have mb : m ≤ B.card := Nat.ceil_le.mpr atLeastB
    have cp : 0 < (A ×ˢ B).card := by
      rw [card_product]
      exact Nat.mul_pos (hm.trans_le ma) (hm.trans_le mb)
    have bound := average_change (X ×ˢ Y) (A ×ˢ B) (product_subset_product hA hB) cp w
      (fun z => by simp only [w]; split <;> norm_num)
      (fun z => by simp only [w]; split <;> norm_num)
    simp only [card_product, Nat.cast_mul, hX, hY] at bound
    change |(∑ z ∈ A ×ˢ B, w z) / (A.card * (B.card : ℝ)) -
      (∑ z ∈ X ×ˢ Y, w z) / (X.card * (Y.card : ℝ))| < ε
    rw [hX, hY]
    apply bound.trans_lt
    have goalSize : (1-ε) * (k:ℝ)^2 < (m:ℝ)^2 := by
      rcases size with h | h
      · change k = m at h
        rw [← h]
        nlinarith [mul_pos hε (sq_pos_of_pos hkpos)]
      · exact h.2
    have ab : (m:ℝ)^2 ≤ (A.card : ℝ) * B.card := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul ma mb
    have frac : 1 - ε < (A.card * (B.card : ℝ)) / (k * (k:ℝ)) := by
      apply (lt_div_iff₀ (mul_pos hkpos hkpos)).mpr
      nlinarith only [goalSize, ab]
    linarith

private def fiber {t q : ℕ} (X : Finset (Fin t → Fin q)) (i : Fin t) (a : Fin q) :=
  X.filter (fun x => x i = a)

private lemma almost_box {t q : ℕ} (ht : 0 < t) (hq : 0 < q)
    (X : Finset (Fin t → Fin q)) (S : Fin t → Finset (Fin q))
    (low : ∀ i a, a ∉ S i → 2*(t*q)*(fiber X i a).card ≤ X.card) :
    X.card ≤ 2*(Fintype.piFinset S).card := by
  classical
  let box := Fintype.piFinset S
  let bad (p : Fin t × Fin q) := if p.2 ∈ S p.1 then ∅ else fiber X p.1 p.2
  have sub : X \ box ⊆ univ.biUnion bad := by
    intro x hx
    obtain ⟨hxX,hxS⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi⟩ : ∃ i, x i ∉ S i := by
      by_contra! h
      exact hxS (Fintype.mem_piFinset.mpr h)
    apply mem_biUnion.mpr
    exact ⟨(i,x i), mem_univ _, by simp [bad,hi,fiber,hxX]⟩
  have hterm (p : Fin t × Fin q) : 2*(t*q)*(bad p).card ≤ X.card := by
    by_cases h : p.2 ∈ S p.1
    · simp [bad,h]
    · simpa [bad,h] using low p.1 p.2 h
  have bound : 2*(t*q)*(X \ box).card ≤ (t*q)*X.card := calc
    _ ≤ 2*(t*q)*(∑ p : Fin t × Fin q, (bad p).card) :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ p : Fin t × Fin q, 2*(t*q)*(bad p).card := mul_sum ..
    _ ≤ ∑ _p : Fin t × Fin q, X.card := sum_le_sum (fun p _ => hterm p)
    _ = _ := by simp
  have cancel : 2*(X \ box).card ≤ X.card := by
    exact Nat.le_of_mul_le_mul_left (show (t*q)*(2*(X \ box).card) ≤ (t*q)*X.card by nlinarith only [bound]) (Nat.mul_pos ht hq)
  have add := card_sdiff_add_card_inter X box
  have inside := card_le_card (inter_subset_right (s₁ := X) (s₂ := box))
  change X.card ≤ 2 * box.card
  omega

private lemma common_fiber (t : ℕ) (ht : 0 < t) (X Y : Finset (Word t))
    (hx : 2*t^t < X.card) (hy : 2*t^t < Y.card) :
    ∃ (i : Fin t) (a : Fin (2*t)),
      X.card ≤ 4*t^2*(fiber X i a).card ∧ Y.card ≤ 4*t^2*(fiber Y i a).card := by
  classical
  by_contra! none
  let S (i : Fin t) := univ.filter (fun a => X.card ≤ 4*t^2*(fiber X i a).card)
  let T (i : Fin t) := (S i)ᶜ
  have hq : 0 < 2*t := by omega
  have cx := almost_box ht hq X S (by
    intro i a h
    have low : 4*t^2*(fiber X i a).card < X.card := by simpa [S] using h
    nlinarith only [low])
  have cy := almost_box ht hq Y T (by
    intro i a h
    have high : X.card ≤ 4*t^2*(fiber X i a).card := by simpa [T,S] using h
    have low := none i a high
    nlinarith only [low])
  have sides (i : Fin t) : (S i).card + (T i).card = 2*t := by
    simp [T]
  have pair (i : Fin t) : (S i).card * (T i).card ≤ t^2 := by
    have eq := sides i
    zify at eq ⊢
    nlinarith [sq_nonneg (((S i).card : ℤ) - (T i).card)]
  have boxes : (Fintype.piFinset S).card * (Fintype.piFinset T).card ≤ (t^t)^2 := calc
    _ = ∏ i : Fin t, (S i).card * (T i).card := by rw [Fintype.card_piFinset, Fintype.card_piFinset, prod_mul_distrib]
    _ ≤ ∏ _i : Fin t, t^2 := prod_le_prod' (fun i _ => pair i)
    _ = _ := by simp [← pow_mul, Nat.mul_comm]
  have xlarge : t^t < (Fintype.piFinset S).card := by omega
  have ylarge : t^t < (Fintype.piFinset T).card := by omega
  have strict : t^t * t^t < (Fintype.piFinset S).card * (Fintype.piFinset T).card := calc
    _ < (Fintype.piFinset S).card * t^t := Nat.mul_lt_mul_of_pos_right xlarge (by positivity)
    _ ≤ _ := Nat.mul_le_mul_left _ ylarge.le
  nlinarith only [strict,boxes]

private lemma word_degree (t : ℕ) (x : Word t) :
    (univ.filter (fun y : Word t => ∀ i, x i ≠ y i)).card = (2*t-1)^t := by
  classical
  have eq : univ.filter (fun y : Word t => ∀ i, x i ≠ y i) =
      Fintype.piFinset (fun i => (univ : Finset (Fin (2*t))).erase (x i)) := by
    ext y
    simp [ne_comm]
  rw [eq, Fintype.card_piFinset]
  simp [card_erase_of_mem]

private lemma word_density (t : ℕ) (ht : 0 < t) :
    (1/2 : ℝ) ≤ density (wordEdges t) univ univ := by
  classical
  let q := (2*t : ℕ)
  have qpos : (0 : ℝ) < q := by dsimp [q]; positivity
  have qN : 1 ≤ q := by dsimp [q]; omega
  have card : Fintype.card (Word t) = q^t := by simp [Word,q]
  have row (x : Word t) :
      (∑ y : Word t, (if (x,y) ∈ wordEdges t then (1:ℝ) else 0)) = ((q-1:ℕ):ℝ)^t := by
    simp only [wordEdges, mem_filter, mem_univ, true_and]
    rw [sum_boole]
    exact_mod_cast word_degree t x
  have ratio : (1/2 : ℝ) ≤ (((q:ℝ)-1) / q)^t := by
    have rq : (q:ℝ) = 2*(t:ℝ) := by simp [q]
    have arg : -2 ≤ -(q:ℝ)⁻¹ := by
      have small : (q:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ qpos).mpr (by exact_mod_cast qN)
      linarith
    have h := one_add_mul_le_pow arg t
    have lhs : 1 + (t : ℝ) * -(q:ℝ)⁻¹ = 1/2 := by rw [rq]; field_simp; ring
    have rhs : 1 + -(q:ℝ)⁻¹ = ((q:ℝ)-1)/q := by field_simp; ring
    rwa [lhs,rhs] at h
  have eq : density (wordEdges t) univ univ = (((q:ℝ)-1)/q)^t := by
    simp only [density, sum_product, row, sum_const, card_univ, nsmul_eq_mul, card,
      Nat.cast_pow, Nat.cast_sub qN, Nat.cast_one, div_pow]
    field_simp
  rwa [eq]

private lemma irregular_words (t : ℕ) (ht : 0 < t) (X Y : Finset (Word t))
    (hx : 2*t^t < X.card) (hy : 2*t^t < Y.card) (η : ℝ) (hp : 0 < η)
    (hs : η ≤ 1/(4*(t:ℝ)^2)) (hd : η ≤ density (wordEdges t) X Y) :
    ¬ relativelyRegular (wordEdges t) η X Y := by
  classical
  intro hr
  obtain ⟨i,a,hA,hB⟩ := common_fiber t ht X Y hx hy
  let A := fiber X i a
  let B := fiber Y i a
  have large {u v : ℕ} (h : u ≤ 4*t^2*v) : η*u ≤ (v:ℝ) := calc
    _ ≤ 1/(4*(t:ℝ)^2)*u := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, one_mul]
      apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast (show u ≤ v*(4*t^2) by simpa [Nat.mul_comm] using h)
  have noedge (z : Word t × Word t) (hz : z ∈ A ×ˢ B) : z ∉ wordEdges t := by
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    intro he
    exact (mem_filter.mp he).2 i ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have emptyD : density (wordEdges t) A B = 0 := by
    simp only [density]
    rw [sum_eq_zero (fun z hz => if_neg (noedge z hz)),zero_div]
  have est := hr A (filter_subset _ _) B (filter_subset _ _) (large hA) (large hB)
  rw [emptyD,zero_sub,abs_neg,abs_of_nonneg (hp.le.trans hd)] at est
  exact (not_lt_of_ge hd) est

private lemma polylog_bounds (D : ℕ) : ∀ᶠ t : ℕ in Filter.atTop,
    4*(t:ℝ)^2 ≤ (Real.log ((2*(t:ℝ))^t))^100 ∧
    2*(t:ℝ)^t * (Real.log ((2*(t:ℝ))^t))^D < (2*(t:ℝ))^t := by
  have little := tendsto_pow_const_div_const_pow_of_one_lt (3*D) (show (1:ℝ)<2 by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (4:ℕ),
    little.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with t ht small
  have h4 : 4 ≤ (t:ℝ) := by exact_mod_cast ht
  have tp : 0 < (t:ℝ) := by linarith
  have hl : 1 ≤ Real.log (2*(t:ℝ)) := (Real.le_log_iff_exp_le (by positivity)).2
    (by linarith [Real.exp_one_lt_three])
  have hu := Real.log_le_sub_one_of_pos (show 0<2*(t:ℝ) by positivity)
  have low : (t:ℝ) ≤ Real.log ((2*(t:ℝ))^t) := by
    rw [Real.log_pow]
    nlinarith [mul_nonneg tp.le (sub_nonneg.mpr hl)]
  have up : Real.log ((2*(t:ℝ))^t) ≤ (t:ℝ)^3 := by
    rw [Real.log_pow]
    nlinarith [mul_nonneg tp.le (sub_nonneg.mpr hu), mul_nonneg (sq_nonneg (t:ℝ)) (show 0 ≤ (t:ℝ)-2 by linarith)]
  constructor
  · calc
      _ ≤ (t:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (t:ℝ)) (sub_nonneg.mpr h4)]
      _ ≤ (t:ℝ)^100 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := pow_le_pow_left₀ tp.le low 100
  · have a := (div_lt_iff₀ (show 0 < (2:ℝ)^t by positivity)).mp small
    have grow : 2*(t:ℝ)^(3*D) < (2:ℝ)^t := by linarith
    have upper := pow_le_pow_left₀ (tp.le.trans low) up D
    rw [← pow_mul] at upper
    calc
      _ ≤ (t:ℝ)^t * (2*(t:ℝ)^(3*D)) := by
        nlinarith only [mul_le_mul_of_nonneg_left upper (show 0 ≤ 2*(t:ℝ)^t by positivity)]
      _ < (t:ℝ)^t * 2^t := mul_lt_mul_of_pos_left grow (pow_pos tp _)
      _ = _ := by rw [mul_pow,mul_comm]


theorem OMA.solution : type_of% @OMA.S_mo_435527.main := by
  refine ⟨?_, ?_, polylog_bounds⟩
  · intro n hn ε hε he E
    exact ⟨Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)),
      absolute_pair n hn ε hε E⟩
  · intro t ht
    exact ⟨by simp [Word], word_density t ht, irregular_words t ht⟩
