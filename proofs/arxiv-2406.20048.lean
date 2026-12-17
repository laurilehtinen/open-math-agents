import OMAStatements.S_arxiv_2406_20048

open scoped BigOperators Classical

namespace LocalZig

abbrev Edge (n : ℕ) := Fin (n - 1) ⊕ Fin n

def tail {n : ℕ} : Edge n → ℕ
  | .inl i => i.val + 1
  | .inr i => max 1 i.val

def head {n : ℕ} : Edge n → ℕ
  | .inl i => i.val + 2
  | .inr i => min n (i.val + 2)

abbrev Flow (n : ℕ) (supply : ℕ → ℤ) :=
  {f : Edge n → ℕ // ∀ v : Fin n,
    (∑ e : Edge n, if head e = v.val + 1 then (f e : ℤ) else 0) + supply (v.val + 1) =
      ∑ e : Edge n, if tail e = v.val + 1 then (f e : ℤ) else 0}

def shiftedSupply (n v : ℕ) : ℤ :=
  if v = n then -(↑(n - 2) : ℤ) else if v = 1 then 0 else 1

def unitSupply (n t v : ℕ) : ℤ :=
  if v = 1 then t else if v = n then -(t : ℤ) else 0

abbrev ShiftedFlow (n : ℕ) := Flow n (shiftedSupply n)

def xAt {n : ℕ} (f : ShiftedFlow n) (j : ℕ) : ℤ :=
  if h : 0 < j ∧ j < n then f.val (.inl ⟨j - 1, by omega⟩) else 0

def yAt {n : ℕ} (f : ShiftedFlow n) (j : ℕ) : ℤ :=
  if h : j < n then f.val (.inr ⟨j, h⟩) else 0

def noZeroOffsets {n : ℕ} (f : ShiftedFlow n) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | fuel + 1, j, z =>
    if n ≤ j then true
    else if z = 0 then false
    else if z < 0 then noZeroOffsets f fuel (j + 1) (z + yAt f (j + 1))
    else noZeroOffsets f fuel (j + 2) (z - xAt f (j + 2))

def moveChange {n : ℕ} (i : ℕ) : Edge n → ℤ
  | .inl j => if j.val + 1 = i then -1 else if j.val + 1 = i + 2 then 1 else 0
  | .inr j => if j.val = i then 1 else if j.val = i + 1 then -1 else 0

def PointsTo {n : ℕ} (f g : ShiftedFlow n) : Prop :=
  ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true ∧
    ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i e

noncomputable def stepCount {n : ℕ} (f : ShiftedFlow n) (outward : Bool) : ℕ :=
  Nat.card {g : ShiftedFlow n // if outward then PointsTo f g else PointsTo g f}

noncomputable def ehrhart (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => Nat.card (Flow n (unitSupply n t))

noncomputable def enumerator (n : ℕ) (outward : Bool) : PowerSeries ℤ :=
  PowerSeries.mk fun k => Nat.card {f : ShiftedFlow n // stepCount f outward = k}

lemma noZeroOffsets_unique {n : ℕ} (f : ShiftedFlow n)
    (F : ℕ → ℕ → ℤ → Bool)
    (h0 : ∀ j z, F 0 j z = true)
    (hs : ∀ fuel j z, F (fuel + 1) j z =
      if n ≤ j then true
      else if z = 0 then false
      else if z < 0 then F fuel (j + 1) (z + yAt f (j + 1))
      else F fuel (j + 2) (z - xAt f (j + 2))) :
    ∀ fuel j z, F fuel j z = noZeroOffsets f fuel j z := by
  intro fuel
  induction fuel with
  | zero => intro j z; exact h0 j z
  | succ fuel ih =>
    intro j z
    rw [hs, noZeroOffsets]
    split_ifs <;> simp [ih]

lemma sub_eq_of_iff {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    {x : α // P x} = {x : α // Q x} := by
  congr 1; funext x; exact propext (h x)

lemma card_sub_eq_of_iff {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    Nat.card {x : α // P x} = Nat.card {x : α // Q x} :=
  congrArg Nat.card (sub_eq_of_iff h)

lemma enum_eq_helper {n : ℕ} (b : Bool)
    (P : ShiftedFlow n → ShiftedFlow n → Prop)
    (hP : ∀ f g, P f g ↔ PointsTo f g) :
    PowerSeries.mk (fun k => (Nat.card {f : ShiftedFlow n //
      Nat.card {g : ShiftedFlow n // if b then P f g else P g f} = k} : ℤ)) =
    enumerator n b := by
  refine congrArg PowerSeries.mk (funext fun k => congrArg (Nat.cast : ℕ → ℤ) ?_)
  refine card_sub_eq_of_iff fun f => ?_
  have hc : Nat.card {g : ShiftedFlow n // if b then P f g else P g f} = stepCount f b := by
    refine card_sub_eq_of_iff fun g => ?_
    cases b <;> simp [hP]
  rw [hc]

lemma pointsTo_eq_helper {n : ℕ}
    (F : ShiftedFlow n → ℕ → ℕ → ℤ → Bool)
    (h0 : ∀ f j z, F f 0 j z = true)
    (hs : ∀ f fuel j z, F f (fuel + 1) j z =
      if n ≤ j then true
      else if z = 0 then false
      else if z < 0 then F f fuel (j + 1) (z + yAt f (j + 1))
      else F f fuel (j + 2) (z - xAt f (j + 2)))
    (f g : ShiftedFlow n) :
    (∃ i : ℕ, 2 ≤ i ∧ i < n ∧ F f n (i + 1) (yAt f (i + 1)) = true ∧
      ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i e) ↔ PointsTo f g := by
  have hF : ∀ fuel j z, F f fuel j z = noZeroOffsets f fuel j z :=
    noZeroOffsets_unique f (F f) (h0 f) (hs f)
  simp only [PointsTo, hF]

theorem bridge_main
    (hmain : ∀ n : ℕ, 2 ≤ n →
      let numerator := (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * ehrhart n
      enumerator n true = numerator ∧ enumerator n false = numerator) :
    type_of% @OMA.S_arxiv_2406_20048.main := by
  intro n hn
  dsimp only
  have h1 : ∀ a1 a2 c : PowerSeries ℤ,
      a1 = enumerator n true →
      a2 = enumerator n false →
      c = ehrhart n →
      a1 = (1 - PowerSeries.X) ^ (n + 1) * c ∧ a2 = (1 - PowerSeries.X) ^ (n + 1) * c := by
    rintro _ _ _ rfl rfl rfl
    exact hmain n hn
  apply h1
  · exact enum_eq_helper true _ (pointsTo_eq_helper _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
  · exact enum_eq_helper false _ (pointsTo_eq_helper _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
  · rfl

/-! ### Edge helpers and basic properties for `2 ≤ n` -/

def xEdge {n : ℕ} (j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) : Edge n :=
  .inl ⟨j - 1, by omega⟩

def yEdge {n : ℕ} (j : ℕ) (h : j < n) : Edge n :=
  .inr ⟨j, h⟩

lemma xEdge_congr {n j k : ℕ} (h1 : 1 ≤ j) (h2 : j < n) (hk1 : 1 ≤ k) (hk2 : k < n) (h : j = k) :
    xEdge (n := n) j h1 h2 = xEdge (n := n) k hk1 hk2 := by
  subst h; rfl

lemma yEdge_congr {n j k : ℕ} (h1 : j < n) (h2 : k < n) (h : j = k) :
    yEdge (n := n) j h1 = yEdge (n := n) k h2 := by
  subst h; rfl

@[simp] lemma tail_xEdge {n j : ℕ} (h1 : 1 ≤ j) (h2 : j < n) :
    tail (xEdge (n := n) j h1 h2) = j := by
  simp [xEdge, tail]; omega

@[simp] lemma head_xEdge {n j : ℕ} (h1 : 1 ≤ j) (h2 : j < n) :
    head (xEdge (n := n) j h1 h2) = j + 1 := by
  simp [xEdge, head]; omega

@[simp] lemma tail_yEdge {n j : ℕ} (h : j < n) :
    tail (yEdge (n := n) j h) = max 1 j := rfl

@[simp] lemma head_yEdge {n j : ℕ} (h : j < n) :
    head (yEdge (n := n) j h) = min n (j + 2) := rfl

lemma one_le_tail {n : ℕ} (e : Edge n) : 1 ≤ tail e := by
  rcases e with i | i <;> simp [tail]

lemma head_le_n {n : ℕ} (e : Edge n) : head e ≤ n := by
  rcases e with i | i
  · simp [head]; omega
  · simp [head]

lemma tail_lt_head {n : ℕ} (hn : 2 ≤ n) (e : Edge n) : tail e < head e := by
  rcases e with i | i
  · simp [tail, head]
  · simp [tail, head]; omega

lemma head_ne_one {n : ℕ} (hn : 2 ≤ n) (e : Edge n) : head e ≠ 1 := by
  have h1 := one_le_tail e
  have h2 := tail_lt_head hn e
  omega

lemma tail_lt_n {n : ℕ} (hn : 2 ≤ n) (e : Edge n) : tail e < n := by
  have h1 := tail_lt_head hn e
  have h2 := head_le_n e
  omega

/-- Value helpers on arbitrary `f : Edge n → ℕ`. -/
def xVal {n : ℕ} (f : Edge n → ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j < n then f (xEdge j h.1 h.2) else 0

def yVal {n : ℕ} (f : Edge n → ℕ) (j : ℕ) : ℕ :=
  if h : j < n then f (yEdge j h) else 0

lemma xVal_eq {n : ℕ} (f : Edge n → ℕ) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) :
    xVal f j = f (xEdge j h1 h2) := by
  simp [xVal, h1, h2]

lemma yVal_eq {n : ℕ} (f : Edge n → ℕ) (j : ℕ) (h : j < n) :
    yVal f j = f (yEdge j h) := by
  simp [yVal, h]

lemma xAt_eq_xVal {n : ℕ} (f : ShiftedFlow n) (j : ℕ) :
    xAt f j = (xVal f.val j : ℤ) := by
  unfold xAt xVal xEdge
  by_cases h : 1 ≤ j ∧ j < n
  · have h' : 0 < j ∧ j < n := ⟨by omega, h.2⟩
    simp [h, h']
  · have h' : ¬ (0 < j ∧ j < n) := by omega
    simp [h, h']

lemma yAt_eq_yVal {n : ℕ} (f : ShiftedFlow n) (j : ℕ) :
    yAt f j = (yVal f.val j : ℤ) := by
  unfold yAt yVal yEdge
  by_cases h : j < n <;> simp [h]

/-! ### Sum evaluations over incoming and outgoing edges at each vertex -/

lemma sum_head_eq_one {n : ℕ} (hn : 2 ≤ n) (f : Edge n → ℕ) :
    (∑ e : Edge n, if head e = 1 then (f e : ℤ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [head_ne_one hn e]

lemma sum_tail_eq_one {n : ℕ} (hn : 2 ≤ n) (f : Edge n → ℕ) :
    (∑ e : Edge n, if tail e = 1 then (f e : ℤ) else 0) =
      (xVal f 1 : ℤ) + (yVal f 0 : ℤ) + (yVal f 1 : ℤ) := by
  rw [Fintype.sum_sum_type]
  have hL : (∑ i : Fin (n - 1), if tail (.inl i) = 1 then (f (.inl i) : ℤ) else 0) =
      (xVal f 1 : ℤ) := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [xVal, xEdge, tail]
      omega
    · intro b _ hb
      have : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
      simp [tail]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ i : Fin n, if tail (.inr i) = 1 then (f (.inr i) : ℤ) else 0) =
      (yVal f 0 : ℤ) + (yVal f 1 : ℤ) := by
    have hsub : (Finset.univ : Finset (Fin n)).filter (fun i => tail (n := n) (.inr i) = 1) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, tail]
      have hi := i.isLt
      omega
    rw [← Finset.sum_filter, hsub, Finset.sum_pair]
    · simp [yVal, yEdge, show (0 : ℕ) < n by omega, show (1 : ℕ) < n by omega]
    · intro h; simp [Fin.ext_iff] at h
  rw [hL, hR]; ring

lemma sum_tail_eq_inner {n v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) (f : Edge n → ℕ) :
    (∑ e : Edge n, if tail e = v then (f e : ℤ) else 0) =
      (xVal f v : ℤ) + (yVal f v : ℤ) := by
  rw [Fintype.sum_sum_type]
  have hL : (∑ i : Fin (n - 1), if tail (.inl i) = v then (f (.inl i) : ℤ) else 0) =
      (xVal f v : ℤ) := by
    rw [Finset.sum_eq_single ⟨v - 1, by omega⟩]
    · have h1 : 1 ≤ v := by omega
      simp [xVal, xEdge, tail, h1, hv2]
    · intro b _ hb
      have : b.val ≠ v - 1 := fun h => hb (Fin.ext h)
      simp [tail]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ i : Fin n, if tail (.inr i) = v then (f (.inr i) : ℤ) else 0) =
      (yVal f v : ℤ) := by
    rw [Finset.sum_eq_single ⟨v, hv2⟩]
    · simp [yVal, yEdge, tail, hv2]; omega
    · intro b _ hb
      have : b.val ≠ v := fun h => hb (Fin.ext h)
      simp [tail]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

lemma sum_head_eq_inner {n v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) (f : Edge n → ℕ) :
    (∑ e : Edge n, if head e = v then (f e : ℤ) else 0) =
      (xVal f (v - 1) : ℤ) + (yVal f (v - 2) : ℤ) := by
  rw [Fintype.sum_sum_type]
  have hL : (∑ i : Fin (n - 1), if head (.inl i) = v then (f (.inl i) : ℤ) else 0) =
      (xVal f (v - 1) : ℤ) := by
    rw [Finset.sum_eq_single ⟨v - 2, by omega⟩]
    · have h1 : 1 ≤ v - 1 := by omega
      have h2 : v - 1 < n := by omega
      have hsub : v - 1 - 1 = v - 2 := by omega
      have hhd : head (n := n) (.inl ⟨v - 2, by omega⟩) = v := by simp [head]; omega
      rw [if_pos hhd, xVal_eq f (v - 1) h1 h2]
      simp only [xEdge, hsub]
    · intro b _ hb
      have : b.val ≠ v - 2 := fun h => hb (Fin.ext h)
      simp [head]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ i : Fin n, if head (.inr i) = v then (f (.inr i) : ℤ) else 0) =
      (yVal f (v - 2) : ℤ) := by
    rw [Finset.sum_eq_single ⟨v - 2, by omega⟩]
    · have hhd : head (n := n) (.inr ⟨v - 2, by omega⟩) = v := by simp [head]; omega
      rw [if_pos hhd, yVal_eq f (v - 2) (by omega)]
      rfl
    · intro b _ hb
      have : b.val ≠ v - 2 := fun h => hb (Fin.ext h)
      simp [head]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

lemma sum_tail_eq_n {n : ℕ} (hn : 2 ≤ n) (f : Edge n → ℕ) :
    (∑ e : Edge n, if tail e = n then (f e : ℤ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  have := tail_lt_n hn e
  simp [Nat.ne_of_lt this]

lemma sum_head_eq_n {n : ℕ} (hn : 2 ≤ n) (f : Edge n → ℕ) :
    (∑ e : Edge n, if head e = n then (f e : ℤ) else 0) =
      (xVal f (n - 1) : ℤ) + (yVal f (n - 2) : ℤ) + (yVal f (n - 1) : ℤ) := by
  rw [Fintype.sum_sum_type]
  have hL : (∑ i : Fin (n - 1), if head (.inl i) = n then (f (.inl i) : ℤ) else 0) =
      (xVal f (n - 1) : ℤ) := by
    rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
    · have h1 : 1 ≤ n - 1 := by omega
      have h2 : n - 1 < n := by omega
      have hsub : n - 1 - 1 = n - 2 := by omega
      have hhd : head (n := n) (.inl ⟨n - 2, by omega⟩) = n := by simp [head]; omega
      rw [if_pos hhd, xVal_eq f (n - 1) h1 h2]
      simp only [xEdge, hsub]
    · intro b _ hb
      have : b.val ≠ n - 2 := fun h => hb (Fin.ext h)
      simp [head]; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ i : Fin n, if head (.inr i) = n then (f (.inr i) : ℤ) else 0) =
      (yVal f (n - 2) : ℤ) + (yVal f (n - 1) : ℤ) := by
    have hsub : (Finset.univ : Finset (Fin n)).filter (fun i => head (n := n) (.inr i) = n) =
        {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext i
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, head]
      have hi := i.isLt
      omega
    rw [← Finset.sum_filter, hsub, Finset.sum_pair]
    · rw [yVal_eq f (n - 2) (by omega), yVal_eq f (n - 1) (by omega)]
      rfl
    · intro h; simp [Fin.ext_iff] at h; omega
  rw [hL, hR]; ring

/-! ### Explicit `ℕ` flow equations and cut bounds (`Finite` instances) -/

lemma unitFlow_v1 {n t : ℕ} (hn : 2 ≤ n) (f : Flow n (unitSupply n t)) :
    xVal f.val 1 + yVal f.val 0 + yVal f.val 1 = t := by
  have hv := f.prop ⟨0, by omega⟩
  simp only [Nat.zero_add, sum_head_eq_one hn, sum_tail_eq_one hn, unitSupply, ite_true] at hv
  omega

lemma unitFlow_inner {n t v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) (f : Flow n (unitSupply n t)) :
    xVal f.val (v - 1) + yVal f.val (v - 2) = xVal f.val v + yVal f.val v := by
  have hv := f.prop ⟨v - 1, by omega⟩
  have hsub : v - 1 + 1 = v := by omega
  rw [hsub, sum_head_eq_inner hv1 hv2, sum_tail_eq_inner hv1 hv2] at hv
  simp only [unitSupply] at hv
  have h1 : v ≠ 1 := by omega
  have h2 : v ≠ n := by omega
  simp only [h1, h2, ite_false] at hv
  omega

lemma unitFlow_vn {n t : ℕ} (hn : 2 ≤ n) (f : Flow n (unitSupply n t)) :
    xVal f.val (n - 1) + yVal f.val (n - 2) + yVal f.val (n - 1) = t := by
  have hv := f.prop ⟨n - 1, by omega⟩
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub, sum_head_eq_n hn, sum_tail_eq_n hn] at hv
  simp only [unitSupply] at hv
  have h1 : n ≠ 1 := by omega
  simp only [h1, ite_false, ite_true] at hv
  omega

lemma unitFlow_cut_raw {n t : ℕ} (f : Edge n → ℕ)
    (h1 : xVal f 1 + yVal f 0 + yVal f 1 = t)
    (hinner : ∀ v, 2 ≤ v → v < n → xVal f (v - 1) + yVal f (v - 2) = xVal f v + yVal f v) :
    ∀ k, 1 ≤ k → k < n → xVal f k + yVal f (k - 1) + yVal f k = t := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ m ih =>
    intro _ hm2
    by_cases hm0 : m = 0
    · subst hm0; exact h1
    · have hstep := hinner (m + 1) (by omega) hm2
      have hprev := ih (by omega) (by omega)
      have hm1 : m + 1 - 1 = m := by omega
      have hm2' : m + 1 - 2 = m - 1 := by omega
      rw [hm1, hm2'] at hstep
      rw [hm1]
      omega

def mkUnitFlow {n t : ℕ} (hn : 2 ≤ n) (f : Edge n → ℕ)
    (h1 : xVal f 1 + yVal f 0 + yVal f 1 = t)
    (hinner : ∀ v, 2 ≤ v → v < n → xVal f (v - 1) + yVal f (v - 2) = xVal f v + yVal f v) :
    Flow n (unitSupply n t) := by
  refine ⟨f, fun v => ?_⟩
  by_cases hv0 : v.val = 0
  · simp only [hv0, Nat.zero_add, sum_head_eq_one hn, sum_tail_eq_one hn, unitSupply, ite_true]
    omega
  · by_cases hvn : v.val + 1 = n
    · rw [hvn, sum_head_eq_n hn, sum_tail_eq_n hn]
      simp only [unitSupply]
      have hn1 : n ≠ 1 := by omega
      simp only [hn1, ite_false, ite_true]
      have hlast := unitFlow_cut_raw f h1 hinner (n - 1) (by omega) (by omega)
      have hn2 : n - 1 - 1 = n - 2 := by omega
      rw [hn2] at hlast
      omega
    · have hge : 2 ≤ v.val + 1 := by omega
      have hlt : v.val + 1 < n := by omega
      rw [sum_head_eq_inner hge hlt, sum_tail_eq_inner hge hlt]
      simp only [unitSupply]
      have hne1 : v.val + 1 ≠ 1 := by omega
      simp only [hne1, hvn, ite_false]
      have hi := hinner (v.val + 1) hge hlt
      omega

lemma unitFlow_cut {n t : ℕ} (hn : 2 ≤ n) (f : Flow n (unitSupply n t)) :
    ∀ k, 1 ≤ k → k < n → xVal f.val k + yVal f.val (k - 1) + yVal f.val k = t :=
  unitFlow_cut_raw f.val (unitFlow_v1 hn f) (fun _ hv1 hv2 => unitFlow_inner hv1 hv2 f)

lemma unitFlow_le {n t : ℕ} (hn : 2 ≤ n) (f : Flow n (unitSupply n t)) (e : Edge n) :
    f.val e ≤ t := by
  rcases e with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hc := unitFlow_cut hn f (j + 1) (by omega) (by omega)
    rw [xVal_eq f.val (j + 1) (by omega) (by omega)] at hc
    have : xEdge (n := n) (j + 1) (by omega) (by omega) = .inl ⟨j, hj⟩ := by simp [xEdge]
    rw [this] at hc; omega
  · by_cases hj0 : j = 0
    · subst hj0
      have hc := unitFlow_v1 hn f
      rw [yVal_eq f.val 0 (by omega)] at hc
      have : yEdge (n := n) 0 (by omega) = .inr ⟨0, hj⟩ := rfl
      rw [this] at hc; omega
    · have hc := unitFlow_cut hn f j (by omega) hj
      rw [yVal_eq f.val j hj] at hc
      have : yEdge (n := n) j hj = .inr ⟨j, hj⟩ := rfl
      rw [this] at hc; omega

lemma shiftedFlow_v1 {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    xVal f.val 1 = 0 ∧ yVal f.val 0 = 0 ∧ yVal f.val 1 = 0 := by
  have hv := f.prop ⟨0, by omega⟩
  simp only [Nat.zero_add, sum_head_eq_one hn, sum_tail_eq_one hn, shiftedSupply] at hv
  have h1n : (1 : ℕ) ≠ n := by omega
  simp only [h1n, ite_false, ite_true] at hv
  omega

lemma shiftedFlow_inner {n v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) (f : ShiftedFlow n) :
    xVal f.val (v - 1) + yVal f.val (v - 2) + 1 = xVal f.val v + yVal f.val v := by
  have hv := f.prop ⟨v - 1, by omega⟩
  have hsub : v - 1 + 1 = v := by omega
  rw [hsub, sum_head_eq_inner hv1 hv2, sum_tail_eq_inner hv1 hv2] at hv
  simp only [shiftedSupply] at hv
  have h1 : v ≠ 1 := by omega
  have h2 : v ≠ n := by omega
  simp only [h1, h2, ite_false] at hv
  omega

lemma shiftedFlow_vn {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    xVal f.val (n - 1) + yVal f.val (n - 2) + yVal f.val (n - 1) = n - 2 := by
  have hv := f.prop ⟨n - 1, by omega⟩
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub, sum_head_eq_n hn, sum_tail_eq_n hn] at hv
  simp only [shiftedSupply, ite_true] at hv
  omega

lemma shiftedFlow_cut_raw {n : ℕ} (f : Edge n → ℕ)
    (hx1 : xVal f 1 = 0) (hy0 : yVal f 0 = 0) (hy1 : yVal f 1 = 0)
    (hinner : ∀ v, 2 ≤ v → v < n →
      xVal f (v - 1) + yVal f (v - 2) + 1 = xVal f v + yVal f v) :
    ∀ k, 1 ≤ k → k < n → xVal f k + yVal f (k - 1) + yVal f k = k - 1 := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ m ih =>
    intro _ hm2
    by_cases hm0 : m = 0
    · subst hm0; simp [hx1, hy0, hy1]
    · have hstep := hinner (m + 1) (by omega) hm2
      have hprev := ih (by omega) (by omega)
      have hm1 : m + 1 - 1 = m := by omega
      have hm2' : m + 1 - 2 = m - 1 := by omega
      rw [hm1, hm2'] at hstep
      rw [hm1]
      omega

lemma shiftedFlow_cut {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    ∀ k, 1 ≤ k → k < n → xVal f.val k + yVal f.val (k - 1) + yVal f.val k = k - 1 := by
  obtain ⟨hx1, hy0, hy1⟩ := shiftedFlow_v1 hn f
  exact shiftedFlow_cut_raw f.val hx1 hy0 hy1 (fun _ hv1 hv2 => shiftedFlow_inner hv1 hv2 f)

def mkShiftedFlow {n : ℕ} (hn : 2 ≤ n) (f : Edge n → ℕ)
    (hx1 : xVal f 1 = 0) (hy0 : yVal f 0 = 0) (hy1 : yVal f 1 = 0)
    (hinner : ∀ v, 2 ≤ v → v < n →
      xVal f (v - 1) + yVal f (v - 2) + 1 = xVal f v + yVal f v) :
    ShiftedFlow n := by
  refine ⟨f, fun v => ?_⟩
  by_cases hv0 : v.val = 0
  · simp only [hv0, Nat.zero_add, sum_head_eq_one hn, sum_tail_eq_one hn, shiftedSupply]
    have h1n : (1 : ℕ) ≠ n := by omega
    simp only [h1n, ite_false, ite_true, hx1, hy0, hy1]
    norm_num
  · by_cases hvn : v.val + 1 = n
    · rw [hvn, sum_head_eq_n hn, sum_tail_eq_n hn]
      simp only [shiftedSupply, ite_true]
      have hlast := shiftedFlow_cut_raw f hx1 hy0 hy1 hinner (n - 1) (by omega) (by omega)
      have hn2 : n - 1 - 1 = n - 2 := by omega
      rw [hn2] at hlast
      omega
    · have hge : 2 ≤ v.val + 1 := by omega
      have hlt : v.val + 1 < n := by omega
      rw [sum_head_eq_inner hge hlt, sum_tail_eq_inner hge hlt]
      simp only [shiftedSupply]
      have hne1 : v.val + 1 ≠ 1 := by omega
      simp only [hne1, hvn, ite_false]
      have hi := hinner (v.val + 1) hge hlt
      omega

lemma shiftedFlow_le {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (e : Edge n) :
    f.val e ≤ n := by
  rcases e with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hc := shiftedFlow_cut hn f (j + 1) (by omega) (by omega)
    rw [xVal_eq f.val (j + 1) (by omega) (by omega)] at hc
    have : xEdge (n := n) (j + 1) (by omega) (by omega) = .inl ⟨j, hj⟩ := by simp [xEdge]
    rw [this] at hc; omega
  · by_cases hj0 : j = 0
    · subst hj0
      have h1 := (shiftedFlow_v1 hn f).2.1
      rw [yVal_eq f.val 0 (by omega)] at h1
      have : yEdge (n := n) 0 (by omega) = .inr ⟨0, hj⟩ := rfl
      rw [this] at h1; omega
    · have hc := shiftedFlow_cut hn f j (by omega) hj
      rw [yVal_eq f.val j hj] at hc
      have : yEdge (n := n) j hj = .inr ⟨j, hj⟩ := rfl
      rw [this] at hc; omega

lemma finiteUnitFlow {n t : ℕ} (hn : 2 ≤ n) : Finite (Flow n (unitSupply n t)) :=
  Finite.of_injective
    (fun (f : Flow n (unitSupply n t)) (e : Edge n) =>
      (⟨f.val e, Nat.lt_succ_of_le (unitFlow_le hn f e)⟩ : Fin (t + 1)))
    (fun _ _ h => Subtype.ext (funext fun e => Fin.mk.inj (congrFun h e)))

lemma finiteShiftedFlow {n : ℕ} (hn : 2 ≤ n) : Finite (ShiftedFlow n) :=
  Finite.of_injective
    (fun (f : ShiftedFlow n) (e : Edge n) =>
      (⟨f.val e, Nat.lt_succ_of_le (shiftedFlow_le hn f e)⟩ : Fin (n + 1)))
    (fun _ _ h => Subtype.ext (funext fun e => Fin.mk.inj (congrFun h e)))

/-! ### Edge classification helpers -/

def isY {n : ℕ} : Edge n → Bool
  | .inl _ => false
  | .inr _ => true

def isX {n : ℕ} : Edge n → Bool
  | .inl _ => true
  | .inr _ => false

@[simp] lemma isY_xEdge {n j : ℕ} (h1 : 1 ≤ j) (h2 : j < n) :
    isY (xEdge (n := n) j h1 h2) = false := rfl

@[simp] lemma isY_yEdge {n j : ℕ} (h : j < n) :
    isY (yEdge (n := n) j h) = true := rfl

@[simp] lemma isX_xEdge {n j : ℕ} (h1 : 1 ≤ j) (h2 : j < n) :
    isX (xEdge (n := n) j h1 h2) = true := rfl

@[simp] lemma isX_yEdge {n j : ℕ} (h : j < n) :
    isX (yEdge (n := n) j h) = false := rfl

lemma edge_of_head_inner {n v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) {e : Edge n} (he : head e = v) :
    (e = xEdge (v - 1) (by omega) (by omega) ∧ isY e = false) ∨
    (e = yEdge (v - 2) (by omega) ∧ isY e = true) := by
  rcases e with ⟨i, hi⟩ | ⟨i, hi⟩
  · left
    simp only [head] at he
    refine ⟨?_, rfl⟩
    simp only [xEdge]; congr 1; apply Fin.ext; dsimp only; omega
  · right
    simp only [head] at he
    refine ⟨?_, rfl⟩
    simp only [yEdge]; congr 1; apply Fin.ext; dsimp only; omega

lemma edge_of_tail_inner {n v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) {e : Edge n} (he : tail e = v) :
    (e = xEdge v (by omega) hv2 ∧ isX e = true) ∨
    (e = yEdge v hv2 ∧ isX e = false) := by
  rcases e with ⟨i, hi⟩ | ⟨i, hi⟩
  · left
    simp only [tail] at he
    refine ⟨?_, rfl⟩
    simp only [xEdge]; congr 1; apply Fin.ext; dsimp only; omega
  · right
    simp only [tail] at he
    refine ⟨?_, rfl⟩
    simp only [yEdge]; congr 1; apply Fin.ext; dsimp only; omega

lemma eq_of_head_eq_isY_eq {n v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) {e₁ e₂ : Edge n}
    (h1 : head e₁ = v) (h2 : head e₂ = v) (hy : isY e₁ = isY e₂) : e₁ = e₂ := by
  rcases edge_of_head_inner hv1 hv2 h1 with ⟨he1, hy1⟩ | ⟨he1, hy1⟩ <;>
  rcases edge_of_head_inner hv1 hv2 h2 with ⟨he2, hy2⟩ | ⟨he2, hy2⟩
  · rw [he1, he2]
  · rw [hy1, hy2] at hy; contradiction
  · rw [hy1, hy2] at hy; contradiction
  · rw [he1, he2]

lemma eq_of_tail_eq_isX_eq {n v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) {e₁ e₂ : Edge n}
    (h1 : tail e₁ = v) (h2 : tail e₂ = v) (hx : isX e₁ = isX e₂) : e₁ = e₂ := by
  rcases edge_of_tail_inner hv1 hv2 h1 with ⟨he1, hx1⟩ | ⟨he1, hx1⟩ <;>
  rcases edge_of_tail_inner hv1 hv2 h2 with ⟨he2, hx2⟩ | ⟨he2, hx2⟩
  · rw [he1, he2]
  · rw [hx1, hx2] at hx; contradiction
  · rw [hx1, hx2] at hx; contradiction
  · rw [he1, he2]

lemma edge_of_tail_one {n : ℕ} (hn : 2 ≤ n) {e : Edge n} (he : tail e = 1) :
    e = xEdge 1 (by omega) (by omega) ∨
    e = yEdge 0 (by omega) ∨
    e = yEdge 1 (by omega) := by
  rcases e with ⟨i, hi⟩ | ⟨i, hi⟩
  · left; simp only [tail] at he; simp only [xEdge]; congr 1; apply Fin.ext; dsimp only; omega
  · simp only [tail] at he
    by_cases h0 : i = 0
    · right; left; simp only [yEdge]; congr 1; apply Fin.ext; dsimp only; omega
    · right; right; simp only [yEdge]; congr 1; apply Fin.ext; dsimp only; omega

lemma edge_of_head_n {n : ℕ} (hn : 2 ≤ n) {e : Edge n} (he : head e = n) :
    e = xEdge (n - 1) (by omega) (by omega) ∨
    e = yEdge (n - 2) (by omega) ∨
    e = yEdge (n - 1) (by omega) := by
  rcases e with ⟨i, hi⟩ | ⟨i, hi⟩
  · left; simp only [head] at he; simp only [xEdge]; congr 1; apply Fin.ext; dsimp only; omega
  · simp only [head] at he
    by_cases h2 : i = n - 2
    · right; left; simp only [yEdge]; congr 1; apply Fin.ext; dsimp only; omega
    · right; right; simp only [yEdge]; congr 1; apply Fin.ext; dsimp only; omega

/-! ### Valid paths and routes -/

inductive ValidPath {n : ℕ} : ℕ → ℕ → List (Edge n) → Prop
  | nil (u : ℕ) : ValidPath u u []
  | cons {u w v : ℕ} (e : Edge n) {es : List (Edge n)} :
      tail e = u → head e = w → ValidPath w v es → ValidPath u v (e :: es)

lemma ValidPath.le {n u v : ℕ} (hn : 2 ≤ n) {p : List (Edge n)} (hp : ValidPath u v p) :
    u ≤ v := by
  induction hp with
  | nil _ => exact le_rfl
  | cons e ht hh _ ih =>
    have := tail_lt_head hn e
    omega

lemma ValidPath.nil_of_eq {n u : ℕ} (hn : 2 ≤ n) {p : List (Edge n)} (hp : ValidPath u u p) :
    p = [] := by
  cases hp with
  | nil _ => rfl
  | cons e ht hh hp' =>
    have h1 := tail_lt_head hn e
    have h2 := hp'.le hn
    omega

lemma ValidPath.append {n u w v : ℕ} {p q : List (Edge n)}
    (hp : ValidPath u w p) (hq : ValidPath w v q) : ValidPath u v (p ++ q) := by
  induction hp with
  | nil _ => exact hq
  | cons e ht hh _ ih => exact .cons e ht hh (ih hq)

lemma ValidPath.snoc {n u w v : ℕ} {p : List (Edge n)} {e : Edge n}
    (hp : ValidPath u w p) (ht : tail e = w) (hh : head e = v) : ValidPath u v (p ++ [e]) :=
  hp.append (.cons e ht hh (.nil v))

lemma ValidPath.length_le {n u v : ℕ} (hn : 2 ≤ n) {p : List (Edge n)} (hp : ValidPath u v p) :
    p.length ≤ v - u := by
  induction hp with
  | nil _ => simp
  | cons e ht hh hp' ih =>
    have hlt := tail_lt_head hn e
    have hle := hp'.le hn
    simp only [List.length_cons]
    omega

lemma ValidPath.mem_bounds {n u v : ℕ} (hn : 2 ≤ n) {p : List (Edge n)} (hp : ValidPath u v p)
    {e : Edge n} (he : e ∈ p) : u ≤ tail e ∧ head e ≤ v := by
  induction hp with
  | nil _ => cases he
  | cons e' ht hh hp' ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨le_of_eq ht.symm, by rw [hh]; exact hp'.le hn⟩
    · obtain ⟨h1, h2⟩ := ih hmem
      have hlt := tail_lt_head hn e'
      omega

lemma ValidPath.nodup {n u v : ℕ} (hn : 2 ≤ n) {p : List (Edge n)} (hp : ValidPath u v p) :
    p.Nodup := by
  induction hp with
  | nil _ => exact List.nodup_nil
  | cons e ht hh hp' ih =>
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih⟩
    have h1 := (hp'.mem_bounds hn hmem).1
    have h2 := tail_lt_head hn e
    omega

lemma ValidPath.of_prefix_append {n u w v : ℕ} {p q : List (Edge n)}
    (hpq : ValidPath u v (p ++ q)) (hp : ValidPath u w p) : ValidPath w v q := by
  induction hp generalizing v with
  | nil _ => simpa using hpq
  | cons e ht hh _ ih =>
    cases hpq with
    | cons _ _ hh2 hpq' =>
      rw [← hh2, hh] at hpq'
      exact ih hpq'

lemma ValidPath.exists_last_of_ne_nil {n u v : ℕ} {p : List (Edge n)}
    (hp : ValidPath u v p) (hne : p ≠ []) :
    ∃ p' e, p = p' ++ [e] ∧ ValidPath u (tail e) p' ∧ head e = v := by
  induction hp with
  | nil _ => exact absurd rfl hne
  | @cons u' w v' e es ht hh hp' ih =>
    cases es with
    | nil =>
      cases hp'
      exact ⟨[], e, rfl, ht ▸ .nil _, hh⟩
    | cons e₂ es₂ =>
      obtain ⟨p', el, heq, hp1, hh1⟩ := ih (List.cons_ne_nil _ _)
      refine ⟨e :: p', el, by simp [heq], .cons e ht hh hp1, hh1⟩

lemma ValidPath.exists_last {n u v : ℕ} {p : List (Edge n)}
    (hp : ValidPath u v p) (huv : u < v) :
    ∃ p' e, p = p' ++ [e] ∧ ValidPath u (tail e) p' ∧ head e = v :=
  hp.exists_last_of_ne_nil (by intro h0; subst h0; cases hp; omega)

lemma ValidPath.of_snoc {n u v : ℕ} {p : List (Edge n)} {e : Edge n}
    (hp : ValidPath u v (p ++ [e])) : ValidPath u (tail e) p ∧ head e = v := by
  induction p generalizing u with
  | nil =>
    cases hp with
    | cons _ ht hh hp' =>
      cases hp'
      exact ⟨ht ▸ .nil _, hh⟩
  | cons e₁ es ih =>
    cases hp with
    | cons _ ht hh hp' =>
      obtain ⟨hp1, hh1⟩ := ih hp'
      exact ⟨.cons e₁ ht hh hp1, hh1⟩

lemma ValidPath.of_append_suffix {n u w v : ℕ} {p q : List (Edge n)}
    (hpq : ValidPath u v (p ++ q)) (hq : ValidPath w v q) : ValidPath u w p := by
  induction p generalizing u with
  | nil =>
    cases hpq with
    | nil _ =>
      cases hq
      exact .nil _
    | cons e ht hh hp' =>
      cases hq with
      | cons _ ht2 _ _ =>
        rw [← ht, ht2]; exact .nil _
  | cons e es ih =>
    cases hpq with
    | cons _ ht hh hp' =>
      exact .cons e ht hh (ih hp')

lemma ValidPath.target_unique {n u v₁ v₂ : ℕ} {p : List (Edge n)}
    (h1 : ValidPath u v₁ p) (h2 : ValidPath u v₂ p) : v₁ = v₂ := by
  induction h1 generalizing v₂ with
  | nil _ => cases h2; rfl
  | cons _ _ hh1 _ ih =>
    cases h2 with
    | cons _ _ hh2 h2' =>
      rw [← hh2, hh1] at h2'
      exact ih h2'

lemma ValidPath.split_unique {n u w v : ℕ} (hn : 2 ≤ n) {p₁ s₁ p₂ s₂ : List (Edge n)}
    (heq : p₁ ++ s₁ = p₂ ++ s₂)
    (hp1 : ValidPath u w p₁) (hs1 : ValidPath w v s₁)
    (hp2 : ValidPath u w p₂) : p₁ = p₂ ∧ s₁ = s₂ := by
  rcases List.append_eq_append_iff.mp heq with ⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩
  · have hr : ValidPath w w r := hp2.of_prefix_append hp1
    have hr0 : r = [] := hr.nil_of_eq hn
    subst hr0; simp
  · have hr : ValidPath w w r := hp1.of_prefix_append hp2
    have hr0 : r = [] := hr.nil_of_eq hn
    subst hr0; simp

lemma ValidPath.mem_split {n u v : ℕ} {p : List (Edge n)} (hp : ValidPath u v p)
    {e : Edge n} (he : e ∈ p) :
    ∃ p₁ p₂, p = p₁ ++ e :: p₂ ∧ ValidPath u (tail e) p₁ ∧ ValidPath (head e) v p₂ := by
  induction hp with
  | nil _ => cases he
  | cons e' ht hh hp' ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨[], _, rfl, ht ▸ .nil _, hh ▸ hp'⟩
    · obtain ⟨p₁, p₂, rfl, h1, h2⟩ := ih hmem
      exact ⟨e' :: p₁, p₂, rfl, .cons e' ht hh h1, h2⟩

/-! ### Lexicographic order on `List Bool` and Sandwich Lemma -/

def lexLtB : List Bool → List Bool → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLtB as bs else !a && b

def lexLeB (a b : List Bool) : Bool := (a == b) || lexLtB a b

lemma lexLtB_irrefl (a : List Bool) : lexLtB a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lexLtB, ih]

lemma lexLtB_asymm {a b : List Bool} (h : lexLtB a b = true) : lexLtB b a = false := by
  induction a generalizing b with
  | nil => cases b <;> simp [lexLtB] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLtB] at h
    | cons y ys =>
      simp only [lexLtB] at h ⊢
      by_cases hxy : x = y
      · subst hxy; simp only [ite_true] at h ⊢; exact ih h
      · have hyx : y ≠ x := Ne.symm hxy
        simp only [hxy, hyx, ite_false] at h ⊢
        cases x <;> cases y <;> simp at h ⊢

lemma lexLtB_trans {a b c : List Bool} (h1 : lexLtB a b = true) (h2 : lexLtB b c = true) :
    lexLtB a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLtB] at h1
    | cons _ _ =>
      cases c with
      | nil => simp [lexLtB] at h2
      | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLtB] at h1
    | cons y ys =>
      cases c with
      | nil => simp [lexLtB] at h2
      | cons z zs =>
        simp only [lexLtB] at h1 h2 ⊢
        by_cases hxy : x = y
        · subst hxy; simp only [ite_true] at h1
          by_cases hxz : x = z
          · subst hxz; simp only [ite_true] at h2 ⊢; exact ih h1 h2
          · simp only [hxz, ite_false] at h2 ⊢; exact h2
        · simp only [hxy, ite_false] at h1
          cases x <;> cases y <;> simp at h1
          -- Now x = false, y = true
          cases z
          · simp at h2
          · simp

lemma lexLtB_trichotomy (a b : List Bool) :
    lexLtB a b = true ∨ a = b ∨ lexLtB b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => right; left; rfl
    | cons _ _ => left; rfl
  | cons x xs ih =>
    cases b with
    | nil => right; right; rfl
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        rcases ih ys with h | rfl | h
        · left; simp [lexLtB, h]
        · right; left; rfl
        · right; right; simp [lexLtB, h]
      · cases x <;> cases y
        · exact absurd rfl hxy
        · left; simp [lexLtB]
        · right; right; simp [lexLtB]
        · exact absurd rfl hxy

lemma lexLeB_iff {a b : List Bool} : lexLeB a b = true ↔ a = b ∨ lexLtB a b = true := by
  simp [lexLeB]

lemma lexLeB_refl (a : List Bool) : lexLeB a a = true := by
  simp [lexLeB]

lemma lexLeB_antisymm {a b : List Bool} (h1 : lexLeB a b = true) (h2 : lexLeB b a = true) :
    a = b := by
  rw [lexLeB_iff] at h1 h2
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · rw [lexLtB_asymm h1] at h2; contradiction

lemma lexLeB_trans {a b c : List Bool} (h1 : lexLeB a b = true) (h2 : lexLeB b c = true) :
    lexLeB a c = true := by
  rw [lexLeB_iff] at h1 h2 ⊢
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (lexLtB_trans h1 h2)

lemma lexLeB_total (a b : List Bool) : lexLeB a b = true ∨ lexLeB b a = true := by
  rcases lexLtB_trichotomy a b with h | rfl | h
  · left; exact lexLeB_iff.mpr (Or.inr h)
  · left; exact lexLeB_refl a
  · right; exact lexLeB_iff.mpr (Or.inr h)

lemma lexLeB_sandwich {pref a x c : List Bool}
    (h1 : lexLeB (pref ++ a) x = true) (h2 : lexLeB x (pref ++ c) = true) :
    ∃ y, x = pref ++ y ∧ lexLeB a y = true ∧ lexLeB y c = true := by
  induction pref generalizing x with
  | nil => exact ⟨x, rfl, h1, h2⟩
  | cons b bs ih =>
    cases x with
    | nil =>
      rw [lexLeB_iff] at h1
      rcases h1 with h1 | h1 <;> simp [lexLtB] at h1
    | cons d ds =>
      have hbd : d = b := by
        rw [lexLeB_iff] at h1 h2
        cases b <;> cases d
        · rfl
        · rcases h2 with h2 | h2 <;> simp [lexLtB] at h2
        · rcases h1 with h1 | h1 <;> simp [lexLtB] at h1
        · rfl
      subst hbd
      have h1' : lexLeB (bs ++ a) ds = true := by
        rw [lexLeB_iff] at h1 ⊢
        rcases h1 with h1 | h1
        · left; simpa using h1
        · right; simpa [lexLtB] using h1
      have h2' : lexLeB ds (bs ++ c) = true := by
        rw [lexLeB_iff] at h2 ⊢
        rcases h2 with h2 | h2
        · left; simpa using h2
        · right; simpa [lexLtB] using h2
      obtain ⟨y, rfl, hy1, hy2⟩ := ih h1' h2'
      exact ⟨y, rfl, hy1, hy2⟩

lemma lexLtB_append_left (pref a b : List Bool) :
    lexLtB (pref ++ a) (pref ++ b) = lexLtB a b := by
  induction pref with
  | nil => rfl
  | cons x xs ih => simp [lexLtB, ih]

lemma lexLeB_append_left (pref a b : List Bool) :
    lexLeB (pref ++ a) (pref ++ b) = lexLeB a b := by
  have heq : (pref ++ a == pref ++ b) = (a == b) := by
    by_cases h : a = b
    · subst h; simp
    · have h' : pref ++ a ≠ pref ++ b := fun h1 => h (List.append_cancel_left h1)
      simp [h, h']
  simp [lexLeB, heq, lexLtB_append_left]

/-! ### Prefix and suffix keys, injectivity, and path reconstruction -/

def prefKey {n : ℕ} (p : List (Edge n)) : List Bool := (p.map isY).reverse

def suffKey {n : ℕ} (s : List (Edge n)) : List Bool := s.map isX

lemma prefKey_append {n : ℕ} (p q : List (Edge n)) :
    prefKey (p ++ q) = prefKey q ++ prefKey p := by
  simp [prefKey]

lemma prefKey_snoc {n : ℕ} (p : List (Edge n)) (e : Edge n) :
    prefKey (p ++ [e]) = isY e :: prefKey p := by
  simp [prefKey]

lemma suffKey_append {n : ℕ} (p q : List (Edge n)) :
    suffKey (p ++ q) = suffKey p ++ suffKey q := by
  simp [suffKey]

lemma suffKey_cons {n : ℕ} (e : Edge n) (s : List (Edge n)) :
    suffKey (e :: s) = isX e :: suffKey s := rfl

lemma prefKey_inj {n : ℕ} (hn : 2 ≤ n) :
    ∀ v, v < n → ∀ p₁ p₂ : List (Edge n),
      ValidPath 1 v p₁ → ValidPath 1 v p₂ → prefKey p₁ = prefKey p₂ → p₁ = p₂ := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hvn p₁ p₂ h1 h2 hk
    have hv1 : 1 ≤ v := h1.le hn
    by_cases hv : v = 1
    · subst hv; rw [h1.nil_of_eq hn, h2.nil_of_eq hn]
    · have hne1 : p₁ ≠ [] := by intro h0; subst h0; cases h1; omega
      have hne2 : p₂ ≠ [] := by intro h0; subst h0; cases h2; omega
      obtain ⟨q₁, e₁, rfl, hq1, he1⟩ := h1.exists_last_of_ne_nil hne1
      obtain ⟨q₂, e₂, rfl, hq2, he2⟩ := h2.exists_last_of_ne_nil hne2
      rw [prefKey_snoc, prefKey_snoc] at hk
      injection hk with hy hkq
      have hee : e₁ = e₂ := eq_of_head_eq_isY_eq (by omega) hvn he1 he2 hy
      subst hee
      have hlt : tail e₁ < v := by rw [← he1]; exact tail_lt_head hn e₁
      have hqeq : q₁ = q₂ := ih (tail e₁) hlt (by omega) q₁ q₂ hq1 hq2 hkq
      rw [hqeq]

lemma suffKey_inj {n : ℕ} (hn : 2 ≤ n) :
    ∀ k v, n - v = k → 2 ≤ v → v ≤ n → ∀ s₁ s₂ : List (Edge n),
      ValidPath v n s₁ → ValidPath v n s₂ → suffKey s₁ = suffKey s₂ → s₁ = s₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hkv hv2 hvn s₁ s₂ h1 h2 hk
    by_cases hv : v = n
    · subst hv; rw [h1.nil_of_eq hn, h2.nil_of_eq hn]
    · cases h1 with
      | nil _ => omega
      | cons e₁ ht1 hh1 h1' =>
        cases h2 with
        | nil _ => omega
        | cons e₂ ht2 hh2 h2' =>
          rw [suffKey_cons, suffKey_cons] at hk
          injection hk with hx hks
          have hee : e₁ = e₂ := eq_of_tail_eq_isX_eq hv2 (by omega) ht1 ht2 hx
          subst hee
          have hlt := tail_lt_head hn e₁
          have hw : head e₁ ≤ n := head_le_n e₁
          have hseq := ih (n - head e₁) (by omega) (head e₁) rfl (by omega) hw _ _
            (hh1 ▸ h1') (hh2 ▸ h2') hks
          rw [hseq]

/-- Right-to-left suffix reconstruction: if `prefKey p` starts with `prefKey q`,
then `p` ends with `q` (for `ValidPath 1 b p` and `ValidPath a b q` with `b < n`). -/
lemma validPath_suffix_of_prefKey_prefix {n : ℕ} (hn : 2 ≤ n) :
    ∀ q : List (Edge n), ∀ a b : ℕ, b < n → ValidPath a b q →
      ∀ p : List (Edge n), ValidPath 1 b p →
      ∀ rest : List Bool, prefKey p = prefKey q ++ rest →
      ∃ p', p = p' ++ q ∧ ValidPath 1 a p' := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro a b _ hq p hp _ _
    cases hq
    exact ⟨p, by simp, hp⟩
  | append_singleton q' e ih =>
    intro a b hbn hqe p hp rest hk
    obtain ⟨hq', hh⟩ := hqe.of_snoc
    have hb2 : 2 ≤ b := by
      have := one_le_tail e; have := tail_lt_head hn e; omega
    have hpne : p ≠ [] := by
      intro h0; subst h0; cases hp; omega
    obtain ⟨p₁, e', rfl, hp1, hh'⟩ := hp.exists_last_of_ne_nil hpne
    rw [prefKey_snoc, prefKey_snoc, List.cons_append] at hk
    injection hk with hy hkr
    have hee : e' = e := eq_of_head_eq_isY_eq hb2 hbn hh' hh hy
    subst hee
    have hlt : tail e' < n := tail_lt_n hn e'
    obtain ⟨p', rfl, hp'⟩ := ih a (tail e') hlt hq' p₁ hp1 rest hkr
    exact ⟨p', by simp [List.append_assoc], hp'⟩

/-- Left-to-right prefix reconstruction: if `suffKey s` starts with `suffKey q`,
then `s` starts with `q` (for `ValidPath a n s` and `ValidPath a b q` with `2 ≤ a`). -/
lemma validPath_prefix_of_suffKey_prefix {n : ℕ} (hn : 2 ≤ n) :
    ∀ q : List (Edge n), ∀ a b : ℕ, 2 ≤ a → ValidPath a b q →
      ∀ s : List (Edge n), ValidPath a n s →
      ∀ rest : List Bool, suffKey s = suffKey q ++ rest →
      ∃ s', s = q ++ s' ∧ ValidPath b n s' := by
  intro q
  induction q with
  | nil =>
    intro a b _ hq s hs _ _
    cases hq
    exact ⟨s, rfl, hs⟩
  | cons e q' ih =>
    intro a b ha2 hqe s hs rest hk
    cases hqe with
    | cons _ ht hh hq' =>
      have han : a < n := by rw [← ht]; exact tail_lt_n hn e
      cases hs with
      | nil _ => omega
      | cons e' ht' hh' hs' =>
        rw [suffKey_cons, suffKey_cons, List.cons_append] at hk
        injection hk with hx hkr
        have hee : e' = e := eq_of_tail_eq_isX_eq ha2 han ht' ht hx
        subst hee
        have hw2 : 2 ≤ head e' := by have := tail_lt_head hn e'; omega
        obtain ⟨s', rfl, hs''⟩ := ih (head e') b hw2 (hh ▸ hq') _ (hh' ▸ hs') rest hkr
        exact ⟨s', rfl, hs''⟩

/-! ### Routes and Coherence -/

abbrev Route (n : ℕ) := { r : List (Edge n) // ValidPath 1 n r }

lemma finiteRoute {n : ℕ} (hn : 2 ≤ n) : Finite (Route n) :=
  Finite.of_injective
    (fun (r : Route n) (i : Fin n) => r.val[i.val]?)
    (fun r₁ r₂ h => by
      apply Subtype.ext
      have hlen1 : r₁.val.length ≤ n := by
        have := r₁.prop.length_le hn; omega
      have hlen2 : r₂.val.length ≤ n := by
        have := r₂.prop.length_le hn; omega
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < n
      · exact congrFun h ⟨i, hi⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])

def prefLe {n : ℕ} (p₁ p₂ : List (Edge n)) : Prop := lexLeB (prefKey p₁) (prefKey p₂) = true
def prefLt {n : ℕ} (p₁ p₂ : List (Edge n)) : Prop := lexLtB (prefKey p₁) (prefKey p₂) = true
def suffLe {n : ℕ} (s₁ s₂ : List (Edge n)) : Prop := lexLeB (suffKey s₁) (suffKey s₂) = true
def suffLt {n : ℕ} (s₁ s₂ : List (Edge n)) : Prop := lexLtB (suffKey s₁) (suffKey s₂) = true

/-- Two routes are coherent iff at every shared inner vertex `v`, their prefixes and suffixes
are comonotone. -/
def Coherent {n : ℕ} (r₁ r₂ : Route n) : Prop :=
  ∀ v, 2 ≤ v → v < n → ∀ p₁ s₁ p₂ s₂,
    r₁.val = p₁ ++ s₁ → ValidPath 1 v p₁ →
    r₂.val = p₂ ++ s₂ → ValidPath 1 v p₂ →
    (prefLe p₁ p₂ ∧ suffLe s₁ s₂) ∨ (prefLe p₂ p₁ ∧ suffLe s₂ s₁)

lemma coherent_refl {n : ℕ} (hn : 2 ≤ n) (r : Route n) : Coherent r r := by
  intro v _ _ p₁ s₁ p₂ s₂ hr1 hp1 hr2 hp2
  have hs1 : ValidPath v n s₁ := (hr1 ▸ r.prop).of_prefix_append hp1
  obtain ⟨rfl, rfl⟩ := ValidPath.split_unique hn (hr1.symm.trans hr2) hp1 hs1 hp2
  exact Or.inl ⟨lexLeB_refl _, lexLeB_refl _⟩

lemma coherent_symm {n : ℕ} {r₁ r₂ : Route n} (h : Coherent r₁ r₂) : Coherent r₂ r₁ := by
  intro v hv1 hv2 p₂ s₂ p₁ s₁ hr2 hp2 hr1 hp1
  exact (h v hv1 hv2 p₁ s₁ p₂ s₂ hr1 hp1 hr2 hp2).symm

lemma prefLt_extract {n : ℕ} (hn : 2 ≤ n) :
    ∀ v, (hvn : v < n) → ∀ p₁ p₂ : List (Edge n),
      ValidPath 1 v p₁ → ValidPath 1 v p₂ → prefLt p₁ p₂ →
      ∃ (v₁ : ℕ) (a₁ a₂ mid : List (Edge n)) (hv1 : 2 ≤ v₁) (hv1v : v₁ ≤ v),
        ValidPath 1 (v₁ - 1) a₁ ∧ ValidPath 1 (max 1 (v₁ - 2)) a₂ ∧ ValidPath v₁ v mid ∧
        p₁ = a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ mid ∧
        p₂ = a₂ ++ [yEdge (v₁ - 2) (by omega)] ++ mid := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hvn p₁ p₂ hp1 hp2 hlt
    have hv1 : 1 ≤ v := hp1.le hn
    by_cases hv : v = 1
    · subst hv
      rw [hp1.nil_of_eq hn, hp2.nil_of_eq hn] at hlt
      simp [prefLt, prefKey, lexLtB] at hlt
    · obtain ⟨q₁, e₁, rfl, hq1, he1⟩ := hp1.exists_last (by omega)
      obtain ⟨q₂, e₂, rfl, hq2, he2⟩ := hp2.exists_last (by omega)
      unfold prefLt at hlt
      rw [prefKey_snoc, prefKey_snoc] at hlt
      simp only [lexLtB] at hlt
      by_cases hy : isY e₁ = isY e₂
      · simp only [hy, ite_true] at hlt
        have hee : e₁ = e₂ := eq_of_head_eq_isY_eq (by omega) hvn he1 he2 hy
        subst hee
        have htlt : tail e₁ < v := by rw [← he1]; exact tail_lt_head hn e₁
        obtain ⟨v₁, a₁, a₂, mid, hv1', hv1t, ha1, ha2, hmid, hq1eq, hq2eq⟩ :=
          ih (tail e₁) htlt (by omega) q₁ q₂ hq1 hq2 hlt
        refine ⟨v₁, a₁, a₂, mid ++ [e₁], hv1', by omega, ha1, ha2, hmid.snoc rfl he1, ?_, ?_⟩
        · rw [hq1eq]; simp [List.append_assoc]
        · rw [hq2eq]; simp [List.append_assoc]
      · simp only [hy, ite_false] at hlt
        have hy1 : isY e₁ = false := by cases h : isY e₁ <;> simp [h] at hlt ⊢
        have hy2 : isY e₂ = true := by cases h : isY e₂ <;> simp [h, hy1] at hlt ⊢
        rcases edge_of_head_inner (by omega) hvn he1 with ⟨he1x, _⟩ | ⟨_, hbad⟩
        · rcases edge_of_head_inner (by omega) hvn he2 with ⟨_, hbad⟩ | ⟨he2y, _⟩
          · rw [hbad] at hy2; contradiction
          · refine ⟨v, q₁, q₂, [], by omega, le_rfl, ?_, ?_, .nil v, by simp [he1x], by simp [he2y]⟩
            · rw [he1x, tail_xEdge] at hq1; exact hq1
            · rw [he2y, tail_yEdge] at hq2; exact hq2
        · rw [hbad] at hy1; contradiction

lemma suffLt_extract {n : ℕ} (hn : 2 ≤ n) :
    ∀ k v, n - v = k → (hv2 : 2 ≤ v) → v ≤ n → ∀ s₂ s₁ : List (Edge n),
      ValidPath v n s₂ → ValidPath v n s₁ → suffLt s₂ s₁ →
      ∃ (v₂ : ℕ) (mid b₂ b₁ : List (Edge n)) (hvv2 : v ≤ v₂) (hv2n : v₂ < n),
        ValidPath v v₂ mid ∧ ValidPath (min n (v₂ + 2)) n b₂ ∧ ValidPath (v₂ + 1) n b₁ ∧
        s₂ = mid ++ [yEdge v₂ hv2n] ++ b₂ ∧
        s₁ = mid ++ [xEdge v₂ (by omega) hv2n] ++ b₁ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hkv hv2 hvn s₂ s₁ hs2 hs1 hlt
    by_cases hv : v = n
    · subst hv
      rw [hs2.nil_of_eq hn, hs1.nil_of_eq hn] at hlt
      simp [suffLt, suffKey, lexLtB] at hlt
    · cases hs2 with
      | nil _ => omega
      | @cons _ _ _ e₂ es₂ ht2 hh2 hs2' =>
        cases hs1 with
        | nil _ => omega
        | @cons _ _ _ e₁ es₁ ht1 hh1 hs1' =>
          unfold suffLt at hlt
          rw [suffKey_cons, suffKey_cons] at hlt
          simp only [lexLtB] at hlt
          by_cases hx : isX e₂ = isX e₁
          · simp only [hx, ite_true] at hlt
            have hee : e₂ = e₁ := eq_of_tail_eq_isX_eq hv2 (by omega) ht2 ht1 hx
            subst hee
            have hstep := tail_lt_head hn e₂
            have hwn : head e₂ ≤ n := head_le_n e₂
            obtain ⟨v₂, mid, b₂, b₁, hvv2, hv2n, hmid, hb2, hb1, hs2eq, hs1eq⟩ :=
              ih (n - head e₂) (by omega) (head e₂) rfl (by omega) hwn _ _
                (hh2 ▸ hs2') (hh1 ▸ hs1') hlt
            refine ⟨v₂, e₂ :: mid, b₂, b₁, by omega, hv2n, .cons e₂ ht2 rfl hmid, hb2, hb1, ?_, ?_⟩
            · rw [hs2eq]; simp
            · rw [hs1eq]; simp
          · simp only [hx, ite_false] at hlt
            have hx2 : isX e₂ = false := by cases h : isX e₂ <;> simp [h] at hlt ⊢
            have hx1 : isX e₁ = true := by cases h : isX e₁ <;> simp [h, hx2] at hlt ⊢
            rcases edge_of_tail_inner hv2 (by omega) ht2 with ⟨_, hbad⟩ | ⟨he2y, _⟩
            · rw [hbad] at hx2; contradiction
            · rcases edge_of_tail_inner hv2 (by omega) ht1 with ⟨he1x, _⟩ | ⟨_, hbad⟩
              · refine ⟨v, [], es₂, es₁, le_rfl, by omega, .nil v, ?_, ?_, by simp [he2y], by simp [he1x]⟩
                · rw [← hh2, he2y, head_yEdge] at hs2'; exact hs2'
                · rw [← hh1, he1x, head_xEdge] at hs1'; exact hs1'
              · rw [hbad] at hx1; contradiction

/-- `CrossesAt r_xx r_yy v₁ v₂` means `r_xx` (entering `v₁` via `x`, leaving `v₂` via `x`)
and `r_yy` (entering `v₁` via `y`, leaving `v₂` via `y`) share a common subpath `v₁ → ... → v₂`. -/
def CrossesAt {n : ℕ} (r_xx r_yy : Route n) (v₁ v₂ : ℕ) : Prop :=
  ∃ (hv1 : 2 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2n : v₂ < n) (a₁ a₂ P b₁ b₂ : List (Edge n)),
    ValidPath 1 (v₁ - 1) a₁ ∧ ValidPath 1 (max 1 (v₁ - 2)) a₂ ∧
    ValidPath v₁ v₂ P ∧
    ValidPath (v₂ + 1) n b₁ ∧ ValidPath (min n (v₂ + 2)) n b₂ ∧
    r_xx.val = a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++
      [xEdge v₂ (by omega) hv2n] ++ b₁ ∧
    r_yy.val = a₂ ++ [yEdge (v₁ - 2) (by omega)] ++ P ++
      [yEdge v₂ hv2n] ++ b₂

lemma not_coherent_of_crossesAt {n : ℕ} {r_xx r_yy : Route n} {v₁ v₂ : ℕ}
    (h : CrossesAt r_xx r_yy v₁ v₂) : ¬ Coherent r_xx r_yy := by
  obtain ⟨hv1, hv12, hv2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, hb1, hb2, hxx, hyy⟩ := h
  intro hcoh
  let p₁ := a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)]
  let s₁ := P ++ [xEdge v₂ (by omega) hv2n] ++ b₁
  let p₂ := a₂ ++ [yEdge (v₁ - 2) (by omega)]
  let s₂ := P ++ [yEdge v₂ hv2n] ++ b₂
  have hp1 : ValidPath 1 v₁ p₁ := ha1.snoc (by simp) (by simp; omega)
  have hp2 : ValidPath 1 v₁ p₂ := ha2.snoc (by simp) (by simp; omega)
  have hr1 : r_xx.val = p₁ ++ s₁ := by simp [p₁, s₁, hxx, List.append_assoc]
  have hr2 : r_yy.val = p₂ ++ s₂ := by simp [p₂, s₂, hyy, List.append_assoc]
  have hplt : prefLt p₁ p₂ := by
    simp [prefLt, p₁, p₂, prefKey_snoc, lexLtB]
  have hslt : suffLt s₂ s₁ := by
    unfold suffLt
    simp only [s₁, s₂, List.append_assoc, suffKey_append, lexLtB_append_left]
    simp [suffKey, lexLtB]
  rcases hcoh v₁ hv1 (by omega) p₁ s₁ p₂ s₂ hr1 hp1 hr2 hp2 with ⟨_, hs12⟩ | ⟨hp21, _⟩
  · unfold suffLe at hs12
    unfold suffLt at hslt
    rw [lexLeB_iff] at hs12
    rcases hs12 with heq | hlt
    · rw [heq] at hslt; exact absurd hslt (by simp [lexLtB_irrefl])
    · rw [lexLtB_asymm hslt] at hlt; contradiction
  · unfold prefLe at hp21
    unfold prefLt at hplt
    rw [lexLeB_iff] at hp21
    rcases hp21 with heq | hlt
    · rw [heq] at hplt; exact absurd hplt (by simp [lexLtB_irrefl])
    · rw [lexLtB_asymm hplt] at hlt; contradiction

lemma crossesAt_of_not_coherent {n : ℕ} (hn : 2 ≤ n) {r₁ r₂ : Route n}
    (hnc : ¬ Coherent r₁ r₂) :
    ∃ v₁ v₂, CrossesAt r₁ r₂ v₁ v₂ ∨ CrossesAt r₂ r₁ v₁ v₂ := by
  unfold Coherent at hnc
  push Not at hnc
  obtain ⟨v, hv1, hv2, p₁, s₁, p₂, s₂, hr1, hp1, hr2, hp2, hbad1, hbad2⟩ := hnc
  have hs1 : ValidPath v n s₁ := (hr1 ▸ r₁.prop).of_prefix_append hp1
  have hs2 : ValidPath v n s₂ := (hr2 ▸ r₂.prop).of_prefix_append hp2
  rcases lexLtB_trichotomy (prefKey p₁) (prefKey p₂) with hplt | hpeq | hpgt
  · have hslt : suffLt s₂ s₁ := by
      rcases lexLtB_trichotomy (suffKey s₁) (suffKey s₂) with h | h | h
      · exact absurd (lexLeB_iff.mpr (Or.inr h)) (hbad1 (lexLeB_iff.mpr (Or.inr hplt)))
      · exact absurd (lexLeB_iff.mpr (Or.inl h)) (hbad1 (lexLeB_iff.mpr (Or.inr hplt)))
      · exact h
    obtain ⟨v₁, a₁, a₂, mid1, hv1', hv1v, ha1, ha2, hmid1, hp1eq, hp2eq⟩ :=
      prefLt_extract hn v hv2 p₁ p₂ hp1 hp2 hplt
    obtain ⟨v₂, mid2, b₂, b₁, hvv2, hv2n, hmid2, hb2, hb1, hs2eq, hs1eq⟩ :=
      suffLt_extract hn (n - v) v rfl hv1 (by omega) s₂ s₁ hs2 hs1 hslt
    refine ⟨v₁, v₂, Or.inl ⟨hv1', by omega, hv2n, a₁, a₂, mid1 ++ mid2, b₁, b₂,
      ha1, ha2, hmid1.append hmid2, hb1, hb2, ?_, ?_⟩⟩
    · rw [hr1, hp1eq, hs1eq]; simp [List.append_assoc]
    · rw [hr2, hp2eq, hs2eq]; simp [List.append_assoc]
  · rcases lexLeB_total (suffKey s₁) (suffKey s₂) with hs | hs
    · exact absurd hs (hbad1 (lexLeB_iff.mpr (Or.inl hpeq)))
    · exact absurd hs (hbad2 (lexLeB_iff.mpr (Or.inl hpeq.symm)))
  · have hslt : suffLt s₁ s₂ := by
      rcases lexLtB_trichotomy (suffKey s₂) (suffKey s₁) with h | h | h
      · exact absurd (lexLeB_iff.mpr (Or.inr h)) (hbad2 (lexLeB_iff.mpr (Or.inr hpgt)))
      · exact absurd (lexLeB_iff.mpr (Or.inl h)) (hbad2 (lexLeB_iff.mpr (Or.inr hpgt)))
      · exact h
    obtain ⟨v₁, a₂, a₁, mid1, hv1', hv1v, ha2, ha1, hmid1, hp2eq, hp1eq⟩ :=
      prefLt_extract hn v hv2 p₂ p₁ hp2 hp1 hpgt
    obtain ⟨v₂, mid2, b₁, b₂, hvv2, hv2n, hmid2, hb1, hb2, hs1eq, hs2eq⟩ :=
      suffLt_extract hn (n - v) v rfl hv1 (by omega) s₁ s₂ hs1 hs2 hslt
    refine ⟨v₁, v₂, Or.inr ⟨hv1', by omega, hv2n, a₂, a₁, mid1 ++ mid2, b₂, b₁,
      ha2, ha1, hmid1.append hmid2, hb2, hb1, ?_, ?_⟩⟩
    · rw [hr2, hp2eq, hs2eq]; simp [List.append_assoc]
    · rw [hr1, hp1eq, hs1eq]; simp [List.append_assoc]

/-- Pairwise coherent multisets of `t` routes in `Zig_n`. -/
abbrev CohMulti (n t : ℕ) :=
  { M : Multiset (Route n) // M.card = t ∧ ∀ r₁ ∈ M, ∀ r₂ ∈ M, Coherent r₁ r₂ }

/-! ### Edge membership on a single route -/

lemma route_start_unique {n : ℕ} (hn : 2 ≤ n) (r : Route n) :
    (if xEdge 1 (by omega) (by omega) ∈ r.val then 1 else 0) +
    (if yEdge 0 (by omega) ∈ r.val then 1 else 0) +
    (if yEdge 1 (by omega) ∈ r.val then 1 else 0) = 1 := by
  cases h : r.val with
  | nil =>
    have hp := r.prop; rw [h] at hp; cases hp; omega
  | cons e es =>
    have hp := r.prop; rw [h] at hp
    cases hp with
    | cons _ ht hh hes =>
      have hnot : ∀ e', tail e' = 1 → e' ∉ es := by
        intro e' ht' hmem
        have hb := (hes.mem_bounds hn hmem).1
        have hlt := tail_lt_head hn e
        omega
      rcases edge_of_tail_one hn ht with heq | heq | heq
      · have h2 : yEdge (n := n) 0 (by omega) ≠ xEdge 1 (by omega) (by omega) := by
          intro h0; cases h0
        have h3 : yEdge (n := n) 1 (by omega) ≠ xEdge 1 (by omega) (by omega) := by
          intro h0; cases h0
        simp [heq, h2, h3, hnot (yEdge 0 (by omega)) (by simp), hnot (yEdge 1 (by omega)) (by simp)]
      · have h1 : xEdge (n := n) 1 (by omega) (by omega) ≠ yEdge 0 (by omega) := by
          intro h0; cases h0
        have h3 : yEdge (n := n) 1 (by omega) ≠ yEdge 0 (by omega) := by
          intro h0; simp [yEdge] at h0
        simp [heq, h1, h3, hnot (xEdge 1 (by omega) (by omega)) (by simp), hnot (yEdge 1 (by omega)) (by simp)]
      · have h1 : xEdge (n := n) 1 (by omega) (by omega) ≠ yEdge 1 (by omega) := by
          intro h0; cases h0
        have h2 : yEdge (n := n) 0 (by omega) ≠ yEdge 1 (by omega) := by
          intro h0; simp [yEdge] at h0
        simp [heq, h1, h2, hnot (xEdge 1 (by omega) (by omega)) (by simp), hnot (yEdge 0 (by omega)) (by simp)]

lemma route_inner_disjoint_in {n v : ℕ} (hn : 2 ≤ n) (hv1 : 2 ≤ v) (hv2 : v < n) (r : Route n) :
    ¬ (xEdge (v - 1) (by omega) (by omega) ∈ r.val ∧ yEdge (v - 2) (by omega) ∈ r.val) := by
  rintro ⟨hx, hy⟩
  obtain ⟨p₁, s₁, h1, hp1, hs1⟩ := r.prop.mem_split hx
  obtain ⟨p₂, s₂, h2, hp2, hs2⟩ := r.prop.mem_split hy
  have hp1' : ValidPath 1 v (p₁ ++ [xEdge (v - 1) (by omega) (by omega)]) :=
    hp1.snoc (by simp) (by simp; omega)
  have hp2' : ValidPath 1 v (p₂ ++ [yEdge (v - 2) (by omega)]) :=
    hp2.snoc (by simp) (by simp; omega)
  have hs1' : ValidPath v n s₁ := by simpa [head_xEdge, show v - 1 + 1 = v by omega] using hs1
  have h1' : r.val = (p₁ ++ [xEdge (v - 1) (by omega) (by omega)]) ++ s₁ := by
    simp [h1, List.append_assoc]
  have h2' : r.val = (p₂ ++ [yEdge (v - 2) (by omega)]) ++ s₂ := by
    simp [h2, List.append_assoc]
  obtain ⟨heq, _⟩ := ValidPath.split_unique hn (h1'.symm.trans h2') hp1' hs1' hp2'
  have hlast := congrArg List.getLast? heq
  simp [xEdge, yEdge] at hlast

lemma route_inner_disjoint_out {n v : ℕ} (hn : 2 ≤ n) (hv1 : 2 ≤ v) (hv2 : v < n) (r : Route n) :
    ¬ (xEdge v (by omega) hv2 ∈ r.val ∧ yEdge v hv2 ∈ r.val) := by
  rintro ⟨hx, hy⟩
  obtain ⟨p₁, s₁, h1, hp1, hs1⟩ := r.prop.mem_split hx
  obtain ⟨p₂, s₂, h2, hp2, hs2⟩ := r.prop.mem_split hy
  have hp1' : ValidPath 1 v p₁ := by simpa [tail_xEdge] using hp1
  have hp2' : ValidPath 1 v p₂ := by simpa [tail_yEdge, show max 1 v = v by omega] using hp2
  have hs1' : ValidPath v n (xEdge v (by omega) hv2 :: s₁) :=
    .cons _ (by simp) rfl hs1
  obtain ⟨_, hseq⟩ := ValidPath.split_unique hn (h1.symm.trans h2) hp1' hs1' hp2'
  injection hseq with heq _
  cases heq

lemma route_inner_in_iff_out {n v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) (r : Route n) :
    (xEdge (v - 1) (by omega) (by omega) ∈ r.val ∨ yEdge (v - 2) (by omega) ∈ r.val) ↔
    (xEdge v (by omega) hv2 ∈ r.val ∨ yEdge v hv2 ∈ r.val) := by
  constructor
  · rintro (h | h)
    · obtain ⟨_, s, hr, _, hs⟩ := r.prop.mem_split h
      have hs' : ValidPath v n s := by simpa [head_xEdge, show v - 1 + 1 = v by omega] using hs
      cases hs' with
      | nil _ => omega
      | cons e ht _ _ =>
        have hmem : e ∈ r.val := by rw [hr]; simp
        rcases edge_of_tail_inner hv1 hv2 ht with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact Or.inl (heq ▸ hmem)
        · exact Or.inr (heq ▸ hmem)
    · obtain ⟨_, s, hr, _, hs⟩ := r.prop.mem_split h
      have hs' : ValidPath v n s := by simpa [head_yEdge, show min n (v - 2 + 2) = v by omega] using hs
      cases hs' with
      | nil _ => omega
      | cons e ht _ _ =>
        have hmem : e ∈ r.val := by rw [hr]; simp
        rcases edge_of_tail_inner hv1 hv2 ht with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact Or.inl (heq ▸ hmem)
        · exact Or.inr (heq ▸ hmem)
  · rintro (h | h)
    · obtain ⟨p, _, hr, hp, _⟩ := r.prop.mem_split h
      have hp' : ValidPath 1 v p := by simpa [tail_xEdge] using hp
      obtain ⟨_, e, hpeq, _, hh⟩ := hp'.exists_last (by omega)
      have hmem : e ∈ r.val := by rw [hr, hpeq]; simp
      rcases edge_of_head_inner hv1 hv2 hh with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact Or.inl (heq ▸ hmem)
      · exact Or.inr (heq ▸ hmem)
    · obtain ⟨p, _, hr, hp, _⟩ := r.prop.mem_split h
      have hp' : ValidPath 1 v p := by simpa [tail_yEdge, show max 1 v = v by omega] using hp
      obtain ⟨_, e, hpeq, _, hh⟩ := hp'.exists_last (by omega)
      have hmem : e ∈ r.val := by rw [hr, hpeq]; simp
      rcases edge_of_head_inner hv1 hv2 hh with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact Or.inl (heq ▸ hmem)
      · exact Or.inr (heq ▸ hmem)

lemma route_inner_balance {n v : ℕ} (hn : 2 ≤ n) (hv1 : 2 ≤ v) (hv2 : v < n) (r : Route n) :
    (if xEdge (v - 1) (by omega) (by omega) ∈ r.val then 1 else 0) +
    (if yEdge (v - 2) (by omega) ∈ r.val then 1 else 0) =
    (if xEdge v (by omega) hv2 ∈ r.val then 1 else 0) +
    (if yEdge v hv2 ∈ r.val then 1 else 0) := by
  have hd1 := route_inner_disjoint_in hn hv1 hv2 r
  have hd2 := route_inner_disjoint_out hn hv1 hv2 r
  have hiff := route_inner_in_iff_out hv1 hv2 r
  by_cases hx1 : xEdge (v - 1) (by omega) (by omega) ∈ r.val <;>
  by_cases hy1 : yEdge (v - 2) (by omega) ∈ r.val <;>
  by_cases hx2 : xEdge v (by omega) hv2 ∈ r.val <;>
  by_cases hy2 : yEdge v hv2 ∈ r.val <;>
  simp_all

noncomputable def flowFunOfMulti {n : ℕ} (M : Multiset (Route n)) (e : Edge n) : ℕ :=
  (M.filter fun r => e ∈ r.val).card

lemma flowFunOfMulti_v1 {n : ℕ} (hn : 2 ≤ n) (M : Multiset (Route n)) :
    xVal (flowFunOfMulti M) 1 + yVal (flowFunOfMulti M) 0 + yVal (flowFunOfMulti M) 1 = M.card := by
  rw [xVal_eq _ 1 (by omega) (by omega), yVal_eq _ 0 (by omega), yVal_eq _ 1 (by omega)]
  induction M using Multiset.induction with
  | empty => simp [flowFunOfMulti]
  | cons r s ih =>
    simp only [flowFunOfMulti, Multiset.filter_cons, Multiset.card_cons] at ih ⊢
    have h1 := route_start_unique hn r
    split_ifs <;> simp_all <;> omega

lemma flowFunOfMulti_inner {n v : ℕ} (hn : 2 ≤ n) (hv1 : 2 ≤ v) (hv2 : v < n)
    (M : Multiset (Route n)) :
    xVal (flowFunOfMulti M) (v - 1) + yVal (flowFunOfMulti M) (v - 2) =
    xVal (flowFunOfMulti M) v + yVal (flowFunOfMulti M) v := by
  rw [xVal_eq _ (v - 1) (by omega) (by omega), yVal_eq _ (v - 2) (by omega),
      xVal_eq _ v (by omega) hv2, yVal_eq _ v hv2]
  induction M using Multiset.induction with
  | empty => simp [flowFunOfMulti]
  | cons r s ih =>
    simp only [flowFunOfMulti, Multiset.filter_cons] at ih ⊢
    have h1 := route_inner_balance hn hv1 hv2 r
    split_ifs <;> simp_all <;> omega

noncomputable def flowOfCohMulti {n t : ℕ} (hn : 2 ≤ n) (M : CohMulti n t) : Flow n (unitSupply n t) :=
  mkUnitFlow hn (flowFunOfMulti M.val)
    (by rw [flowFunOfMulti_v1 hn M.val, M.prop.1])
    (fun v hv1 hv2 => flowFunOfMulti_inner hn hv1 hv2 M.val)

/-! ### Greedy comonotone cut-list decomposition -/

def cutLists {n : ℕ} (f : Edge n → ℕ) :
    ℕ → List (List (Edge n)) × List (List (Edge n)) × List (List (Edge n))
  | 0 =>
    if h : 2 ≤ n then
      (List.replicate (xVal f 1) [xEdge 1 (by omega) (by omega)],
       List.replicate (yVal f 0) [yEdge 0 (by omega)],
       List.replicate (yVal f 1) [yEdge 1 (by omega)])
    else ([], [], [])
  | m + 1 =>
    let (px, pyp, py) := cutLists f m
    if h : m + 2 < n then
      let L := px ++ pyp
      ((L.drop (yVal f (m + 2))).map (· ++ [xEdge (m + 2) (by omega) h]),
       py,
       (L.take (yVal f (m + 2))).map (· ++ [yEdge (m + 2) h]))
    else ([], [], [])

lemma pairwise_append_prefLe {n : ℕ} {a b : List (List (Edge n))}
    (ha : a.Pairwise prefLe) (hb : b.Pairwise prefLe)
    (hab : ∀ x ∈ a, ∀ y ∈ b, prefLe x y) : (a ++ b).Pairwise prefLe :=
  List.pairwise_append.mpr ⟨ha, hb, hab⟩

lemma pairwise_map_snoc_prefLe {n : ℕ} {L : List (List (Edge n))} (e : Edge n)
    (hL : L.Pairwise prefLe) : (L.map (· ++ [e])).Pairwise prefLe := by
  rw [List.pairwise_map]
  refine hL.imp fun {p q} h => ?_
  unfold prefLe at h ⊢
  rw [prefKey_snoc, prefKey_snoc]
  exact lexLeB_append_left [isY e] (prefKey p) (prefKey q) ▸ h

lemma pairwise_take_drop_le {α : Type*} {R : α → α → Prop} {L : List α}
    (hL : L.Pairwise R) (m : ℕ) :
    ∀ x ∈ L.take m, ∀ y ∈ L.drop m, R x y := by
  have h1 : (L.take m ++ L.drop m).Pairwise R := by simpa using hL
  exact (List.pairwise_append.mp h1).2.2

/-- Local vertex coherence up to level `k`: whenever two paths visit inner `v ≤ k`,
a path leaving via `y_v` has prefix `≤_pref` any path leaving via `x_v`. -/
def LocalCohUpTo {n : ℕ} (k : ℕ) (S : List (List (Edge n))) : Prop :=
  ∀ v, 2 ≤ v → v ≤ k → ∀ p₁ ∈ S, ∀ p₂ ∈ S,
    ∀ a₁ e₁ b₁ a₂ e₂ b₂,
      p₁ = a₁ ++ e₁ :: b₁ → ValidPath 1 v a₁ → tail e₁ = v →
      p₂ = a₂ ++ e₂ :: b₂ → ValidPath 1 v a₂ → tail e₂ = v →
      isX e₁ = false → isX e₂ = true → prefLe a₁ a₂

lemma coherent_of_localCohUpTo {n : ℕ} (hn : 2 ≤ n) {S : List (List (Edge n))}
    (hloc : LocalCohUpTo (n - 1) S) {r₁ r₂ : Route n}
    (hr1 : r₁.val ∈ S) (hr2 : r₂.val ∈ S) : Coherent r₁ r₂ := by
  by_contra hnc
  obtain ⟨v₁, v₂, hcr | hcr⟩ := crossesAt_of_not_coherent hn hnc
  · obtain ⟨hv1, hv12, hv2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, _, _, hxx, hyy⟩ := hcr
    let pref1 := a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P
    let pref2 := a₂ ++ [yEdge (v₁ - 2) (by omega)] ++ P
    have hp1 : ValidPath 1 v₂ pref1 :=
      (ha1.snoc (by simp) (by simp; omega)).append hP
    have hp2 : ValidPath 1 v₂ pref2 :=
      (ha2.snoc (by simp) (by simp; omega)).append hP
    have h1eq : r₁.val = pref1 ++ xEdge v₂ (by omega) hv2n :: b₁ := by
      simp [pref1, hxx, List.append_assoc]
    have h2eq : r₂.val = pref2 ++ yEdge v₂ hv2n :: b₂ := by
      simp [pref2, hyy, List.append_assoc]
    have hle := hloc v₂ (by omega) (by omega) r₂.val hr2 r₁.val hr1
      pref2 (yEdge v₂ hv2n) b₂ pref1 (xEdge v₂ (by omega) hv2n) b₁
      h2eq hp2 (by simp; omega) h1eq hp1 (by simp) rfl rfl
    have hlt : prefLt pref1 pref2 := by
      unfold prefLt
      simp only [pref1, pref2, prefKey_append]
      rw [lexLtB_append_left]
      rfl
    unfold prefLe at hle; unfold prefLt at hlt
    rw [lexLeB_iff] at hle
    rcases hle with heq | hgt
    · rw [heq] at hlt; simp [lexLtB_irrefl] at hlt
    · rw [lexLtB_asymm hlt] at hgt; contradiction
  · obtain ⟨hv1, hv12, hv2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, _, _, hxx, hyy⟩ := hcr
    let pref1 := a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P
    let pref2 := a₂ ++ [yEdge (v₁ - 2) (by omega)] ++ P
    have hp1 : ValidPath 1 v₂ pref1 :=
      (ha1.snoc (by simp) (by simp; omega)).append hP
    have hp2 : ValidPath 1 v₂ pref2 :=
      (ha2.snoc (by simp) (by simp; omega)).append hP
    have h1eq : r₂.val = pref1 ++ xEdge v₂ (by omega) hv2n :: b₁ := by
      simp [pref1, hxx, List.append_assoc]
    have h2eq : r₁.val = pref2 ++ yEdge v₂ hv2n :: b₂ := by
      simp [pref2, hyy, List.append_assoc]
    have hle := hloc v₂ (by omega) (by omega) r₁.val hr1 r₂.val hr2
      pref2 (yEdge v₂ hv2n) b₂ pref1 (xEdge v₂ (by omega) hv2n) b₁
      h2eq hp2 (by simp; omega) h1eq hp1 (by simp) rfl rfl
    have hlt : prefLt pref1 pref2 := by
      unfold prefLt
      simp only [pref1, pref2, prefKey_append]
      rw [lexLtB_append_left]
      rfl
    unfold prefLe at hle; unfold prefLt at hlt
    rw [lexLeB_iff] at hle
    rcases hle with heq | hgt
    · rw [heq] at hlt; simp [lexLtB_irrefl] at hlt
    · rw [lexLtB_asymm hlt] at hgt; contradiction

/-- Bundle of invariants for `cutLists f m` at level `k = m + 1 < n`. -/
structure CutInv {n t : ℕ} (f : Flow n (unitSupply n t)) (k : ℕ)
    (px pyp py : List (List (Edge n))) : Prop where
  hk1 : 1 ≤ k
  hkn : k < n
  len_px : px.length = xVal f.val k
  len_pyp : pyp.length = yVal f.val (k - 1)
  len_py : py.length = yVal f.val k
  mem_px : ∀ p ∈ px, ValidPath 1 (k + 1) p ∧ ∃ q, p = q ++ [xEdge k hk1 hkn]
  mem_pyp : ∀ p ∈ pyp, ValidPath 1 (min n (k + 1)) p ∧ ∃ q, p = q ++ [yEdge (k - 1) (by omega)]
  mem_py : ∀ p ∈ py, ValidPath 1 (min n (k + 2)) p ∧ ∃ q, p = q ++ [yEdge k hkn]
  pw_px : px.Pairwise prefLe
  pw_pyp : pyp.Pairwise prefLe
  pw_py : py.Pairwise prefLe
  cnt : ∀ e : Edge n, tail e ≤ k → ((px ++ pyp ++ py).countP (fun p => decide (e ∈ p))) = f.val e
  coh : LocalCohUpTo k (px ++ pyp ++ py)

lemma countP_map_snoc_of_ne {n : ℕ} (L : List (List (Edge n))) (e₀ e : Edge n) (hne : e ≠ e₀) :
    (L.map (· ++ [e₀])).countP (fun p => decide (e ∈ p)) = L.countP (fun p => decide (e ∈ p)) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.countP_cons, List.mem_append, List.mem_singleton, hne, or_false]
    omega

lemma countP_map_snoc_eq {n : ℕ} (L : List (List (Edge n))) (e₀ : Edge n) :
    (L.map (· ++ [e₀])).countP (fun p => decide (e₀ ∈ p)) = L.length := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp [ih]

lemma countP_eq_zero_of_forall_not_mem {α : Type*} {L : List α} {p : α → Bool}
    (h : ∀ x ∈ L, p x = false) : L.countP p = 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma cutLists_inv {n t : ℕ} (hn : 2 ≤ n) (f : Flow n (unitSupply n t)) :
    ∀ m, m + 1 < n →
      let res := cutLists f.val m
      CutInv f (m + 1) res.1 res.2.1 res.2.2 := by
  intro m
  induction m with
  | zero =>
    intro h1n
    dsimp only [cutLists]
    rw [dif_pos hn]
    refine ⟨by omega, h1n, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [List.mem_replicate] at hp
      refine ⟨hp.2 ▸ .cons _ (by simp) (by simp) (.nil _), [], by simp [hp.2]⟩
    · intro p hp
      rw [List.mem_replicate] at hp
      refine ⟨hp.2 ▸ .cons _ (by simp) (by simp) (.nil _), [], by simp [hp.2]⟩
    · intro p hp
      rw [List.mem_replicate] at hp
      refine ⟨hp.2 ▸ .cons _ (by simp) (by simp) (.nil _), [], by simp [hp.2]⟩
    · exact List.pairwise_replicate.mpr (Or.inr (lexLeB_refl _))
    · exact List.pairwise_replicate.mpr (Or.inr (lexLeB_refl _))
    · exact List.pairwise_replicate.mpr (Or.inr (lexLeB_refl _))
    · intro e he
      have ht1 : tail e = 1 := by have := one_le_tail e; omega
      simp only [List.countP_append, List.countP_replicate]
      rcases edge_of_tail_one hn ht1 with heq | heq | heq
      · have hne1 : xEdge (n := n) 1 (by omega) (by omega) ≠ yEdge 0 (by omega) := by intro h; cases h
        have hne2 : xEdge (n := n) 1 (by omega) (by omega) ≠ yEdge 1 (by omega) := by intro h; cases h
        rw [heq]; simp [hne1, hne2, xVal_eq f.val 1 (by omega) (by omega)]
      · have hne1 : yEdge (n := n) 0 (by omega) ≠ xEdge 1 (by omega) (by omega) := by intro h; cases h
        have hne2 : yEdge (n := n) 0 (by omega) ≠ yEdge 1 (by omega) := by intro h; simp [yEdge] at h
        rw [heq]; simp [hne1, hne2, yVal_eq f.val 0 (by omega)]
      · have hne1 : yEdge (n := n) 1 (by omega) ≠ xEdge 1 (by omega) (by omega) := by intro h; cases h
        have hne2 : yEdge (n := n) 1 (by omega) ≠ yEdge 0 (by omega) := by intro h; simp [yEdge] at h
        rw [heq]; simp [hne1, hne2, yVal_eq f.val 1 (by omega)]
    · intro v hv1 hv2; omega
  | succ m ih =>
    intro hmn
    have inv := ih (by omega)
    dsimp only [cutLists]
    set px := (cutLists f.val m).1
    set pyp := (cutLists f.val m).2.1
    set py := (cutLists f.val m).2.2
    rw [dif_pos hmn]
    set L := px ++ pyp
    have hL_len : L.length = xVal f.val (m + 2) + yVal f.val (m + 2) := by
      have hbal := unitFlow_inner (v := m + 2) (by omega) hmn f
      have h1 : m + 2 - 1 = m + 1 := by omega
      have h2 : m + 2 - 2 = m := by omega
      have h3 : m + 1 - 1 = m := by omega
      rw [h1, h2] at hbal
      have hpxlen : px.length = xVal f.val (m + 1) := inv.len_px
      have hpyplen : pyp.length = yVal f.val m := by simpa [h3] using inv.len_pyp
      simp only [L, List.length_append, hpxlen, hpyplen]
      omega
    have hL_valid : ∀ p ∈ L, ValidPath 1 (m + 2) p := by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact (inv.mem_px p h1).1
      · have hv := (inv.mem_pyp p h2).1
        have hm : min n (m + 1 + 1) = m + 2 := by omega
        rwa [hm] at hv
    have hL_pw : L.Pairwise prefLe := by
      refine pairwise_append_prefLe inv.pw_px inv.pw_pyp fun x hx y hy => ?_
      obtain ⟨_, q1, rfl⟩ := inv.mem_px x hx
      obtain ⟨_, q2, rfl⟩ := inv.mem_pyp y hy
      unfold prefLe
      rw [prefKey_snoc, prefKey_snoc, lexLeB_iff]
      right; simp [lexLtB]
    set px' := (L.drop (yVal f.val (m + 2))).map (· ++ [xEdge (m + 2) (by omega) hmn])
    set py' := (L.take (yVal f.val (m + 2))).map (· ++ [yEdge (m + 2) hmn])
    have hlen_px' : px'.length = xVal f.val (m + 2) := by
      simp [px', hL_len]
    have hlen_py' : py'.length = yVal f.val (m + 2) := by
      simp only [py', List.length_map, List.length_take, hL_len]
      omega
    have hmem_px' : ∀ p ∈ px', ValidPath 1 (m + 2 + 1) p ∧ ∃ q, p = q ++ [xEdge (m + 2) (by omega) hmn] := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hqL : q ∈ L := List.mem_of_mem_drop hq
      exact ⟨(hL_valid q hqL).snoc (by simp) (by simp), q, rfl⟩
    have hmem_py' : ∀ p ∈ py', ValidPath 1 (min n (m + 2 + 2)) p ∧ ∃ q, p = q ++ [yEdge (m + 2) hmn] := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hqL : q ∈ L := List.mem_of_mem_take hq
      exact ⟨(hL_valid q hqL).snoc (by simp) (by simp), q, rfl⟩
    have hpw_px' : px'.Pairwise prefLe :=
      pairwise_map_snoc_prefLe _ hL_pw.drop
    have hpw_py' : py'.Pairwise prefLe :=
      pairwise_map_snoc_prefLe _ hL_pw.take
    -- Edge count invariant
    have hcnt : ∀ e : Edge n, tail e ≤ m + 2 →
        ((px' ++ py ++ py').countP (fun p => decide (e ∈ p))) = f.val e := by
      intro e he
      by_cases hte : tail e = m + 2
      · have hnot_L : ∀ q ∈ L, e ∉ q := fun q hq hmem => by
          have hb := ((hL_valid q hq).mem_bounds hn hmem).2
          have hlt := tail_lt_head hn e
          omega
        have hnot_py : ∀ q ∈ py, e ∉ q := fun q hq hmem => by
          obtain ⟨hvp, q0, rfl⟩ := inv.mem_py q hq
          rcases List.mem_append.mp hmem with hm1 | hm2
          · obtain ⟨hq0, _⟩ := hvp.of_snoc
            have hb := (hq0.mem_bounds hn hm1).2
            have hlt := tail_lt_head hn e
            simp only [tail_yEdge] at hb; omega
          · rw [List.mem_singleton] at hm2
            rw [hm2] at hte; simp at hte
        rcases edge_of_tail_inner (v := m + 2) (by omega) hmn hte with ⟨heq, _⟩ | ⟨heq, _⟩
        · have hne : xEdge (n := n) (m + 2) (by omega) hmn ≠ yEdge (m + 2) hmn := by intro h; cases h
          rw [heq, List.countP_append, List.countP_append]
          have c1 : px'.countP (fun p => decide (xEdge (m + 2) (by omega) hmn ∈ p)) = xVal f.val (m + 2) := by
            rw [countP_map_snoc_eq]; simp [hL_len]
          have c2 : py.countP (fun p => decide (xEdge (m + 2) (by omega) hmn ∈ p)) = 0 :=
            countP_eq_zero_of_forall_not_mem (fun q hq => by simp [heq ▸ hnot_py q hq])
          have c3 : py'.countP (fun p => decide (xEdge (m + 2) (by omega) hmn ∈ p)) = 0 := by
            rw [countP_map_snoc_of_ne _ _ _ hne]
            exact countP_eq_zero_of_forall_not_mem (fun q hq => by simp [heq ▸ hnot_L q (List.mem_of_mem_take hq)])
          rw [c1, c2, c3, xVal_eq f.val (m + 2) (by omega) hmn]; omega
        · have hne : yEdge (n := n) (m + 2) hmn ≠ xEdge (m + 2) (by omega) hmn := by intro h; cases h
          rw [heq, List.countP_append, List.countP_append]
          have c1 : px'.countP (fun p => decide (yEdge (m + 2) hmn ∈ p)) = 0 := by
            rw [countP_map_snoc_of_ne _ _ _ hne]
            exact countP_eq_zero_of_forall_not_mem (fun q hq => by simp [heq ▸ hnot_L q (List.mem_of_mem_drop hq)])
          have c2 : py.countP (fun p => decide (yEdge (m + 2) hmn ∈ p)) = 0 :=
            countP_eq_zero_of_forall_not_mem (fun q hq => by simp [heq ▸ hnot_py q hq])
          have c3 : py'.countP (fun p => decide (yEdge (m + 2) hmn ∈ p)) = yVal f.val (m + 2) := by
            rw [countP_map_snoc_eq]; simp only [List.length_take, hL_len]; omega
          rw [c1, c2, c3, yVal_eq f.val (m + 2) hmn]; omega
      · have hle1 : tail e ≤ m + 1 := by omega
        have hne_x : e ≠ xEdge (m + 2) (by omega) hmn := fun h => by rw [h] at hle1; simp at hle1
        have hne_y : e ≠ yEdge (m + 2) hmn := fun h => by rw [h] at hle1; simp at hle1
        have hprev : (px ++ pyp ++ py).countP (fun p => decide (e ∈ p)) = f.val e := inv.cnt e hle1
        rw [List.countP_append, List.countP_append] at hprev ⊢
        rw [countP_map_snoc_of_ne _ _ _ hne_x, countP_map_snoc_of_ne _ _ _ hne_y]
        have hsplit : (L.take (yVal f.val (m + 2))).countP (fun p => decide (e ∈ p)) +
            (L.drop (yVal f.val (m + 2))).countP (fun p => decide (e ∈ p)) =
            L.countP (fun p => decide (e ∈ p)) := by
          rw [← List.countP_append, List.take_append_drop]
        have hLcnt : L.countP (fun p => decide (e ∈ p)) =
            px.countP (fun p => decide (e ∈ p)) + pyp.countP (fun p => decide (e ∈ p)) :=
          List.countP_append
        omega
    -- Local coherence invariant up to m + 2
    have hcoh : LocalCohUpTo (m + 2) (px' ++ py ++ py') := by
      intro v hv1 hv2 p₁ hp1 p₂ hp2 a₁ e₁ b₁ a₂ e₂ b₂ heq1 ha1 ht1 heq2 ha2 ht2 hx1 hx2
      by_cases hveq : v = m + 2
      · subst hveq
        -- p₁ leaves m+2 via y_{m+2} (isX = false), p₂ leaves m+2 via x_{m+2} (isX = true)
        rcases edge_of_tail_inner hv1 hmn ht1 with ⟨_, hbad⟩ | ⟨he1y, _⟩
        · rw [hbad] at hx1; contradiction
        rcases edge_of_tail_inner hv1 hmn ht2 with ⟨he2x, _⟩ | ⟨_, hbad⟩
        · have hp1_in_py' : a₁ ∈ L.take (yVal f.val (m + 2)) := by
            have hmem1 : p₁ ∈ px' ∨ p₁ ∈ py ∨ p₁ ∈ py' := by
              simpa [List.mem_append, or_assoc] using hp1
            rcases hmem1 with h | h | h
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              have hqL : q ∈ L := List.mem_of_mem_drop hq
              have hqvp := hL_valid q hqL
              have hlen : (q ++ [xEdge (m + 2) (by omega) hmn]).length = (a₁ ++ e₁ :: b₁).length :=
                congrArg List.length heq1
              -- Compare prefix splits at m+2: q = a₁ and [x_{m+2}] = e₁ :: b₁ -> x = y contradiction!
              have hs1 : ValidPath (m + 2) (m + 2 + 1) [xEdge (m + 2) (by omega) hmn] :=
                .cons _ (by simp) (by simp) (.nil _)
              obtain ⟨_, hseq⟩ := ValidPath.split_unique hn heq1 hqvp hs1 ha1
              injection hseq with heq _
              rw [he1y] at heq; cases heq
            · obtain ⟨hvp, q, rfl⟩ := inv.mem_py p₁ h
              obtain ⟨hq, _⟩ := hvp.of_snoc
              have hm1 : e₁ ∈ q ++ [yEdge (m + 1) (by omega)] := by rw [heq1]; simp
              rcases List.mem_append.mp hm1 with hmq | hms
              · have hb := (hq.mem_bounds hn hmq).2
                have hlt := tail_lt_head hn e₁
                simp only [tail_yEdge] at hb; omega
              · rw [List.mem_singleton] at hms
                rw [hms] at ht1; simp at ht1
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              have hqL : q ∈ L := List.mem_of_mem_take hq
              have hqvp := hL_valid q hqL
              have hs1 : ValidPath (m + 2) (min n (m + 2 + 2)) [yEdge (m + 2) hmn] :=
                .cons _ (by simp) (by simp) (.nil _)
              obtain ⟨hqa, _⟩ := ValidPath.split_unique hn heq1 hqvp hs1 ha1
              rwa [← hqa]
          have hp2_in_px' : a₂ ∈ L.drop (yVal f.val (m + 2)) := by
            have hmem2 : p₂ ∈ px' ∨ p₂ ∈ py ∨ p₂ ∈ py' := by
              simpa [List.mem_append, or_assoc] using hp2
            rcases hmem2 with h | h | h
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              have hqL : q ∈ L := List.mem_of_mem_drop hq
              have hqvp := hL_valid q hqL
              have hs1 : ValidPath (m + 2) (m + 2 + 1) [xEdge (m + 2) (by omega) hmn] :=
                .cons _ (by simp) (by simp) (.nil _)
              obtain ⟨hqa, _⟩ := ValidPath.split_unique hn heq2 hqvp hs1 ha2
              rwa [← hqa]
            · obtain ⟨hvp, q, rfl⟩ := inv.mem_py p₂ h
              obtain ⟨hq, _⟩ := hvp.of_snoc
              have hm2 : e₂ ∈ q ++ [yEdge (m + 1) (by omega)] := by rw [heq2]; simp
              rcases List.mem_append.mp hm2 with hmq | hms
              · have hb := (hq.mem_bounds hn hmq).2
                have hlt := tail_lt_head hn e₂
                simp only [tail_yEdge] at hb; omega
              · rw [List.mem_singleton] at hms
                rw [hms] at ht2; simp at ht2
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              have hqL : q ∈ L := List.mem_of_mem_take hq
              have hqvp := hL_valid q hqL
              have hs1 : ValidPath (m + 2) (min n (m + 2 + 2)) [yEdge (m + 2) hmn] :=
                .cons _ (by simp) (by simp) (.nil _)
              obtain ⟨_, hseq⟩ := ValidPath.split_unique hn heq2 hqvp hs1 ha2
              injection hseq with heq _
              rw [he2x] at heq; cases heq
          exact pairwise_take_drop_le hL_pw (yVal f.val (m + 2)) a₁ hp1_in_py' a₂ hp2_in_px'
        · rw [hbad] at hx2; contradiction
      · -- v ≤ m + 1: strip the trailing edge of p₁ and p₂ (if they came from px' or py') and apply inv.coh!
        have hvle : v ≤ m + 1 := by omega
        have strip : ∀ p ∈ px' ++ py ++ py', ∀ a e b, p = a ++ e :: b → ValidPath 1 v a → tail e = v →
            ∃ q ∈ px ++ pyp ++ py, ∃ b', q = a ++ e :: b' := by
          intro p hp a e b heq ha ht
          have hmem : p ∈ px' ∨ p ∈ py ∨ p ∈ py' := by simpa [List.mem_append, or_assoc] using hp
          rcases hmem with h | h | h
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            have hqL : q ∈ L := List.mem_of_mem_drop hq
            cases hbr : b.reverse with
            | nil =>
              have hb0 : b = [] := List.reverse_eq_nil_iff.mp hbr
              subst hb0
              have hl : q ++ [xEdge (m + 2) (by omega) hmn] = a ++ [e] := heq
              have hlast := congrArg List.getLast? hl
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hlast
              injection hlast with hee
              rw [← hee] at ht; simp at ht; omega
            | cons e' bs' =>
              have hbeq : b = bs'.reverse ++ [e'] := by
                have := congrArg List.reverse hbr; simpa using this
              rw [hbeq] at heq
              have heq' : q ++ [xEdge (m + 2) (by omega) hmn] = (a ++ e :: bs'.reverse) ++ [e'] := by
                simpa [List.append_assoc] using heq
              have hqeq : q = a ++ e :: bs'.reverse := (List.append_inj_left' heq' rfl)
              exact ⟨q, by simp [L, List.mem_append] at hqL ⊢; tauto, bs'.reverse, hqeq⟩
          · exact ⟨p, by simp [List.mem_append, h], b, heq⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            have hqL : q ∈ L := List.mem_of_mem_take hq
            cases hbr : b.reverse with
            | nil =>
              have hb0 : b = [] := List.reverse_eq_nil_iff.mp hbr
              subst hb0
              have hl : q ++ [yEdge (m + 2) hmn] = a ++ [e] := heq
              have hlast := congrArg List.getLast? hl
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hlast
              injection hlast with hee
              rw [← hee] at ht; simp at ht; omega
            | cons e' bs' =>
              have hbeq : b = bs'.reverse ++ [e'] := by
                have := congrArg List.reverse hbr; simpa using this
              rw [hbeq] at heq
              have heq' : q ++ [yEdge (m + 2) hmn] = (a ++ e :: bs'.reverse) ++ [e'] := by
                simpa [List.append_assoc] using heq
              have hqeq : q = a ++ e :: bs'.reverse := (List.append_inj_left' heq' rfl)
              exact ⟨q, by simp [L, List.mem_append] at hqL ⊢; tauto, bs'.reverse, hqeq⟩
        obtain ⟨q₁, hq1, b₁', hq1eq⟩ := strip p₁ hp1 a₁ e₁ b₁ heq1 ha1 ht1
        obtain ⟨q₂, hq2, b₂', hq2eq⟩ := strip p₂ hp2 a₂ e₂ b₂ heq2 ha2 ht2
        exact inv.coh v hv1 hvle q₁ hq1 q₂ hq2 a₁ e₁ b₁' a₂ e₂ b₂' hq1eq ha1 ht1 hq2eq ha2 ht2 hx1 hx2
    refine ⟨by omega, hmn, hlen_px', by simpa using inv.len_py, hlen_py',
      hmem_px', ?_, hmem_py', hpw_px', inv.pw_py, hpw_py', hcnt, hcoh⟩
    · intro p hp
      obtain ⟨hvp, q, hq⟩ := inv.mem_py p hp
      have h1 : m + 2 - 1 = m + 1 := by omega
      have h2 : min n (m + 2 + 1) = min n (m + 1 + 2) := by omega
      rw [h2]; exact ⟨hvp, q, by simpa [h1] using hq⟩

/-! ### Constructing `cohMultiOfFlow` and proving uniqueness (`flowEquivCohMulti`) -/

def cohMultiOfFlow {n t : ℕ} (hn : 2 ≤ n) (f : Flow n (unitSupply n t)) : CohMulti n t := by
  have inv := cutLists_inv hn f (n - 2) (by omega)
  set res := cutLists f.val (n - 2)
  set all := res.1 ++ res.2.1 ++ res.2.2
  have hall_valid : ∀ p ∈ all, ValidPath 1 n p := by
    intro p hp
    have hmem : p ∈ res.1 ∨ p ∈ res.2.1 ∨ p ∈ res.2.2 := by
      simpa [all, List.mem_append, or_assoc] using hp
    rcases hmem with h | h | h
    · have hvp := (inv.mem_px p h).1
      have : n - 2 + 1 + 1 = n := by omega
      rwa [this] at hvp
    · have hvp := (inv.mem_pyp p h).1
      have : min n (n - 2 + 1 + 1) = n := by omega
      rwa [this] at hvp
    · have hvp := (inv.mem_py p h).1
      have : min n (n - 2 + 1 + 2) = n := by omega
      rwa [this] at hvp
  let routesList : List (Route n) := all.attach.map fun ⟨p, hp⟩ => ⟨p, hall_valid p hp⟩
  refine ⟨(routesList : Multiset (Route n)), ?_, ?_⟩
  · simp only [Multiset.coe_card, routesList, List.length_map, List.length_attach,
      all, List.length_append, inv.len_px, inv.len_pyp, inv.len_py]
    have hvn := unitFlow_vn hn f
    have h1 : n - 2 + 1 = n - 1 := by omega
    have h2 : n - 1 - 1 = n - 2 := by omega
    rw [h1, h2]; omega
  · intro r₁ hr1 r₂ hr2
    simp only [routesList, Multiset.mem_coe, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hr1 hr2
    obtain ⟨p₁, hp1, rfl⟩ := hr1
    obtain ⟨p₂, hp2, rfl⟩ := hr2
    have hloc : LocalCohUpTo (n - 1) all := by
      have : n - 2 + 1 = n - 1 := by omega
      rw [← this]; exact inv.coh
    exact coherent_of_localCohUpTo hn hloc hp1 hp2

lemma flowOfCohMulti_cohMultiOfFlow {n t : ℕ} (hn : 2 ≤ n) (f : Flow n (unitSupply n t)) :
    flowOfCohMulti hn (cohMultiOfFlow hn f) = f := by
  apply Subtype.ext; funext e
  have inv := cutLists_inv hn f (n - 2) (by omega)
  have hte : tail e ≤ n - 2 + 1 := by have := tail_lt_n hn e; omega
  have hcnt := inv.cnt e hte
  change (Multiset.filter (fun r : Route n => e ∈ r.val) (cohMultiOfFlow hn f).val).card = f.val e
  unfold cohMultiOfFlow
  dsimp only
  rw [Multiset.filter_coe, Multiset.coe_card, List.filter_map, List.length_map,
      ← List.countP_eq_length_filter]
  have haux : ∀ (L : List (List (Edge n))) (P : List (Edge n) → Bool),
      L.attach.countP (fun x => P x.val) = L.countP P := by
    intro L P
    have h1 := List.countP_map (f := Subtype.val) (p := P) (l := L.attach)
    have h2 : L.attach.map Subtype.val = L := by
      simp
    rw [h2] at h1
    exact h1.symm
  exact (haux _ (fun p => decide (e ∈ p))).trans hcnt

/-! ### Uniqueness: `cohMultiOfFlow (flowOfCohMulti M) = M` -/

lemma multiset_split_unique {n v : ℕ} (hn : 2 ≤ n) (hvn : v < n)
    (L : List (List (Edge n)))
    (hvalid : ∀ p ∈ L, ValidPath 1 v p)
    (hL : L.Pairwise prefLe)
    (A B : Multiset (List (Edge n)))
    (heq : (L : Multiset (List (Edge n))) = A + B)
    (m : ℕ) (hm : A.card = m)
    (hab : ∀ a ∈ A, ∀ b ∈ B, prefLe a b) :
    A = (L.take m : Multiset (List (Edge n))) ∧ B = (L.drop m : Multiset (List (Edge n))) := by
  induction L generalizing A B m with
  | nil =>
    have hAB : A + B = 0 := heq.symm
    have hA : A = 0 := (add_eq_zero.mp hAB).1
    have hB : B = 0 := (add_eq_zero.mp hAB).2
    subst hA; subst hB; simp
  | cons x xs ih =>
    cases m with
    | zero =>
      have hA : A = 0 := Multiset.card_eq_zero.mp hm
      subst hA
      simp only [zero_add] at heq
      exact ⟨by simp, heq.symm⟩
    | succ m' =>
      have hxA : x ∈ A := by
        by_contra hxnot
        have hxAB : x ∈ A + B := heq ▸ (Multiset.mem_coe.mpr List.mem_cons_self)
        have hxB : x ∈ B := by
          rcases Multiset.mem_add.mp hxAB with h | h
          · exact absurd h hxnot
          · exact h
        have hAne : A ≠ 0 := by intro h0; rw [h0] at hm; simp at hm
        obtain ⟨a, haA⟩ := Multiset.exists_mem_of_ne_zero hAne
        have haL : a ∈ x :: xs := by
          have : a ∈ (x :: xs : Multiset _) := heq ▸ Multiset.mem_add.mpr (Or.inl haA)
          exact Multiset.mem_coe.mp this
        rcases List.mem_cons.mp haL with rfl | haxs
        · exact hxnot haA
        · have hxa : prefLe x a := (List.pairwise_cons.mp hL).1 a haxs
          have hax : prefLe a x := hab a haA x hxB
          have hkeq : prefKey x = prefKey a := lexLeB_antisymm hxa hax
          have hxeqa : x = a := prefKey_inj hn v hvn x a
            (hvalid x List.mem_cons_self) (hvalid a (List.mem_cons_of_mem _ haxs)) hkeq
          rw [hxeqa] at hxnot
          exact hxnot haA
      obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hxA
      have hcard' : A'.card = m' := by simp at hm; exact hm
      have heq' : (xs : Multiset _) = A' + B := by
        have : x ::ₘ (xs : Multiset _) = x ::ₘ (A' + B) := by simpa [Multiset.cons_add] using heq
        exact (Multiset.cons_inj_right x).mp this
      have ⟨hA', hB'⟩ := ih
        (fun p hp => hvalid p (List.mem_cons_of_mem _ hp))
        (List.pairwise_cons.mp hL).2
        A' B heq' m' hcard'
        (fun a ha b hb => hab a (Multiset.mem_cons_of_mem ha) b hb)
      refine ⟨?_, hB'⟩
      rw [hA']; rfl

def prefixThroughEdge {n : ℕ} (e : Edge n) : List (Edge n) → List (Edge n)
  | [] => []
  | e' :: es => if e' = e then [e'] else e' :: prefixThroughEdge e es

lemma prefixThroughEdge_eq {n : ℕ} {e : Edge n} {p₁ p₂ : List (Edge n)}
    (hnot : e ∉ p₁) : prefixThroughEdge e (p₁ ++ e :: p₂) = p₁ ++ [e] := by
  induction p₁ with
  | nil => simp [prefixThroughEdge]
  | cons e' es ih =>
    have hne : e' ≠ e := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : e ∉ es := fun h => hnot (List.mem_cons_of_mem _ h)
    simp [prefixThroughEdge, hne, ih hnot']

lemma prefixThroughEdge_route {n : ℕ} (hn : 2 ≤ n) (r : Route n) {e : Edge n} (he : e ∈ r.val) :
    ∃ s, r.val = prefixThroughEdge e r.val ++ s ∧
      ValidPath 1 (head e) (prefixThroughEdge e r.val) ∧
      ValidPath (head e) n s := by
  obtain ⟨p₁, p₂, hr, hp1, hp2⟩ := r.prop.mem_split he
  have hnot : e ∉ p₁ := fun hm => by
    have hb := (hp1.mem_bounds hn hm).2
    have hlt := tail_lt_head hn e
    omega
  rw [hr, prefixThroughEdge_eq hnot]
  exact ⟨p₂, by simp [List.append_assoc], hp1.snoc rfl rfl, hp2⟩

lemma prefixThroughEdge_of_head_n {n : ℕ} (hn : 2 ≤ n) (r : Route n) {e : Edge n}
    (he : e ∈ r.val) (hh : head e = n) : prefixThroughEdge e r.val = r.val := by
  obtain ⟨s, hr, _, hs⟩ := prefixThroughEdge_route hn r he
  rw [hh] at hs
  rw [hs.nil_of_eq hn] at hr
  simpa using hr.symm

noncomputable def edgePrefMulti {n : ℕ} (M : Multiset (Route n)) (e : Edge n) : Multiset (List (Edge n)) :=
  (M.filter fun r => e ∈ r.val).map fun r => prefixThroughEdge e r.val

lemma dropLast_snoc {α : Type*} (l : List α) (a : α) : (l ++ [a]).dropLast = l := by
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
  simp

lemma edgePrefMulti_step_in {n v : ℕ} (hn : 2 ≤ n) (hv1 : 2 ≤ v) (hv2 : v < n)
    (M : Multiset (Route n)) :
    edgePrefMulti M (xEdge (v - 1) (by omega) (by omega)) +
    edgePrefMulti M (yEdge (v - 2) (by omega)) =
    ((M.filter fun r => xEdge v (by omega) hv2 ∈ r.val).map fun r =>
      (prefixThroughEdge (xEdge v (by omega) hv2) r.val).dropLast) +
    ((M.filter fun r => yEdge v hv2 ∈ r.val).map fun r =>
      (prefixThroughEdge (yEdge v hv2) r.val).dropLast) := by
  induction M using Multiset.induction with
  | empty => simp [edgePrefMulti]
  | cons r s ih =>
    simp only [edgePrefMulti, Multiset.filter_cons] at ih ⊢
    have hd1 := route_inner_disjoint_in hn hv1 hv2 r
    have hd2 := route_inner_disjoint_out hn hv1 hv2 r
    have hiff := route_inner_in_iff_out hv1 hv2 r
    have hmatch : ∀ (e_in e_out : Edge n), e_in ∈ r.val → e_out ∈ r.val →
        head e_in = v → tail e_out = v →
        prefixThroughEdge e_in r.val = (prefixThroughEdge e_out r.val).dropLast := by
      intro e_in e_out hin hout hhi hto
      obtain ⟨s1, hr1, hp1, hs1⟩ := prefixThroughEdge_route hn r hin
      obtain ⟨p2, s2, hr2, hp2, hs2⟩ := r.prop.mem_split hout
      have hnot : e_out ∉ p2 := fun hm => by
        have hb := (hp2.mem_bounds hn hm).2
        have hlt := tail_lt_head hn e_out
        omega
      rw [hhi] at hp1 hs1
      rw [hto] at hp2
      have h12 : prefixThroughEdge e_in r.val ++ s1 = p2 ++ (e_out :: s2) := hr1.symm.trans hr2
      have hres := (ValidPath.split_unique hn h12 hp1 hs1 hp2).1
      rw [hres, hr2, prefixThroughEdge_eq hnot, dropLast_snoc]
    by_cases hx1 : xEdge (v - 1) (by omega) (by omega) ∈ r.val <;>
    by_cases hy1 : yEdge (v - 2) (by omega) ∈ r.val <;>
    by_cases hx2 : xEdge v (by omega) hv2 ∈ r.val <;>
    by_cases hy2 : yEdge v hv2 ∈ r.val
    all_goals try (exfalso; tauto)
    · simp only [hx1, hy1, hx2, hy2, ite_true, ite_false, Multiset.zero_add,
        Multiset.singleton_add, Multiset.map_cons]
      rw [Multiset.cons_add, Multiset.cons_add, hmatch _ _ hx1 hx2 (by simp; omega) (by simp), ih]
    · simp only [hx1, hy1, hx2, hy2, ite_true, ite_false, Multiset.zero_add,
        Multiset.singleton_add, Multiset.map_cons]
      rw [Multiset.cons_add, Multiset.add_cons, hmatch _ _ hx1 hy2 (by simp; omega) (by simp; omega), ih]
    · simp only [hx1, hy1, hx2, hy2, ite_true, ite_false, Multiset.zero_add,
        Multiset.singleton_add, Multiset.map_cons]
      rw [Multiset.add_cons, Multiset.cons_add, hmatch _ _ hy1 hx2 (by simp; omega) (by simp), ih]
    · simp only [hx1, hy1, hx2, hy2, ite_true, ite_false, Multiset.zero_add,
        Multiset.singleton_add, Multiset.map_cons]
      rw [Multiset.add_cons, Multiset.add_cons, hmatch _ _ hy1 hy2 (by simp; omega) (by simp; omega), ih]
    · simp only [hx1, hy1, hx2, hy2, ite_false, Multiset.zero_add, ih]

lemma cutLists_eq_edgePrefMulti {n t : ℕ} (hn : 2 ≤ n) (M : CohMulti n t) :
    ∀ m, (hmn : m + 1 < n) →
      let res := cutLists (flowOfCohMulti hn M).val m
      (res.1 : Multiset _) = edgePrefMulti M.val (xEdge (m + 1) (by omega) hmn) ∧
      (res.2.1 : Multiset _) = edgePrefMulti M.val (yEdge m (by omega)) ∧
      (res.2.2 : Multiset _) = edgePrefMulti M.val (yEdge (m + 1) hmn) := by
  set f := flowOfCohMulti hn M
  intro m
  induction m with
  | zero =>
    intro h1n
    dsimp only [cutLists]
    rw [dif_pos hn]
    have hrep : ∀ (e : Edge n), tail e = 1 →
        (List.replicate (flowFunOfMulti M.val e) [e] : Multiset _) = edgePrefMulti M.val e := by
      intro e ht
      have hcard : (M.val.filter fun r => e ∈ r.val).card = flowFunOfMulti M.val e := rfl
      have hmap : ∀ r ∈ M.val.filter (fun r => e ∈ r.val), prefixThroughEdge e r.val = [e] := by
        intro r hr
        have hmem : e ∈ r.val := (Multiset.mem_filter.mp hr).2
        obtain ⟨p₁, p₂, hreq, hp1, _⟩ := r.prop.mem_split hmem
        rw [ht] at hp1
        have hp0 : p₁ = [] := hp1.nil_of_eq hn
        subst hp0; rw [hreq]; simp [prefixThroughEdge]
      calc (List.replicate (flowFunOfMulti M.val e) [e] : Multiset _)
          = Multiset.replicate (M.val.filter fun r => e ∈ r.val).card [e] := by rw [Multiset.coe_replicate, hcard]
        _ = (M.val.filter fun r => e ∈ r.val).map (fun _ => [e]) := by rw [Multiset.map_const']
        _ = edgePrefMulti M.val e := Multiset.map_congr rfl (fun r hr => (hmap r hr).symm)
    have h0n : (0 : ℕ) < n := by omega
    refine ⟨?_, ?_, ?_⟩
    · change Multiset.ofList (List.replicate (xVal (flowFunOfMulti M.val) 1) [xEdge 1 (by omega) h1n]) = _
      rw [xVal_eq _ 1 (by omega) h1n]; exact hrep _ (by simp)
    · change Multiset.ofList (List.replicate (yVal (flowFunOfMulti M.val) 0) [yEdge 0 h0n]) = _
      rw [yVal_eq _ 0 h0n]; exact hrep _ (by simp)
    · change Multiset.ofList (List.replicate (yVal (flowFunOfMulti M.val) 1) [yEdge 1 h1n]) = _
      rw [yVal_eq _ 1 h1n]; exact hrep _ (by simp)
  | succ m ih =>
    intro hmn
    obtain ⟨hpx, hpyp, hpy⟩ := ih (by omega)
    have inv := cutLists_inv hn f m (by omega)
    dsimp only [cutLists]
    set px := (cutLists f.val m).1
    set pyp := (cutLists f.val m).2.1
    set py := (cutLists f.val m).2.2
    rw [dif_pos hmn]
    set L := px ++ pyp
    have hL_valid : ∀ p ∈ L, ValidPath 1 (m + 2) p := by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact (inv.mem_px p h1).1
      · have hv := (inv.mem_pyp p h2).1
        have hm : min n (m + 1 + 1) = m + 2 := by omega
        rwa [hm] at hv
    have hL_pw : L.Pairwise prefLe := by
      refine pairwise_append_prefLe inv.pw_px inv.pw_pyp fun x hx y hy => ?_
      obtain ⟨_, q1, rfl⟩ := inv.mem_px x hx
      obtain ⟨_, q2, rfl⟩ := inv.mem_pyp y hy
      unfold prefLe; rw [prefKey_snoc, prefKey_snoc, lexLeB_iff]; right; simp [lexLtB]
    set A := (M.val.filter fun r => yEdge (m + 2) hmn ∈ r.val).map fun r =>
      (prefixThroughEdge (yEdge (m + 2) hmn) r.val).dropLast
    set B := (M.val.filter fun r => xEdge (m + 2) (by omega) hmn ∈ r.val).map fun r =>
      (prefixThroughEdge (xEdge (m + 2) (by omega) hmn) r.val).dropLast
    have hLeq : (L : Multiset _) = A + B := by
      have h1 : Multiset.ofList L = Multiset.ofList px + Multiset.ofList pyp := by
        simp [L]
      rw [h1, hpx, hpyp]
      have hstep := edgePrefMulti_step_in (v := m + 2) hn (by omega) hmn M.val
      have hs1 : m + 2 - 1 = m + 1 := by omega
      have hs2 : m + 2 - 2 = m := by omega
      simp only [hs1, hs2] at hstep
      rw [hstep, add_comm]
    have hAcard : A.card = yVal f.val (m + 2) := by
      simp [A, f, flowOfCohMulti, mkUnitFlow, yVal_eq _ (m + 2) hmn, flowFunOfMulti]
    have hAB : ∀ a ∈ A, ∀ b ∈ B, prefLe a b := by
      intro a ha b hb
      obtain ⟨r₁, hr1, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨r₂, hr2, rfl⟩ := Multiset.mem_map.mp hb
      obtain ⟨hr1M, hy1⟩ := Multiset.mem_filter.mp hr1
      obtain ⟨hr2M, hx2⟩ := Multiset.mem_filter.mp hr2
      obtain ⟨p₁, s₁, h1, hp1, hs1⟩ := r₁.prop.mem_split hy1
      obtain ⟨p₂, s₂, h2, hp2, hs2⟩ := r₂.prop.mem_split hx2
      have hnot1 : yEdge (m + 2) hmn ∉ p₁ := fun hm => by
        have hb := (hp1.mem_bounds hn hm).2; have hlt := tail_lt_head hn (yEdge (m + 2) hmn); omega
      have hnot2 : xEdge (m + 2) (by omega) hmn ∉ p₂ := fun hm => by
        have hb := (hp2.mem_bounds hn hm).2; have hlt := tail_lt_head hn (xEdge (m + 2) (by omega) hmn); omega
      rw [h1, prefixThroughEdge_eq hnot1, dropLast_snoc]
      rw [h2, prefixThroughEdge_eq hnot2, dropLast_snoc]
      have hp1' : ValidPath 1 (m + 2) p₁ := by simpa [tail_yEdge, show max 1 (m + 2) = m + 2 by omega] using hp1
      have hp2' : ValidPath 1 (m + 2) p₂ := by simpa [tail_xEdge] using hp2
      have hcoh := M.prop.2 r₁ hr1M r₂ hr2M (m + 2) (by omega) hmn p₁ (yEdge (m + 2) hmn :: s₁)
        p₂ (xEdge (m + 2) (by omega) hmn :: s₂) h1 hp1' h2 hp2'
      rcases hcoh with ⟨hle, _⟩ | ⟨_, hbad⟩
      · exact hle
      · exfalso
        unfold suffLe at hbad
        rw [lexLeB_iff] at hbad
        rcases hbad with heq | hlt
        · simp [suffKey] at heq
        · simp [suffKey, lexLtB] at hlt
    obtain ⟨hAeq, hBeq⟩ := multiset_split_unique hn hmn L hL_valid hL_pw A B hLeq (yVal f.val (m + 2)) hAcard hAB
    have hmap_back : ∀ (e : Edge n),
        ((M.val.filter fun r => e ∈ r.val).map fun r => (prefixThroughEdge e r.val).dropLast).map (· ++ [e]) =
        edgePrefMulti M.val e := by
      intro e
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun r hr => ?_
      have hmem : e ∈ r.val := (Multiset.mem_filter.mp hr).2
      obtain ⟨p₁, p₂, hr', hp1, _⟩ := r.prop.mem_split hmem
      have hnot : e ∉ p₁ := fun hm => by
        have hb := (hp1.mem_bounds hn hm).2; have hlt := tail_lt_head hn e; omega
      simp [Function.comp, hr', prefixThroughEdge_eq hnot]
    refine ⟨?_, hpy, ?_⟩
    · rw [← Multiset.map_coe, ← hBeq, hmap_back]
    · rw [← Multiset.map_coe, ← hAeq, hmap_back]

lemma cohMultiOfFlow_flowOfCohMulti {n t : ℕ} (hn : 2 ≤ n) (M : CohMulti n t) :
    cohMultiOfFlow hn (flowOfCohMulti hn M) = M := by
  apply Subtype.ext
  have ⟨h1, h2, h3⟩ := cutLists_eq_edgePrefMulti hn M (n - 2) (by omega)
  have hval : (cohMultiOfFlow hn (flowOfCohMulti hn M)).val.map Subtype.val =
      M.val.map Subtype.val := by
    have hlhs : (cohMultiOfFlow hn (flowOfCohMulti hn M)).val.map Subtype.val =
        ((cutLists (flowOfCohMulti hn M).val (n - 2)).1 : Multiset _) +
        ((cutLists (flowOfCohMulti hn M).val (n - 2)).2.1 : Multiset _) +
        ((cutLists (flowOfCohMulti hn M).val (n - 2)).2.2 : Multiset _) := by
      unfold cohMultiOfFlow
      dsimp only
      rw [Multiset.map_coe, List.map_map]
      change Multiset.ofList (List.map Subtype.val (List.attach _)) = _
      have h2 : ∀ L : List (List (Edge n)), L.attach.map Subtype.val = L :=
        fun L => by simp
      rw [h2]
      simp [Multiset.coe_add]
    rw [hlhs, h1, h2, h3]
    have hpart : ∀ (S : Multiset (Route n)),
        edgePrefMulti S (xEdge (n - 1) (by omega) (by omega)) +
        edgePrefMulti S (yEdge (n - 2) (by omega)) +
        edgePrefMulti S (yEdge (n - 1) (by omega)) = S.map Subtype.val := by
      intro S
      induction S using Multiset.induction with
      | empty => simp [edgePrefMulti]
      | cons r s ih =>
        obtain ⟨p, e, hreq, hp, hhe⟩ := r.prop.exists_last (by omega)
        have hnot : ∀ e', head e' = n → e' ≠ e → e' ∉ r.val := by
          intro e' hhe' hne hmem
          rw [hreq] at hmem
          rcases List.mem_append.mp hmem with hmp | hms
          · have hb := (hp.mem_bounds hn hmp).2
            have hlt := tail_lt_head hn e
            omega
          · rw [List.mem_singleton] at hms; exact hne hms
        have he_mem : e ∈ r.val := by rw [hreq]; simp
        have hpfx : prefixThroughEdge e r.val = r.val := prefixThroughEdge_of_head_n hn r he_mem hhe
        simp only [edgePrefMulti, Multiset.filter_cons, Multiset.map_cons] at ih ⊢
        rcases edge_of_head_n hn hhe with heq | heq | heq
        · have hm1 : xEdge (n := n) (n - 1) (by omega) (by omega) ∈ r.val := heq ▸ he_mem
          have hm2 : yEdge (n := n) (n - 2) (by omega) ∉ r.val :=
            hnot _ (by simp; omega) (by intro h; have := h.trans heq; cases this)
          have hm3 : yEdge (n := n) (n - 1) (by omega) ∉ r.val :=
            hnot _ (by simp; omega) (by intro h; have := h.trans heq; cases this)
          have hpfx' : prefixThroughEdge (xEdge (n - 1) (by omega) (by omega)) r.val = r.val :=
            heq ▸ hpfx
          simp only [hm1, hm2, hm3, ite_true, ite_false, Multiset.zero_add,
            Multiset.singleton_add, Multiset.map_cons]
          rw [Multiset.cons_add, Multiset.cons_add, hpfx', ih]
        · have hm2 : yEdge (n := n) (n - 2) (by omega) ∈ r.val := heq ▸ he_mem
          have hm1 : xEdge (n := n) (n - 1) (by omega) (by omega) ∉ r.val :=
            hnot _ (by simp; omega) (by intro h; have := h.trans heq; cases this)
          have hm3 : yEdge (n := n) (n - 1) (by omega) ∉ r.val :=
            hnot _ (by simp; omega) (by intro h; have := h.trans heq; simp [yEdge] at this; omega)
          have hpfx' : prefixThroughEdge (yEdge (n - 2) (by omega)) r.val = r.val :=
            heq ▸ hpfx
          simp only [hm1, hm2, hm3, ite_true, ite_false, Multiset.zero_add,
            Multiset.singleton_add, Multiset.map_cons]
          rw [Multiset.add_cons, Multiset.cons_add, hpfx', ih]
        · have hm3 : yEdge (n := n) (n - 1) (by omega) ∈ r.val := heq ▸ he_mem
          have hm1 : xEdge (n := n) (n - 1) (by omega) (by omega) ∉ r.val :=
            hnot _ (by simp; omega) (by intro h; have := h.trans heq; cases this)
          have hm2 : yEdge (n := n) (n - 2) (by omega) ∉ r.val :=
            hnot _ (by simp; omega) (by intro h; have := h.trans heq; simp [yEdge] at this; omega)
          have hpfx' : prefixThroughEdge (yEdge (n - 1) (by omega)) r.val = r.val :=
            heq ▸ hpfx
          simp only [hm1, hm2, hm3, ite_true, ite_false, Multiset.zero_add,
            Multiset.singleton_add, Multiset.map_cons]
          rw [Multiset.add_cons, hpfx', ih]
    have hs1 : n - 2 + 1 = n - 1 := by omega
    simpa [hs1] using hpart M.val
  exact Multiset.map_injective Subtype.val_injective hval

/-- Theorem 1 (DKK Unique Coherent Decomposition): unit-supply flows of total size `t`
are in bijection with pairwise-coherent multisets of `t` routes. -/
noncomputable def flowEquivCohMulti {n t : ℕ} (hn : 2 ≤ n) : Flow n (unitSupply n t) ≃ CohMulti n t where
  toFun := cohMultiOfFlow hn
  invFun := flowOfCohMulti hn
  left_inv := flowOfCohMulti_cohMultiOfFlow hn
  right_inv := cohMultiOfFlow_flowOfCohMulti hn

/-! ### Prefix-splitting clique construction for `ShiftedFlow n` -/

def cliqueCutLists {n : ℕ} (f : Edge n → ℕ) :
    ℕ → List (List (Edge n)) × List (List (Edge n)) × List (List (Edge n))
  | 0 =>
    if h : 2 ≤ n then
      ([[xEdge 1 (by omega) (by omega)]],
       [[yEdge 0 (by omega)]],
       [[yEdge 1 (by omega)]])
    else ([], [], [])
  | m + 1 =>
    let (px, pyp, py) := cliqueCutLists f m
    if h : m + 2 < n then
      let L := px ++ pyp
      ((L.drop (yVal f (m + 2))).map (· ++ [xEdge (m + 2) (by omega) h]),
       py,
       (L.take (yVal f (m + 2) + 1)).map (· ++ [yEdge (m + 2) h]))
    else ([], [], [])

lemma pairwise_append_prefLt {n : ℕ} {a b : List (List (Edge n))}
    (ha : a.Pairwise prefLt) (hb : b.Pairwise prefLt)
    (hab : ∀ x ∈ a, ∀ y ∈ b, prefLt x y) : (a ++ b).Pairwise prefLt :=
  List.pairwise_append.mpr ⟨ha, hb, hab⟩

lemma pairwise_map_snoc_prefLt {n : ℕ} {L : List (List (Edge n))} (e : Edge n)
    (hL : L.Pairwise prefLt) : (L.map (· ++ [e])).Pairwise prefLt := by
  rw [List.pairwise_map]
  refine hL.imp fun {p q} h => ?_
  unfold prefLt at h ⊢
  rw [prefKey_snoc, prefKey_snoc]
  exact lexLtB_append_left [isY e] (prefKey p) (prefKey q) ▸ h

lemma pairwise_prefLe_of_prefLt {n : ℕ} {L : List (List (Edge n))} (hL : L.Pairwise prefLt) :
    L.Pairwise prefLe :=
  hL.imp fun h => lexLeB_iff.mpr (Or.inr h)

lemma nodup_of_pairwise_prefLt {n : ℕ} {L : List (List (Edge n))} (hL : L.Pairwise prefLt) :
    L.Nodup :=
  hL.imp fun h heq => by
    rw [heq] at h; simp [prefLt, lexLtB_irrefl] at h

lemma pairwise_take_succ_drop_le {n : ℕ} {L : List (List (Edge n))}
    (hL : L.Pairwise prefLt) (s : ℕ) :
    ∀ x ∈ L.take (s + 1), ∀ y ∈ L.drop s, prefLe x y := by
  intro x hx y hy
  rw [List.mem_iff_getElem] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  simp only [List.getElem_take, List.getElem_drop]
  simp only [List.length_take] at hi
  simp only [List.length_drop] at hj
  by_cases hlt : i < s + j
  · have hlt' := List.pairwise_iff_getElem.mp hL i (s + j) (by omega) (by omega) hlt
    exact lexLeB_iff.mpr (Or.inr hlt')
  · have heq : i = s + j := by omega
    subst heq; exact lexLeB_refl _

structure CliqueCutInv {n : ℕ} (f : ShiftedFlow n) (k : ℕ)
    (px pyp py : List (List (Edge n))) : Prop where
  hk1 : 1 ≤ k
  hkn : k < n
  len_px : px.length = xVal f.val k + 1
  len_pyp : pyp.length = yVal f.val (k - 1) + 1
  len_py : py.length = yVal f.val k + 1
  mem_px : ∀ p ∈ px, ValidPath 1 (k + 1) p ∧ ∃ q, p = q ++ [xEdge k hk1 hkn]
  mem_pyp : ∀ p ∈ pyp, ValidPath 1 (min n (k + 1)) p ∧ ∃ q, p = q ++ [yEdge (k - 1) (by omega)]
  mem_py : ∀ p ∈ py, ValidPath 1 (min n (k + 2)) p ∧ ∃ q, p = q ++ [yEdge k hkn]
  pw_px : px.Pairwise prefLt
  pw_pyp : pyp.Pairwise prefLt
  pw_py : py.Pairwise prefLt
  coh : LocalCohUpTo k (px ++ pyp ++ py)

lemma cliqueCutLists_inv {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    ∀ m, m + 1 < n →
      let res := cliqueCutLists f.val m
      CliqueCutInv f (m + 1) res.1 res.2.1 res.2.2 := by
  intro m
  induction m with
  | zero =>
    intro h1n
    dsimp only [cliqueCutLists]
    rw [dif_pos hn]
    obtain ⟨hx1, hy0, hy1⟩ := shiftedFlow_v1 hn f
    refine ⟨by omega, h1n, by simp [hx1], by simp [hy0], by simp [hy1], ?_, ?_, ?_,
      by simp, by simp, by simp, fun v hv1 hv2 => by omega⟩
    · intro p hp; rw [List.mem_singleton] at hp; subst hp
      exact ⟨.cons _ (by simp) (by simp) (.nil _), [], rfl⟩
    · intro p hp; rw [List.mem_singleton] at hp; subst hp
      exact ⟨.cons _ (by simp) (by simp) (.nil _), [], rfl⟩
    · intro p hp; rw [List.mem_singleton] at hp; subst hp
      exact ⟨.cons _ (by simp) (by simp) (.nil _), [], rfl⟩
  | succ m ih =>
    intro hmn
    have inv := ih (by omega)
    dsimp only [cliqueCutLists]
    set px := (cliqueCutLists f.val m).1
    set pyp := (cliqueCutLists f.val m).2.1
    set py := (cliqueCutLists f.val m).2.2
    rw [dif_pos hmn]
    set L := px ++ pyp
    have hL_len : L.length = xVal f.val (m + 2) + yVal f.val (m + 2) + 1 := by
      have hbal := shiftedFlow_inner (v := m + 2) (by omega) hmn f
      have h1 : m + 2 - 1 = m + 1 := by omega
      have h2 : m + 2 - 2 = m := by omega
      have h3 : m + 1 - 1 = m := by omega
      rw [h1, h2] at hbal
      have hpxl : px.length = xVal f.val (m + 1) + 1 := inv.len_px
      have hpypl : pyp.length = yVal f.val m + 1 := by simpa [h3] using inv.len_pyp
      simp only [L, List.length_append, hpxl, hpypl]
      omega
    have hL_valid : ∀ p ∈ L, ValidPath 1 (m + 2) p := by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact (inv.mem_px p h1).1
      · have hv := (inv.mem_pyp p h2).1
        have hm : min n (m + 1 + 1) = m + 2 := by omega
        rwa [hm] at hv
    have hL_pw : L.Pairwise prefLt := by
      refine pairwise_append_prefLt inv.pw_px inv.pw_pyp fun x hx y hy => ?_
      obtain ⟨_, q1, rfl⟩ := inv.mem_px x hx
      obtain ⟨_, q2, rfl⟩ := inv.mem_pyp y hy
      unfold prefLt; rw [prefKey_snoc, prefKey_snoc]; rfl
    set px' := (L.drop (yVal f.val (m + 2))).map (· ++ [xEdge (m + 2) (by omega) hmn])
    set py' := (L.take (yVal f.val (m + 2) + 1)).map (· ++ [yEdge (m + 2) hmn])
    have hlen_px' : px'.length = xVal f.val (m + 2) + 1 := by
      simp only [px', List.length_map, List.length_drop, hL_len]; omega
    have hlen_py' : py'.length = yVal f.val (m + 2) + 1 := by
      simp only [py', List.length_map, List.length_take, hL_len]; omega
    have hmem_px' : ∀ p ∈ px', ValidPath 1 (m + 2 + 1) p ∧ ∃ q, p = q ++ [xEdge (m + 2) (by omega) hmn] := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨(hL_valid q (List.mem_of_mem_drop hq)).snoc (by simp) (by simp), q, rfl⟩
    have hmem_py' : ∀ p ∈ py', ValidPath 1 (min n (m + 2 + 2)) p ∧ ∃ q, p = q ++ [yEdge (m + 2) hmn] := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨(hL_valid q (List.mem_of_mem_take hq)).snoc (by simp) (by simp), q, rfl⟩
    have hpw_px' : px'.Pairwise prefLt := pairwise_map_snoc_prefLt _ hL_pw.drop
    have hpw_py' : py'.Pairwise prefLt := pairwise_map_snoc_prefLt _ hL_pw.take
    have hcoh : LocalCohUpTo (m + 2) (px' ++ py ++ py') := by
      intro v hv1 hv2 p₁ hp1 p₂ hp2 a₁ e₁ b₁ a₂ e₂ b₂ heq1 ha1 ht1 heq2 ha2 ht2 hx1 hx2
      by_cases hveq : v = m + 2
      · subst hveq
        rcases edge_of_tail_inner hv1 hmn ht1 with ⟨_, hbad⟩ | ⟨he1y, _⟩
        · rw [hbad] at hx1; contradiction
        rcases edge_of_tail_inner hv1 hmn ht2 with ⟨he2x, _⟩ | ⟨_, hbad⟩
        · have hp1_in : a₁ ∈ L.take (yVal f.val (m + 2) + 1) := by
            have hmem1 : p₁ ∈ px' ∨ p₁ ∈ py ∨ p₁ ∈ py' := by simpa [List.mem_append, or_assoc] using hp1
            rcases hmem1 with h | h | h
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              have hs1 : ValidPath (m + 2) (m + 2 + 1) [xEdge (m + 2) (by omega) hmn] :=
                .cons _ (by simp) (by simp) (.nil _)
              obtain ⟨_, hseq⟩ := ValidPath.split_unique hn heq1 (hL_valid q (List.mem_of_mem_drop hq)) hs1 ha1
              injection hseq with heq _; rw [he1y] at heq; cases heq
            · obtain ⟨hvp, q, rfl⟩ := inv.mem_py p₁ h
              obtain ⟨hq, _⟩ := hvp.of_snoc
              have hm1 : e₁ ∈ q ++ [yEdge (m + 1) (by omega)] := by rw [heq1]; simp
              rcases List.mem_append.mp hm1 with hmq | hms
              · have hb := (hq.mem_bounds hn hmq).2
                have hlt := tail_lt_head hn e₁
                simp only [tail_yEdge] at hb; omega
              · rw [List.mem_singleton] at hms; rw [hms] at ht1; simp at ht1
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              have hs1 : ValidPath (m + 2) (min n (m + 2 + 2)) [yEdge (m + 2) hmn] :=
                .cons _ (by simp) (by simp) (.nil _)
              obtain ⟨hqa, _⟩ := ValidPath.split_unique hn heq1 (hL_valid q (List.mem_of_mem_take hq)) hs1 ha1
              rwa [← hqa]
          have hp2_in : a₂ ∈ L.drop (yVal f.val (m + 2)) := by
            have hmem2 : p₂ ∈ px' ∨ p₂ ∈ py ∨ p₂ ∈ py' := by simpa [List.mem_append, or_assoc] using hp2
            rcases hmem2 with h | h | h
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              have hs1 : ValidPath (m + 2) (m + 2 + 1) [xEdge (m + 2) (by omega) hmn] :=
                .cons _ (by simp) (by simp) (.nil _)
              obtain ⟨hqa, _⟩ := ValidPath.split_unique hn heq2 (hL_valid q (List.mem_of_mem_drop hq)) hs1 ha2
              rwa [← hqa]
            · obtain ⟨hvp, q, rfl⟩ := inv.mem_py p₂ h
              obtain ⟨hq, _⟩ := hvp.of_snoc
              have hm2 : e₂ ∈ q ++ [yEdge (m + 1) (by omega)] := by rw [heq2]; simp
              rcases List.mem_append.mp hm2 with hmq | hms
              · have hb := (hq.mem_bounds hn hmq).2
                have hlt := tail_lt_head hn e₂
                simp only [tail_yEdge] at hb; omega
              · rw [List.mem_singleton] at hms; rw [hms] at ht2; simp at ht2
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
              have hs1 : ValidPath (m + 2) (min n (m + 2 + 2)) [yEdge (m + 2) hmn] :=
                .cons _ (by simp) (by simp) (.nil _)
              obtain ⟨_, hseq⟩ := ValidPath.split_unique hn heq2 (hL_valid q (List.mem_of_mem_take hq)) hs1 ha2
              injection hseq with heq _; rw [he2x] at heq; cases heq
          exact pairwise_take_succ_drop_le hL_pw (yVal f.val (m + 2)) a₁ hp1_in a₂ hp2_in
        · rw [hbad] at hx2; contradiction
      · have hvle : v ≤ m + 1 := by omega
        have strip : ∀ p ∈ px' ++ py ++ py', ∀ a e b, p = a ++ e :: b → ValidPath 1 v a → tail e = v →
            ∃ q ∈ px ++ pyp ++ py, ∃ b', q = a ++ e :: b' := by
          intro p hp a e b heq ha ht
          have hmem : p ∈ px' ∨ p ∈ py ∨ p ∈ py' := by simpa [List.mem_append, or_assoc] using hp
          rcases hmem with h | h | h
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            have hqL : q ∈ L := List.mem_of_mem_drop hq
            cases hbr : b.reverse with
            | nil =>
              have hb0 : b = [] := List.reverse_eq_nil_iff.mp hbr
              subst hb0
              have hlast := congrArg List.getLast? heq
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hlast
              injection hlast with hee; rw [← hee] at ht; simp at ht; omega
            | cons e' bs' =>
              have hbeq : b = bs'.reverse ++ [e'] := by
                have := congrArg List.reverse hbr; simpa using this
              rw [hbeq] at heq
              have heq' : q ++ [xEdge (m + 2) (by omega) hmn] = (a ++ e :: bs'.reverse) ++ [e'] := by
                simpa [List.append_assoc] using heq
              exact ⟨q, by simp [L, List.mem_append] at hqL ⊢; tauto, bs'.reverse, List.append_inj_left' heq' rfl⟩
          · exact ⟨p, by simp [List.mem_append, h], b, heq⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            have hqL : q ∈ L := List.mem_of_mem_take hq
            cases hbr : b.reverse with
            | nil =>
              have hb0 : b = [] := List.reverse_eq_nil_iff.mp hbr
              subst hb0
              have hlast := congrArg List.getLast? heq
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hlast
              injection hlast with hee; rw [← hee] at ht; simp at ht; omega
            | cons e' bs' =>
              have hbeq : b = bs'.reverse ++ [e'] := by
                have := congrArg List.reverse hbr; simpa using this
              rw [hbeq] at heq
              have heq' : q ++ [yEdge (m + 2) hmn] = (a ++ e :: bs'.reverse) ++ [e'] := by
                simpa [List.append_assoc] using heq
              exact ⟨q, by simp [L, List.mem_append] at hqL ⊢; tauto, bs'.reverse, List.append_inj_left' heq' rfl⟩
        obtain ⟨q₁, hq1, b₁', hq1eq⟩ := strip p₁ hp1 a₁ e₁ b₁ heq1 ha1 ht1
        obtain ⟨q₂, hq2, b₂', hq2eq⟩ := strip p₂ hp2 a₂ e₂ b₂ heq2 ha2 ht2
        exact inv.coh v hv1 hvle q₁ hq1 q₂ hq2 a₁ e₁ b₁' a₂ e₂ b₂' hq1eq ha1 ht1 hq2eq ha2 ht2 hx1 hx2
    refine ⟨by omega, hmn, hlen_px', by simpa using inv.len_py, hlen_py',
      hmem_px', ?_, hmem_py', hpw_px', inv.pw_py, hpw_py', hcoh⟩
    · intro p hp
      obtain ⟨hvp, q, hq⟩ := inv.mem_py p hp
      have h1 : m + 2 - 1 = m + 1 := by omega
      have h2 : min n (m + 2 + 1) = min n (m + 1 + 2) := by omega
      rw [h2]; exact ⟨hvp, q, by simpa [h1] using hq⟩

/-- The `(n + 1)`-element maximal coherent clique associated to `f : ShiftedFlow n`. -/
noncomputable def cliqueOf {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) : Finset (Route n) := by
  have inv := cliqueCutLists_inv hn f (n - 2) (by omega)
  set res := cliqueCutLists f.val (n - 2)
  set all := res.1 ++ res.2.1 ++ res.2.2
  have hall_valid : ∀ p ∈ all, ValidPath 1 n p := by
    intro p hp
    have hmem : p ∈ res.1 ∨ p ∈ res.2.1 ∨ p ∈ res.2.2 := by
      simpa [all, List.mem_append, or_assoc] using hp
    rcases hmem with h | h | h
    · have hvp := (inv.mem_px p h).1
      have : n - 2 + 1 + 1 = n := by omega
      rwa [this] at hvp
    · have hvp := (inv.mem_pyp p h).1
      have : min n (n - 2 + 1 + 1) = n := by omega
      rwa [this] at hvp
    · have hvp := (inv.mem_py p h).1
      have : min n (n - 2 + 1 + 2) = n := by omega
      rwa [this] at hvp
  exact (all.attach.map fun ⟨p, hp⟩ => (⟨p, hall_valid p hp⟩ : Route n)).toFinset

lemma mem_cliqueOf_iff {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r : Route n) :
    r ∈ cliqueOf hn f ↔
      r.val ∈ (cliqueCutLists f.val (n - 2)).1 ++
        (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2 := by
  unfold cliqueOf
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨p, hp, heq⟩
    have hval : p = r.val := congrArg Subtype.val heq
    rwa [← hval]
  · intro hr
    exact ⟨r.val, hr, Subtype.ext rfl⟩

lemma cliqueOf_nodup_raw {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    ((cliqueCutLists f.val (n - 2)).1 ++
     (cliqueCutLists f.val (n - 2)).2.1 ++
     (cliqueCutLists f.val (n - 2)).2.2).Nodup := by
  have inv := cliqueCutLists_inv hn f (n - 2) (by omega)
  set px := (cliqueCutLists f.val (n - 2)).1
  set pyp := (cliqueCutLists f.val (n - 2)).2.1
  set py := (cliqueCutLists f.val (n - 2)).2.2
  have hdisj : ∀ (e₁ e₂ : Edge n) (A B : List (List (Edge n))), e₁ ≠ e₂ →
      (∀ p ∈ A, ∃ q, p = q ++ [e₁]) → (∀ p ∈ B, ∃ q, p = q ++ [e₂]) →
      ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    intro e₁ e₂ A B hne hA hB a haA b hbB hab
    subst hab
    obtain ⟨q₁, h1⟩ := hA a haA
    obtain ⟨q₂, h2⟩ := hB a hbB
    have hlast := congrArg List.getLast? (h1.symm.trans h2)
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hlast
    injection hlast with hee
    exact hne hee
  have hd12 := hdisj _ _ px pyp (by intro h; cases h)
    (fun p hp => (inv.mem_px p hp).2) (fun p hp => (inv.mem_pyp p hp).2)
  have hd13 := hdisj _ _ px py (by intro h; cases h)
    (fun p hp => (inv.mem_px p hp).2) (fun p hp => (inv.mem_py p hp).2)
  have hd23 := hdisj _ _ pyp py
    (by intro h; simp [yEdge] at h)
    (fun p hp => (inv.mem_pyp p hp).2) (fun p hp => (inv.mem_py p hp).2)
  have h12 : (px ++ pyp).Nodup := List.nodup_append.mpr
    ⟨nodup_of_pairwise_prefLt inv.pw_px, nodup_of_pairwise_prefLt inv.pw_pyp, hd12⟩
  refine List.nodup_append.mpr ⟨h12, nodup_of_pairwise_prefLt inv.pw_py, fun a ha12 b hb3 => ?_⟩
  rcases List.mem_append.mp ha12 with ha1 | ha2
  · exact hd13 a ha1 b hb3
  · exact hd23 a ha2 b hb3

lemma cliqueOf_card {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    (cliqueOf hn f).card = n + 1 := by
  have inv := cliqueCutLists_inv hn f (n - 2) (by omega)
  have hnd := cliqueOf_nodup_raw hn f
  unfold cliqueOf
  dsimp only
  rw [List.toFinset_card_of_nodup, List.length_map, List.length_attach,
      List.length_append, List.length_append, inv.len_px, inv.len_pyp, inv.len_py]
  · have hvn := shiftedFlow_vn hn f
    have h1 : n - 2 + 1 = n - 1 := by omega
    have h2 : n - 1 - 1 = n - 2 := by omega
    rw [h1, h2]; omega
  · refine List.Nodup.map (fun a b h => Subtype.ext (congrArg (fun r : Route n => r.val) h)) ?_
    exact List.nodup_attach.mpr hnd

lemma cliqueOf_coherent {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    ∀ r₁ ∈ cliqueOf hn f, ∀ r₂ ∈ cliqueOf hn f, Coherent r₁ r₂ := by
  intro r₁ hr1 r₂ hr2
  rw [mem_cliqueOf_iff] at hr1 hr2
  have inv := cliqueCutLists_inv hn f (n - 2) (by omega)
  have hloc : LocalCohUpTo (n - 1) ((cliqueCutLists f.val (n - 2)).1 ++
      (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2) :=
    fun v hv1 hv2 => inv.coh v hv1 (by omega)
  exact coherent_of_localCohUpTo hn hloc hr1 hr2

/-! ### Prefix coverage: every prefix in `cliqueCutLists f m` extends to a route in `cliqueOf f`,
and every prefix of a route in `cliqueOf f` lies in `cliqueCutLists f m`! -/

lemma cliqueCutLists_step_mem {n : ℕ} (f : ShiftedFlow n) (m : ℕ) (hmn : m + 2 < n) :
    let res := cliqueCutLists f.val m
    let res' := cliqueCutLists f.val (m + 1)
    (∀ p ∈ res.1 ++ res.2.1,
      (p ++ [xEdge (m + 2) (by omega) hmn] ∈ res'.1) ∨
      (p ++ [yEdge (m + 2) hmn] ∈ res'.2.2)) ∧
    (∀ p ∈ res'.1, ∃ q ∈ res.1 ++ res.2.1, p = q ++ [xEdge (m + 2) (by omega) hmn]) ∧
    (∀ p ∈ res'.2.2, ∃ q ∈ res.1 ++ res.2.1, p = q ++ [yEdge (m + 2) hmn]) ∧
    res'.2.1 = res.2.2 := by
  dsimp only [cliqueCutLists]
  rw [dif_pos hmn]
  set L := (cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, rfl⟩
  · rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    by_cases his : i ≤ yVal f.val (m + 2)
    · right
      refine List.mem_map.mpr ⟨L[i], ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp only [List.length_take]; omega, by simp⟩
    · left
      refine List.mem_map.mpr ⟨L[i], ?_, rfl⟩
      rw [List.mem_iff_getElem]
      refine ⟨i - yVal f.val (m + 2), by simp only [List.length_drop]; omega, ?_⟩
      simp only [List.getElem_drop]
      congr 1; omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨q, List.mem_of_mem_drop hq, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨q, List.mem_of_mem_take hq, rfl⟩

lemma cliqueCutLists_extends {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    ∀ d m, m + d = n - 2 →
      ∀ p ∈ (cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1 ++ (cliqueCutLists f.val m).2.2,
      ∃ r ∈ cliqueOf hn f, ∃ s, r.val = p ++ s := by
  intro d
  induction d with
  | zero =>
    intro m hmd p hp
    have hm : m = n - 2 := by omega
    subst hm
    have inv := cliqueCutLists_inv hn f (n - 2) (by omega)
    have hvp : ValidPath 1 n p := by
      have hmem : p ∈ (cliqueCutLists f.val (n - 2)).1 ∨
          p ∈ (cliqueCutLists f.val (n - 2)).2.1 ∨ p ∈ (cliqueCutLists f.val (n - 2)).2.2 := by
        simpa [List.mem_append, or_assoc] using hp
      rcases hmem with h | h | h
      · have h1 := (inv.mem_px p h).1
        rwa [show n - 2 + 1 + 1 = n by omega] at h1
      · have h1 := (inv.mem_pyp p h).1
        rwa [min_eq_left (by omega)] at h1
      · have h1 := (inv.mem_py p h).1
        rwa [min_eq_left (by omega)] at h1
    exact ⟨⟨p, hvp⟩, (mem_cliqueOf_iff hn f ⟨p, hvp⟩).mpr hp, [], by simp⟩
  | succ d ih =>
    intro m hmd p hp
    have hmn : m + 2 < n := by omega
    obtain ⟨hext, _, _, hpyeq⟩ := cliqueCutLists_step_mem f m hmn
    have hmem : p ∈ (cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1 ∨
        p ∈ (cliqueCutLists f.val m).2.2 := List.mem_append.mp hp
    rcases hmem with h12 | h3
    · rcases hext p h12 with hx | hy
      · obtain ⟨r, hr, s, hrs⟩ := ih (m + 1) (by omega) (p ++ [xEdge (m + 2) (by omega) hmn])
          (by simp [List.mem_append, hx])
        exact ⟨r, hr, xEdge (m + 2) (by omega) hmn :: s, by simpa [List.append_assoc] using hrs⟩
      · obtain ⟨r, hr, s, hrs⟩ := ih (m + 1) (by omega) (p ++ [yEdge (m + 2) hmn])
          (by simp [List.mem_append, hy])
        exact ⟨r, hr, yEdge (m + 2) hmn :: s, by simpa [List.append_assoc] using hrs⟩
    · have h3' : p ∈ (cliqueCutLists f.val (m + 1)).2.1 := hpyeq ▸ h3
      exact ih (m + 1) (by omega) p (by simp [List.mem_append, h3'])

lemma cliqueOf_mem_edge_prefix {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    ∀ m, (hmn : m + 1 < n) →
      ∀ r ∈ cliqueOf hn f, ∀ e : Edge n, e ∈ r.val →
        (e = xEdge (m + 1) (by omega) hmn → prefixThroughEdge e r.val ∈ (cliqueCutLists f.val m).1) ∧
        (e = yEdge m (by omega) → prefixThroughEdge e r.val ∈ (cliqueCutLists f.val m).2.1) ∧
        (e = yEdge (m + 1) hmn → prefixThroughEdge e r.val ∈ (cliqueCutLists f.val m).2.2) := by
  -- Prove by downward induction on d = (n - 2) - m: any route prefix at level m+1 comes from level m!
  have hdown : ∀ d m, m + d = n - 2 →
      ∀ r ∈ cliqueOf hn f,
        ∃ p ∈ (cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1 ++ (cliqueCutLists f.val m).2.2,
          ∃ s, r.val = p ++ s := by
    intro d
    induction d with
    | zero =>
      intro m hmd r hr
      have hm : m = n - 2 := by omega
      subst hm
      exact ⟨r.val, (mem_cliqueOf_iff hn f r).mp hr, [], by simp⟩
    | succ d ih =>
      intro m hmd r hr
      obtain ⟨p, hp, s, hrs⟩ := ih (m + 1) (by omega) r hr
      have hmn : m + 2 < n := by omega
      obtain ⟨_, hxback, hyback, hpyeq⟩ := cliqueCutLists_step_mem f m hmn
      have hmem : p ∈ (cliqueCutLists f.val (m + 1)).1 ∨
          p ∈ (cliqueCutLists f.val (m + 1)).2.1 ∨ p ∈ (cliqueCutLists f.val (m + 1)).2.2 := by
        simpa [List.mem_append, or_assoc] using hp
      rcases hmem with h1 | h2 | h3
      · obtain ⟨q, hq, rfl⟩ := hxback p h1
        exact ⟨q, List.mem_append_left _ hq, xEdge (m + 2) (by omega) hmn :: s,
          by simpa [List.append_assoc] using hrs⟩
      · exact ⟨p, by simp [List.mem_append, hpyeq ▸ h2], s, hrs⟩
      · obtain ⟨q, hq, rfl⟩ := hyback p h3
        exact ⟨q, List.mem_append_left _ hq, yEdge (m + 2) hmn :: s,
          by simpa [List.append_assoc] using hrs⟩
  intro m hmn r hr e he
  obtain ⟨p, hp, s, hrs⟩ := hdown ((n - 2) - m) m (by omega) r hr
  have inv := cliqueCutLists_inv hn f m hmn
  have hmem : p ∈ (cliqueCutLists f.val m).1 ∨
      p ∈ (cliqueCutLists f.val m).2.1 ∨ p ∈ (cliqueCutLists f.val m).2.2 := by
    simpa [List.mem_append, or_assoc] using hp
  have hmatch : ∀ e₀, (∃ q, p = q ++ [e₀]) → ValidPath 1 (head e₀) p →
      e = e₀ → prefixThroughEdge e r.val = p := by
    rintro e₀ ⟨q, rfl⟩ hvp heq
    obtain ⟨hq, _⟩ := hvp.of_snoc
    have hnot : e₀ ∉ q := fun hm => by
      have hb := (hq.mem_bounds hn hm).2; have hlt := tail_lt_head hn e₀; omega
    rw [heq, hrs, List.append_assoc, List.singleton_append, prefixThroughEdge_eq hnot]
  have hnot_in_tail : ∀ e₀, (∃ q, p = q ++ [e₀]) → ValidPath 1 (head e₀) p →
      tail e₀ ≤ m + 1 → m + 2 ≤ head e₀ →
      e ≠ e₀ → tail e ≤ m + 1 → m + 2 ≤ head e → e ∉ r.val := by
    rintro e₀ ⟨q, rfl⟩ hvp ht0 hh0 hne hte hhe hmemr
    rw [hrs] at hmemr
    rcases List.mem_append.mp hmemr with hm1 | hm2
    · rcases List.mem_append.mp hm1 with hmq | hms
      · obtain ⟨hq, _⟩ := hvp.of_snoc
        have hb := (hq.mem_bounds hn hmq).2
        omega
      · rw [List.mem_singleton] at hms; exact hne hms
    · have hs : ValidPath (head e₀) n s := (hrs ▸ r.prop).of_prefix_append hvp
      have hb := (hs.mem_bounds hn hm2).1
      omega
  have hcase : ∀ (e_target : Edge n), tail e_target ≤ m + 1 → m + 2 ≤ head e_target → e = e_target →
      (e_target = xEdge (m + 1) (by omega) hmn → prefixThroughEdge e r.val ∈ (cliqueCutLists f.val m).1) ∧
      (e_target = yEdge m (by omega) → prefixThroughEdge e r.val ∈ (cliqueCutLists f.val m).2.1) ∧
      (e_target = yEdge (m + 1) hmn → prefixThroughEdge e r.val ∈ (cliqueCutLists f.val m).2.2) := by
    intro e_target htet hhet he_eq
    rcases hmem with hp1 | hp2 | hp3
    · obtain ⟨hvp, hsn⟩ := inv.mem_px p hp1
      have hvp' : ValidPath 1 (head (xEdge (m + 1) (by omega) hmn)) p := by
        simpa [head_xEdge] using hvp
      have he0 : e = xEdge (m + 1) (by omega) hmn := by
        by_contra hne
        exact hnot_in_tail _ hsn hvp' (by simp) (by simp) hne (he_eq ▸ htet) (he_eq ▸ hhet) he
      refine ⟨fun _ => ?_, fun hbad => ?_, fun hbad => ?_⟩
      · rwa [hmatch _ hsn hvp' he0]
      · exfalso; have := he0.symm.trans (he_eq.trans hbad); cases this
      · exfalso; have := he0.symm.trans (he_eq.trans hbad); cases this
    · obtain ⟨hvp, hsn⟩ := inv.mem_pyp p hp2
      have hvp' : ValidPath 1 (head (yEdge (n := n) m (by omega))) p := by
        have hm2 : min n (m + 2) = min n (m + 1 + 1) := by omega
        simpa [head_yEdge, hm2] using hvp
      have hsn' : ∃ q, p = q ++ [yEdge m (by omega)] := by
        simpa [show m + 1 - 1 = m by omega] using hsn
      have he0 : e = yEdge m (by omega) := by
        by_contra hne
        exact hnot_in_tail _ hsn' hvp' (by simp) (by simp; omega) hne (he_eq ▸ htet) (he_eq ▸ hhet) he
      refine ⟨fun hbad => ?_, fun _ => ?_, fun hbad => ?_⟩
      · exfalso; have := he0.symm.trans (he_eq.trans hbad); cases this
      · rwa [hmatch _ hsn' hvp' he0]
      · exfalso; have := he0.symm.trans (he_eq.trans hbad); simp [yEdge] at this
    · obtain ⟨hvp, hsn⟩ := inv.mem_py p hp3
      have hvp' : ValidPath 1 (head (yEdge (n := n) (m + 1) hmn)) p := by
        simpa [head_yEdge] using hvp
      have he0 : e = yEdge (m + 1) hmn := by
        by_contra hne
        exact hnot_in_tail _ hsn hvp' (by simp) (by simp; omega) hne (he_eq ▸ htet) (he_eq ▸ hhet) he
      refine ⟨fun hbad => ?_, fun hbad => ?_, fun _ => ?_⟩
      · exfalso; have := he0.symm.trans (he_eq.trans hbad); cases this
      · exfalso; have := he0.symm.trans (he_eq.trans hbad); simp [yEdge] at this
      · rwa [hmatch _ hsn hvp' he0]
  refine ⟨fun h => (hcase _ (by simp) (by simp) h).1 rfl,
          fun h => (hcase _ (by simp) (by simp; omega) h).2.1 rfl,
          fun h => (hcase _ (by simp) (by simp; omega) h).2.2 rfl⟩

noncomputable def edgePrefSet {n : ℕ} (C : Finset (Route n)) (e : Edge n) : Finset (List (Edge n)) :=
  (C.filter fun r => e ∈ r.val).image fun r => prefixThroughEdge e r.val

lemma cliqueOf_edgePrefSet_eq {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (m : ℕ) (hmn : m + 1 < n) :
    edgePrefSet (cliqueOf hn f) (xEdge (m + 1) (by omega) hmn) = (cliqueCutLists f.val m).1.toFinset ∧
    edgePrefSet (cliqueOf hn f) (yEdge m (by omega)) = (cliqueCutLists f.val m).2.1.toFinset ∧
    edgePrefSet (cliqueOf hn f) (yEdge (m + 1) hmn) = (cliqueCutLists f.val m).2.2.toFinset := by
  have inv := cliqueCutLists_inv hn f m hmn
  have hback : ∀ (e : Edge n) (L : List (List (Edge n))),
      (∀ p ∈ L, ValidPath 1 (head e) p ∧ ∃ q, p = q ++ [e]) →
      (∀ p ∈ L, p ∈ (cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1 ++ (cliqueCutLists f.val m).2.2) →
      (∀ r ∈ cliqueOf hn f, e ∈ r.val → prefixThroughEdge e r.val ∈ L) →
      edgePrefSet (cliqueOf hn f) e = L.toFinset := by
    intro e L hL hLsub hforw
    ext p
    simp only [edgePrefSet, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨r, ⟨hr, he⟩, rfl⟩
      exact hforw r hr he
    · intro hp
      obtain ⟨r, hr, s, hrs⟩ := cliqueCutLists_extends hn f ((n - 2) - m) m (by omega) p (hLsub p hp)
      obtain ⟨hvp, q, rfl⟩ := hL p hp
      obtain ⟨hq, _⟩ := hvp.of_snoc
      have hnot : e ∉ q := fun hm => by
        have hb := (hq.mem_bounds hn hm).2; have hlt := tail_lt_head hn e; omega
      have he_mem : e ∈ r.val := by rw [hrs]; simp
      refine ⟨r, ⟨hr, he_mem⟩, ?_⟩
      rw [hrs, List.append_assoc, List.singleton_append, prefixThroughEdge_eq hnot]
  refine ⟨?_, ?_, ?_⟩
  · refine hback _ _ (fun p hp => ?_) (fun p hp => by simp [List.mem_append, hp])
      (fun r hr he => (cliqueOf_mem_edge_prefix hn f m hmn r hr _ he).1 rfl)
    obtain ⟨hvp, hsn⟩ := inv.mem_px p hp
    exact ⟨by simpa [head_xEdge] using hvp, hsn⟩
  · refine hback _ _ (fun p hp => ?_) (fun p hp => by simp [List.mem_append, hp])
      (fun r hr he => (cliqueOf_mem_edge_prefix hn f m hmn r hr _ he).2.1 rfl)
    obtain ⟨hvp, hsn⟩ := inv.mem_pyp p hp
    have h1 : m + 1 - 1 = m := by omega
    have h2 : min n (m + 2) = min n (m + 1 + 1) := by omega
    exact ⟨by simpa [head_yEdge, h2] using hvp, by simpa [h1] using hsn⟩
  · refine hback _ _ (fun p hp => ?_) (fun p hp => by simp [List.mem_append, hp])
      (fun r hr he => (cliqueOf_mem_edge_prefix hn f m hmn r hr _ he).2.2 rfl)
    obtain ⟨hvp, hsn⟩ := inv.mem_py p hp
    exact ⟨by simpa [head_yEdge] using hvp, hsn⟩

lemma cliqueOf_edgePrefSet_card {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (e : Edge n) :
    (edgePrefSet (cliqueOf hn f) e).card = f.val e + 1 := by
  rcases e with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hmn : j + 1 < n := by omega
    have inv := cliqueCutLists_inv hn f j hmn
    have heq := (cliqueOf_edgePrefSet_eq hn f j hmn).1
    have hxe : xEdge (n := n) (j + 1) (by omega) hmn = .inl ⟨j, hj⟩ := by simp [xEdge]
    rw [← hxe, heq, List.toFinset_card_of_nodup (nodup_of_pairwise_prefLt inv.pw_px), inv.len_px,
        xVal_eq f.val (j + 1) (by omega) hmn]
  · by_cases hj0 : j = 0
    · subst hj0
      have inv := cliqueCutLists_inv hn f 0 (by omega)
      have heq := (cliqueOf_edgePrefSet_eq hn f 0 (by omega)).2.1
      have hye : yEdge (n := n) 0 hj = .inr ⟨0, hj⟩ := rfl
      rw [← hye, heq, List.toFinset_card_of_nodup (nodup_of_pairwise_prefLt inv.pw_pyp), inv.len_pyp]
      simp [yVal_eq f.val 0 hj]
    · have inv := cliqueCutLists_inv hn f (j - 1) (by omega)
      have heq := (cliqueOf_edgePrefSet_eq hn f (j - 1) (by omega)).2.2
      have h1 : j - 1 + 1 = j := by omega
      have hye : yEdge (n := n) (j - 1 + 1) (by omega) = .inr ⟨j, hj⟩ := by
        simp only [yEdge]; congr 1; apply Fin.ext; dsimp only; omega
      rw [← hye, heq, List.toFinset_card_of_nodup (nodup_of_pairwise_prefLt inv.pw_py), inv.len_py]
      simp only [h1, yVal_eq f.val j hj]

lemma cliqueOf_injective {n : ℕ} (hn : 2 ≤ n) {f g : ShiftedFlow n}
    (h : cliqueOf hn f = cliqueOf hn g) : f = g := by
  apply Subtype.ext; funext e
  have hf := cliqueOf_edgePrefSet_card hn f e
  have hg := cliqueOf_edgePrefSet_card hn g e
  rw [h] at hf
  omega

/-! ### Every coherent set `S` is contained in some `cliqueOf hn f`, hence `cliqueOf hn f` is maximal -/

lemma exists_cliqueOf_subset {n : ℕ} (hn : 2 ≤ n) (S : Finset (Route n))
    (hS : ∀ r₁ ∈ S, ∀ r₂ ∈ S, Coherent r₁ r₂) :
    ∃ f : ShiftedFlow n, S ⊆ cliqueOf hn f := by
  -- Build a partial shifted flow step-by-step for m = 0 .. n - 2!
  -- State: for each m (m + 1 < n), there exists a partial function `f : Edge n → ℕ` satisfying
  -- ShiftedFlow equations up to k = m + 1, such that all prefixes of S at cut m+1 lie in cliqueCutLists f m!
  have hbuild : ∀ m, m + 1 < n →
      ∃ f : Edge n → ℕ,
        xVal f 1 = 0 ∧ yVal f 0 = 0 ∧ yVal f 1 = 0 ∧
        (∀ v, 2 ≤ v → v ≤ m + 1 →
          xVal f (v - 1) + yVal f (v - 2) + 1 = xVal f v + yVal f v) ∧
        (∀ r ∈ S, ∃ p ∈ (cliqueCutLists f m).1 ++ (cliqueCutLists f m).2.1 ++ (cliqueCutLists f m).2.2,
          ∃ s, r.val = p ++ s) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => 0, by simp [xVal], by simp [yVal], by simp [yVal],
        fun v hv1 hv2 => by omega, ?_⟩
      intro r _
      dsimp only [cliqueCutLists]
      rw [dif_pos hn]
      cases hr : r.val with
      | nil => have := r.prop; rw [hr] at this; cases this; omega
      | cons e es =>
        have hp := r.prop; rw [hr] at hp
        cases hp with
        | cons _ ht _ _ =>
          rcases edge_of_tail_one hn ht with heq | heq | heq
          · exact ⟨[e], by simp [heq], es, rfl⟩
          · exact ⟨[e], by simp [heq], es, rfl⟩
          · exact ⟨[e], by simp [heq], es, rfl⟩
    | succ m ih =>
      intro hmn
      obtain ⟨f0, hx1, hy0, hy1, hinner0, hcov0⟩ := ih (by omega)
      -- First extend f0 arbitrarily to a dummy ShiftedFlow? No, just check invariants of cliqueCutLists f0 m!
      -- Wait: even simpler! Extend f0 to a full ShiftedFlow `fFull` by setting y_v = 0, x_v = in + 1 for v > m + 1!
      -- Wait: we only need L = (cliqueCutLists f0 m).1 ++ (cliqueCutLists f0 m).2.1 to be strictly sorted
      -- of length xVal f0 (m + 1) + yVal f0 m + 2!
      -- Let's construct a valid ShiftedFlow `g0` agreeing with `f0` for all tail ≤ m + 1!
      have hg0 : ∃ g0 : ShiftedFlow n, ∀ e, tail e ≤ m + 1 → g0.val e = f0 e := by
        -- Define by recursion on v = m + 2 .. n - 1: set y_v = 0, x_v = x_{v-1} + y_{v-2} + 1
        have hrec : ∀ d, m + 1 + d < n →
            ∃ g : Edge n → ℕ,
              (∀ e, tail e ≤ m + 1 → g e = f0 e) ∧
              (∀ v, 2 ≤ v → v ≤ m + 1 + d →
                xVal g (v - 1) + yVal g (v - 2) + 1 = xVal g v + yVal g v) := by
          intro d
          induction d with
          | zero =>
            intro _; exact ⟨f0, fun _ _ => rfl, fun v hv1 hv2 => hinner0 v hv1 (by omega)⟩
          | succ d ihd =>
            intro hd
            obtain ⟨g, hg_eq, hg_in⟩ := ihd (by omega)
            let v0 := m + 1 + (d + 1)
            let ex := xEdge (n := n) v0 (by omega) hd
            let ey := yEdge (n := n) v0 hd
            let g' : Edge n → ℕ := fun e =>
              if e = ex then xVal g (v0 - 1) + yVal g (v0 - 2) + 1
              else if e = ey then 0 else g e
            have hkeep : ∀ e, tail e < v0 → g' e = g e := by
              intro e hlt
              have h1 : e ≠ ex := fun h => by rw [h] at hlt; simp [ex] at hlt
              have h2 : e ≠ ey := fun h => by rw [h] at hlt; simp [ey] at hlt
              simp [g', h1, h2]
            have hx_keep : ∀ k, k < v0 → xVal g' k = xVal g k := by
              intro k hk; unfold xVal; split_ifs with h
              · exact hkeep _ (by simp [hk])
              · rfl
            have hy_keep : ∀ k, k < v0 → yVal g' k = yVal g k := by
              intro k hk; unfold yVal; split_ifs with h
              · exact hkeep _ (by simp; omega)
              · rfl
            refine ⟨g', fun e he => (hkeep e (by omega)).trans (hg_eq e he), fun v hv1 hv2 => ?_⟩
            by_cases hveq : v = v0
            · subst hveq
              rw [hx_keep (v0 - 1) (by omega), hy_keep (v0 - 2) (by omega),
                  xVal_eq g' v0 (by omega) hd, yVal_eq g' v0 hd]
              have hne : ey ≠ ex := by intro h; simp [ex, ey, xEdge, yEdge] at h
              simp [g', ex, ey, hne]
            · rw [hx_keep (v - 1) (by omega), hy_keep (v - 2) (by omega),
                  hx_keep v (by omega), hy_keep v (by omega)]
              exact hg_in v hv1 (by omega)
        obtain ⟨g, hgeq, hgin⟩ := hrec ((n - 1) - (m + 1)) (by omega)
        have h1 : xVal g 1 = 0 := by rw [xVal_eq g 1 (by omega) (by omega), hgeq _ (by simp), ← xVal_eq f0 1 (by omega) (by omega), hx1]
        have h2 : yVal g 0 = 0 := by rw [yVal_eq g 0 (by omega), hgeq _ (by simp), ← yVal_eq f0 0 (by omega), hy0]
        have h3 : yVal g 1 = 0 := by rw [yVal_eq g 1 (by omega), hgeq _ (by simp), ← yVal_eq f0 1 (by omega), hy1]
        exact ⟨mkShiftedFlow hn g h1 h2 h3 (fun v hv1 hv2 => hgin v hv1 (by omega)), hgeq⟩
      obtain ⟨g0, hg0_eq⟩ := hg0
      -- Show cliqueCutLists g0.val m = cliqueCutLists f0 m
      have hcut_eq : ∀ k, k ≤ m → cliqueCutLists g0.val k = cliqueCutLists f0 k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hkm
          dsimp only [cliqueCutLists]
          rw [ihk (by omega)]
          split_ifs with hk
          · have hyk : yVal g0.val (k + 2) = yVal f0 (k + 2) := by
              rw [yVal_eq g0.val (k + 2) hk, yVal_eq f0 (k + 2) hk]
              exact hg0_eq _ (by simp; omega)
            rw [hyk]
          · rfl
      have inv := cliqueCutLists_inv hn g0 m (by omega)
      rw [hcut_eq m le_rfl] at inv
      set px := (cliqueCutLists f0 m).1
      set pyp := (cliqueCutLists f0 m).2.1
      set py := (cliqueCutLists f0 m).2.2
      set L := px ++ pyp
      have hL_valid : ∀ p ∈ L, ValidPath 1 (m + 2) p := by
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact (inv.mem_px p h1).1
        · have hv := (inv.mem_pyp p h2).1
          have hm : min n (m + 1 + 1) = m + 2 := by omega
          rwa [hm] at hv
      have hL_pw : L.Pairwise prefLt := by
        refine pairwise_append_prefLt inv.pw_px inv.pw_pyp fun x hx y hy => ?_
        obtain ⟨_, q1, rfl⟩ := inv.mem_px x hx
        obtain ⟨_, q2, rfl⟩ := inv.mem_pyp y hy
        unfold prefLt; rw [prefKey_snoc, prefKey_snoc]; rfl
      have hL_len : L.length = xVal f0 (m + 1) + yVal f0 m + 2 := by
        have h1 : xVal g0.val (m + 1) = xVal f0 (m + 1) := by
          rw [xVal_eq _ _ (by omega) (by omega), xVal_eq _ _ (by omega) (by omega)]; exact hg0_eq _ (by simp)
        have h2 : yVal g0.val m = yVal f0 m := by
          rw [yVal_eq _ _ (by omega), yVal_eq _ _ (by omega)]; exact hg0_eq _ (by simp)
        have h3 : m + 1 - 1 = m := by omega
        have hpxl : px.length = xVal g0.val (m + 1) + 1 := inv.len_px
        have hpypl : pyp.length = yVal g0.val m + 1 := by simpa [h3] using inv.len_pyp
        simp only [L, List.length_append, hpxl, hpypl, h1, h2]; omega
      -- Choose split index s = max ({0} ∪ {i < L.length | ∃ r ∈ S, ∃ b, r.val = L[i] ++ y_{m+2} :: b})
      let idxSet : Finset ℕ := (Finset.range L.length).filter fun i =>
        ∃ (hi : i < L.length) (r : Route n), r ∈ S ∧ ∃ b, r.val = L[i] ++ yEdge (m + 2) hmn :: b
      let s : ℕ := if hne : idxSet.Nonempty then idxSet.max' hne else 0
      have hs_lt : s < L.length := by
        dsimp only [s]
        split_ifs with hne
        · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem idxSet hne)).1
        · omega
      -- Define f1 agreeing with f0 except at x_{m+2} and y_{m+2}!
      let ex := xEdge (n := n) (m + 2) (by omega) hmn
      let ey := yEdge (n := n) (m + 2) hmn
      let f1 : Edge n → ℕ := fun e =>
        if e = ey then s else if e = ex then L.length - 1 - s else f0 e
      have hf1_keep : ∀ e, tail e ≤ m + 1 → f1 e = f0 e := by
        intro e he
        have h1 : e ≠ ey := fun h => by rw [h] at he; simp [ey] at he
        have h2 : e ≠ ex := fun h => by rw [h] at he; simp [ex] at he
        simp [f1, h1, h2]
      have hf1_x : ∀ k, k ≤ m + 1 → xVal f1 k = xVal f0 k := by
        intro k hk; unfold xVal; split_ifs with h
        · exact hf1_keep _ (by simp [hk])
        · rfl
      have hf1_y : ∀ k, k ≤ m + 1 → yVal f1 k = yVal f0 k := by
        intro k hk; unfold yVal; split_ifs with h
        · exact hf1_keep _ (by simp; omega)
        · rfl
      have hcut1 : ∀ k, k ≤ m → cliqueCutLists f1 k = cliqueCutLists f0 k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hkm
          dsimp only [cliqueCutLists]
          rw [ihk (by omega), hf1_y (k + 2) (by omega)]
      have hy_m2 : yVal f1 (m + 2) = s := by
        rw [yVal_eq f1 (m + 2) hmn]; simp [f1, ey]
      have hx_m2 : xVal f1 (m + 2) = L.length - 1 - s := by
        rw [xVal_eq f1 (m + 2) (by omega) hmn]
        have hne : ex ≠ ey := by intro h; simp [ex, ey, xEdge, yEdge] at h
        simp [f1, ex, hne]
      refine ⟨f1, by rw [hf1_x 1 (by omega), hx1], by rw [hf1_y 0 (by omega), hy0],
        by rw [hf1_y 1 (by omega), hy1], ?_, ?_⟩
      · intro v hv1 hv2
        by_cases hveq : v = m + 2
        · subst hveq
          have h1 : m + 2 - 1 = m + 1 := by omega
          have h2 : m + 2 - 2 = m := by omega
          rw [h1, h2, hf1_x (m + 1) le_rfl, hf1_y m (by omega), hx_m2, hy_m2]
          omega
        · rw [hf1_x (v - 1) (by omega), hf1_y (v - 2) (by omega),
              hf1_x v (by omega), hf1_y v (by omega)]
          exact hinner0 v hv1 (by omega)
      · intro r hrS
        obtain ⟨p, hp, s_rem, hrs⟩ := hcov0 r hrS
        dsimp only [cliqueCutLists]
        rw [hcut1 m le_rfl, dif_pos hmn, hy_m2]
        have hmem : p ∈ L ∨ p ∈ py := List.mem_append.mp hp
        rcases hmem with hpL | hppy
        · -- p ∈ L has ValidPath 1 (m + 2), so s_rem is nonempty starting with x_{m+2} or y_{m+2}!
          have hvp := hL_valid p hpL
          have hs_vp : ValidPath (m + 2) n s_rem := (hrs ▸ r.prop).of_prefix_append hvp
          cases hs_vp with
          | nil _ => omega
          | @cons _ _ _ e es' ht hh hs' =>
            rw [List.mem_iff_getElem] at hpL
            obtain ⟨i, hi, rfl⟩ := hpL
            rcases edge_of_tail_inner (by omega) hmn ht with ⟨heq, _⟩ | ⟨heq, _⟩
            · -- r leaves m + 2 via x_{m+2}: show s ≤ i!
              have hsi : s ≤ i := by
                dsimp only [s]
                split_ifs with hne
                · have hmax_mem := Finset.max'_mem idxSet hne
                  obtain ⟨_, hs_lt', r_y, hr_yS, b_y, hr_yeq⟩ := Finset.mem_filter.mp hmax_mem
                  have hcoh := hS r_y hr_yS r hrS (m + 2) (by omega) hmn
                    L[idxSet.max' hne] (ey :: b_y) L[i] (ex :: es')
                    hr_yeq (hL_valid _ (List.getElem_mem hs_lt'))
                    (by rw [hrs, heq]) (hL_valid _ (List.getElem_mem hi))
                  have hle : prefLe L[idxSet.max' hne] L[i] := by
                    rcases hcoh with ⟨h1, _⟩ | ⟨_, hbad⟩
                    · exact h1
                    · exfalso; unfold suffLe at hbad; rw [lexLeB_iff] at hbad
                      rcases hbad with h1 | h1
                      · simp [suffKey, ex, ey] at h1
                      · simp [suffKey, lexLtB, ex, ey] at h1
                  by_contra hlt
                  have hlt' : i < idxSet.max' hne := by omega
                  have hgt := List.pairwise_iff_getElem.mp hL_pw i (idxSet.max' hne) hi hs_lt' hlt'
                  unfold prefLe at hle; unfold prefLt at hgt
                  rw [lexLeB_iff] at hle
                  rcases hle with h1 | h1
                  · rw [h1] at hgt; simp [lexLtB_irrefl] at hgt
                  · rw [lexLtB_asymm hgt] at h1; contradiction
                · omega
              refine ⟨L[i] ++ [ex], ?_, es', by rw [hrs, heq]; simp [ex]⟩
              simp only [List.mem_append, List.mem_map]
              left; left
              refine ⟨L[i], ?_, rfl⟩
              change L[i] ∈ L.drop s
              rw [List.mem_iff_getElem]
              refine ⟨i - s, by simp only [List.length_drop]; omega, ?_⟩
              simp only [List.getElem_drop]
              congr 1; omega
            · -- r leaves m + 2 via y_{m+2}: so i ∈ idxSet, hence i ≤ s!
              have hi_mem : i ∈ idxSet := by
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_range.mpr hi, hi, r, hrS, es', by rw [hrs, heq]⟩
              have his : i ≤ s := by
                dsimp only [s]
                rw [dif_pos ⟨i, hi_mem⟩]
                exact Finset.le_max' idxSet i hi_mem
              refine ⟨L[i] ++ [ey], ?_, es', by rw [hrs, heq]; simp [ey]⟩
              simp only [List.mem_append, List.mem_map]
              right
              refine ⟨L[i], ?_, rfl⟩
              change L[i] ∈ L.take (s + 1)
              rw [List.mem_iff_getElem]
              exact ⟨i, by simp only [List.length_take]; omega, by simp⟩
        · refine ⟨p, ?_, s_rem, hrs⟩
          simp only [List.mem_append]; left; right; exact hppy
  obtain ⟨f0, hx1, hy0, hy1, hinner0, hcov0⟩ := hbuild (n - 2) (by omega)
  let f : ShiftedFlow n := mkShiftedFlow hn f0 hx1 hy0 hy1 (fun v hv1 hv2 => hinner0 v hv1 (by omega))
  refine ⟨f, fun r hrS => ?_⟩
  obtain ⟨p, hp, s, hrs⟩ := hcov0 r hrS
  have hp' : p ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++
      (cliqueCutLists f.val (n - 2)).2.2 := hp
  have inv := cliqueCutLists_inv hn f (n - 2) (by omega)
  have hvp : ValidPath 1 n p := by
    have hmem : p ∈ (cliqueCutLists f.val (n - 2)).1 ∨
        p ∈ (cliqueCutLists f.val (n - 2)).2.1 ∨ p ∈ (cliqueCutLists f.val (n - 2)).2.2 := by
      simpa [List.mem_append, or_assoc] using hp'
    rcases hmem with h | h | h
    · have h1 := (inv.mem_px p h).1
      rwa [show n - 2 + 1 + 1 = n by omega] at h1
    · have h1 := (inv.mem_pyp p h).1
      rwa [min_eq_left (by omega)] at h1
    · have h1 := (inv.mem_py p h).1
      rwa [min_eq_left (by omega)] at h1
  have hs0 : s = [] := ((hrs ▸ r.prop).of_prefix_append hvp).nil_of_eq hn
  subst hs0
  rw [List.append_nil] at hrs
  exact (mem_cliqueOf_iff hn f r).mpr (hrs ▸ hp')

lemma cliqueOf_maximal {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r : Route n)
    (hcoh : ∀ q ∈ cliqueOf hn f, Coherent r q) : r ∈ cliqueOf hn f := by
  have hall : ∀ r₁ ∈ insert r (cliqueOf hn f), ∀ r₂ ∈ insert r (cliqueOf hn f), Coherent r₁ r₂ := by
    intro r₁ h1 r₂ h2
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
    rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact coherent_refl hn _
    · exact hcoh r₂ h2'
    · exact coherent_symm (hcoh r₁ h1')
    · exact cliqueOf_coherent hn f r₁ h1' r₂ h2'
  obtain ⟨g, hsub⟩ := exists_cliqueOf_subset hn (insert r (cliqueOf hn f)) hall
  have hfg_sub : cliqueOf hn f ⊆ cliqueOf hn g := Finset.Subset.trans (Finset.subset_insert _ _) hsub
  have hfg : cliqueOf hn f = cliqueOf hn g :=
    Finset.eq_of_subset_of_card_le hfg_sub (by rw [cliqueOf_card hn f, cliqueOf_card hn g])
  rw [hfg]
  exact hsub (Finset.mem_insert_self r _)

/-! ### Split prefixes `π_v(f)` and Merge suffixes `σ_v(f)` -/

lemma exists_splitPrefix {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) {v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) :
    ∃ π : List (Edge n), ValidPath 1 v π ∧
      (∃ s_y, ∃ hvp : ValidPath 1 n (π ++ yEdge v hv2 :: s_y), ⟨π ++ yEdge v hv2 :: s_y, hvp⟩ ∈ cliqueOf hn f) ∧
      (∃ s_x, ∃ hvp : ValidPath 1 n (π ++ xEdge v (by omega) hv2 :: s_x), ⟨π ++ xEdge v (by omega) hv2 :: s_x, hvp⟩ ∈ cliqueOf hn f) ∧
      (∀ r ∈ cliqueOf hn f, ∀ p s, r.val = p ++ yEdge v hv2 :: s → ValidPath 1 v p → prefLe p π) ∧
      (∀ r ∈ cliqueOf hn f, ∀ p s, r.val = p ++ xEdge v (by omega) hv2 :: s → ValidPath 1 v p → prefLe π p) := by
  have inv_prev := cliqueCutLists_inv hn f (v - 2) (by omega)
  set px := (cliqueCutLists f.val (v - 2)).1
  set pyp := (cliqueCutLists f.val (v - 2)).2.1
  set L := px ++ pyp
  have hL_len : L.length = xVal f.val v + yVal f.val v + 1 := by
    have hbal := shiftedFlow_inner hv1 hv2 f
    have h1 : v - 2 + 1 = v - 1 := by omega
    have h2 : v - 1 - 1 = v - 2 := by omega
    have hpxl : px.length = xVal f.val (v - 1) + 1 := by simpa [h1] using inv_prev.len_px
    have hpypl : pyp.length = yVal f.val (v - 2) + 1 := by simpa [h1, h2] using inv_prev.len_pyp
    simp only [L, List.length_append, hpxl, hpypl]; omega
  have hs_lt : yVal f.val v < L.length := by omega
  let π := L[yVal f.val v]
  have hL_valid : ∀ p ∈ L, ValidPath 1 v p := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · have hv := (inv_prev.mem_px p h1).1
      have : v - 2 + 1 + 1 = v := by omega
      rwa [this] at hv
    · have hv := (inv_prev.mem_pyp p h2).1
      have : min n (v - 2 + 1 + 1) = v := by omega
      rwa [this] at hv
  have hL_pw : L.Pairwise prefLt := by
    refine pairwise_append_prefLt inv_prev.pw_px inv_prev.pw_pyp fun x hx y hy => ?_
    obtain ⟨_, q1, rfl⟩ := inv_prev.mem_px x hx
    obtain ⟨_, q2, rfl⟩ := inv_prev.mem_pyp y hy
    unfold prefLt; rw [prefKey_snoc, prefKey_snoc]; rfl
  have hπ_vp : ValidPath 1 v π := hL_valid π (List.getElem_mem hs_lt)
  -- At step v - 1 = (v - 2) + 1: π ++ [y_v] ∈ py', π ++ [x_v] ∈ px'!
  have hstep : cliqueCutLists f.val (v - 1) =
      ((L.drop (yVal f.val v)).map (· ++ [xEdge v (by omega) hv2]),
       (cliqueCutLists f.val (v - 2)).2.2,
       (L.take (yVal f.val v + 1)).map (· ++ [yEdge v hv2])) := by
    have h1 : v - 1 = (v - 2) + 1 := by omega
    have h2 : (v - 2) + 2 = v := by omega
    rw [h1]
    dsimp only [cliqueCutLists]
    have hlt : v - 2 + 2 < n := by omega
    rw [dif_pos hlt]
    simp only [h2, L, px, pyp]
  have hπ_in_py : π ++ [yEdge v hv2] ∈ (cliqueCutLists f.val (v - 1)).2.2 := by
    rw [hstep]; dsimp only
    refine List.mem_map.mpr ⟨π, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨yVal f.val v, by simp only [List.length_take]; omega, by simp [π]⟩
  have hπ_in_px : π ++ [xEdge v (by omega) hv2] ∈ (cliqueCutLists f.val (v - 1)).1 := by
    rw [hstep]; dsimp only
    refine List.mem_map.mpr ⟨π, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨0, by simp only [List.length_drop]; omega, by simp [π]⟩
  obtain ⟨ry, hry, sy, hryeq⟩ := cliqueCutLists_extends hn f ((n - 2) - (v - 1)) (v - 1) (by omega)
    (π ++ [yEdge v hv2]) (by simp [List.mem_append, hπ_in_py])
  obtain ⟨rx, hrx, sx, hrxeq⟩ := cliqueCutLists_extends hn f ((n - 2) - (v - 1)) (v - 1) (by omega)
    (π ++ [xEdge v (by omega) hv2]) (by simp [List.mem_append, hπ_in_px])
  refine ⟨π, hπ_vp, ?_, ?_, ?_, ?_⟩
  · have heq : ry.val = π ++ yEdge v hv2 :: sy := by simpa [List.append_assoc] using hryeq
    have hry_eq : (⟨π ++ yEdge v hv2 :: sy, heq ▸ ry.prop⟩ : Route n) = ry := Subtype.ext heq.symm
    exact ⟨sy, heq ▸ ry.prop, hry_eq.symm ▸ hry⟩
  · have heq : rx.val = π ++ xEdge v (by omega) hv2 :: sx := by simpa [List.append_assoc] using hrxeq
    have hrx_eq : (⟨π ++ xEdge v (by omega) hv2 :: sx, heq ▸ rx.prop⟩ : Route n) = rx := Subtype.ext heq.symm
    exact ⟨sx, heq ▸ rx.prop, hrx_eq.symm ▸ hrx⟩
  · intro r hr p s hreq hpv
    have heq : rx.val = π ++ xEdge v (by omega) hv2 :: sx := by simpa [List.append_assoc] using hrxeq
    have hcoh := cliqueOf_coherent hn f r hr rx hrx v hv1 hv2 p (yEdge v hv2 :: s) π (xEdge v (by omega) hv2 :: sx)
      hreq hpv heq hπ_vp
    rcases hcoh with ⟨hle, _⟩ | ⟨_, hbad⟩
    · exact hle
    · exfalso; unfold suffLe at hbad; rw [lexLeB_iff] at hbad
      rcases hbad with h | h <;> simp [suffKey, lexLtB] at h
  · intro r hr p s hreq hpv
    have heq : ry.val = π ++ yEdge v hv2 :: sy := by simpa [List.append_assoc] using hryeq
    have hcoh := cliqueOf_coherent hn f ry hry r hr v hv1 hv2 π (yEdge v hv2 :: sy) p (xEdge v (by omega) hv2 :: s)
      heq hπ_vp hreq hpv
    rcases hcoh with ⟨hle, _⟩ | ⟨_, hbad⟩
    · exact hle
    · exfalso; unfold suffLe at hbad; rw [lexLeB_iff] at hbad
      rcases hbad with h | h <;> simp [suffKey, lexLtB] at h

/-- Every nonempty finite set of paths from `v` to `n` has a `suffLe`-maximum and `suffLe`-minimum. -/
lemma exists_suffLe_max {n : ℕ} (S : Finset (List (Edge n))) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ s ∈ S, suffLe s m := by
  induction S using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm⟩ := ih hT
      rcases lexLeB_total (suffKey a) (suffKey m) with h | h
      · exact ⟨m, Finset.mem_insert_of_mem hmT, fun s hs => by
          rcases Finset.mem_insert.mp hs with rfl | hsT
          · exact h
          · exact hm s hsT⟩
      · exact ⟨a, Finset.mem_insert_self _ _, fun s hs => by
          rcases Finset.mem_insert.mp hs with rfl | hsT
          · exact lexLeB_refl _
          · exact lexLeB_trans (hm s hsT) h⟩
    · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hT0
      exact ⟨a, Finset.mem_singleton_self a, fun s hs => by
        rw [Finset.mem_singleton.mp hs]; exact lexLeB_refl _⟩

lemma exists_suffLe_min {n : ℕ} (S : Finset (List (Edge n))) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ s ∈ S, suffLe m s := by
  induction S using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm⟩ := ih hT
      rcases lexLeB_total (suffKey a) (suffKey m) with h | h
      · exact ⟨a, Finset.mem_insert_self _ _, fun s hs => by
          rcases Finset.mem_insert.mp hs with rfl | hsT
          · exact lexLeB_refl _
          · exact lexLeB_trans h (hm s hsT)⟩
      · exact ⟨m, Finset.mem_insert_of_mem hmT, fun s hs => by
          rcases Finset.mem_insert.mp hs with rfl | hsT
          · exact h
          · exact hm s hsT⟩
    · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hT0
      exact ⟨a, Finset.mem_singleton_self a, fun s hs => by
        rw [Finset.mem_singleton.mp hs]; exact lexLeB_refl _⟩

def suffixAfterEdge {n : ℕ} (e : Edge n) : List (Edge n) → List (Edge n)
  | [] => []
  | e' :: es => if e' = e then es else suffixAfterEdge e es

lemma suffixAfterEdge_eq {n : ℕ} {e : Edge n} {p₁ p₂ : List (Edge n)}
    (hnot : e ∉ p₁) : suffixAfterEdge e (p₁ ++ e :: p₂) = p₂ := by
  induction p₁ with
  | nil => simp [suffixAfterEdge]
  | cons e' es ih =>
    have hne : e' ≠ e := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : e ∉ es := fun h => hnot (List.mem_cons_of_mem _ h)
    simp [suffixAfterEdge, hne, ih hnot']

lemma exists_mergeSuffix {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) {v : ℕ} (hv1 : 2 ≤ v) (hv2 : v < n) :
    ∃ σ : List (Edge n), ValidPath v n σ ∧
      (∃ p_x, ∃ hvp : ValidPath 1 n (p_x ++ xEdge (v - 1) (by omega) (by omega) :: σ),
        ⟨p_x ++ xEdge (v - 1) (by omega) (by omega) :: σ, hvp⟩ ∈ cliqueOf hn f) ∧
      (∃ p_y, ∃ hvp : ValidPath 1 n (p_y ++ yEdge (v - 2) (by omega) :: σ),
        ⟨p_y ++ yEdge (v - 2) (by omega) :: σ, hvp⟩ ∈ cliqueOf hn f) ∧
      (∀ r ∈ cliqueOf hn f, ∀ p s, r.val = p ++ xEdge (v - 1) (by omega) (by omega) :: s →
        ValidPath v n s → suffLe s σ) ∧
      (∀ r ∈ cliqueOf hn f, ∀ p s, r.val = p ++ yEdge (v - 2) (by omega) :: s →
        ValidPath v n s → suffLe σ s) := by
  let ex := xEdge (n := n) (v - 1) (by omega) (by omega)
  let ey := yEdge (n := n) (v - 2) (by omega)
  let Sx : Finset (List (Edge n)) := ((cliqueOf hn f).filter fun r => ex ∈ r.val).image (fun r => suffixAfterEdge ex r.val)
  let Sy : Finset (List (Edge n)) := ((cliqueOf hn f).filter fun r => ey ∈ r.val).image (fun r => suffixAfterEdge ey r.val)
  have hSx_ne : Sx.Nonempty := by
    have hcard := cliqueOf_edgePrefSet_card hn f ex
    have hne : (edgePrefSet (cliqueOf hn f) ex).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨_, hmem⟩ := hne
    obtain ⟨r, hr, _⟩ := Finset.mem_image.mp hmem
    exact ⟨suffixAfterEdge ex r.val, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩
  have hSy_ne : Sy.Nonempty := by
    have hcard := cliqueOf_edgePrefSet_card hn f ey
    have hne : (edgePrefSet (cliqueOf hn f) ey).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨_, hmem⟩ := hne
    obtain ⟨r, hr, _⟩ := Finset.mem_image.mp hmem
    exact ⟨suffixAfterEdge ey r.val, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩
  obtain ⟨smax, hsmax_mem, hsmax⟩ := exists_suffLe_max Sx hSx_ne
  obtain ⟨tmin, htmin_mem, htmin⟩ := exists_suffLe_min Sy hSy_ne
  obtain ⟨rx, hrx_f, hsmax_eq⟩ := Finset.mem_image.mp hsmax_mem
  obtain ⟨ry, hry_f, htmin_eq⟩ := Finset.mem_image.mp htmin_mem
  obtain ⟨hrxC, hrx_ex⟩ := Finset.mem_filter.mp hrx_f
  obtain ⟨hryC, hry_ey⟩ := Finset.mem_filter.mp hry_f
  -- Helper: extract split of r at edge e ∈ {ex, ey}
  have hsplit_e : ∀ (e : Edge n) (r : Route n), e ∈ r.val → head e = v →
      ∃ p, r.val = p ++ e :: suffixAfterEdge e r.val ∧
        ValidPath 1 (tail e) p ∧ ValidPath v n (suffixAfterEdge e r.val) := by
    intro e r he hh
    obtain ⟨p, s, hr, hp, hs⟩ := r.prop.mem_split he
    have hnot : e ∉ p := fun hm => by
      have hb := (hp.mem_bounds hn hm).2; have hlt := tail_lt_head hn e; omega
    rw [hr, suffixAfterEdge_eq hnot]
    exact ⟨p, rfl, hp, hh ▸ hs⟩
  obtain ⟨px_max, hrx_eq, hpx_vp, hsmax_vp⟩ := hsplit_e ex rx hrx_ex (by simp [ex]; omega)
  obtain ⟨py_min, hry_eq, hpy_vp, htmin_vp⟩ := hsplit_e ey ry hry_ey (by simp [ey]; omega)
  rw [hsmax_eq] at hrx_eq hsmax_vp
  rw [htmin_eq] at hry_eq htmin_vp
  -- Every s ∈ Sx satisfies suffLe s t for every t ∈ Sy!
  have hxy_le : ∀ s ∈ Sx, ∀ t ∈ Sy, suffLe s t := by
    intro s hs t ht
    obtain ⟨r₁, hr1f, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨r₂, hr2f, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hr1C, hr1ex⟩ := Finset.mem_filter.mp hr1f
    obtain ⟨hr2C, hr2ey⟩ := Finset.mem_filter.mp hr2f
    obtain ⟨p₁, h1, hp1, _⟩ := hsplit_e ex r₁ hr1ex (by simp [ex]; omega)
    obtain ⟨p₂, h2, hp2, _⟩ := hsplit_e ey r₂ hr2ey (by simp [ey]; omega)
    have hp1' : ValidPath 1 v (p₁ ++ [ex]) := hp1.snoc rfl (by simp [ex]; omega)
    have hp2' : ValidPath 1 v (p₂ ++ [ey]) := hp2.snoc rfl (by simp [ey]; omega)
    have hcoh := cliqueOf_coherent hn f r₁ hr1C r₂ hr2C v hv1 hv2
      (p₁ ++ [ex]) (suffixAfterEdge ex r₁.val) (p₂ ++ [ey]) (suffixAfterEdge ey r₂.val)
      (by simpa [List.append_assoc] using h1) hp1'
      (by simpa [List.append_assoc] using h2) hp2'
    rcases hcoh with ⟨_, hst⟩ | ⟨hbad, _⟩
    · exact hst
    · exfalso; unfold prefLe at hbad; rw [prefKey_snoc, prefKey_snoc, lexLeB_iff] at hbad
      rcases hbad with h | h <;> simp [ex, ey, lexLtB] at h
  have hle_st : suffLe smax tmin := hxy_le smax hsmax_mem tmin htmin_mem
  -- Now prove smax = tmin using p_L = last element of (cliqueCutLists f.val (v - 2)).1 and maximality!
  have heq_st : smax = tmin := by
    by_contra hne
    have inv_prev := cliqueCutLists_inv hn f (v - 2) (by omega)
    set pxL := (cliqueCutLists f.val (v - 2)).1
    have hpxL_len : pxL.length = xVal f.val (v - 2 + 1) + 1 := inv_prev.len_px
    have hpxL_ne : pxL ≠ [] := by
      intro h0; rw [h0] at hpxL_len; simp at hpxL_len
    let pL := pxL.getLast hpxL_ne
    have hpL_mem : pL ∈ pxL := List.getLast_mem hpxL_ne
    have hpL_vp : ValidPath 1 v pL := by
      have hv := (inv_prev.mem_px pL hpL_mem).1
      have : v - 2 + 1 + 1 = v := by omega
      rwa [this] at hv
    obtain ⟨qL, hpL_snoc⟩ := (inv_prev.mem_px pL hpL_mem).2
    have hqL_eq : pL = qL ++ [ex] := by
      simpa [ex, show v - 2 + 1 = v - 1 by omega] using hpL_snoc
    -- pL is the prefLe-MAXIMUM of all x-prefixes at v in cliqueOf f!
    have hpL_max : ∀ p ∈ pxL, prefLe p pL := by
      intro p hp
      rw [List.mem_iff_getElem] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      have hlast : pL = pxL[pxL.length - 1]'(by omega) := List.getLast_eq_getElem hpxL_ne
      rw [hlast]
      by_cases hil : i = pxL.length - 1
      · subst hil; exact lexLeB_refl _
      · have hpos : 0 < pxL.length := by omega
        have hpw_pxL : pxL.Pairwise prefLt := inv_prev.pw_px
        exact lexLeB_iff.mpr (Or.inr (List.pairwise_iff_getElem.mp hpw_pxL i (pxL.length - 1) hi (by omega) (by omega)))
    -- Get a route rL ∈ cliqueOf f with prefix pL
    have hpL_all : pL ∈ (cliqueCutLists f.val (v - 2)).1 ++ (cliqueCutLists f.val (v - 2)).2.1 ++ (cliqueCutLists f.val (v - 2)).2.2 := by
      simp only [List.mem_append]; left; left; exact hpL_mem
    obtain ⟨rL, hrLC, sL, hrL_eq⟩ := cliqueCutLists_extends hn f ((n - 2) - (v - 2)) (v - 2) (by omega) pL hpL_all
    -- Build candidate route r_gap = pL ++ tmin!
    let r_gap : Route n := ⟨pL ++ tmin, hpL_vp.append htmin_vp⟩
    have hgap_coh : ∀ q ∈ cliqueOf hn f, Coherent r_gap q := by
      intro q hqC
      by_contra hnc
      have hcross_bad : ∀ (v₁ v₂ : ℕ), CrossesAt r_gap q v₁ v₂ ∨ CrossesAt q r_gap v₁ v₂ → False := by
        intro v₁ v₂ hcr
        have hcheck_v : ∀ (r₁ r₂ : Route n), (r₁ = r_gap ∧ r₂ = q ∨ r₁ = q ∧ r₂ = r_gap) →
            CrossesAt r₁ r₂ v₁ v₂ → False := by
          intro r₁ r₂ hpair hcr12
          obtain ⟨hv1', hv12, hv2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, hb1, hb2, hxx, hyy⟩ := hcr12
          by_cases hbv : v₂ < v
          · have hsub_rL : ∀ (e_in e_out : Edge n) (a b : List (Edge n)),
                ValidPath 1 (tail e_in) a → head e_in = v₁ → tail e_out = v₂ →
                r_gap.val = a ++ [e_in] ++ P ++ [e_out] ++ b →
                ∃ b', ValidPath (head e_out) n b' ∧ rL.val = a ++ [e_in] ++ P ++ [e_out] ++ b' := by
              intro e_in e_out a b ha hhi hto hrg
              have hpref_vp : ValidPath 1 (head e_out) (a ++ [e_in] ++ P ++ [e_out]) :=
                ((ha.snoc rfl hhi).append hP).snoc hto rfl
              have hhle : head e_out ≤ v := by
                by_contra hgt
                have hgt' : v < head e_out := by omega
                have hmem_e : e_out ∈ pL ++ tmin := by
                  change e_out ∈ r_gap.val; rw [hrg]; simp
                rcases List.mem_append.mp hmem_e with hm1 | hm2
                · have := (hpL_vp.mem_bounds hn hm1).2; omega
                · have := (htmin_vp.mem_bounds hn hm2).1; omega
              have hsplit_le : ∃ mid, pL = (a ++ [e_in] ++ P ++ [e_out]) ++ mid ∧ ValidPath (head e_out) v mid := by
                rcases List.append_eq_append_iff.mp (hrg.symm.trans rfl : (a ++ [e_in] ++ P ++ [e_out]) ++ b = pL ++ tmin) with
                  ⟨mid, h1, _⟩ | ⟨mid, h1, _⟩
                · exact ⟨mid, h1, (h1 ▸ hpL_vp).of_prefix_append hpref_vp⟩
                · have hmid_vp : ValidPath v (head e_out) mid := (h1 ▸ hpref_vp).of_prefix_append hpL_vp
                  have hle2 := hmid_vp.le hn
                  have heq_v : head e_out = v := by omega
                  rw [heq_v] at hmid_vp
                  have hmid0 : mid = [] := hmid_vp.nil_of_eq hn
                  subst hmid0
                  exact ⟨[], by simpa using h1.symm, heq_v ▸ .nil v⟩
              obtain ⟨mid, hpLeq, hmid_vp⟩ := hsplit_le
              have hsL_vp : ValidPath v n sL := (hrL_eq ▸ rL.prop).of_prefix_append hpL_vp
              exact ⟨mid ++ sL, hmid_vp.append hsL_vp, by rw [hrL_eq, hpLeq]; simp [List.append_assoc]⟩
            rcases hpair with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
            · rw [hr1] at hxx; rw [hr2] at hyy
              obtain ⟨b₁', hb1', hrL'⟩ := hsub_rL (xEdge (v₁ - 1) (by omega) (by omega)) (xEdge v₂ (by omega) hv2n) a₁ b₁
                (by simpa [tail_xEdge] using ha1) (by simp; omega) (by simp) hxx
              have hcrL : CrossesAt rL q v₁ v₂ :=
                ⟨hv1', hv12, hv2n, a₁, a₂, P, b₁', b₂, ha1, ha2, hP, by simpa using hb1', hb2, hrL', hyy⟩
              exact not_coherent_of_crossesAt hcrL (cliqueOf_coherent hn f rL hrLC q hqC)
            · rw [hr1] at hxx; rw [hr2] at hyy
              obtain ⟨b₂', hb2', hrL'⟩ := hsub_rL (yEdge (v₁ - 2) (by omega)) (yEdge v₂ hv2n) a₂ b₂
                (by simpa [tail_yEdge] using ha2) (by simp; omega) (by simp; omega) hyy
              have hcrL : CrossesAt q rL v₁ v₂ :=
                ⟨hv1', hv12, hv2n, a₁, a₂, P, b₁, b₂', ha1, ha2, hP, hb1, by simpa using hb2', hxx, hrL'⟩
              exact not_coherent_of_crossesAt hcrL (cliqueOf_coherent hn f q hqC rL hrLC)
          · by_cases hav : v < v₁
            · have hsub_ry : ∀ (e_in e_out : Edge n) (a b : List (Edge n)),
                  ValidPath 1 (tail e_in) a → head e_in = v₁ → tail e_out = v₂ →
                  ValidPath (head e_out) n b →
                  r_gap.val = a ++ [e_in] ++ P ++ [e_out] ++ b →
                  ∃ a', ValidPath 1 (tail e_in) a' ∧ ry.val = a' ++ [e_in] ++ P ++ [e_out] ++ b := by
                intro e_in e_out a b ha hhi hto hb hrg
                have htle : v ≤ tail e_in := by
                  by_contra hlt
                  have hmem_e : e_in ∈ pL ++ tmin := by
                    change e_in ∈ r_gap.val; rw [hrg]; simp
                  rcases List.mem_append.mp hmem_e with hm1 | hm2
                  · have := (hpL_vp.mem_bounds hn hm1).2; omega
                  · have := (htmin_vp.mem_bounds hn hm2).1; omega
                have hrg' : pL ++ tmin = a ++ ([e_in] ++ P ++ [e_out] ++ b) := by
                  simpa [r_gap, List.append_assoc] using hrg
                have hsplit_ge : ∃ mid, tmin = mid ++ ([e_in] ++ P ++ [e_out] ++ b) ∧ ValidPath v (tail e_in) mid := by
                  rcases List.append_eq_append_iff.mp hrg' with ⟨mid, h1, h2⟩ | ⟨mid, h1, h2⟩
                  · exact ⟨mid, h2, (h1 ▸ ha).of_prefix_append hpL_vp⟩
                  · have hmid_vp : ValidPath (tail e_in) v mid := (h1 ▸ hpL_vp).of_prefix_append ha
                    have hle2 := hmid_vp.le hn
                    have heq_v : tail e_in = v := by omega
                    rw [heq_v] at hmid_vp
                    have hmid0 : mid = [] := hmid_vp.nil_of_eq hn
                    subst hmid0
                    exact ⟨[], by simpa using h2.symm, heq_v ▸ .nil v⟩
                obtain ⟨mid, htmeq, hmid_vp⟩ := hsplit_ge
                have hpy_v : ValidPath 1 v (py_min ++ [ey]) := hpy_vp.snoc rfl (by simp [ey]; omega)
                exact ⟨(py_min ++ [ey]) ++ mid, hpy_v.append hmid_vp,
                  by rw [hry_eq, htmeq]; simp [List.append_assoc]⟩
              rcases hpair with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
              · rw [hr1] at hxx; rw [hr2] at hyy
                obtain ⟨a₁', ha1', hry'⟩ := hsub_ry (xEdge (v₁ - 1) (by omega) (by omega)) (xEdge v₂ (by omega) hv2n) a₁ b₁
                  (by simpa [tail_xEdge] using ha1) (by simp; omega) (by simp) (by simpa [head_xEdge] using hb1) hxx
                have hcrY : CrossesAt ry q v₁ v₂ :=
                  ⟨hv1', hv12, hv2n, a₁', a₂, P, b₁, b₂, by simpa using ha1', ha2, hP, hb1, hb2, hry', hyy⟩
                exact not_coherent_of_crossesAt hcrY (cliqueOf_coherent hn f ry hryC q hqC)
              · rw [hr1] at hxx; rw [hr2] at hyy
                obtain ⟨a₂', ha2', hry'⟩ := hsub_ry (yEdge (v₁ - 2) (by omega)) (yEdge v₂ hv2n) a₂ b₂
                  (by simpa [tail_yEdge] using ha2) (by simp; omega) (by simp; omega) (by simpa [head_yEdge] using hb2) hyy
                have hcrY : CrossesAt q ry v₁ v₂ :=
                  ⟨hv1', hv12, hv2n, a₁, a₂', P, b₁, b₂, ha1, by simpa using ha2', hP, hb1, hb2, hxx, hry'⟩
                exact not_coherent_of_crossesAt hcrY (cliqueOf_coherent hn f q hqC ry hryC)
            · have hP_split : ∃ P₁ P₂, P = P₁ ++ P₂ ∧ ValidPath v₁ v P₁ ∧ ValidPath v v₂ P₂ := by
                have hvisit : ∀ (e_in e_out : Edge n) (a b : List (Edge n)),
                    ValidPath 1 (tail e_in) a → head e_in = v₁ → tail e_out = v₂ →
                    ValidPath (head e_out) n b →
                    r_gap.val = a ++ [e_in] ++ P ++ [e_out] ++ b →
                    ∃ P₁ P₂, P = P₁ ++ P₂ ∧ ValidPath v₁ v P₁ ∧ ValidPath v v₂ P₂ := by
                  intro e_in e_out a b ha hhi hto _ hrg
                  have h1 : ValidPath 1 v₁ (a ++ [e_in]) := ha.snoc rfl hhi
                  have hrg1 : (a ++ [e_in]) ++ (P ++ [e_out] ++ b) = pL ++ tmin := by
                    simpa [r_gap, List.append_assoc] using hrg.symm
                  rcases List.append_eq_append_iff.mp hrg1 with ⟨P₁, hpL_eq, hrest⟩ | ⟨rem, h1eq, _⟩
                  · have hP1 : ValidPath v₁ v P₁ := (hpL_eq ▸ hpL_vp).of_prefix_append h1
                    have hrest' : P ++ ([e_out] ++ b) = P₁ ++ tmin := by
                      simpa [List.append_assoc] using hrest
                    rcases List.append_eq_append_iff.mp hrest' with ⟨rem2, hP1eq, _⟩ | ⟨P₂, hPeq, _⟩
                    · have hrem2 : ValidPath v₂ v rem2 := (hP1eq ▸ hP1).of_prefix_append hP
                      have hle := hrem2.le hn
                      have hv2eq : v₂ = v := by omega
                      rw [hv2eq] at hrem2
                      have hrem0 : rem2 = [] := hrem2.nil_of_eq hn
                      subst hrem0
                      exact ⟨P, [], by simp, hv2eq ▸ hP, hv2eq ▸ .nil v⟩
                    · exact ⟨P₁, P₂, hPeq, hP1, (hPeq ▸ hP).of_prefix_append hP1⟩
                  · have hrem : ValidPath v v₁ rem := (h1eq ▸ h1).of_prefix_append hpL_vp
                    have hle := hrem.le hn
                    have hv1eq : v₁ = v := by omega
                    exact ⟨[], P, rfl, hv1eq ▸ .nil v, hv1eq ▸ hP⟩
                rcases hpair with ⟨hr1, _⟩ | ⟨_, hr2⟩
                · rw [hr1] at hxx
                  exact hvisit (xEdge (v₁ - 1) (by omega) (by omega)) (xEdge v₂ (by omega) hv2n) a₁ b₁
                    (by simpa [tail_xEdge] using ha1) (by simp; omega) (by simp) (by simpa [head_xEdge] using hb1) hxx
                · rw [hr2] at hyy
                  exact hvisit (yEdge (v₁ - 2) (by omega)) (yEdge v₂ hv2n) a₂ b₂
                    (by simpa [tail_yEdge] using ha2) (by simp; omega) (by simp; omega) (by simpa [head_yEdge] using hb2) hyy
              obtain ⟨P₁, P₂, rfl, hP1, hP2⟩ := hP_split
              let p₁ := a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P₁
              let s₁ := P₂ ++ [xEdge v₂ (by omega) hv2n] ++ b₁
              let p₂ := a₂ ++ [yEdge (v₁ - 2) (by omega)] ++ P₁
              let s₂ := P₂ ++ [yEdge v₂ hv2n] ++ b₂
              have hp1v : ValidPath 1 v p₁ := (ha1.snoc (by simp) (by simp; omega)).append hP1
              have hp2v : ValidPath 1 v p₂ := (ha2.snoc (by simp) (by simp; omega)).append hP1
              have hs1v : ValidPath v n s₁ := (hP2.snoc (by simp) (by simp)).append hb1
              have hs2v : ValidPath v n s₂ := (hP2.snoc (by simp; omega) (by simp)).append hb2
              have hplt : prefLt p₁ p₂ := by
                unfold prefLt; simp only [p₁, p₂, prefKey_append]
                rw [lexLtB_append_left]; rfl
              have hslt : suffLt s₂ s₁ := by
                unfold suffLt; simp only [s₁, s₂, List.append_assoc, suffKey_append]
                rw [lexLtB_append_left]; rfl
              have hq_comon : ∀ pq sq, q.val = pq ++ sq → ValidPath 1 v pq → ValidPath v n sq →
                  (prefLe pq pL ∧ suffLe sq tmin) ∨ (prefLe pL pq ∧ suffLe tmin sq) := by
                intro pq sq hqeq hpq hsq
                obtain ⟨pq', eq_in, hpq_snoc, hpq', hheq⟩ := hpq.exists_last (by omega)
                have heq_mem : eq_in ∈ q.val := by rw [hqeq, hpq_snoc]; simp
                have hnot : eq_in ∉ pq' := fun hm => by
                  have hb := (hpq'.mem_bounds hn hm).2; have hlt := tail_lt_head hn eq_in; omega
                have hsq_eq : suffixAfterEdge eq_in q.val = sq := by
                  rw [hqeq, hpq_snoc, List.append_assoc, List.singleton_append, suffixAfterEdge_eq hnot]
                have hpq_eq : prefixThroughEdge eq_in q.val = pq := by
                  rw [hqeq, hpq_snoc, List.append_assoc, List.singleton_append, prefixThroughEdge_eq hnot]
                rcases edge_of_head_inner hv1 hv2 hheq with ⟨he_x, _⟩ | ⟨he_y, _⟩
                · left
                  have hpq_in : pq ∈ pxL := by
                    have := (cliqueOf_mem_edge_prefix hn f (v - 2) (by omega) q hqC eq_in heq_mem).1
                      (by simpa [show v - 2 + 1 = v - 1 by omega] using he_x)
                    rwa [hpq_eq] at this
                  have hex_mem_q : ex ∈ q.val := by change xEdge (v - 1) _ _ ∈ q.val; rwa [← he_x]
                  have hsq_in : sq ∈ Sx := by
                    rw [← hsq_eq]
                    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqC, hex_mem_q⟩, ?_⟩
                    simp [ex, he_x]
                  exact ⟨hpL_max pq hpq_in, lexLeB_trans (hsmax sq hsq_in) hle_st⟩
                · right
                  have hlt_xy : prefLe pL pq := by
                    rw [hqL_eq, hpq_snoc, he_y]
                    unfold prefLe; rw [prefKey_snoc, prefKey_snoc, lexLeB_iff]
                    right; rfl
                  have hey_mem_q : ey ∈ q.val := by change yEdge (v - 2) _ ∈ q.val; rwa [← he_y]
                  have hsq_in : sq ∈ Sy := by
                    rw [← hsq_eq]
                    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqC, hey_mem_q⟩, ?_⟩
                    simp [ey, he_y]
                  exact ⟨hlt_xy, htmin sq hsq_in⟩
              rcases hpair with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
              · rw [hr1] at hxx; rw [hr2] at hyy
                have hr1_eq : r_gap.val = p₁ ++ s₁ := by simp [p₁, s₁, hxx, List.append_assoc]
                have hr2_eq : q.val = p₂ ++ s₂ := by simp [p₂, s₂, hyy, List.append_assoc]
                obtain ⟨hp1_eq, hs1_eq⟩ := ValidPath.split_unique hn (hr1_eq.symm.trans rfl : p₁ ++ s₁ = pL ++ tmin) hp1v hs1v hpL_vp
                rw [hp1_eq] at hplt; rw [hs1_eq] at hslt
                rcases hq_comon p₂ s₂ hr2_eq hp2v hs2v with ⟨hp21, _⟩ | ⟨_, hs12⟩
                · unfold prefLe at hp21; unfold prefLt at hplt; rw [lexLeB_iff] at hp21
                  rcases hp21 with h | h
                  · rw [h] at hplt; simp [lexLtB_irrefl] at hplt
                  · rw [lexLtB_asymm hplt] at h; contradiction
                · unfold suffLe at hs12; unfold suffLt at hslt; rw [lexLeB_iff] at hs12
                  rcases hs12 with h | h
                  · rw [h] at hslt; simp [lexLtB_irrefl] at hslt
                  · rw [lexLtB_asymm hslt] at h; contradiction
              · rw [hr1] at hxx; rw [hr2] at hyy
                have hr1_eq : q.val = p₁ ++ s₁ := by simp [p₁, s₁, hxx, List.append_assoc]
                have hr2_eq : r_gap.val = p₂ ++ s₂ := by simp [p₂, s₂, hyy, List.append_assoc]
                obtain ⟨hp2_eq, hs2_eq⟩ := ValidPath.split_unique hn (hr2_eq.symm.trans rfl : p₂ ++ s₂ = pL ++ tmin) hp2v hs2v hpL_vp
                rw [hp2_eq] at hplt; rw [hs2_eq] at hslt
                rcases hq_comon p₁ s₁ hr1_eq hp1v hs1v with ⟨_, hs12⟩ | ⟨hp21, _⟩
                · unfold suffLe at hs12; unfold suffLt at hslt; rw [lexLeB_iff] at hs12
                  rcases hs12 with h | h
                  · rw [h] at hslt; simp [lexLtB_irrefl] at hslt
                  · rw [lexLtB_asymm hslt] at h; contradiction
                · unfold prefLe at hp21; unfold prefLt at hplt; rw [lexLeB_iff] at hp21
                  rcases hp21 with h | h
                  · rw [h] at hplt; simp [lexLtB_irrefl] at hplt
                  · rw [lexLtB_asymm hplt] at h; contradiction
        rcases hcr with h1 | h2
        · exact hcheck_v r_gap q (Or.inl ⟨rfl, rfl⟩) h1
        · exact hcheck_v q r_gap (Or.inr ⟨rfl, rfl⟩) h2
      obtain ⟨v₁, v₂, hcr⟩ := crossesAt_of_not_coherent hn hnc
      exact hcross_bad v₁ v₂ hcr
    have hgap_mem : r_gap ∈ cliqueOf hn f := cliqueOf_maximal hn f r_gap hgap_coh
    have hex_in_gap : ex ∈ r_gap.val := by change ex ∈ pL ++ tmin; rw [hqL_eq]; simp
    have hnot_qL : ex ∉ qL := fun hm => by
      have hqL_vp : ValidPath 1 (tail ex) qL := (hqL_eq ▸ hpL_vp).of_snoc.1
      have hb := (hqL_vp.mem_bounds hn hm).2; have hlt := tail_lt_head hn ex; omega
    have htm_in_Sx : tmin ∈ Sx := by
      refine Finset.mem_image.mpr ⟨r_gap, Finset.mem_filter.mpr ⟨hgap_mem, hex_in_gap⟩, ?_⟩
      change suffixAfterEdge ex (pL ++ tmin) = tmin
      rw [hqL_eq, List.append_assoc, List.singleton_append, suffixAfterEdge_eq hnot_qL]
    have hle_ts : suffLe tmin smax := hsmax tmin htm_in_Sx
    exact hne (suffKey_inj hn (n - v) v rfl hv1 (by omega) smax tmin hsmax_vp htmin_vp
      (lexLeB_antisymm hle_st hle_ts))
  -- Now σ := smax (= tmin) satisfies every property!
  refine ⟨smax, hsmax_vp, ?_, ?_, ?_, ?_⟩
  · have hrx_sub : (⟨px_max ++ ex :: smax, hrx_eq ▸ rx.prop⟩ : Route n) = rx := Subtype.ext hrx_eq.symm
    exact ⟨px_max, hrx_eq ▸ rx.prop, hrx_sub.symm ▸ hrxC⟩
  · have hry_eq' : ry.val = py_min ++ ey :: smax := heq_st ▸ hry_eq
    have hry_sub : (⟨py_min ++ ey :: smax, hry_eq' ▸ ry.prop⟩ : Route n) = ry := Subtype.ext hry_eq'.symm
    exact ⟨py_min, hry_eq' ▸ ry.prop, hry_sub.symm ▸ hryC⟩
  · intro r hr p s hreq hsv
    have hreq' : r.val = p ++ ex :: s := hreq
    have hex_mem : ex ∈ r.val := by rw [hreq']; simp
    have hpv : ValidPath 1 (tail ex) p := by
      have h1 : ValidPath 1 v (p ++ [ex]) :=
        ((by simpa [List.append_assoc] using hreq' : r.val = (p ++ [ex]) ++ s) ▸ r.prop).of_append_suffix hsv
      exact h1.of_snoc.1
    have hnot : ex ∉ p := fun hm => by
      have hb := (hpv.mem_bounds hn hm).2; have hlt := tail_lt_head hn ex; omega
    have hs_in : s ∈ Sx := by
      refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hex_mem⟩, ?_⟩
      rw [hreq', suffixAfterEdge_eq hnot]
    exact hsmax s hs_in
  · intro r hr p s hreq hsv
    have hreq' : r.val = p ++ ey :: s := hreq
    have hey_mem : ey ∈ r.val := by rw [hreq']; simp
    have hpv : ValidPath 1 (tail ey) p := by
      have h1 : ValidPath 1 v (p ++ [ey]) :=
        ((by simpa [List.append_assoc] using hreq' : r.val = (p ++ [ey]) ++ s) ▸ r.prop).of_append_suffix hsv
      exact h1.of_snoc.1
    have hnot : ey ∉ p := fun hm => by
      have hb := (hpv.mem_bounds hn hm).2; have hlt := tail_lt_head hn ey; omega
    have hs_in : s ∈ Sy := by
      refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hey_mem⟩, ?_⟩
      rw [hreq', suffixAfterEdge_eq hnot]
    rw [heq_st]
    exact htmin s hs_in

/-! ### Restriction sets `R_in` and `R_out` and `FacetFlip` -/

def InR_in {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r : Route n) : Prop :=
  r ∈ cliqueOf hn f ∧
  ∃ (v₁ v₂ : ℕ) (hv1 : 2 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2n : v₂ < n) (a P b : List (Edge n)),
    ValidPath 1 (max 1 (v₁ - 2)) a ∧ ValidPath v₁ v₂ P ∧ ValidPath (min n (v₂ + 2)) n b ∧
    r.val = a ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b ∧
    (∃ r₁ ∈ cliqueOf hn f, ∃ a₁, ValidPath 1 (v₁ - 1) a₁ ∧
      r₁.val = a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b) ∧
    (∃ r₂ ∈ cliqueOf hn f, ∃ b₂, ValidPath (v₂ + 1) n b₂ ∧
      r₂.val = a ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b₂)

def InR_out {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r : Route n) : Prop :=
  r ∈ cliqueOf hn f ∧
  ∃ (v₁ v₂ : ℕ) (hv1 : 2 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2n : v₂ < n) (a P b : List (Edge n)),
    ValidPath 1 (v₁ - 1) a ∧ ValidPath v₁ v₂ P ∧ ValidPath (v₂ + 1) n b ∧
    r.val = a ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b ∧
    (∃ r₁ ∈ cliqueOf hn f, ∃ a₁, ValidPath 1 (max 1 (v₁ - 2)) a₁ ∧
      r₁.val = a₁ ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b) ∧
    (∃ r₂ ∈ cliqueOf hn f, ∃ b₂, ValidPath (min n (v₂ + 2)) n b₂ ∧
      r₂.val = a ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b₂)

noncomputable def R_in {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) : Finset (Route n) :=
  (cliqueOf hn f).filter (InR_in hn f)

noncomputable def R_out {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) : Finset (Route n) :=
  (cliqueOf hn f).filter (InR_out hn f)

lemma R_in_subset {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) : R_in hn f ⊆ cliqueOf hn f :=
  Finset.filter_subset _ _

lemma R_out_subset {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) : R_out hn f ⊆ cliqueOf hn f :=
  Finset.filter_subset _ _

lemma mem_R_in_iff {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r : Route n) :
    r ∈ R_in hn f ↔ InR_in hn f r := by
  simp only [R_in, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => h.1

lemma mem_R_out_iff {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r : Route n) :
    r ∈ R_out hn f ↔ InR_out hn f r := by
  simp only [R_out, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => h.1

def FacetFlip {n : ℕ} (hn : 2 ≤ n) (f g : ShiftedFlow n) : Prop :=
  ∃ (r_out r_in : Route n),
    r_out ∈ cliqueOf hn f ∧ r_out ∉ cliqueOf hn g ∧
    r_in ∈ cliqueOf hn g ∧ r_in ∉ cliqueOf hn f ∧
    (cliqueOf hn f).erase r_out = (cliqueOf hn g).erase r_in ∧
    ∃ v₁ v₂, CrossesAt r_out r_in v₁ v₂

/-! ### `moveChange` and `ShiftedFlow` arithmetic -/

lemma moveChange_xEdge {n : ℕ} (i j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) :
    moveChange (n := n) i (xEdge j h1 h2) =
      if j = i then -1 else if j = i + 2 then 1 else 0 := by
  unfold moveChange xEdge
  have hj : j - 1 + 1 = j := by omega
  simp [hj]

lemma moveChange_yEdge {n : ℕ} (i j : ℕ) (h : j < n) :
    moveChange (n := n) i (yEdge j h) =
      if j = i then 1 else if j = i + 1 then -1 else 0 := by
  rfl

lemma moveChange_eq_of_pointsTo {n : ℕ} {f g : ShiftedFlow n} {i : ℕ}
    (heq : ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i e) :
    (∀ j, 1 ≤ j → j < n → (xVal g.val j : ℤ) = (xVal f.val j : ℤ) +
      if j = i then -1 else if j = i + 2 then 1 else 0) ∧
    (∀ j, j < n → (yVal g.val j : ℤ) = (yVal f.val j : ℤ) +
      if j = i then 1 else if j = i + 1 then -1 else 0) := by
  constructor
  · intro j h1 h2
    rw [xVal_eq g.val j h1 h2, xVal_eq f.val j h1 h2, heq, moveChange_xEdge]
  · intro j h
    rw [yVal_eq g.val j h, yVal_eq f.val j h, heq, moveChange_yEdge]

lemma mkShiftedFlow_add_moveChange {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (i : ℕ)
    (hi1 : 2 ≤ i) (hi2 : i < n)
    (hx : 1 ≤ xVal f.val i) (hy : i + 1 < n → 1 ≤ yVal f.val (i + 1)) :
    ∃ g : ShiftedFlow n, ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i e := by
  let gv : Edge n → ℕ := fun e => ((f.val e : ℤ) + moveChange i e).toNat
  have hnonneg : ∀ e : Edge n, 0 ≤ (f.val e : ℤ) + moveChange i e := by
    intro e
    rcases e with j | j
    · unfold moveChange
      by_cases h1 : j.val + 1 = i
      · simp only [h1, ite_true]
        have he : (Sum.inl j : Edge n) = xEdge i (by omega) hi2 := by
          unfold xEdge; congr 1; apply Fin.ext; dsimp only; omega
        rw [he, ← xVal_eq f.val i (by omega) hi2]; omega
      · by_cases h2 : j.val + 1 = i + 2 <;> simp [h1, h2] <;> omega
    · unfold moveChange
      by_cases h1 : j.val = i
      · simp [h1]; omega
      · by_cases h2 : j.val = i + 1
        · simp only [h2, ite_true]
          have hlt : i + 1 < n := by omega
          have he : (Sum.inr j : Edge n) = yEdge (i + 1) hlt := by
            unfold yEdge; congr 1; apply Fin.ext; dsimp only; omega
          have hy' := hy hlt
          rw [he, ← yVal_eq f.val (i + 1) hlt]; omega
        · simp [h1, h2]
  have hgv : ∀ e : Edge n, (gv e : ℤ) = (f.val e : ℤ) + moveChange i e := by
    intro e; exact Int.toNat_of_nonneg (hnonneg e)
  have hgx : ∀ j, 1 ≤ j → j < n → (xVal gv j : ℤ) = (xVal f.val j : ℤ) +
      if j = i then -1 else if j = i + 2 then 1 else 0 := by
    intro j h1 h2
    rw [xVal_eq gv j h1 h2, xVal_eq f.val j h1 h2, hgv, moveChange_xEdge]
  have hgy : ∀ j, j < n → (yVal gv j : ℤ) = (yVal f.val j : ℤ) +
      if j = i then 1 else if j = i + 1 then -1 else 0 := by
    intro j h
    rw [yVal_eq gv j h, yVal_eq f.val j h, hgv, moveChange_yEdge]
  have hx1 : xVal gv 1 = 0 := by
    have h := hgx 1 le_rfl (by omega)
    have hf1 := (shiftedFlow_v1 hn f).1
    have : (1 : ℕ) ≠ i := by omega
    have : (1 : ℕ) ≠ i + 2 := by omega
    simp [*] at h; omega
  have hy0 : yVal gv 0 = 0 := by
    have h := hgy 0 (by omega)
    have hf0 := (shiftedFlow_v1 hn f).2.1
    have : (0 : ℕ) ≠ i := by omega
    have : (0 : ℕ) ≠ i + 1 := by omega
    simp [*] at h; omega
  have hy1 : yVal gv 1 = 0 := by
    have h := hgy 1 (by omega)
    have hf1 := (shiftedFlow_v1 hn f).2.2
    have : (1 : ℕ) ≠ i := by omega
    have : (1 : ℕ) ≠ i + 1 := by omega
    simp [*] at h; omega
  have hinner : ∀ v, 2 ≤ v → v < n →
      xVal gv (v - 1) + yVal gv (v - 2) + 1 = xVal gv v + yVal gv v := by
    intro v hv1 hv2
    have hf := shiftedFlow_inner hv1 hv2 f
    have hx_prev := hgx (v - 1) (by omega) (by omega)
    have hy_prev := hgy (v - 2) (by omega)
    have hx_cur := hgx v (by omega) hv2
    have hy_cur := hgy v hv2
    split_ifs at hx_prev hy_prev hx_cur hy_cur <;> omega
  exact ⟨mkShiftedFlow hn gv hx1 hy0 hy1 hinner, hgv⟩

lemma mkShiftedFlow_sub_moveChange {n : ℕ} (hn : 2 ≤ n) (g : ShiftedFlow n) (i : ℕ)
    (hi1 : 2 ≤ i) (hi2 : i < n)
    (hy : 1 ≤ yVal g.val i) (hx : i + 2 < n → 1 ≤ xVal g.val (i + 2)) :
    ∃ f : ShiftedFlow n, ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i e := by
  let fv : Edge n → ℕ := fun e => ((g.val e : ℤ) - moveChange i e).toNat
  have hnonneg : ∀ e : Edge n, 0 ≤ (g.val e : ℤ) - moveChange i e := by
    intro e
    rcases e with j | j
    · unfold moveChange
      by_cases h1 : j.val + 1 = i
      · simp [h1]; omega
      · by_cases h2 : j.val + 1 = i + 2
        · simp only [h2, ite_true]
          have hlt : i + 2 < n := by omega
          have he : (Sum.inl j : Edge n) = xEdge (i + 2) (by omega) hlt := by
            unfold xEdge; congr 1; apply Fin.ext; dsimp only; omega
          have hx' := hx hlt
          rw [he, ← xVal_eq g.val (i + 2) (by omega) hlt]; omega
        · simp only [h1, h2, ite_false]; omega
    · unfold moveChange
      by_cases h1 : j.val = i
      · simp only [h1, ite_true]
        have he : (Sum.inr j : Edge n) = yEdge i hi2 := by
          unfold yEdge; congr 1; apply Fin.ext; dsimp only; omega
        rw [he, ← yVal_eq g.val i hi2]; omega
      · by_cases h2 : j.val = i + 1
        · simp [h2]; omega
        · simp [h1, h2]
  have hfv : ∀ e : Edge n, (fv e : ℤ) = (g.val e : ℤ) - moveChange i e := by
    intro e; exact Int.toNat_of_nonneg (hnonneg e)
  have hfx : ∀ j, 1 ≤ j → j < n → (xVal fv j : ℤ) = (xVal g.val j : ℤ) -
      if j = i then -1 else if j = i + 2 then 1 else 0 := by
    intro j h1 h2
    rw [xVal_eq fv j h1 h2, xVal_eq g.val j h1 h2, hfv, moveChange_xEdge]
  have hfy : ∀ j, j < n → (yVal fv j : ℤ) = (yVal g.val j : ℤ) -
      if j = i then 1 else if j = i + 1 then -1 else 0 := by
    intro j h
    rw [yVal_eq fv j h, yVal_eq g.val j h, hfv, moveChange_yEdge]
  have hx1 : xVal fv 1 = 0 := by
    have h := hfx 1 le_rfl (by omega)
    have hg1 := (shiftedFlow_v1 hn g).1
    have : (1 : ℕ) ≠ i := by omega
    have : (1 : ℕ) ≠ i + 2 := by omega
    simp [*] at h; omega
  have hy0 : yVal fv 0 = 0 := by
    have h := hfy 0 (by omega)
    have hg0 := (shiftedFlow_v1 hn g).2.1
    have : (0 : ℕ) ≠ i := by omega
    have : (0 : ℕ) ≠ i + 1 := by omega
    simp [*] at h; omega
  have hy1 : yVal fv 1 = 0 := by
    have h := hfy 1 (by omega)
    have hg1 := (shiftedFlow_v1 hn g).2.2
    have : (1 : ℕ) ≠ i := by omega
    have : (1 : ℕ) ≠ i + 1 := by omega
    simp [*] at h; omega
  have hinner : ∀ v, 2 ≤ v → v < n →
      xVal fv (v - 1) + yVal fv (v - 2) + 1 = xVal fv v + yVal fv v := by
    intro v hv1 hv2
    have hg := shiftedFlow_inner hv1 hv2 g
    have hx_prev := hfx (v - 1) (by omega) (by omega)
    have hy_prev := hfy (v - 2) (by omega)
    have hx_cur := hfx v (by omega) hv2
    have hy_cur := hfy v hv2
    split_ifs at hx_prev hy_prev hx_cur hy_cur <;> omega
  refine ⟨mkShiftedFlow hn fv hx1 hy0 hy1 hinner, fun e => ?_⟩
  change (g.val e : ℤ) = (fv e : ℤ) + moveChange i e
  linarith [hfv e]

/-! ### `noZeroOffsets` fuel independence and stepping -/

lemma noZeroOffsets_ge {n : ℕ} (f : ShiftedFlow n) (fuel j : ℕ) (z : ℤ) (hj : n ≤ j) :
    noZeroOffsets f fuel j z = true := by
  cases fuel with
  | zero => rfl
  | succ k => simp [noZeroOffsets, hj]

lemma noZeroOffsets_fuel_indep {n : ℕ} (f : ShiftedFlow n) :
    ∀ k j fuel₁ fuel₂ (z : ℤ), n - j = k → k ≤ fuel₁ → k ≤ fuel₂ →
      noZeroOffsets f fuel₁ j z = noZeroOffsets f fuel₂ j z := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j fuel₁ fuel₂ z hjk h1 h2
    by_cases hj : n ≤ j
    · rw [noZeroOffsets_ge f fuel₁ j z hj, noZeroOffsets_ge f fuel₂ j z hj]
    · obtain ⟨f1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel₁ ≠ 0)
      obtain ⟨f2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel₂ ≠ 0)
      simp only [noZeroOffsets, hj, ite_false]
      by_cases hz0 : z = 0
      · simp [hz0]
      · simp only [hz0, ite_false]
        by_cases hzn : z < 0
        · simp only [hzn, ite_true]
          exact ih (n - (j + 1)) (by omega) (j + 1) f1 f2 _ rfl (by omega) (by omega)
        · simp only [hzn, ite_false]
          exact ih (n - (j + 2)) (by omega) (j + 2) f1 f2 _ rfl (by omega) (by omega)

lemma noZeroOffsets_unfold {n : ℕ} (f : ShiftedFlow n) {fuel j : ℕ} {z : ℤ}
    (hj : j < n) (hfuel : n - j ≤ fuel) :
    noZeroOffsets f fuel j z =
      (if z = 0 then false
       else if z < 0 then noZeroOffsets f (n - (j + 1)) (j + 1) (z + yAt f (j + 1))
       else noZeroOffsets f (n - (j + 2)) (j + 2) (z - xAt f (j + 2))) := by
  rw [noZeroOffsets_fuel_indep f (n - j) j fuel (n - j) z rfl hfuel le_rfl]
  have hpos : n - j = (n - (j + 1)) + 1 := by omega
  rw [hpos]
  simp only [noZeroOffsets, show ¬ (n ≤ j) by omega, ite_false]
  by_cases hz0 : z = 0
  · simp [hz0]
  · simp only [hz0, ite_false]
    by_cases hzn : z < 0
    · simp [hzn]
    · simp only [hzn, ite_false]
      exact noZeroOffsets_fuel_indep f (n - (j + 2)) (j + 2) (n - (j + 1)) (n - (j + 2)) _ rfl (by omega) le_rfl

/-! ### Uncrossing lemma: `FacetFlip` puts both uncrossed routes into `F` -/

lemma ValidPath.eq_of_nil {n a b : ℕ} (h : ValidPath (n := n) a b []) : a = b := by
  cases h; rfl

lemma coherent_uncross {n : ℕ} (hn : 2 ≤ n)
    {r_A r_B q : Route n} {u₁ u₂ : ℕ}
    (hu1 : 2 ≤ u₁) (hu12 : u₁ ≤ u₂) (hu2n : u₂ < n)
    {a₁ a₂ P b₁ b₂ : List (Edge n)}
    (ha1 : ValidPath 1 (u₁ - 1) a₁) (ha2 : ValidPath 1 (max 1 (u₁ - 2)) a₂)
    (hP : ValidPath u₁ u₂ P)
    (hb1 : ValidPath (u₂ + 1) n b₁) (hb2 : ValidPath (min n (u₂ + 2)) n b₂)
    (hA : r_A.val = a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge u₂ (by omega) hu2n] ++ b₁)
    (hB : r_B.val = a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P ++ [yEdge u₂ hu2n] ++ b₂)
    (hqA : Coherent q r_A) (hqB : Coherent q r_B) :
    let hxy : ValidPath 1 n (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge u₂ hu2n] ++ b₂) :=
      (((ha1.snoc (by simp) (by simp; omega)).append hP).snoc (by simp; omega) (by simp)).append hb2
    let hyx : ValidPath 1 n (a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) :=
      (((ha2.snoc (by simp) (by simp; omega)).append hP).snoc (by simp) (by simp)).append hb1
    Coherent q ⟨_, hxy⟩ ∧ Coherent q ⟨_, hyx⟩ := by
  intro hxy hyx
  let r_xy : Route n := ⟨_, hxy⟩
  let r_yx : Route n := ⟨_, hyx⟩
  let pA_u2 := a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P
  let pB_u2 := a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P
  let sA_u1 := P ++ [xEdge u₂ (by omega) hu2n] ++ b₁
  let sB_u1 := P ++ [yEdge u₂ hu2n] ++ b₂
  have hpA_u2 : ValidPath 1 u₂ pA_u2 := (ha1.snoc (by simp) (by simp; omega)).append hP
  have hpB_u2 : ValidPath 1 u₂ pB_u2 := (ha2.snoc (by simp) (by simp; omega)).append hP
  have hsA_u1 : ValidPath u₁ n sA_u1 := (hP.snoc (by simp) (by simp)).append hb1
  have hsB_u1 : ValidPath u₁ n sB_u1 := (hP.snoc (by simp; omega) (by simp)).append hb2
  have hplt_u2 : prefLt pA_u2 pB_u2 := by
    unfold prefLt
    have h1 : prefKey pA_u2 = prefKey P ++ (false :: prefKey a₁) := by
      dsimp only [pA_u2]; rw [prefKey_append, prefKey_snoc]; rfl
    have h2 : prefKey pB_u2 = prefKey P ++ (true :: prefKey a₂) := by
      dsimp only [pB_u2]; rw [prefKey_append, prefKey_snoc]; rfl
    rw [h1, h2, lexLtB_append_left]; rfl
  have hslt_u1 : suffLt sB_u1 sA_u1 := by
    unfold suffLt; simp only [sB_u1, sA_u1, List.append_assoc, suffKey_append]
    rw [lexLtB_append_left]; simp [suffKey, lexLtB]
  -- Helper: split a path `u ++ w` at an intermediate vertex `v`
  have hsplit_le : ∀ (v : ℕ) (pr sr u w : List (Edge n)),
      pr ++ sr = u ++ w → ValidPath 1 v pr → ValidPath v n sr →
      ValidPath 1 u₂ u → ValidPath u₂ n w → v ≤ u₂ →
      ∃ M, u = pr ++ M ∧ sr = M ++ w ∧ ValidPath v u₂ M := by
    intro v pr sr u w heq hpr hsr hu hw hle
    rcases List.append_eq_append_iff.mp heq with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
    · exact ⟨M, h1, h2, (h1 ▸ hu).of_prefix_append hpr⟩
    · have hM : ValidPath u₂ v M := (h1 ▸ hpr).of_prefix_append hu
      have hle2 := hM.le hn
      have hveq : v = u₂ := by omega
      subst hveq
      have hM0 : M = [] := hM.nil_of_eq hn
      subst hM0
      exact ⟨[], by simpa using h1.symm, by simpa using h2.symm, .nil v⟩
  have hsplit_gt : ∀ (v : ℕ) (pr sr u w : List (Edge n)),
      pr ++ sr = u ++ w → ValidPath 1 v pr → ValidPath v n sr →
      ValidPath 1 u₂ u → ValidPath u₂ n w → u₂ < v →
      ∃ M, pr = u ++ M ∧ w = M ++ sr ∧ ValidPath u₂ v M := by
    intro v pr sr u w heq hpr hsr hu hw hlt
    rcases List.append_eq_append_iff.mp heq with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
    · have hM : ValidPath v u₂ M := (h1 ▸ hu).of_prefix_append hpr
      have := hM.le hn; omega
    · exact ⟨M, h1, h2, (h1 ▸ hpr).of_prefix_append hu⟩
  constructor
  · -- Coherent q r_xy
    intro v hv1 hv2 pq sq pr sr hqeq hpq hreq hpr
    have hsq : ValidPath v n sq := (hqeq ▸ q.prop).of_prefix_append hpq
    have hsr : ValidPath v n sr := (hreq ▸ r_xy.prop).of_prefix_append hpr
    have hrxy_eq : r_xy.val = pA_u2 ++ (yEdge u₂ hu2n :: b₂) := by
      simp [r_xy, pA_u2, List.append_assoc]
    have hsy_vp : ValidPath u₂ n (yEdge u₂ hu2n :: b₂) :=
      .cons _ (by simp; omega) (by simp) hb2
    by_cases hvu : v ≤ u₂
    · obtain ⟨M, hpA_eq, hsr_eq, hM⟩ := hsplit_le v pr sr pA_u2 (yEdge u₂ hu2n :: b₂)
        (hreq.symm.trans hrxy_eq) hpr hsr hpA_u2 hsy_vp hvu
      let sA := M ++ xEdge u₂ (by omega) hu2n :: b₁
      have hrA_eq : r_A.val = pr ++ sA := by
        rw [hA]; change _ = pr ++ (M ++ xEdge u₂ (by omega) hu2n :: b₁)
        have : pA_u2 ++ (xEdge u₂ (by omega) hu2n :: b₁) =
            a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge u₂ (by omega) hu2n] ++ b₁ := by
          simp [pA_u2, List.append_assoc]
        rw [← this, hpA_eq, List.append_assoc]
      have hslt_sr_sA : suffLt sr sA := by
        unfold suffLt; rw [hsr_eq]; simp only [sA, suffKey_append]
        rw [lexLtB_append_left]; simp [suffKey, lexLtB]
      rcases lexLtB_trichotomy (prefKey pq) (prefKey pr) with hplt | hpeq | hpgt
      · have hsq_sA : suffLe sq sA := by
          rcases hqA v hv1 hv2 pq sq pr sA hqeq hpq hrA_eq hpr with ⟨_, h⟩ | ⟨hbad, _⟩
          · exact h
          · exfalso; unfold prefLe at hbad; rw [lexLeB_iff] at hbad
            rcases hbad with h | h
            · rw [h] at hplt; simp [lexLtB_irrefl] at hplt
            · rw [lexLtB_asymm hplt] at h; contradiction
        by_cases hok : suffLe sq sr
        · exact Or.inl ⟨lexLeB_iff.mpr (Or.inr hplt), hok⟩
        · have hgt : suffLe sr sq := by
            rcases lexLeB_total (suffKey sq) (suffKey sr) with h | h
            · exact absurd h hok
            · exact h
          -- suffLe sr sq ∧ suffLe sq sA ⇒ sq starts with M!
          have hs1 : lexLeB (suffKey M ++ (false :: suffKey b₂)) (suffKey sq) = true := by
            simpa [suffLe, hsr_eq, suffKey_append, suffKey] using hgt
          have hs2 : lexLeB (suffKey sq) (suffKey M ++ (true :: suffKey b₁)) = true := by
            simpa [suffLe, sA, suffKey_append, suffKey] using hsq_sA
          obtain ⟨rest, hsq_key, _, _⟩ := lexLeB_sandwich hs1 hs2
          obtain ⟨sq', rfl, hsq'⟩ := validPath_prefix_of_suffKey_prefix hn M v u₂ hv1 hM sq hsq rest hsq_key
          have hq_u2 : q.val = (pq ++ M) ++ sq' := by rw [hqeq, List.append_assoc]
          have hpqM : ValidPath 1 u₂ (pq ++ M) := hpq.append hM
          have hrB_u2 : r_B.val = pB_u2 ++ (yEdge u₂ hu2n :: b₂) := by
            rw [hB]; simp [pB_u2, List.append_assoc]
          have hplt_qB : prefLt (pq ++ M) pB_u2 := by
            have h1 : prefLt (pq ++ M) pA_u2 := by
              unfold prefLt; rw [hpA_eq, prefKey_append, prefKey_append, lexLtB_append_left]; exact hplt
            exact lexLtB_trans h1 hplt_u2
          have hle_qB : suffLe sq' (yEdge u₂ hu2n :: b₂) := by
            rcases hqB u₂ (by omega) hu2n (pq ++ M) sq' pB_u2 (yEdge u₂ hu2n :: b₂)
              hq_u2 hpqM hrB_u2 hpB_u2 with ⟨_, h⟩ | ⟨hbad, _⟩
            · exact h
            · exfalso; unfold prefLe at hbad; unfold prefLt at hplt_qB; rw [lexLeB_iff] at hbad
              rcases hbad with h | h
              · rw [h] at hplt_qB; simp [lexLtB_irrefl] at hplt_qB
              · rw [lexLtB_asymm hplt_qB] at h; contradiction
          have hsq_le_sr : suffLe (M ++ sq') sr := by
            unfold suffLe; rw [hsr_eq, suffKey_append, suffKey_append, lexLeB_append_left]; exact hle_qB
          exact absurd hsq_le_sr hok
      · rcases lexLeB_total (suffKey sq) (suffKey sr) with h | h
        · exact Or.inl ⟨lexLeB_iff.mpr (Or.inl hpeq), h⟩
        · exact Or.inr ⟨lexLeB_iff.mpr (Or.inl hpeq.symm), h⟩
      · have hsA_sq : suffLe sA sq := by
          rcases hqA v hv1 hv2 pq sq pr sA hqeq hpq hrA_eq hpr with ⟨hbad, _⟩ | ⟨_, h⟩
          · exfalso; unfold prefLe at hbad; rw [lexLeB_iff] at hbad
            rcases hbad with h | h
            · rw [h] at hpgt; simp [lexLtB_irrefl] at hpgt
            · rw [lexLtB_asymm hpgt] at h; contradiction
          · exact h
        exact Or.inr ⟨lexLeB_iff.mpr (Or.inr hpgt), lexLeB_trans (lexLeB_iff.mpr (Or.inr hslt_sr_sA)) hsA_sq⟩
    · -- Case B: u₂ < v
      obtain ⟨M, hpr_eq, hsy_eq, hM⟩ := hsplit_gt v pr sr pA_u2 (yEdge u₂ hu2n :: b₂)
        (hreq.symm.trans hrxy_eq) hpr hsr hpA_u2 hsy_vp (by omega)
      let pB := pB_u2 ++ M
      have hpB : ValidPath 1 v pB := hpB_u2.append hM
      have hrB_eq : r_B.val = pB ++ sr := by
        rw [hB]
        have : pB_u2 ++ (yEdge u₂ hu2n :: b₂) =
            a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P ++ [yEdge u₂ hu2n] ++ b₂ := by
          simp [pB_u2, List.append_assoc]
        rw [← this, hsy_eq, ← List.append_assoc]
      have hplt_pr_pB : prefLt pr pB := by
        unfold prefLt; rw [hpr_eq]; simp only [pB, prefKey_append]
        rw [lexLtB_append_left]; exact hplt_u2
      rcases lexLtB_trichotomy (suffKey sq) (suffKey sr) with hslt | hseq | hsgt
      · have hpq_pB : prefLe pq pB := by
          rcases hqB v hv1 hv2 pq sq pB sr hqeq hpq hrB_eq hpB with ⟨h, _⟩ | ⟨_, hbad⟩
          · exact h
          · exfalso; unfold suffLe at hbad; rw [lexLeB_iff] at hbad
            rcases hbad with h | h
            · rw [h] at hslt; simp [lexLtB_irrefl] at hslt
            · rw [lexLtB_asymm hslt] at h; contradiction
        by_cases hok : prefLe pq pr
        · exact Or.inl ⟨hok, lexLeB_iff.mpr (Or.inr hslt)⟩
        · have hpr_pq : prefLe pr pq := by
            rcases lexLeB_total (prefKey pq) (prefKey pr) with h | h
            · exact absurd h hok
            · exact h
          -- Extract M = yEdge u₂ :: M'
          have hMne : M ≠ [] := by intro h0; subst h0; cases hM; omega
          cases hM_eq : M with
          | nil => exact absurd hM_eq hMne
          | cons em M' =>
            rw [hM_eq] at hsy_eq
            injection hsy_eq with hem hrest_b
            subst hem
            let N := P ++ yEdge u₂ hu2n :: M'
            have hN : ValidPath u₁ v N := hP.append (hM_eq ▸ hM)
            have hpr_N : pr = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ N := by
              rw [hpr_eq, hM_eq]; simp [pA_u2, N, List.append_assoc]
            have hpB_N : pB = (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ N := by
              simp [pB, pB_u2, hM_eq, N, List.append_assoc]
            have hpr_key : prefKey pr = prefKey N ++ (false :: prefKey a₁) := by
              rw [hpr_N, prefKey_append, prefKey_snoc]; rfl
            have hpB_key : prefKey pB = prefKey N ++ (true :: prefKey a₂) := by
              rw [hpB_N, prefKey_append, prefKey_snoc]; rfl
            have hp1 : lexLeB (prefKey N ++ (false :: prefKey a₁)) (prefKey pq) = true := by
              rw [← hpr_key]; exact hpr_pq
            have hp2 : lexLeB (prefKey pq) (prefKey N ++ (true :: prefKey a₂)) = true := by
              rw [← hpB_key]; exact hpq_pB
            obtain ⟨rest, hpq_key, _, _⟩ := lexLeB_sandwich hp1 hp2
            obtain ⟨pq', rfl, hpq'⟩ := validPath_suffix_of_prefKey_prefix hn N u₁ v hv2 hN pq hpq rest hpq_key
            have hq_u1 : q.val = pq' ++ (N ++ sq) := by rw [hqeq, List.append_assoc]
            have hrA_u1 : r_A.val = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ sA_u1 := by
              rw [hA]; simp [sA_u1, List.append_assoc]
            have hpA_u1 : ValidPath 1 u₁ (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) :=
              ha1.snoc (by simp) (by simp; omega)
            have hslt_qA : suffLt (N ++ sq) sA_u1 := by
              unfold suffLt; simp only [N, sA_u1, List.append_assoc, suffKey_append]
              rw [lexLtB_append_left]; simp [suffKey, lexLtB]
            have hle_qA : prefLe pq' (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) := by
              rcases hqA u₁ hu1 (by omega) pq' (N ++ sq) (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) sA_u1
                hq_u1 hpq' hrA_u1 hpA_u1 with ⟨h, _⟩ | ⟨_, hbad⟩
              · exact h
              · exfalso; unfold suffLe at hbad; unfold suffLt at hslt_qA; rw [lexLeB_iff] at hbad
                rcases hbad with h | h
                · rw [h] at hslt_qA; simp [lexLtB_irrefl] at hslt_qA
                · rw [lexLtB_asymm hslt_qA] at h; contradiction
            have hpq_le_pr : prefLe (pq' ++ N) pr := by
              unfold prefLe
              have h1 : prefKey (pq' ++ N) = prefKey N ++ prefKey pq' := prefKey_append pq' N
              have h2 : prefKey pr = prefKey N ++ prefKey (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) := by
                rw [hpr_N, prefKey_append]
              rw [h1, h2, lexLeB_append_left]; exact hle_qA
            exact absurd hpq_le_pr hok
      · rcases lexLeB_total (prefKey pq) (prefKey pr) with h | h
        · exact Or.inl ⟨h, lexLeB_iff.mpr (Or.inl hseq)⟩
        · exact Or.inr ⟨h, lexLeB_iff.mpr (Or.inl hseq.symm)⟩
      · have hpB_pq : prefLe pB pq := by
          rcases hqB v hv1 hv2 pq sq pB sr hqeq hpq hrB_eq hpB with ⟨_, hbad⟩ | ⟨h, _⟩
          · exfalso; unfold suffLe at hbad; rw [lexLeB_iff] at hbad
            rcases hbad with h | h
            · rw [h] at hsgt; simp [lexLtB_irrefl] at hsgt
            · rw [lexLtB_asymm hsgt] at h; contradiction
          · exact h
        exact Or.inr ⟨lexLeB_trans (lexLeB_iff.mpr (Or.inr hplt_pr_pB)) hpB_pq, lexLeB_iff.mpr (Or.inr hsgt)⟩
  · -- Coherent q r_yx (symmetric dual)
    intro v hv1 hv2 pq sq pr sr hqeq hpq hreq hpr
    have hsq : ValidPath v n sq := (hqeq ▸ q.prop).of_prefix_append hpq
    have hsr : ValidPath v n sr := (hreq ▸ r_yx.prop).of_prefix_append hpr
    have hryx_eq : r_yx.val = pB_u2 ++ (xEdge u₂ (by omega) hu2n :: b₁) := by
      simp [r_yx, pB_u2, List.append_assoc]
    have hsx_vp : ValidPath u₂ n (xEdge u₂ (by omega) hu2n :: b₁) :=
      .cons _ (by simp) (by simp) hb1
    by_cases hvu : v ≤ u₂
    · obtain ⟨M, hpB_eq, hsr_eq, hM⟩ := hsplit_le v pr sr pB_u2 (xEdge u₂ (by omega) hu2n :: b₁)
        (hreq.symm.trans hryx_eq) hpr hsr hpB_u2 hsx_vp hvu
      let sB := M ++ yEdge u₂ hu2n :: b₂
      have hrB_eq : r_B.val = pr ++ sB := by
        rw [hB]
        have : pB_u2 ++ (yEdge u₂ hu2n :: b₂) =
            a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P ++ [yEdge u₂ hu2n] ++ b₂ := by
          simp [pB_u2, List.append_assoc]
        rw [← this, hpB_eq, List.append_assoc]
      have hslt_sB_sr : suffLt sB sr := by
        unfold suffLt; rw [hsr_eq]; simp only [sB, suffKey_append]
        rw [lexLtB_append_left]; simp [suffKey, lexLtB]
      rcases lexLtB_trichotomy (prefKey pq) (prefKey pr) with hplt | hpeq | hpgt
      · have hsq_sB : suffLe sq sB := by
          rcases hqB v hv1 hv2 pq sq pr sB hqeq hpq hrB_eq hpr with ⟨_, h⟩ | ⟨hbad, _⟩
          · exact h
          · exfalso; unfold prefLe at hbad; rw [lexLeB_iff] at hbad
            rcases hbad with h | h
            · rw [h] at hplt; simp [lexLtB_irrefl] at hplt
            · rw [lexLtB_asymm hplt] at h; contradiction
        exact Or.inl ⟨lexLeB_iff.mpr (Or.inr hplt), lexLeB_trans hsq_sB (lexLeB_iff.mpr (Or.inr hslt_sB_sr))⟩
      · rcases lexLeB_total (suffKey sq) (suffKey sr) with h | h
        · exact Or.inl ⟨lexLeB_iff.mpr (Or.inl hpeq), h⟩
        · exact Or.inr ⟨lexLeB_iff.mpr (Or.inl hpeq.symm), h⟩
      · have hsB_sq : suffLe sB sq := by
          rcases hqB v hv1 hv2 pq sq pr sB hqeq hpq hrB_eq hpr with ⟨hbad, _⟩ | ⟨_, h⟩
          · exfalso; unfold prefLe at hbad; rw [lexLeB_iff] at hbad
            rcases hbad with h | h
            · rw [h] at hpgt; simp [lexLtB_irrefl] at hpgt
            · rw [lexLtB_asymm hpgt] at h; contradiction
          · exact h
        by_cases hok : suffLe sr sq
        · exact Or.inr ⟨lexLeB_iff.mpr (Or.inr hpgt), hok⟩
        · have hsq_sr : suffLe sq sr := by
            rcases lexLeB_total (suffKey sr) (suffKey sq) with h | h
            · exact absurd h hok
            · exact h
          have hs1 : lexLeB (suffKey M ++ (false :: suffKey b₂)) (suffKey sq) = true := by
            simpa [suffLe, sB, suffKey_append, suffKey] using hsB_sq
          have hs2 : lexLeB (suffKey sq) (suffKey M ++ (true :: suffKey b₁)) = true := by
            simpa [suffLe, hsr_eq, suffKey_append, suffKey] using hsq_sr
          obtain ⟨rest, hsq_key, _, _⟩ := lexLeB_sandwich hs1 hs2
          obtain ⟨sq', rfl, hsq'⟩ := validPath_prefix_of_suffKey_prefix hn M v u₂ hv1 hM sq hsq rest hsq_key
          have hq_u2 : q.val = (pq ++ M) ++ sq' := by rw [hqeq, List.append_assoc]
          have hpqM : ValidPath 1 u₂ (pq ++ M) := hpq.append hM
          have hrA_u2 : r_A.val = pA_u2 ++ (xEdge u₂ (by omega) hu2n :: b₁) := by
            rw [hA]; simp [pA_u2, List.append_assoc]
          have hplt_Aq : prefLt pA_u2 (pq ++ M) := by
            have h1 : prefLt pB_u2 (pq ++ M) := by
              unfold prefLt; rw [hpB_eq, prefKey_append, prefKey_append, lexLtB_append_left]; exact hpgt
            exact lexLtB_trans hplt_u2 h1
          have hle_Aq : suffLe (xEdge u₂ (by omega) hu2n :: b₁) sq' := by
            rcases hqA u₂ (by omega) hu2n (pq ++ M) sq' pA_u2 (xEdge u₂ (by omega) hu2n :: b₁)
              hq_u2 hpqM hrA_u2 hpA_u2 with ⟨hbad, _⟩ | ⟨_, h⟩
            · exfalso; unfold prefLe at hbad; unfold prefLt at hplt_Aq; rw [lexLeB_iff] at hbad
              rcases hbad with h | h
              · rw [h] at hplt_Aq; simp [lexLtB_irrefl] at hplt_Aq
              · rw [lexLtB_asymm hplt_Aq] at h; contradiction
            · exact h
          have hsr_le_sq : suffLe sr (M ++ sq') := by
            unfold suffLe; rw [hsr_eq, suffKey_append, suffKey_append, lexLeB_append_left]; exact hle_Aq
          exact absurd hsr_le_sq hok
    · -- Case B: u₂ < v
      obtain ⟨M, hpr_eq, hsx_eq, hM⟩ := hsplit_gt v pr sr pB_u2 (xEdge u₂ (by omega) hu2n :: b₁)
        (hreq.symm.trans hryx_eq) hpr hsr hpB_u2 hsx_vp (by omega)
      let pA := pA_u2 ++ M
      have hpA : ValidPath 1 v pA := hpA_u2.append hM
      have hrA_eq : r_A.val = pA ++ sr := by
        rw [hA]
        have : pA_u2 ++ (xEdge u₂ (by omega) hu2n :: b₁) =
            a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge u₂ (by omega) hu2n] ++ b₁ := by
          simp [pA_u2, List.append_assoc]
        rw [← this, hsx_eq, ← List.append_assoc]
      have hplt_pA_pr : prefLt pA pr := by
        unfold prefLt; rw [hpr_eq]; simp only [pA, prefKey_append]
        rw [lexLtB_append_left]; exact hplt_u2
      rcases lexLtB_trichotomy (suffKey sq) (suffKey sr) with hslt | hseq | hsgt
      · have hpq_pA : prefLe pq pA := by
          rcases hqA v hv1 hv2 pq sq pA sr hqeq hpq hrA_eq hpA with ⟨h, _⟩ | ⟨_, hbad⟩
          · exact h
          · exfalso; unfold suffLe at hbad; rw [lexLeB_iff] at hbad
            rcases hbad with h | h
            · rw [h] at hslt; simp [lexLtB_irrefl] at hslt
            · rw [lexLtB_asymm hslt] at h; contradiction
        exact Or.inl ⟨lexLeB_trans hpq_pA (lexLeB_iff.mpr (Or.inr hplt_pA_pr)), lexLeB_iff.mpr (Or.inr hslt)⟩
      · rcases lexLeB_total (prefKey pq) (prefKey pr) with h | h
        · exact Or.inl ⟨h, lexLeB_iff.mpr (Or.inl hseq)⟩
        · exact Or.inr ⟨h, lexLeB_iff.mpr (Or.inl hseq.symm)⟩
      · have hpA_pq : prefLe pA pq := by
          rcases hqA v hv1 hv2 pq sq pA sr hqeq hpq hrA_eq hpA with ⟨_, hbad⟩ | ⟨h, _⟩
          · exfalso; unfold suffLe at hbad; rw [lexLeB_iff] at hbad
            rcases hbad with h | h
            · rw [h] at hsgt; simp [lexLtB_irrefl] at hsgt
            · rw [lexLtB_asymm hsgt] at h; contradiction
          · exact h
        by_cases hok : prefLe pr pq
        · exact Or.inr ⟨hok, lexLeB_iff.mpr (Or.inr hsgt)⟩
        · have hpq_pr : prefLe pq pr := by
            rcases lexLeB_total (prefKey pr) (prefKey pq) with h | h
            · exact absurd h hok
            · exact h
          have hMne : M ≠ [] := by intro h0; subst h0; cases hM; omega
          cases hM_eq : M with
          | nil => exact absurd hM_eq hMne
          | cons em M' =>
            rw [hM_eq] at hsx_eq
            injection hsx_eq with hem hrest_b
            subst hem
            let N := P ++ xEdge u₂ (by omega) hu2n :: M'
            have hN : ValidPath u₁ v N := hP.append (hM_eq ▸ hM)
            have hpA_N : pA = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ N := by
              simp [pA, pA_u2, hM_eq, N, List.append_assoc]
            have hpr_N : pr = (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ N := by
              rw [hpr_eq, hM_eq]; simp [pB_u2, N, List.append_assoc]
            have hpA_key : prefKey pA = prefKey N ++ (false :: prefKey a₁) := by
              rw [hpA_N, prefKey_append, prefKey_snoc]; rfl
            have hpr_key : prefKey pr = prefKey N ++ (true :: prefKey a₂) := by
              rw [hpr_N, prefKey_append, prefKey_snoc]; rfl
            have hp1 : lexLeB (prefKey N ++ (false :: prefKey a₁)) (prefKey pq) = true := by
              rw [← hpA_key]; exact hpA_pq
            have hp2 : lexLeB (prefKey pq) (prefKey N ++ (true :: prefKey a₂)) = true := by
              rw [← hpr_key]; exact hpq_pr
            obtain ⟨rest, hpq_key, _, _⟩ := lexLeB_sandwich hp1 hp2
            obtain ⟨pq', rfl, hpq'⟩ := validPath_suffix_of_prefKey_prefix hn N u₁ v hv2 hN pq hpq rest hpq_key
            have hq_u1 : q.val = pq' ++ (N ++ sq) := by rw [hqeq, List.append_assoc]
            have hrB_u1 : r_B.val = (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ sB_u1 := by
              rw [hB]; simp [sB_u1, List.append_assoc]
            have hpB_u1 : ValidPath 1 u₁ (a₂ ++ [yEdge (u₁ - 2) (by omega)]) :=
              ha2.snoc (by simp) (by simp; omega)
            have hslt_Bq : suffLt sB_u1 (N ++ sq) := by
              unfold suffLt; simp only [N, sB_u1, List.append_assoc, suffKey_append]
              rw [lexLtB_append_left]; simp [suffKey, lexLtB]
            have hle_Bq : prefLe (a₂ ++ [yEdge (u₁ - 2) (by omega)]) pq' := by
              rcases hqB u₁ hu1 (by omega) pq' (N ++ sq) (a₂ ++ [yEdge (u₁ - 2) (by omega)]) sB_u1
                hq_u1 hpq' hrB_u1 hpB_u1 with ⟨_, hbad⟩ | ⟨h, _⟩
              · exfalso; unfold suffLe at hbad; unfold suffLt at hslt_Bq; rw [lexLeB_iff] at hbad
                rcases hbad with h | h
                · rw [h] at hslt_Bq; simp [lexLtB_irrefl] at hslt_Bq
                · rw [lexLtB_asymm hslt_Bq] at h; contradiction
              · exact h
            have hpr_le_pq : prefLe pr (pq' ++ N) := by
              unfold prefLe
              have h1 : prefKey (pq' ++ N) = prefKey N ++ prefKey pq' := prefKey_append pq' N
              have h2 : prefKey pr = prefKey N ++ prefKey (a₂ ++ [yEdge (u₁ - 2) (by omega)]) := by
                rw [hpr_N, prefKey_append]
              rw [h1, h2, lexLeB_append_left]; exact hle_Bq
            exact absurd hpr_le_pq hok

-- Fix tiny branch inside Case A of `coherent_uncross`? Wait: let's check line 369 before saving!
/-! ### `FacetFlip` implies `r_out ∈ R_out f` and `r_in ∈ R_in g` -/

lemma crossesAt_imp_inR_of_facetFlip {n : ℕ} (hn : 2 ≤ n) {f g : ShiftedFlow n}
    {r_out r_in : Route n}
    (hout_f : r_out ∈ cliqueOf hn f) (hout_ng : r_out ∉ cliqueOf hn g)
    (hin_g : r_in ∈ cliqueOf hn g) (hin_nf : r_in ∉ cliqueOf hn f)
    (herase : (cliqueOf hn f).erase r_out = (cliqueOf hn g).erase r_in)
    {v₁ v₂ : ℕ} (hcr : CrossesAt r_out r_in v₁ v₂) :
    InR_out hn f r_out ∧ InR_in hn g r_in := by
  -- Pick minimal u₁ among all crossings (in either direction) between r_out and r_in
  have hex : ∃ u₁, ∃ u₂, CrossesAt r_out r_in u₁ u₂ ∨ CrossesAt r_in r_out u₁ u₂ :=
    ⟨v₁, v₂, Or.inl hcr⟩
  let u₁ := Nat.find hex
  have hu1_spec : ∃ u₂, CrossesAt r_out r_in u₁ u₂ ∨ CrossesAt r_in r_out u₁ u₂ := Nat.find_spec hex
  have hu1_min : ∀ w₁ < u₁, ∀ w₂, ¬ (CrossesAt r_out r_in w₁ w₂ ∨ CrossesAt r_in r_out w₁ w₂) := by
    intro w₁ hw₁ w₂ h
    exact Nat.find_min hex hw₁ ⟨w₂, h⟩
  obtain ⟨u₂, hcu⟩ := hu1_spec
  -- Helper: given a crossing with minimal left endpoint u₁ between rA ∈ C(fA) and rB ∈ C(fB),
  -- both uncrossed swaps r_xy and r_yx belong to F = C(fA).erase rA = C(fB).erase rB.
  have huncross_in_F : ∀ (fA fB : ShiftedFlow n) (rA rB : Route n),
      rA ∈ cliqueOf hn fA → rA ∉ cliqueOf hn fB →
      rB ∈ cliqueOf hn fB → rB ∉ cliqueOf hn fA →
      (cliqueOf hn fA).erase rA = (cliqueOf hn fB).erase rB →
      (∀ w₁ < u₁, ∀ w₂, ¬ (CrossesAt rA rB w₁ w₂ ∨ CrossesAt rB rA w₁ w₂)) →
      CrossesAt rA rB u₁ u₂ →
      ∀ (hu1 : 2 ≤ u₁) (hu12 : u₁ ≤ u₂) (hu2n : u₂ < n) (a₁ a₂ P b₁ b₂ : List (Edge n))
        (ha1 : ValidPath 1 (u₁ - 1) a₁) (ha2 : ValidPath 1 (max 1 (u₁ - 2)) a₂)
        (hP : ValidPath u₁ u₂ P)
        (hb1 : ValidPath (u₂ + 1) n b₁) (hb2 : ValidPath (min n (u₂ + 2)) n b₂),
        rA.val = a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge u₂ (by omega) hu2n] ++ b₁ →
        rB.val = a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P ++ [yEdge u₂ hu2n] ++ b₂ →
        let hxy : ValidPath 1 n (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge u₂ hu2n] ++ b₂) :=
          (((ha1.snoc (by simp) (by simp; omega)).append hP).snoc (by simp; omega) (by simp)).append hb2
        let hyx : ValidPath 1 n (a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) :=
          (((ha2.snoc (by simp) (by simp; omega)).append hP).snoc (by simp) (by simp)).append hb1
        (⟨_, hxy⟩ : Route n) ∈ (cliqueOf hn fA).erase rA ∧
        (⟨_, hyx⟩ : Route n) ∈ (cliqueOf hn fA).erase rA := by
    intro fA fB rA rB hrAf hrAnB hrBg hrBnA hEr hmin _ hu1 hu12 hu2n a₁ a₂ P b₁ b₂
      ha1 ha2 hP hb1 hb2 hA hB hxy hyx
    let r_xy : Route n := ⟨_, hxy⟩
    let r_yx : Route n := ⟨_, hyx⟩
    -- 1. Coherent r_xy rB
    have hxy_B : Coherent r_xy rB := by
      by_contra hnc
      obtain ⟨w₁, w₂, hcrw⟩ := crossesAt_of_not_coherent hn hnc
      -- Helper: if r_xy and rB cross at [w₁, w₂], then w₂ < u₁, giving a crossing of rA and rB at [w₁, w₂]
      have hbad : ∀ (r1 r2 : Route n), (r1 = r_xy ∧ r2 = rB ∨ r1 = rB ∧ r2 = r_xy) →
          CrossesAt r1 r2 w₁ w₂ → False := by
        intro r1 r2 hpair hcr12
        obtain ⟨hw1, hw12, hw2n, c₁, c₂, Q, d₁, d₂, hc1, hc2, hQ, hd1, hd2, h1eq, h2eq⟩ := hcr12
        -- First show w₂ < u₁ (if u₁ ≤ w₂, r_xy and rB share suffix from u₁ to n so cannot leave w₂ via different edges!)
        have hw2_lt : w₂ < u₁ := by
          by_contra hge
          have hge' : u₁ ≤ w₂ := by omega
          -- Split r_xy and rB at w₂: both end with suffix starting from u₁
          have hxy_suf : r_xy.val = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ (P ++ [yEdge u₂ hu2n] ++ b₂) := by
            simp [r_xy, List.append_assoc]
          have hB_suf : rB.val = (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ (P ++ [yEdge u₂ hu2n] ++ b₂) := by
            rw [hB]; simp [List.append_assoc]
          have hpu1 : ValidPath 1 u₁ (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) :=
            ha1.snoc (by simp) (by simp; omega)
          have hpu2 : ValidPath 1 u₁ (a₂ ++ [yEdge (u₁ - 2) (by omega)]) :=
            ha2.snoc (by simp) (by simp; omega)
          have hsu : ValidPath u₁ n (P ++ [yEdge u₂ hu2n] ++ b₂) :=
            (hP.snoc (by simp; omega) (by simp)).append hb2
          -- Any route `r = p ++ s` with `ValidPath 1 u₁ p` and `ValidPath u₁ n s` also written `u ++ e :: v`
          -- with `tail e = w₂ ≥ u₁` has `e :: v` determined by `s`!
          have hdet : ∀ (p u v : List (Edge n)) (e : Edge n),
              p ++ (P ++ [yEdge u₂ hu2n] ++ b₂) = u ++ e :: v →
              ValidPath 1 u₁ p → ValidPath 1 w₂ u → tail e = w₂ →
              ∃ pref, (P ++ [yEdge u₂ hu2n] ++ b₂) = pref ++ e :: v ∧ ValidPath u₁ w₂ pref := by
            intro p u v e heq hp hu hte
            rcases List.append_eq_append_iff.mp heq with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
            · exact ⟨M, h2, (h1 ▸ hu).of_prefix_append hp⟩
            · have hM : ValidPath w₂ u₁ M := (h1 ▸ hp).of_prefix_append hu
              have := hM.le hn
              have heq_u : w₂ = u₁ := by omega
              rw [heq_u] at hM
              have hM0 : M = [] := hM.nil_of_eq hn
              subst hM0
              exact ⟨[], by simpa using h2.symm, heq_u ▸ .nil u₁⟩
          have h1' : r1.val = (c₁ ++ [xEdge (w₁ - 1) (by omega) (by omega)] ++ Q) ++
              xEdge w₂ (by omega) hw2n :: d₁ := by
            rw [h1eq]; simp [List.append_assoc]
          have h2' : r2.val = (c₂ ++ [yEdge (w₁ - 2) (by omega)] ++ Q) ++
              yEdge w₂ hw2n :: d₂ := by
            rw [h2eq]; simp [List.append_assoc]
          have hu1_vp : ValidPath 1 w₂ (c₁ ++ [xEdge (w₁ - 1) (by omega) (by omega)] ++ Q) :=
            (hc1.snoc (by simp) (by simp; omega)).append hQ
          have hu2_vp : ValidPath 1 w₂ (c₂ ++ [yEdge (w₁ - 2) (by omega)] ++ Q) :=
            (hc2.snoc (by simp) (by simp; omega)).append hQ
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨pr1, hs1, hpr1⟩ := hdet _ _ _ _ (hxy_suf.symm.trans h1') hpu1 hu1_vp (by simp)
            obtain ⟨pr2, hs2, hpr2⟩ := hdet _ _ _ _ (hB_suf.symm.trans h2') hpu2 hu2_vp (by simp; omega)
            have hsv1 : ValidPath w₂ n (xEdge w₂ (by omega) hw2n :: d₁) := .cons _ (by simp) (by simp) hd1
            obtain ⟨_, hseq⟩ := ValidPath.split_unique hn (hs1.symm.trans hs2) hpr1 hsv1 hpr2
            injection hseq with he
            have : isX (xEdge (n := n) w₂ (by omega) hw2n) = isX (yEdge (n := n) w₂ hw2n) := congrArg isX he
            simp at this
          · obtain ⟨pr1, hs1, hpr1⟩ := hdet _ _ _ _ (hB_suf.symm.trans h1') hpu2 hu1_vp (by simp)
            obtain ⟨pr2, hs2, hpr2⟩ := hdet _ _ _ _ (hxy_suf.symm.trans h2') hpu1 hu2_vp (by simp; omega)
            have hsv1 : ValidPath w₂ n (xEdge w₂ (by omega) hw2n :: d₁) := .cons _ (by simp) (by simp) hd1
            obtain ⟨_, hseq⟩ := ValidPath.split_unique hn (hs1.symm.trans hs2) hpr1 hsv1 hpr2
            injection hseq with he
            have : isX (xEdge (n := n) w₂ (by omega) hw2n) = isX (yEdge (n := n) w₂ hw2n) := congrArg isX he
            simp at this
        -- Since w₂ < u₁, replace suffix of r_xy after w₂ by suffix of rA!
        have hlift : ∀ (e_in e_out : Edge n) (c d : List (Edge n)),
            ValidPath 1 (tail e_in) c → head e_in = w₁ → tail e_out = w₂ →
            r_xy.val = c ++ [e_in] ++ Q ++ [e_out] ++ d →
            ∃ d', ValidPath (head e_out) n d' ∧ rA.val = c ++ [e_in] ++ Q ++ [e_out] ++ d' := by
          intro e_in e_out c d hc hhi hto hxyq
          have hpref : ValidPath 1 (head e_out) (c ++ [e_in] ++ Q ++ [e_out]) :=
            ((hc.snoc rfl hhi).append hQ).snoc hto rfl
          have hxy_pref : r_xy.val = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ (P ++ [yEdge u₂ hu2n] ++ b₂) := by
            simp [r_xy, List.append_assoc]
          have hA_pref : rA.val = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) := by
            rw [hA]; simp [List.append_assoc]
          have hpu1 : ValidPath 1 u₁ (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) :=
            ha1.snoc (by simp) (by simp; omega)
          have hhe_le : head e_out ≤ u₁ := by
            by_contra hgt
            have hmem : e_out ∈ (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ (P ++ [yEdge u₂ hu2n] ++ b₂) := by
              rw [← hxy_pref, hxyq]; simp
            rcases List.mem_append.mp hmem with hm1 | hm2
            · have := (hpu1.mem_bounds hn hm1).2; omega
            · have hsu : ValidPath u₁ n (P ++ [yEdge u₂ hu2n] ++ b₂) :=
                (hP.snoc (by simp; omega) (by simp)).append hb2
              have := (hsu.mem_bounds hn hm2).1; omega
          rcases List.append_eq_append_iff.mp (hxyq.symm.trans hxy_pref) with ⟨M, h1, _⟩ | ⟨M, h1, _⟩
          · have hM : ValidPath (head e_out) u₁ M := (h1 ▸ hpu1).of_prefix_append hpref
            have hsA_vp : ValidPath u₁ n (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) :=
              (hP.snoc (by simp) (by simp)).append hb1
            exact ⟨M ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁), hM.append hsA_vp,
              by rw [hA_pref, h1]; simp [List.append_assoc]⟩
          · have hM : ValidPath u₁ (head e_out) M := (h1 ▸ hpref).of_prefix_append hpu1
            have := hM.le hn
            have heq_u : head e_out = u₁ := by omega
            rw [heq_u] at hM
            have hM0 : M = [] := hM.nil_of_eq hn
            subst hM0
            have hsA_vp : ValidPath (head e_out) n (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) :=
              heq_u ▸ (hP.snoc (by simp) (by simp)).append hb1
            exact ⟨P ++ [xEdge u₂ (by omega) hu2n] ++ b₁, hsA_vp,
              by rw [hA_pref, show a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] = c ++ [e_in] ++ Q ++ [e_out] by simpa using h1.symm]⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨d₁', hd1', hA'⟩ := hlift (xEdge (w₁ - 1) (by omega) (by omega)) (xEdge w₂ (by omega) hw2n) c₁ d₁
            (by simpa [tail_xEdge] using hc1) (by simp; omega) (by simp) h1eq
          exact hmin w₁ (by omega) w₂ (Or.inl ⟨hw1, hw12, hw2n, c₁, c₂, Q, d₁', d₂,
            hc1, hc2, hQ, by simpa using hd1', hd2, hA', h2eq⟩)
        · obtain ⟨d₂', hd2', hA'⟩ := hlift (yEdge (w₁ - 2) (by omega)) (yEdge w₂ hw2n) c₂ d₂
            (by simpa [tail_yEdge] using hc2) (by simp; omega) (by simp; omega) h2eq
          exact hmin w₁ (by omega) w₂ (Or.inr ⟨hw1, hw12, hw2n, c₁, c₂, Q, d₁, d₂',
            hc1, hc2, hQ, hd1, by simpa using hd2', h1eq, hA'⟩)
      rcases hcrw with h1 | h2
      · exact hbad r_xy rB (Or.inl ⟨rfl, rfl⟩) h1
      · exact hbad rB r_xy (Or.inr ⟨rfl, rfl⟩) h2
    -- 2. Coherent r_yx rA (symmetric!)
    have hyx_A : Coherent r_yx rA := by
      by_contra hnc
      obtain ⟨w₁, w₂, hcrw⟩ := crossesAt_of_not_coherent hn hnc
      have hbad : ∀ (r1 r2 : Route n), (r1 = r_yx ∧ r2 = rA ∨ r1 = rA ∧ r2 = r_yx) →
          CrossesAt r1 r2 w₁ w₂ → False := by
        intro r1 r2 hpair hcr12
        obtain ⟨hw1, hw12, hw2n, c₁, c₂, Q, d₁, d₂, hc1, hc2, hQ, hd1, hd2, h1eq, h2eq⟩ := hcr12
        have hw2_lt : w₂ < u₁ := by
          by_contra hge
          have hge' : u₁ ≤ w₂ := by omega
          have hyx_suf : r_yx.val = (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) := by
            simp [r_yx, List.append_assoc]
          have hA_suf : rA.val = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) := by
            rw [hA]; simp [List.append_assoc]
          have hpu1 : ValidPath 1 u₁ (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) :=
            ha1.snoc (by simp) (by simp; omega)
          have hpu2 : ValidPath 1 u₁ (a₂ ++ [yEdge (u₁ - 2) (by omega)]) :=
            ha2.snoc (by simp) (by simp; omega)
          have hdet : ∀ (p u v : List (Edge n)) (e : Edge n),
              p ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) = u ++ e :: v →
              ValidPath 1 u₁ p → ValidPath 1 w₂ u → tail e = w₂ →
              ∃ pref, (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) = pref ++ e :: v ∧ ValidPath u₁ w₂ pref := by
            intro p u v e heq hp hu hte
            rcases List.append_eq_append_iff.mp heq with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
            · exact ⟨M, h2, (h1 ▸ hu).of_prefix_append hp⟩
            · have hM : ValidPath w₂ u₁ M := (h1 ▸ hp).of_prefix_append hu
              have := hM.le hn
              have heq_u : w₂ = u₁ := by omega
              rw [heq_u] at hM
              have hM0 : M = [] := hM.nil_of_eq hn
              subst hM0
              exact ⟨[], by simpa using h2.symm, heq_u ▸ .nil u₁⟩
          have h1' : r1.val = (c₁ ++ [xEdge (w₁ - 1) (by omega) (by omega)] ++ Q) ++
              xEdge w₂ (by omega) hw2n :: d₁ := by
            rw [h1eq]; simp [List.append_assoc]
          have h2' : r2.val = (c₂ ++ [yEdge (w₁ - 2) (by omega)] ++ Q) ++
              yEdge w₂ hw2n :: d₂ := by
            rw [h2eq]; simp [List.append_assoc]
          have hu1_vp : ValidPath 1 w₂ (c₁ ++ [xEdge (w₁ - 1) (by omega) (by omega)] ++ Q) :=
            (hc1.snoc (by simp) (by simp; omega)).append hQ
          have hu2_vp : ValidPath 1 w₂ (c₂ ++ [yEdge (w₁ - 2) (by omega)] ++ Q) :=
            (hc2.snoc (by simp) (by simp; omega)).append hQ
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨pr1, hs1, hpr1⟩ := hdet _ _ _ _ (hyx_suf.symm.trans h1') hpu2 hu1_vp (by simp)
            obtain ⟨pr2, hs2, hpr2⟩ := hdet _ _ _ _ (hA_suf.symm.trans h2') hpu1 hu2_vp (by simp; omega)
            have hsv1 : ValidPath w₂ n (xEdge w₂ (by omega) hw2n :: d₁) := .cons _ (by simp) (by simp) hd1
            obtain ⟨_, hseq⟩ := ValidPath.split_unique hn (hs1.symm.trans hs2) hpr1 hsv1 hpr2
            injection hseq with he
            have : isX (xEdge (n := n) w₂ (by omega) hw2n) = isX (yEdge (n := n) w₂ hw2n) := congrArg isX he
            simp at this
          · obtain ⟨pr1, hs1, hpr1⟩ := hdet _ _ _ _ (hA_suf.symm.trans h1') hpu1 hu1_vp (by simp)
            obtain ⟨pr2, hs2, hpr2⟩ := hdet _ _ _ _ (hyx_suf.symm.trans h2') hpu2 hu2_vp (by simp; omega)
            have hsv1 : ValidPath w₂ n (xEdge w₂ (by omega) hw2n :: d₁) := .cons _ (by simp) (by simp) hd1
            obtain ⟨_, hseq⟩ := ValidPath.split_unique hn (hs1.symm.trans hs2) hpr1 hsv1 hpr2
            injection hseq with he
            have : isX (xEdge (n := n) w₂ (by omega) hw2n) = isX (yEdge (n := n) w₂ hw2n) := congrArg isX he
            simp at this
        have hlift : ∀ (e_in e_out : Edge n) (c d : List (Edge n)),
            ValidPath 1 (tail e_in) c → head e_in = w₁ → tail e_out = w₂ →
            r_yx.val = c ++ [e_in] ++ Q ++ [e_out] ++ d →
            ∃ d', ValidPath (head e_out) n d' ∧ rB.val = c ++ [e_in] ++ Q ++ [e_out] ++ d' := by
          intro e_in e_out c d hc hhi hto hyxq
          have hpref : ValidPath 1 (head e_out) (c ++ [e_in] ++ Q ++ [e_out]) :=
            ((hc.snoc rfl hhi).append hQ).snoc hto rfl
          have hyx_pref : r_yx.val = (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) := by
            simp [r_yx, List.append_assoc]
          have hB_pref : rB.val = (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ (P ++ [yEdge u₂ hu2n] ++ b₂) := by
            rw [hB]; simp [List.append_assoc]
          have hpu2 : ValidPath 1 u₁ (a₂ ++ [yEdge (u₁ - 2) (by omega)]) :=
            ha2.snoc (by simp) (by simp; omega)
          have hhe_le : head e_out ≤ u₁ := by
            by_contra hgt
            have hmem : e_out ∈ (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) := by
              rw [← hyx_pref, hyxq]; simp
            rcases List.mem_append.mp hmem with hm1 | hm2
            · have := (hpu2.mem_bounds hn hm1).2; omega
            · have hsu : ValidPath u₁ n (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) :=
                (hP.snoc (by simp) (by simp)).append hb1
              have := (hsu.mem_bounds hn hm2).1; omega
          rcases List.append_eq_append_iff.mp (hyxq.symm.trans hyx_pref) with ⟨M, h1, _⟩ | ⟨M, h1, _⟩
          · have hM : ValidPath (head e_out) u₁ M := (h1 ▸ hpu2).of_prefix_append hpref
            have hsB_vp : ValidPath u₁ n (P ++ [yEdge u₂ hu2n] ++ b₂) :=
              (hP.snoc (by simp; omega) (by simp)).append hb2
            exact ⟨M ++ (P ++ [yEdge u₂ hu2n] ++ b₂), hM.append hsB_vp,
              by rw [hB_pref, h1]; simp [List.append_assoc]⟩
          · have hM : ValidPath u₁ (head e_out) M := (h1 ▸ hpref).of_prefix_append hpu2
            have := hM.le hn
            have heq_u : head e_out = u₁ := by omega
            rw [heq_u] at hM
            have hM0 : M = [] := hM.nil_of_eq hn
            subst hM0
            have hsB_vp : ValidPath (head e_out) n (P ++ [yEdge u₂ hu2n] ++ b₂) :=
              heq_u ▸ (hP.snoc (by simp; omega) (by simp)).append hb2
            exact ⟨P ++ [yEdge u₂ hu2n] ++ b₂, hsB_vp,
              by rw [hB_pref, show a₂ ++ [yEdge (u₁ - 2) (by omega)] = c ++ [e_in] ++ Q ++ [e_out] by simpa using h1.symm]⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨d₁', hd1', hB'⟩ := hlift (xEdge (w₁ - 1) (by omega) (by omega)) (xEdge w₂ (by omega) hw2n) c₁ d₁
            (by simpa [tail_xEdge] using hc1) (by simp; omega) (by simp) h1eq
          exact hmin w₁ (by omega) w₂ (Or.inr ⟨hw1, hw12, hw2n, c₁, c₂, Q, d₁', d₂,
            hc1, hc2, hQ, by simpa using hd1', hd2, hB', h2eq⟩)
        · obtain ⟨d₂', hd2', hB'⟩ := hlift (yEdge (w₁ - 2) (by omega)) (yEdge w₂ hw2n) c₂ d₂
            (by simpa [tail_yEdge] using hc2) (by simp; omega) (by simp; omega) h2eq
          exact hmin w₁ (by omega) w₂ (Or.inl ⟨hw1, hw12, hw2n, c₁, c₂, Q, d₁, d₂',
            hc1, hc2, hQ, hd1, by simpa using hd2', h1eq, hB'⟩)
      rcases hcrw with h1 | h2
      · exact hbad r_yx rA (Or.inl ⟨rfl, rfl⟩) h1
      · exact hbad rA r_yx (Or.inr ⟨rfl, rfl⟩) h2
    -- 3. By maximality of cliqueOf fB and cliqueOf fA, r_xy ∈ C(fB) and r_yx ∈ C(fA)!
    have hxy_in_B : r_xy ∈ cliqueOf hn fB := by
      refine cliqueOf_maximal hn fB r_xy fun q hq => ?_
      by_cases hqB : q = rB
      · subst hqB; exact hxy_B
      · have hqF : q ∈ (cliqueOf hn fB).erase rB := Finset.mem_erase.mpr ⟨hqB, hq⟩
        have hqA : q ∈ cliqueOf hn fA := Finset.mem_of_mem_erase (hEr ▸ hqF)
        exact coherent_symm (coherent_uncross hn hu1 hu12 hu2n ha1 ha2 hP hb1 hb2 hA hB
          (cliqueOf_coherent hn fA q hqA rA hrAf) (cliqueOf_coherent hn fB q hq rB hrBg)).1
    have hyx_in_A : r_yx ∈ cliqueOf hn fA := by
      refine cliqueOf_maximal hn fA r_yx fun q hq => ?_
      by_cases hqA : q = rA
      · subst hqA; exact hyx_A
      · have hqF : q ∈ (cliqueOf hn fA).erase rA := Finset.mem_erase.mpr ⟨hqA, hq⟩
        have hqB : q ∈ cliqueOf hn fB := Finset.mem_of_mem_erase (hEr.symm ▸ hqF)
        exact coherent_symm (coherent_uncross hn hu1 hu12 hu2n ha1 ha2 hP hb1 hb2 hA hB
          (cliqueOf_coherent hn fA q hq rA hrAf) (cliqueOf_coherent hn fB q hqB rB hrBg)).2
    have hxy_ne_B : r_xy ≠ rB := by
      intro h; have hv := congrArg Subtype.val h
      have h1 : (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ (P ++ [yEdge u₂ hu2n] ++ b₂) =
          (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ (P ++ [yEdge u₂ hu2n] ++ b₂) := by
        simpa [r_xy, hB, List.append_assoc] using hv
      have h2 := List.append_cancel_right h1
      have h3 := congrArg (fun l => l.getLast?) h2
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, Option.some.injEq] at h3
      have : isY (xEdge (n := n) (u₁ - 1) (by omega) (by omega)) = isY (yEdge (n := n) (u₁ - 2) (by omega)) :=
        congrArg isY h3
      simp at this
    have hyx_ne_A : r_yx ≠ rA := by
      intro h; have hv := congrArg Subtype.val h
      have h1 : (a₂ ++ [yEdge (u₁ - 2) (by omega)]) ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) =
          (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) := by
        simpa [r_yx, hA, List.append_assoc] using hv
      have h2 := List.append_cancel_right h1
      have h3 := congrArg (fun l => l.getLast?) h2
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, Option.some.injEq] at h3
      have : isY (yEdge (n := n) (u₁ - 2) (by omega)) = isY (xEdge (n := n) (u₁ - 1) (by omega) (by omega)) :=
        congrArg isY h3
      simp at this
    exact ⟨hEr ▸ Finset.mem_erase.mpr ⟨hxy_ne_B, hxy_in_B⟩, Finset.mem_erase.mpr ⟨hyx_ne_A, hyx_in_A⟩⟩
  -- Now prove the minimal crossing MUST be in the `(r_out, r_in)` direction!
  -- Because if `CrossesAt r_in r_out u₁ u₂`, then `r_xy_rev ∈ F ⊆ C(f)` is coherent with `r_out`,
  -- which rules out any later crossing `[v₁, v₂]`!
  rcases hcu with hdir | hrev
  · obtain ⟨hu1, hu12, hu2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, hb1, hb2, hA, hB⟩ := hdir
    obtain ⟨hxyF, hyxF⟩ := huncross_in_F f g r_out r_in hout_f hout_ng hin_g hin_nf herase
      hu1_min ⟨hu1, hu12, hu2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, hb1, hb2, hA, hB⟩
      hu1 hu12 hu2n a₁ a₂ P b₁ b₂ ha1 ha2 hP hb1 hb2 hA hB
    have hxy_f : _ ∈ cliqueOf hn f := Finset.mem_of_mem_erase hxyF
    have hyx_f : _ ∈ cliqueOf hn f := Finset.mem_of_mem_erase hyxF
    have hxy_g : _ ∈ cliqueOf hn g := Finset.mem_of_mem_erase (herase ▸ hxyF)
    have hyx_g : _ ∈ cliqueOf hn g := Finset.mem_of_mem_erase (herase ▸ hyxF)
    constructor
    · exact ⟨hout_f, u₁, u₂, hu1, hu12, hu2n, a₁, P, b₁, ha1, hP, hb1, hA,
        ⟨_, hyx_f, a₂, ha2, rfl⟩, ⟨_, hxy_f, b₂, hb2, rfl⟩⟩
    · exact ⟨hin_g, u₁, u₂, hu1, hu12, hu2n, a₂, P, b₂, ha2, hP, hb2, hB,
        ⟨_, hxy_g, a₁, ha1, rfl⟩, ⟨_, hyx_g, b₁, hb1, rfl⟩⟩
  · -- Contradiction: `CrossesAt r_in r_out u₁ u₂` with `u₁ ≤ v₁` conflicts with `CrossesAt r_out r_in v₁ v₂`!
    exfalso
    obtain ⟨hu1, hu12, hu2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, hb1, hb2, hA, hB⟩ := hrev
    have hu1_min' : ∀ w₁ < u₁, ∀ w₂, ¬ (CrossesAt r_in r_out w₁ w₂ ∨ CrossesAt r_out r_in w₁ w₂) := by
      intro w₁ hw₁ w₂ h; exact hu1_min w₁ hw₁ w₂ h.symm
    obtain ⟨hxyF, _⟩ := huncross_in_F g f r_in r_out hin_g hin_nf hout_f hout_ng herase.symm
      hu1_min' ⟨hu1, hu12, hu2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, hb1, hb2, hA, hB⟩
      hu1 hu12 hu2n a₁ a₂ P b₁ b₂ ha1 ha2 hP hb1 hb2 hA hB
    -- Here `r_xy_rev = a₁ ++ [x_{u₁-1}] ++ P ++ [y_{u₂}] ++ b₂` is in `F ⊆ C(g)`, so coherent with `r_in`!
    -- Wait: `r_xy_rev` agrees with `r_out` on `[u₂, n]` and with `r_in` on `[1, u₂]`.
    let hxy : ValidPath 1 n (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge u₂ hu2n] ++ b₂) :=
      (((ha1.snoc (by simp) (by simp; omega)).append hP).snoc (by simp; omega) (by simp)).append hb2
    let r_xy : Route n := ⟨_, hxy⟩
    have hxy_in_g : r_xy ∈ cliqueOf hn g := Finset.mem_of_mem_erase hxyF
    have hcoh_xy_in : Coherent r_xy r_in := cliqueOf_coherent hn g r_xy hxy_in_g r_in hin_g
    -- Now inspect `hcr : CrossesAt r_out r_in v₁ v₂`!
    obtain ⟨hv1, hv12, hv2n, c₁, c₂, Q, d₁, d₂, hc1, hc2, hQ, hd1, hd2, hC1, hC2⟩ := hcr
    have hu1_le_v1 : u₁ ≤ v₁ := by
      by_contra hlt; exact hu1_min v₁ (by omega) v₂ (Or.inl ⟨hv1, hv12, hv2n, c₁, c₂, Q, d₁, d₂, hc1, hc2, hQ, hd1, hd2, hC1, hC2⟩)
    -- Show u₂ < v₁ (cannot have u₁ ≤ v₁ ≤ u₂ because r_in and r_out share path P from u₁ to u₂ and enter u₁ via x vs y!)
    have hu2_lt_v1 : u₂ < v₁ := by
      by_contra hle
      have hle' : v₁ ≤ u₂ := by omega
      -- Both r_in and r_out visit v₁; split r_in and r_out at v₁ using hA, hB!
      -- At u₁ = v₁: r_in enters via x_{u₁-1} (from hA) and via y_{v₁-2} (from hC2), impossible!
      -- At u₁ < v₁ ≤ u₂: r_in and r_out both follow P from u₁ to u₂, so enter v₁ via the SAME edge of P, impossible!
      have hB_u2 : r_out.val = (a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P) ++ (yEdge u₂ hu2n :: b₂) := by
        rw [hB]; simp [List.append_assoc]
      have hA_u2 : r_in.val = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P) ++ (xEdge u₂ (by omega) hu2n :: b₁) := by
        rw [hA]; simp [List.append_assoc]
      have hC1_v1 : r_out.val = (c₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)]) ++ (Q ++ [xEdge v₂ (by omega) hv2n] ++ d₁) := by
        rw [hC1]; simp [List.append_assoc]
      have hC2_v1 : r_in.val = (c₂ ++ [yEdge (v₁ - 2) (by omega)]) ++ (Q ++ [yEdge v₂ hv2n] ++ d₂) := by
        rw [hC2]; simp [List.append_assoc]
      have hp_out_v1 : ValidPath 1 v₁ (c₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)]) :=
        hc1.snoc (by simp) (by simp; omega)
      have hp_in_v1 : ValidPath 1 v₁ (c₂ ++ [yEdge (v₁ - 2) (by omega)]) :=
        hc2.snoc (by simp) (by simp; omega)
      by_cases heqv : v₁ = u₁
      · subst heqv
        have hpA_u1 : ValidPath 1 u₁ (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) :=
          ha1.snoc (by simp) (by simp; omega)
        have hsA_u1 : ValidPath u₁ n (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) :=
          (hP.snoc (by simp) (by simp)).append hb1
        have hA_u1 : r_in.val = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)]) ++ (P ++ [xEdge u₂ (by omega) hu2n] ++ b₁) := by
          rw [hA]; simp [List.append_assoc]
        obtain ⟨hpeq, _⟩ := ValidPath.split_unique hn (hA_u1.symm.trans hC2_v1) hpA_u1 hsA_u1 hp_in_v1
        have hlast := congrArg (fun l => l.getLast?) hpeq
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, Option.some.injEq] at hlast
        have : isY (xEdge (n := n) (u₁ - 1) (by omega) (by omega)) = isY (yEdge (n := n) (u₁ - 2) (by omega)) :=
          congrArg isY hlast
        simp at this
      · -- u₁ < v₁ ≤ u₂: compare incoming edge to v₁ along P!
        have hsC1 : ValidPath v₁ n (Q ++ [xEdge v₂ (by omega) hv2n] ++ d₁) :=
          (hQ.snoc (by simp) (by simp)).append hd1
        have hsC2 : ValidPath v₁ n (Q ++ [yEdge v₂ hv2n] ++ d₂) :=
          (hQ.snoc (by simp; omega) (by simp)).append hd2
        have hP_cut : ∀ (p0 s0 u v : List (Edge n)),
            (p0 ++ P) ++ s0 = u ++ v → ValidPath 1 u₁ p0 → ValidPath 1 v₁ u → ValidPath v₁ n v →
            ∃ P₁ P₂, P = P₁ ++ P₂ ∧ u = p0 ++ P₁ ∧ ValidPath u₁ v₁ P₁ ∧ ValidPath v₁ u₂ P₂ := by
          intro p0 s0 u v heq hp0 hu hv
          rcases List.append_eq_append_iff.mp heq with ⟨M, h1, _⟩ | ⟨P₂, h1, _⟩
          · have hM : ValidPath u₂ v₁ M := (h1 ▸ hu).of_prefix_append (hp0.append hP)
            have := hM.le hn
            have heq_vu : v₁ = u₂ := by omega
            subst heq_vu
            have hM0 : M = [] := hM.nil_of_eq hn
            subst hM0
            exact ⟨P, [], by simp, by simpa using h1, hP, .nil v₁⟩
          · -- p0 ++ P = u ++ P₂
            have hP2 : ValidPath v₁ u₂ P₂ := (h1 ▸ (hp0.append hP)).of_prefix_append hu
            rcases List.append_eq_append_iff.mp h1 with ⟨P₁, hu_eq, hP_eq⟩ | ⟨M', hp0_eq, _⟩
            · exact ⟨P₁, P₂, hP_eq, hu_eq, (hu_eq ▸ hu).of_prefix_append hp0, hP2⟩
            · have hM' : ValidPath v₁ u₁ M' := (hp0_eq ▸ hp0).of_prefix_append hu
              have := hM'.le hn; omega
        obtain ⟨P₁, P₂, hPeq1, hu1eq, hP1, hP2⟩ := hP_cut (a₂ ++ [yEdge (u₁ - 2) (by omega)])
          (yEdge u₂ hu2n :: b₂) (c₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)]) _
          (hB_u2.symm.trans hC1_v1) (ha2.snoc (by simp) (by simp; omega)) hp_out_v1 hsC1
        obtain ⟨P₁', P₂', hPeq2, hu2eq, hP1', hP2'⟩ := hP_cut (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)])
          (xEdge u₂ (by omega) hu2n :: b₁) (c₂ ++ [yEdge (v₁ - 2) (by omega)]) _
          (hA_u2.symm.trans hC2_v1) (ha1.snoc (by simp) (by simp; omega)) hp_in_v1 hsC2
        obtain ⟨hP1eq, _⟩ := ValidPath.split_unique hn (hPeq1.symm.trans hPeq2) hP1 hP2 hP1'
        have hP1ne : P₁ ≠ [] := by
          intro h0
          have heq_uv : u₁ = v₁ := ValidPath.eq_of_nil (h0 ▸ hP1)
          omega
        have hlast1 := congrArg (fun l => l.getLast?) hu1eq
        have hlast2 := congrArg (fun l => l.getLast?) (hP1eq ▸ hu2eq)
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_append_of_ne_nil _ hP1ne] at hlast1 hlast2
        rw [List.getLast?_singleton] at hlast1 hlast2
        have he : xEdge (n := n) (v₁ - 1) (by omega) (by omega) = yEdge (n := n) (v₁ - 2) (by omega) :=
          Option.some.inj (hlast1.trans hlast2.symm)
        have : isY (xEdge (n := n) (v₁ - 1) (by omega) (by omega)) = isY (yEdge (n := n) (v₁ - 2) (by omega)) :=
          congrArg isY he
        simp at this
    -- Since u₂ < v₁, r_xy agrees with r_out on [u₂, n], so r_xy crosses r_in on [v₁, v₂]!
    have hxy_u2 : r_xy.val = (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge u₂ hu2n]) ++ b₂ := by
      simp [r_xy, List.append_assoc]
    have hB_u2 : r_out.val = (a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P ++ [yEdge u₂ hu2n]) ++ b₂ := by
      rw [hB]
    have hC1' : r_out.val = c₁ ++ ([xEdge (v₁ - 1) (by omega) (by omega)] ++ Q ++ [xEdge v₂ (by omega) hv2n] ++ d₁) := by
      rw [hC1]; simp [List.append_assoc]
    have hpB_y : ValidPath 1 (min n (u₂ + 2)) (a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P ++ [yEdge u₂ hu2n]) :=
      ((ha2.snoc (by simp) (by simp; omega)).append hP).snoc (by simp; omega) (by simp)
    have hxy_y : ValidPath 1 (min n (u₂ + 2)) (a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge u₂ hu2n]) :=
      ((ha1.snoc (by simp) (by simp; omega)).append hP).snoc (by simp; omega) (by simp)
    have hle_b2 : min n (u₂ + 2) ≤ v₁ - 1 := by
      by_contra hgt
      have hmem : xEdge (n := n) (v₁ - 1) (by omega) (by omega) ∈
          (a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P ++ [yEdge u₂ hu2n]) ++ b₂ := by
        rw [← hB_u2, hC1]; simp
      rcases List.mem_append.mp hmem with hm1 | hm2
      · have hhead := (hpB_y.mem_bounds hn hm1).2
        simp only [head_xEdge] at hhead
        have htail := (hpB_y.mem_bounds hn hm1).1
        -- Wait: hm1 could have edge x_{v₁-1} inside pB_y? Its tail is v₁-1 ≥ u₂.
        -- The last edge of pB_y is y_{u₂} (tail u₂, head u₂+2), all prior edges have head ≤ u₂!
        rcases List.mem_append.mp hm1 with hm1a | hm1b
        · have hpB_u2 : ValidPath 1 u₂ (a₂ ++ [yEdge (u₁ - 2) (by omega)] ++ P) :=
            (ha2.snoc (by simp) (by simp; omega)).append hP
          have := (hpB_u2.mem_bounds hn hm1a).2; simp at this; omega
        · simp only [List.mem_singleton] at hm1b
          have : isX (xEdge (n := n) (v₁ - 1) (by omega) (by omega)) = isX (yEdge (n := n) u₂ hu2n) :=
            congrArg isX hm1b
          simp at this
      · have := (hb2.mem_bounds hn hm2).1; simp at this; omega
    have hsplit_b2 : ∃ M, b₂ = M ++ ([xEdge (v₁ - 1) (by omega) (by omega)] ++ Q ++ [xEdge v₂ (by omega) hv2n] ++ d₁) ∧
        ValidPath (min n (u₂ + 2)) (v₁ - 1) M := by
      rcases List.append_eq_append_iff.mp (hB_u2.symm.trans hC1') with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
      · exact ⟨M, h2, (h1 ▸ hc1).of_prefix_append hpB_y⟩
      · have hM : ValidPath (v₁ - 1) (min n (u₂ + 2)) M := (h1 ▸ hpB_y).of_prefix_append hc1
        have := hM.le hn
        have heq_m : v₁ - 1 = min n (u₂ + 2) := by omega
        rw [heq_m] at hM
        have hM0 : M = [] := hM.nil_of_eq hn
        subst hM0
        exact ⟨[], by simpa using h2.symm, heq_m ▸ .nil _⟩
    obtain ⟨M, hb2_eq, hM⟩ := hsplit_b2
    let c₁' := a₁ ++ [xEdge (u₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge u₂ hu2n] ++ M
    have hc1' : ValidPath 1 (v₁ - 1) c₁' := hxy_y.append hM
    have hcr_xy : CrossesAt r_xy r_in v₁ v₂ :=
      ⟨hv1, hv12, hv2n, c₁', c₂, Q, d₁, d₂, hc1', hc2, hQ, hd1, hd2,
        by rw [hxy_u2, hb2_eq]; simp [c₁', List.append_assoc], hC2⟩
    exact not_coherent_of_crossesAt hcr_xy hcoh_xy_in

/-! ### Unique-extension cut-list tracer (`noZeroOffsets` from unique extension) -/

/-- If `q` appears at index `idx` of `L = px ++ pyp` (at cut `m`) or `py` (at cut `m`),
and `r ∈ cliqueOf f` is the UNIQUE route in `cliqueOf f` extending `q`, then
the corresponding `noZeroOffsets` check succeeds! -/
lemma noZeroOffsets_of_unique_ext {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r : Route n)
    (_hr : r ∈ cliqueOf hn f) :
    ∀ d m, m + d = n - 2 →
      (∀ idx (hidx : idx < ((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1).length),
        (∀ r' ∈ cliqueOf hn f, (∃ s, r'.val = ((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1)[idx]'hidx ++ s) → r' = r) →
        noZeroOffsets f (n - (m + 2)) (m + 2) ((yVal f.val (m + 2) : ℤ) - idx) = true) ∧
      (∀ idx (hidx : idx < (cliqueCutLists f.val m).2.2.length),
        (∀ r' ∈ cliqueOf hn f, (∃ s, r'.val = (cliqueCutLists f.val m).2.2[idx]'hidx ++ s) → r' = r) →
        noZeroOffsets f (n - (m + 3)) (m + 3)
          ((yVal f.val (m + 3) : ℤ) - ((xVal f.val (m + 2) : ℤ) + 1 + idx)) = true) := by
  intro d
  induction d with
  | zero =>
    intro m hm
    constructor
    · intro idx _ _
      exact noZeroOffsets_ge f _ _ _ (by omega)
    · intro idx _ _
      exact noZeroOffsets_ge f _ _ _ (by omega)
  | succ d ih =>
    intro m hm
    have hmn : m + 2 < n := by omega
    have inv := cliqueCutLists_inv hn f m (by omega)
    have hstep : cliqueCutLists f.val (m + 1) =
        ((((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1).drop (yVal f.val (m + 2))).map
          (· ++ [xEdge (m + 2) (by omega) hmn]),
         (cliqueCutLists f.val m).2.2,
         (((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1).take (yVal f.val (m + 2) + 1)).map
          (· ++ [yEdge (m + 2) hmn])) := by
      dsimp only [cliqueCutLists]; rw [dif_pos hmn]
    obtain ⟨ihA, ihB⟩ := ih (m + 1) (by omega)
    set L := (cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1
    have hL_len : L.length = xVal f.val (m + 2) + yVal f.val (m + 2) + 1 := by
      have hbal := shiftedFlow_inner (by omega : 2 ≤ m + 2) hmn f
      have hpx : (cliqueCutLists f.val m).1.length = xVal f.val (m + 1) + 1 := inv.len_px
      have hpyp : (cliqueCutLists f.val m).2.1.length = yVal f.val m + 1 := by
        simpa [show m + 1 - 1 = m by omega] using inv.len_pyp
      have h1 : m + 2 - 1 = m + 1 := by omega
      have h2 : m + 2 - 2 = m := by omega
      rw [h1, h2] at hbal
      simp only [L, List.length_append, hpx, hpyp]; omega
    constructor
    · -- State A at m (vertex j = m + 2)
      intro idx hidx huniq
      set q := L[idx]'hidx
      set s := yVal f.val (m + 2)
      have hs_lt : s < L.length := by omega
      have hne_s : idx ≠ s := by
        intro heq
        have hqx : q ++ [xEdge (m + 2) (by omega) hmn] ∈ (cliqueCutLists f.val (m + 1)).1 := by
          rw [hstep]; dsimp only
          refine List.mem_map.mpr ⟨q, ?_, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨0, by simp only [List.length_drop]; omega, by simp only [List.getElem_drop, Nat.add_zero]; congr 1; exact heq.symm⟩
        have hqy : q ++ [yEdge (m + 2) hmn] ∈ (cliqueCutLists f.val (m + 1)).2.2 := by
          rw [hstep]; dsimp only
          refine List.mem_map.mpr ⟨q, ?_, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨idx, by simp only [List.length_take]; omega, by simp [q]⟩
        obtain ⟨rx, hrx, sx, hrxeq⟩ := cliqueCutLists_extends hn f d (m + 1) (by omega)
          (q ++ [xEdge (m + 2) (by omega) hmn]) (by simp [List.mem_append, hqx])
        obtain ⟨ry, hry, sy, hryeq⟩ := cliqueCutLists_extends hn f d (m + 1) (by omega)
          (q ++ [yEdge (m + 2) hmn]) (by simp [List.mem_append, hqy])
        have hrx_r : rx = r := huniq rx hrx ⟨xEdge (m + 2) (by omega) hmn :: sx, by simpa [q, List.append_assoc] using hrxeq⟩
        have hry_r : ry = r := huniq ry hry ⟨yEdge (m + 2) hmn :: sy, by simpa [q, List.append_assoc] using hryeq⟩
        have hxy_eq : xEdge (m + 2) (by omega) hmn :: sx = yEdge (m + 2) hmn :: sy := by
          have h1 : q ++ (xEdge (m + 2) (by omega) hmn :: sx) = q ++ (yEdge (m + 2) hmn :: sy) := by
            have := hrxeq.symm.trans (congrArg Subtype.val (hrx_r.trans hry_r.symm)) |>.trans hryeq
            simpa [List.append_assoc] using this
          exact List.append_cancel_left h1
        injection hxy_eq with he
        have : isX (xEdge (n := n) (m + 2) (by omega) hmn) = isX (yEdge (n := n) (m + 2) hmn) := congrArg isX he
        simp at this
      rw [noZeroOffsets_unfold f hmn le_rfl]
      rw [if_neg (by omega : ¬ ((yVal f.val (m + 2) : ℤ) - idx = 0))]
      by_cases hlt : idx < s
      · have hnpos : ¬ ((yVal f.val (m + 2) : ℤ) - idx < 0) := by omega
        rw [if_neg hnpos]
        have hidx_py : idx < (cliqueCutLists f.val (m + 1)).2.2.length := by
          rw [hstep]; simp only [List.length_map, List.length_take]; omega
        have hq_py : (cliqueCutLists f.val (m + 1)).2.2[idx]'hidx_py = q ++ [yEdge (m + 2) hmn] := by
          simp only [hstep, List.getElem_map, List.getElem_take, q]
        have huniq' : ∀ r' ∈ cliqueOf hn f,
            (∃ s', r'.val = (cliqueCutLists f.val (m + 1)).2.2[idx]'hidx_py ++ s') → r' = r := by
          intro r' hr' ⟨s', hs'⟩
          rw [hq_py, List.append_assoc] at hs'
          exact huniq r' hr' ⟨[yEdge (m + 2) hmn] ++ s', hs'⟩
        have hres := ihB idx hidx_py huniq'
        by_cases hm4 : m + 4 < n
        · have hbal4 := shiftedFlow_inner (by omega : 2 ≤ m + 4) hm4 f
          have h1 : m + 4 - 1 = m + 3 := by omega
          have h2 : m + 4 - 2 = m + 2 := by omega
          rw [h1, h2] at hbal4
          have hzeq : (yVal f.val (m + 2) : ℤ) - idx - xAt f (m + 2 + 2) =
              (yVal f.val (m + 1 + 3) : ℤ) - ((xVal f.val (m + 1 + 2) : ℤ) + 1 + idx) := by
            rw [xAt_eq_xVal]
            have h_a : m + 2 + 2 = m + 4 := by omega
            have h_b : m + 1 + 3 = m + 4 := by omega
            have h_c : m + 1 + 2 = m + 3 := by omega
            rw [h_a, h_b, h_c]; omega
          rw [show m + 2 + 2 = m + 1 + 3 by omega, hzeq]
          exact hres
        · exact noZeroOffsets_ge f _ _ _ (by omega)
      · have hneg : (yVal f.val (m + 2) : ℤ) - idx < 0 := by omega
        rw [if_pos hneg]
        have hidx_px : idx - s < (cliqueCutLists f.val (m + 1)).1.length := by
          rw [hstep]; simp only [List.length_map, List.length_drop]; omega
        have hidx_L' : idx - s < ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1).length := by
          simp only [List.length_append]; omega
        have hq_L' : ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1)[idx - s]'hidx_L' =
            q ++ [xEdge (m + 2) (by omega) hmn] := by
          rw [List.getElem_append_left hidx_px]
          simp only [hstep, List.getElem_map, List.getElem_drop, q]
          congr 2; omega
        have huniq' : ∀ r' ∈ cliqueOf hn f,
            (∃ s', r'.val = ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1)[idx - s]'hidx_L' ++ s') →
            r' = r := by
          intro r' hr' ⟨s', hs'⟩
          rw [hq_L', List.append_assoc] at hs'
          exact huniq r' hr' ⟨[xEdge (m + 2) (by omega) hmn] ++ s', hs'⟩
        have hres := ihA (idx - s) hidx_L' huniq'
        have hzeq : (yVal f.val (m + 2) : ℤ) - idx + yAt f (m + 2 + 1) =
            (yVal f.val (m + 1 + 2) : ℤ) - ↑(idx - s) := by
          rw [yAt_eq_yVal]
          have : m + 2 + 1 = m + 1 + 2 := by omega
          rw [this]; omega
        rw [show m + 2 + 1 = m + 1 + 2 by omega, hzeq]
        exact hres
    · -- State B at m (q in py_m, moves to pyp_{m+1} inside L_{m+1} at index xVal f (m+2) + 1 + idx!)
      intro idx hidx huniq
      have inv1 := cliqueCutLists_inv hn f (m + 1) (by omega)
      have hpx1_len : (cliqueCutLists f.val (m + 1)).1.length = xVal f.val (m + 2) + 1 := by
        simpa [show m + 1 + 1 = m + 2 by omega] using inv1.len_px
      have hpyp1_eq : (cliqueCutLists f.val (m + 1)).2.1 = (cliqueCutLists f.val m).2.2 := by
        rw [hstep]
      have hidx' : xVal f.val (m + 2) + 1 + idx <
          ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1).length := by
        rw [List.length_append, hpx1_len, hpyp1_eq]; omega
      have hq' : ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1)[xVal f.val (m + 2) + 1 + idx]'hidx' =
          (cliqueCutLists f.val m).2.2[idx]'hidx := by
        rw [List.getElem_append_right (by omega)]
        simp only [hpx1_len, hpyp1_eq]
        congr 1; omega
      have huniq' : ∀ r' ∈ cliqueOf hn f,
          (∃ s', r'.val = ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1)[xVal f.val (m + 2) + 1 + idx]'hidx' ++ s') →
          r' = r := by
        intro r' hr' ⟨s', hs'⟩
        rw [hq'] at hs'
        exact huniq r' hr' ⟨s', hs'⟩
      have hres := ihA (xVal f.val (m + 2) + 1 + idx) hidx' huniq'
      have hzeq : (yVal f.val (m + 3) : ℤ) - ((xVal f.val (m + 2) : ℤ) + 1 + idx) =
          (yVal f.val (m + 1 + 2) : ℤ) - ↑(xVal f.val (m + 2) + 1 + idx) := by
        rw [show m + 1 + 2 = m + 3 by omega]; push_cast; ring
      rw [show m + 3 = m + 1 + 2 by omega, hzeq]
      exact hres

/-! ### Forward cut-list trace: `PointsTo f g → FacetFlip hn f g` with exact endpoints -/

/-- Helper: two nodup lists of routes differing at a single index produce cliques with matching erasures. -/
lemma clique_erase_of_single_diff {n : ℕ} (hn : 2 ≤ n) (f g : ShiftedFlow n)
    (hfg_ne : f ≠ g) (q_f q_g : List (Edge n))
    (hqf : q_f ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2)
    (hqg : q_g ∈ (cliqueCutLists g.val (n - 2)).1 ++ (cliqueCutLists g.val (n - 2)).2.1 ++ (cliqueCutLists g.val (n - 2)).2.2)
    (hother_fg : ∀ p, p ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2 →
      p ≠ q_f → p ∈ (cliqueCutLists g.val (n - 2)).1 ++ (cliqueCutLists g.val (n - 2)).2.1 ++ (cliqueCutLists g.val (n - 2)).2.2)
    (hother_gf : ∀ p, p ∈ (cliqueCutLists g.val (n - 2)).1 ++ (cliqueCutLists g.val (n - 2)).2.1 ++ (cliqueCutLists g.val (n - 2)).2.2 →
      p ≠ q_g → p ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2) :
    ∃ (r_out r_in : Route n),
      r_out.val = q_f ∧ r_in.val = q_g ∧
      r_out ∈ cliqueOf hn f ∧ r_out ∉ cliqueOf hn g ∧
      r_in ∈ cliqueOf hn g ∧ r_in ∉ cliqueOf hn f ∧
      (cliqueOf hn f).erase r_out = (cliqueOf hn g).erase r_in := by
  have hvp_of : ∀ (h : ShiftedFlow n) (p : List (Edge n)),
      p ∈ (cliqueCutLists h.val (n - 2)).1 ++ (cliqueCutLists h.val (n - 2)).2.1 ++ (cliqueCutLists h.val (n - 2)).2.2 →
      ValidPath 1 n p := by
    intro h p hp
    have inv := cliqueCutLists_inv hn h (n - 2) (by omega)
    have hmem : p ∈ (cliqueCutLists h.val (n - 2)).1 ∨
        p ∈ (cliqueCutLists h.val (n - 2)).2.1 ∨ p ∈ (cliqueCutLists h.val (n - 2)).2.2 := by
      simpa [List.mem_append, or_assoc] using hp
    rcases hmem with h1 | h1 | h1
    · have hv := (inv.mem_px p h1).1; rwa [show n - 2 + 1 + 1 = n by omega] at hv
    · have hv := (inv.mem_pyp p h1).1; rwa [min_eq_left (by omega)] at hv
    · have hv := (inv.mem_py p h1).1; rwa [min_eq_left (by omega)] at hv
  let r_out : Route n := ⟨q_f, hvp_of f q_f hqf⟩
  let r_in : Route n := ⟨q_g, hvp_of g q_g hqg⟩
  have hout_f : r_out ∈ cliqueOf hn f := (mem_cliqueOf_iff hn f r_out).mpr hqf
  have hin_g : r_in ∈ cliqueOf hn g := (mem_cliqueOf_iff hn g r_in).mpr hqg
  have hout_ng : r_out ∉ cliqueOf hn g := by
    intro hmem
    have hsub : cliqueOf hn f ⊆ cliqueOf hn g := by
      intro r hr
      by_cases hre : r = r_out
      · exact hre ▸ hmem
      · exact (mem_cliqueOf_iff hn g r).mpr
          (hother_fg r.val ((mem_cliqueOf_iff hn f r).mp hr) (fun h => hre (Subtype.ext h)))
    have heq : cliqueOf hn f = cliqueOf hn g :=
      Finset.eq_of_subset_of_card_le hsub (by rw [cliqueOf_card hn f, cliqueOf_card hn g])
    exact hfg_ne (cliqueOf_injective hn heq)
  have hin_nf : r_in ∉ cliqueOf hn f := by
    intro hmem
    have hsub : cliqueOf hn g ⊆ cliqueOf hn f := by
      intro r hr
      by_cases hre : r = r_in
      · exact hre ▸ hmem
      · exact (mem_cliqueOf_iff hn f r).mpr
          (hother_gf r.val ((mem_cliqueOf_iff hn g r).mp hr) (fun h => hre (Subtype.ext h)))
    have heq : cliqueOf hn g = cliqueOf hn f :=
      Finset.eq_of_subset_of_card_le hsub (by rw [cliqueOf_card hn g, cliqueOf_card hn f])
    exact hfg_ne (cliqueOf_injective hn heq.symm)
  have herase : (cliqueOf hn f).erase r_out = (cliqueOf hn g).erase r_in := by
    ext r
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hne, hrf⟩
      refine ⟨fun h => hin_nf (h ▸ hrf), ?_⟩
      exact (mem_cliqueOf_iff hn g r).mpr
        (hother_fg r.val ((mem_cliqueOf_iff hn f r).mp hrf) (fun h => hne (Subtype.ext h)))
    · rintro ⟨hne, hrg⟩
      refine ⟨fun h => hout_ng (h ▸ hrg), ?_⟩
      exact (mem_cliqueOf_iff hn f r).mpr
        (hother_gf r.val ((mem_cliqueOf_iff hn g r).mp hrg) (fun h => hne (Subtype.ext h)))
  exact ⟨r_out, r_in, rfl, rfl, hout_f, hout_ng, hin_g, hin_nf, herase⟩

/-- Two-state single-replacement cut-list tracer from cut `m` to cut `n - 2`. -/
lemma singleDiff_trace {n : ℕ} (hn : 2 ≤ n) (f g : ShiftedFlow n) (p_out p_in : List (Edge n)) :
    ∀ d m, m + d = n - 2 →
      (∀ v, m + 2 ≤ v → v < n → xVal g.val v = xVal f.val v ∧ yVal g.val v = yVal f.val v) →
      ∀ (q_f q_g : List (Edge n)) (s_f s_g : List (Edge n)),
        q_f = p_out ++ s_f → q_g = p_in ++ s_g →
        ((∃ hlen : ((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1).length =
            ((cliqueCutLists g.val m).1 ++ (cliqueCutLists g.val m).2.1).length,
          (cliqueCutLists f.val m).2.2 = (cliqueCutLists g.val m).2.2 ∧
          ∃ idx, ∃ (hidx : idx < ((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1).length),
            ((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1)[idx]'hidx = q_f ∧
            ((cliqueCutLists g.val m).1 ++ (cliqueCutLists g.val m).2.1)[idx]'(hlen ▸ hidx) = q_g ∧
            (∀ k (hk : k < ((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1).length), k ≠ idx →
              ((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1)[k]'hk =
              ((cliqueCutLists g.val m).1 ++ (cliqueCutLists g.val m).2.1)[k]'(hlen ▸ hk)) ∧
            noZeroOffsets f (n - (m + 2)) (m + 2) ((yVal f.val (m + 2) : ℤ) - idx) = true)
        ∨
        ((cliqueCutLists f.val m).1 = (cliqueCutLists g.val m).1 ∧
         (cliqueCutLists f.val m).2.1 = (cliqueCutLists g.val m).2.1 ∧
         ∃ hlen : (cliqueCutLists f.val m).2.2.length = (cliqueCutLists g.val m).2.2.length,
         ∃ idx, ∃ (hidx : idx < (cliqueCutLists f.val m).2.2.length),
           (cliqueCutLists f.val m).2.2[idx]'hidx = q_f ∧
           (cliqueCutLists g.val m).2.2[idx]'(hlen ▸ hidx) = q_g ∧
           (∀ k (hk : k < (cliqueCutLists f.val m).2.2.length), k ≠ idx →
             (cliqueCutLists f.val m).2.2[k]'hk = (cliqueCutLists g.val m).2.2[k]'(hlen ▸ hk)) ∧
           noZeroOffsets f (n - (m + 3)) (m + 3)
             ((yVal f.val (m + 3) : ℤ) - ((xVal f.val (m + 2) : ℤ) + 1 + idx)) = true)) →
      ∃ (Q_f Q_g B_f B_g : List (Edge n)),
        Q_f = p_out ++ B_f ∧ Q_g = p_in ++ B_g ∧
        Q_f ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2 ∧
        Q_g ∈ (cliqueCutLists g.val (n - 2)).1 ++ (cliqueCutLists g.val (n - 2)).2.1 ++ (cliqueCutLists g.val (n - 2)).2.2 ∧
        (∀ p, p ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2 →
          p ≠ Q_f → p ∈ (cliqueCutLists g.val (n - 2)).1 ++ (cliqueCutLists g.val (n - 2)).2.1 ++ (cliqueCutLists g.val (n - 2)).2.2) ∧
        (∀ p, p ∈ (cliqueCutLists g.val (n - 2)).1 ++ (cliqueCutLists g.val (n - 2)).2.1 ++ (cliqueCutLists g.val (n - 2)).2.2 →
          p ≠ Q_g → p ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2) := by
  intro d
  induction d with
  | zero =>
    intro m hm _ q_f q_g s_f s_g hqf hqg hstate
    have hm_eq : m = n - 2 := by omega
    subst hm_eq
    rcases hstate with ⟨hlen, hpy, idx, hidx, hLf, hLg, hoth, _⟩ | ⟨hpx, hpyp, hlen, idx, hidx, hpyf, hpyg, hoth, _⟩
    · refine ⟨q_f, q_g, s_f, s_g, hqf, hqg, ?_, ?_, ?_, ?_⟩
      · exact List.mem_append_left _ (hLf ▸ List.getElem_mem hidx)
      · exact List.mem_append_left _ (hLg ▸ List.getElem_mem (by omega))
      · intro p hp hne
        rcases List.mem_append.mp hp with hL | hP
        · rw [List.mem_iff_getElem] at hL
          obtain ⟨k, hk, rfl⟩ := hL
          have hki : k ≠ idx := fun h => hne (by subst h; exact hLf)
          exact List.mem_append_left _ (by rw [hoth k hk hki]; exact List.getElem_mem (by omega))
        · exact List.mem_append_right _ (hpy ▸ hP)
      · intro p hp hne
        rcases List.mem_append.mp hp with hL | hP
        · rw [List.mem_iff_getElem] at hL
          obtain ⟨k, hk, rfl⟩ := hL
          have hki : k ≠ idx := fun h => hne (by subst h; exact hLg)
          exact List.mem_append_left _ (by rw [← hoth k (by omega) hki]; exact List.getElem_mem (by omega))
        · exact List.mem_append_right _ (hpy.symm ▸ hP)
    · refine ⟨q_f, q_g, s_f, s_g, hqf, hqg, ?_, ?_, ?_, ?_⟩
      · exact List.mem_append_right _ (hpyf ▸ List.getElem_mem hidx)
      · exact List.mem_append_right _ (hpyg ▸ List.getElem_mem (by omega))
      · intro p hp hne
        rcases List.mem_append.mp hp with hL | hP
        · exact List.mem_append_left _ (by rwa [← hpx, ← hpyp])
        · rw [List.mem_iff_getElem] at hP
          obtain ⟨k, hk, rfl⟩ := hP
          have hki : k ≠ idx := fun h => hne (by subst h; exact hpyf)
          exact List.mem_append_right _ (by rw [hoth k hk hki]; exact List.getElem_mem (by omega))
      · intro p hp hne
        rcases List.mem_append.mp hp with hL | hP
        · exact List.mem_append_left _ (by rwa [hpx, hpyp])
        · rw [List.mem_iff_getElem] at hP
          obtain ⟨k, hk, rfl⟩ := hP
          have hki : k ≠ idx := fun h => hne (by subst h; exact hpyg)
          exact List.mem_append_right _ (by rw [← hoth k (by omega) hki]; exact List.getElem_mem (by omega))
  | succ d ih =>
    intro m hm hfg q_f q_g s_f s_g hqf hqg hstate
    have hmn : m + 2 < n := by omega
    obtain ⟨hx_eq, hy_eq⟩ := hfg (m + 2) le_rfl hmn
    have hstep_f : cliqueCutLists f.val (m + 1) =
        ((((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1).drop (yVal f.val (m + 2))).map
          (· ++ [xEdge (m + 2) (by omega) hmn]),
         (cliqueCutLists f.val m).2.2,
         (((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1).take (yVal f.val (m + 2) + 1)).map
          (· ++ [yEdge (m + 2) hmn])) := by
      dsimp only [cliqueCutLists]; rw [dif_pos hmn]
    have hstep_g : cliqueCutLists g.val (m + 1) =
        ((((cliqueCutLists g.val m).1 ++ (cliqueCutLists g.val m).2.1).drop (yVal f.val (m + 2))).map
          (· ++ [xEdge (m + 2) (by omega) hmn]),
         (cliqueCutLists g.val m).2.2,
         (((cliqueCutLists g.val m).1 ++ (cliqueCutLists g.val m).2.1).take (yVal f.val (m + 2) + 1)).map
          (· ++ [yEdge (m + 2) hmn])) := by
      dsimp only [cliqueCutLists]; rw [dif_pos hmn, hy_eq]
    have hfg' : ∀ v, (m + 1) + 2 ≤ v → v < n → xVal g.val v = xVal f.val v ∧ yVal g.val v = yVal f.val v :=
      fun v hv1 hv2 => hfg v (by omega) hv2
    rcases hstate with ⟨hlen, hpy, idx, hidx, hLf, hLg, hoth, hnz⟩ | ⟨hpx, hpyp, hlen, idx, hidx, hpyf, hpyg, hoth, hnz⟩
    · -- State A at m
      set s := yVal f.val (m + 2)
      have inv := cliqueCutLists_inv hn f m (by omega)
      have hL_len : ((cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1).length =
          xVal f.val (m + 2) + yVal f.val (m + 2) + 1 := by
        have hbal := shiftedFlow_inner (by omega : 2 ≤ m + 2) hmn f
        have hpx : (cliqueCutLists f.val m).1.length = xVal f.val (m + 1) + 1 := inv.len_px
        have hpyp : (cliqueCutLists f.val m).2.1.length = yVal f.val m + 1 := by
          simpa [show m + 1 - 1 = m by omega] using inv.len_pyp
        have h1 : m + 2 - 1 = m + 1 := by omega
        have h2 : m + 2 - 2 = m := by omega
        rw [h1, h2] at hbal
        rw [List.length_append, hpx, hpyp]; omega
      rw [noZeroOffsets_unfold f hmn le_rfl] at hnz
      have hz0 : ¬ ((yVal f.val (m + 2) : ℤ) - idx = 0) := by
        intro h0; rw [if_pos h0] at hnz; cases hnz
      rw [if_neg hz0] at hnz
      by_cases hlt : idx < s
      · -- z > 0: transitions to State B at m + 1!
        have hnpos : ¬ ((yVal f.val (m + 2) : ℤ) - idx < 0) := by omega
        rw [if_neg hnpos] at hnz
        have hpx_eq : (cliqueCutLists f.val (m + 1)).1 = (cliqueCutLists g.val (m + 1)).1 := by
          rw [hstep_f, hstep_g]; dsimp only
          congr 1
          refine List.ext_getElem (by simp only [List.length_drop, hlen]) fun k hk1 hk2 => ?_
          simp only [List.getElem_drop]
          exact hoth (s + k) (by simp only [List.length_drop] at hk1; omega) (by omega)
        have hpyp_eq : (cliqueCutLists f.val (m + 1)).2.1 = (cliqueCutLists g.val (m + 1)).2.1 := by
          rw [hstep_f, hstep_g]; exact hpy
        have hpy_len : (cliqueCutLists f.val (m + 1)).2.2.length = (cliqueCutLists g.val (m + 1)).2.2.length := by
          rw [hstep_f, hstep_g]; simp only [List.length_map, List.length_take, hlen]
        have hidx' : idx < (cliqueCutLists f.val (m + 1)).2.2.length := by
          rw [hstep_f]; simp only [List.length_map, List.length_take]; omega
        have hnz' : noZeroOffsets f (n - (m + 1 + 3)) (m + 1 + 3)
            ((yVal f.val (m + 1 + 3) : ℤ) - ((xVal f.val (m + 1 + 2) : ℤ) + 1 + idx)) = true := by
          by_cases hm4 : m + 4 < n
          · have hbal4 := shiftedFlow_inner (by omega : 2 ≤ m + 4) hm4 f
            have h1 : m + 4 - 1 = m + 3 := by omega
            have h2 : m + 4 - 2 = m + 2 := by omega
            rw [h1, h2] at hbal4
            have hzeq : (yVal f.val (m + 2) : ℤ) - idx - xAt f (m + 2 + 2) =
                (yVal f.val (m + 1 + 3) : ℤ) - ((xVal f.val (m + 1 + 2) : ℤ) + 1 + idx) := by
              rw [xAt_eq_xVal]
              have : m + 2 + 2 = m + 4 := by omega
              have : m + 1 + 3 = m + 4 := by omega
              have : m + 1 + 2 = m + 3 := by omega
              simp only [*] at hbal4 ⊢; omega
            rw [show m + 2 + 2 = m + 1 + 3 by omega, hzeq] at hnz
            exact hnz
          · exact noZeroOffsets_ge f _ _ _ (by omega)
        refine ih (m + 1) (by omega) hfg'
          (q_f ++ [yEdge (m + 2) hmn]) (q_g ++ [yEdge (m + 2) hmn])
          (s_f ++ [yEdge (m + 2) hmn]) (s_g ++ [yEdge (m + 2) hmn])
          (by rw [hqf, List.append_assoc]) (by rw [hqg, List.append_assoc])
          (Or.inr ⟨hpx_eq, hpyp_eq, hpy_len, idx, hidx', ?_, ?_, ?_, hnz'⟩)
        · simp only [hstep_f, List.getElem_map, List.getElem_take, hLf]
        · simp only [hstep_g, List.getElem_map, List.getElem_take, hLg]
        · intro k hk hki
          simp only [hstep_f, hstep_g, List.getElem_map, List.getElem_take]
          rw [hoth k (by rw [hstep_f] at hk; simp only [List.length_map, List.length_take] at hk; omega) hki]
      · -- z < 0: s < idx, transitions to State A at m + 1 with idx' = idx - s!
        have hneg : (yVal f.val (m + 2) : ℤ) - idx < 0 := by omega
        rw [if_pos hneg] at hnz
        have hpy_eq : (cliqueCutLists f.val (m + 1)).2.2 = (cliqueCutLists g.val (m + 1)).2.2 := by
          rw [hstep_f, hstep_g]; dsimp only
          congr 1
          refine List.ext_getElem (by simp only [List.length_take, hlen]) fun k hk1 hk2 => ?_
          simp only [List.getElem_take]
          exact hoth k (by simp only [List.length_take] at hk1; omega)
            (by simp only [List.length_take] at hk1; omega)
        have hpx_len : (cliqueCutLists f.val (m + 1)).1.length = (cliqueCutLists g.val (m + 1)).1.length := by
          rw [hstep_f, hstep_g]; simp only [List.length_map, List.length_drop, hlen]
        have hL'_len : ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1).length =
            ((cliqueCutLists g.val (m + 1)).1 ++ (cliqueCutLists g.val (m + 1)).2.1).length := by
          rw [List.length_append, List.length_append, hpx_len, hstep_f, hstep_g]
          dsimp only; rw [hpy]
        have hidx_px : idx - s < (cliqueCutLists f.val (m + 1)).1.length := by
          rw [hstep_f]; simp only [List.length_map, List.length_drop]; omega
        have hidx' : idx - s < ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1).length := by
          rw [List.length_append]; omega
        have hnz' : noZeroOffsets f (n - (m + 1 + 2)) (m + 1 + 2)
            ((yVal f.val (m + 1 + 2) : ℤ) - ↑(idx - s)) = true := by
          have hzeq : (yVal f.val (m + 2) : ℤ) - idx + yAt f (m + 2 + 1) =
              (yVal f.val (m + 1 + 2) : ℤ) - ↑(idx - s) := by
            rw [yAt_eq_yVal]
            have : m + 2 + 1 = m + 1 + 2 := by omega
            rw [this]; omega
          rw [show m + 2 + 1 = m + 1 + 2 by omega, hzeq] at hnz
          exact hnz
        refine ih (m + 1) (by omega) hfg'
          (q_f ++ [xEdge (m + 2) (by omega) hmn]) (q_g ++ [xEdge (m + 2) (by omega) hmn])
          (s_f ++ [xEdge (m + 2) (by omega) hmn]) (s_g ++ [xEdge (m + 2) (by omega) hmn])
          (by rw [hqf, List.append_assoc]) (by rw [hqg, List.append_assoc])
          (Or.inl ⟨hL'_len, hpy_eq, idx - s, hidx', ?_, ?_, ?_, hnz'⟩)
        · rw [List.getElem_append_left hidx_px]
          simp only [hstep_f, List.getElem_map, List.getElem_drop,
            show s + (idx - s) = idx by omega, hLf]
        · rw [List.getElem_append_left (by omega)]
          simp only [hstep_g, List.getElem_map, List.getElem_drop,
            show s + (idx - s) = idx by omega, hLg]
        · intro k hk hki
          by_cases hkpx : k < (cliqueCutLists f.val (m + 1)).1.length
          · rw [List.getElem_append_left hkpx, List.getElem_append_left (by omega)]
            simp only [hstep_f, hstep_g, List.getElem_map, List.getElem_drop]
            rw [hoth (s + k) (by rw [hstep_f] at hkpx; simp only [List.length_map, List.length_drop] at hkpx; omega) (by omega)]
          · have hpyp_f : (cliqueCutLists f.val (m + 1)).2.1 = (cliqueCutLists f.val m).2.2 := by rw [hstep_f]
            have hpyp_g : (cliqueCutLists g.val (m + 1)).2.1 = (cliqueCutLists g.val m).2.2 := by rw [hstep_g]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [hpyp_f, hpyp_g, hpx_len, hpy]
    · -- State B at m: transitions to State A at m + 1 with idx' = xVal f (m + 2) + 1 + idx!
      have hL_eq : (cliqueCutLists f.val m).1 ++ (cliqueCutLists f.val m).2.1 =
          (cliqueCutLists g.val m).1 ++ (cliqueCutLists g.val m).2.1 := by rw [hpx, hpyp]
      have hpx1_eq : (cliqueCutLists f.val (m + 1)).1 = (cliqueCutLists g.val (m + 1)).1 := by
        rw [hstep_f, hstep_g]; dsimp only; rw [hL_eq]
      have hpy1_eq : (cliqueCutLists f.val (m + 1)).2.2 = (cliqueCutLists g.val (m + 1)).2.2 := by
        rw [hstep_f, hstep_g]; dsimp only; rw [hL_eq]
      have hpyp1_f : (cliqueCutLists f.val (m + 1)).2.1 = (cliqueCutLists f.val m).2.2 := by rw [hstep_f]
      have hpyp1_g : (cliqueCutLists g.val (m + 1)).2.1 = (cliqueCutLists g.val m).2.2 := by rw [hstep_g]
      have inv1 := cliqueCutLists_inv hn f (m + 1) (by omega)
      have hpx1_len : (cliqueCutLists f.val (m + 1)).1.length = xVal f.val (m + 2) + 1 := by
        simpa [show m + 1 + 1 = m + 2 by omega] using inv1.len_px
      have hL'_len : ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1).length =
          ((cliqueCutLists g.val (m + 1)).1 ++ (cliqueCutLists g.val (m + 1)).2.1).length := by
        rw [List.length_append, List.length_append, hpx1_eq, hpyp1_f, hpyp1_g, hlen]
      let idx' := xVal f.val (m + 2) + 1 + idx
      have hidx' : idx' < ((cliqueCutLists f.val (m + 1)).1 ++ (cliqueCutLists f.val (m + 1)).2.1).length := by
        rw [List.length_append, hpx1_len, hpyp1_f]; omega
      have hnz' : noZeroOffsets f (n - (m + 1 + 2)) (m + 1 + 2)
          ((yVal f.val (m + 1 + 2) : ℤ) - ↑idx') = true := by
        have hzeq : (yVal f.val (m + 3) : ℤ) - ((xVal f.val (m + 2) : ℤ) + 1 + idx) =
            (yVal f.val (m + 1 + 2) : ℤ) - ↑idx' := by
          simp only [idx', show m + 1 + 2 = m + 3 by omega]; push_cast; ring
        rw [show m + 3 = m + 1 + 2 by omega] at hnz
        rwa [show m + 1 + 2 = m + 3 by omega, hzeq] at hnz
      refine ih (m + 1) (by omega) hfg' q_f q_g s_f s_g hqf hqg
        (Or.inl ⟨hL'_len, hpy1_eq, idx', hidx', ?_, ?_, ?_, hnz'⟩)
      · rw [List.getElem_append_right (by rw [hpx1_len]; omega)]
        simp only [hpyp1_f, show idx' - (cliqueCutLists f.val (m + 1)).1.length = idx by rw [hpx1_len]; omega, hpyf]
      · rw [List.getElem_append_right (by rw [← hpx1_eq, hpx1_len]; omega)]
        simp only [hpyp1_g, show idx' - (cliqueCutLists g.val (m + 1)).1.length = idx by rw [← hpx1_eq, hpx1_len]; omega, hpyg]
      · intro k hk hki
        by_cases hkpx : k < (cliqueCutLists f.val (m + 1)).1.length
        · rw [List.getElem_append_left hkpx, List.getElem_append_left (by rwa [← hpx1_eq])]
          simp only [hpx1_eq]
        · have hk_ge : (cliqueCutLists f.val (m + 1)).1.length ≤ k := by omega
          rw [List.getElem_append_right hk_ge, List.getElem_append_right (by rwa [← hpx1_eq])]
          simp only [hpyp1_f, hpyp1_g, ← hpx1_eq]
          have hsub_ne : k - (cliqueCutLists f.val (m + 1)).1.length ≠ idx := by
            intro heq; apply hki; dsimp only [idx']; omega
          have hsub_lt : k - (cliqueCutLists f.val (m + 1)).1.length < (cliqueCutLists f.val m).2.2.length := by
            rw [List.length_append, hpyp1_f] at hk; omega
          exact hoth (k - (cliqueCutLists f.val (m + 1)).1.length) hsub_lt hsub_ne

lemma cliqueCutLists_congr {n : ℕ} {f g : Edge n → ℕ} :
    ∀ m, (∀ e : Edge n, tail e ≤ m + 1 → f e = g e) →
      cliqueCutLists f m = cliqueCutLists g m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hfg
    dsimp only [cliqueCutLists]
    by_cases hmn : m + 2 < n
    · rw [dif_pos hmn, dif_pos hmn, ih (fun e he => hfg e (by omega))]
      have hy : yVal f (m + 2) = yVal g (m + 2) := by
        rw [yVal_eq f (m + 2) hmn, yVal_eq g (m + 2) hmn]
        exact hfg (yEdge (m + 2) hmn) (by simp)
      rw [hy]
    · rw [dif_neg hmn, dif_neg hmn]

/-- Main forward theorem: `PointsTo f g` produces a `FacetFlip` whose removed route `r_out`
uniquely extends `π_i(f) ++ [x_i]` in `C(f)` and whose added route `r_in` uniquely extends
`L_i(f)[f(y_i)+1] ++ [y_i]` in `C(g)`. -/
lemma pointsTo_imp_facetFlip_detail {n : ℕ} (hn : 2 ≤ n) {f g : ShiftedFlow n} {i : ℕ}
    (hi1 : 2 ≤ i) (hi2 : i < n)
    (hnz : noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true)
    (heq : ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i e) :
    ∃ (r_out r_in : Route n),
      r_out ∈ cliqueOf hn f ∧ r_out ∉ cliqueOf hn g ∧
      r_in ∈ cliqueOf hn g ∧ r_in ∉ cliqueOf hn f ∧
      (cliqueOf hn f).erase r_out = (cliqueOf hn g).erase r_in ∧
      (∃ v₁, CrossesAt r_out r_in v₁ i) ∧
      InR_out hn f r_out ∧ InR_in hn g r_in ∧
      (∃ p s_out, ValidPath 1 i p ∧ r_out.val = p ++ xEdge i (by omega) hi2 :: s_out ∧
        (∃ r₂ ∈ cliqueOf hn f, ∃ s₂, r₂.val = p ++ yEdge i hi2 :: s₂) ∧
        ∀ r' ∈ cliqueOf hn f, (∃ s', r'.val = p ++ xEdge i (by omega) hi2 :: s') → r' = r_out) ∧
      (∃ p s_in, ValidPath 1 i p ∧ r_in.val = p ++ yEdge i hi2 :: s_in ∧
        (∃ r₂ ∈ cliqueOf hn g, ∃ s₂, r₂.val = p ++ xEdge i (by omega) hi2 :: s₂) ∧
        ∀ r' ∈ cliqueOf hn g, (∃ s', r'.val = p ++ yEdge i hi2 :: s') → r' = r_in) := by
  obtain ⟨hmx, hmy⟩ := moveChange_eq_of_pointsTo heq
  have hx_i : (xVal g.val i : ℤ) = (xVal f.val i : ℤ) - 1 := by
    have h := hmx i (by omega) hi2; simp at h; omega
  have hy_i : (yVal g.val i : ℤ) = (yVal f.val i : ℤ) + 1 := by
    have h := hmy i hi2; simp at h; omega
  have hfg_ne : f ≠ g := by
    intro h; subst h; omega
  -- Agreement of cut lists up to i - 2
  have hcut_prev : cliqueCutLists g.val (i - 2) = cliqueCutLists f.val (i - 2) := by
    refine cliqueCutLists_congr (i - 2) fun e hte => ?_
    have hte' : tail e < i := by omega
    rcases e with j | j
    · have hj : j.val + 1 < i := by simpa [tail] using hte'
      have h1 : j.val + 1 ≠ i := by omega
      have h2 : j.val + 1 ≠ i + 2 := by omega
      have h := heq (.inl j)
      simp only [moveChange, h1, h2, ite_false, add_zero] at h
      exact Int.ofNat.inj h
    · have hj : max 1 j.val < i := by simpa [tail] using hte'
      have h1 : j.val ≠ i := by omega
      have h2 : j.val ≠ i + 1 := by omega
      have h := heq (.inr j)
      simp only [moveChange, h1, h2, ite_false, add_zero] at h
      exact Int.ofNat.inj h
  set L := (cliqueCutLists f.val (i - 2)).1 ++ (cliqueCutLists f.val (i - 2)).2.1
  have inv_prev := cliqueCutLists_inv hn f (i - 2) (by omega)
  have hL_len : L.length = xVal f.val i + yVal f.val i + 1 := by
    have hbal := shiftedFlow_inner hi1 hi2 f
    have hpx : (cliqueCutLists f.val (i - 2)).1.length = xVal f.val (i - 1) + 1 := by
      simpa [show i - 2 + 1 = i - 1 by omega] using inv_prev.len_px
    have hpyp : (cliqueCutLists f.val (i - 2)).2.1.length = yVal f.val (i - 2) + 1 := by
      simpa [show i - 2 + 1 - 1 = i - 2 by omega] using inv_prev.len_pyp
    simp only [L, List.length_append, hpx, hpyp]; omega
  have hL_valid : ∀ p ∈ L, ValidPath 1 i p := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · have hv := (inv_prev.mem_px p h1).1; rwa [show i - 2 + 1 + 1 = i by omega] at hv
    · have hv := (inv_prev.mem_pyp p h2).1
      have hmin : min n (i - 2 + 1 + 1) = i := by omega
      rwa [hmin] at hv
  have hL_pw : L.Pairwise prefLt := by
    refine pairwise_append_prefLt inv_prev.pw_px inv_prev.pw_pyp fun x hx y hy => ?_
    obtain ⟨_, q1, rfl⟩ := inv_prev.mem_px x hx
    obtain ⟨_, q2, rfl⟩ := inv_prev.mem_pyp y hy
    unfold prefLt; rw [prefKey_snoc, prefKey_snoc]; rfl
  set s := yVal f.val i
  have hs1_lt : s + 1 < L.length := by omega
  set p_f := L[s]'(by omega)
  set p_g := L[s + 1]'hs1_lt
  have hpf_vp : ValidPath 1 i p_f := hL_valid p_f (List.getElem_mem (by omega))
  have hpg_vp : ValidPath 1 i p_g := hL_valid p_g (List.getElem_mem hs1_lt)
  have hplt_fg : prefLt p_f p_g :=
    List.pairwise_iff_getElem.mp hL_pw s (s + 1) (by omega) hs1_lt (by omega)
  obtain ⟨v₁, a₁, a₂, P, hv1, hv1i, ha1, ha2, hP, hpf_eq, hpg_eq⟩ :=
    prefLt_extract hn i hi2 p_f p_g hpf_vp hpg_vp hplt_fg
  set p_out := p_f ++ [xEdge i (by omega) hi2]
  set p_in := p_g ++ [yEdge i hi2]
  -- Cut lists at step m = i - 1 (leaving i)
  have hstep_f1 : cliqueCutLists f.val (i - 1) =
      ((L.drop s).map (· ++ [xEdge i (by omega) hi2]),
       (cliqueCutLists f.val (i - 2)).2.2,
       (L.take (s + 1)).map (· ++ [yEdge i hi2])) := by
    have h1 : i - 1 = (i - 2) + 1 := by omega
    rw [h1]; dsimp only [cliqueCutLists]; rw [dif_pos (by omega)]
    simp only [show i - 2 + 2 = i by omega, L, s]
  have hstep_g1 : cliqueCutLists g.val (i - 1) =
      ((L.drop (s + 1)).map (· ++ [xEdge i (by omega) hi2]),
       (cliqueCutLists f.val (i - 2)).2.2,
       (L.take (s + 2)).map (· ++ [yEdge i hi2])) := by
    have h1 : i - 1 = (i - 2) + 1 := by omega
    rw [h1]; dsimp only [cliqueCutLists]; rw [dif_pos (by omega), hcut_prev]
    have hyg : yVal g.val i = s + 1 := by omega
    simp only [show i - 2 + 2 = i by omega, L, hyg]
  have hpx_rel : (cliqueCutLists f.val (i - 1)).1 = p_out :: (cliqueCutLists g.val (i - 1)).1 := by
    rw [hstep_f1, hstep_g1]; dsimp only
    rw [List.drop_eq_getElem_cons (by omega : s < L.length)]; rfl
  have hpyp_rel : (cliqueCutLists f.val (i - 1)).2.1 = (cliqueCutLists g.val (i - 1)).2.1 := by
    rw [hstep_f1, hstep_g1]
  have hpy_rel : (cliqueCutLists g.val (i - 1)).2.2 = (cliqueCutLists f.val (i - 1)).2.2 ++ [p_in] := by
    rw [hstep_f1, hstep_g1]; dsimp only
    rw [List.take_add_one, List.getElem?_eq_getElem hs1_lt, Option.toList_some, List.map_append]; rfl
  -- Obtain Q_f, Q_g and single-diff membership properties in all 3 cases (i = n - 1, i = n - 2, i + 2 < n)
  have hQ : ∃ (Q_f Q_g B_f B_g : List (Edge n)),
      Q_f = p_out ++ B_f ∧ Q_g = p_in ++ B_g ∧
      Q_f ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2 ∧
      Q_g ∈ (cliqueCutLists g.val (n - 2)).1 ++ (cliqueCutLists g.val (n - 2)).2.1 ++ (cliqueCutLists g.val (n - 2)).2.2 ∧
      (∀ p, p ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2 →
        p ≠ Q_f → p ∈ (cliqueCutLists g.val (n - 2)).1 ++ (cliqueCutLists g.val (n - 2)).2.1 ++ (cliqueCutLists g.val (n - 2)).2.2) ∧
      (∀ p, p ∈ (cliqueCutLists g.val (n - 2)).1 ++ (cliqueCutLists g.val (n - 2)).2.1 ++ (cliqueCutLists g.val (n - 2)).2.2 →
        p ≠ Q_g → p ∈ (cliqueCutLists f.val (n - 2)).1 ++ (cliqueCutLists f.val (n - 2)).2.1 ++ (cliqueCutLists f.val (n - 2)).2.2) := by
    by_cases hin1 : i = n - 1
    · have hm_eq : i - 1 = n - 2 := by omega
      rw [hm_eq] at hpx_rel hpyp_rel hpy_rel
      refine ⟨p_out, p_in, [], [], by simp, by simp, ?_, ?_, ?_, ?_⟩
      · rw [hpx_rel]; simp
      · rw [hpy_rel]; simp
      · intro p hp hne
        simp only [hpx_rel, hpyp_rel, hpy_rel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with ((rfl | h1) | h2) | h3
        · exact absurd rfl hne
        · left; left; exact h1
        · left; right; exact h2
        · right; left; exact h3
      · intro p hp hne
        simp only [hpx_rel, hpyp_rel, hpy_rel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with (h1 | h2) | (h3 | rfl)
        · left; left; right; exact h1
        · left; right; exact h2
        · right; exact h3
        · exact absurd rfl hne
    · have hi1n : i + 1 < n := by omega
      have hnz1 := hnz
      rw [noZeroOffsets_unfold f hi1n (by omega), yAt_eq_yVal] at hnz1
      have hy_i1_pos : 1 ≤ yVal f.val (i + 1) := by
        by_contra h0
        have h0' : (yVal f.val (i + 1) : ℤ) = 0 := by omega
        simp [h0'] at hnz1
      have hnpos1 : ¬ ((yVal f.val (i + 1) : ℤ) = 0) := by omega
      have hnn1 : ¬ ((yVal f.val (i + 1) : ℤ) < 0) := by omega
      simp only [hnpos1, hnn1, ite_false] at hnz1
      have hx_i1 : xVal g.val (i + 1) = xVal f.val (i + 1) := by
        have h := hmx (i + 1) (by omega) hi1n
        rw [if_neg (by omega), if_neg (by omega)] at h; omega
      have hy_i1 : yVal g.val (i + 1) = yVal f.val (i + 1) - 1 := by
        have h := hmy (i + 1) hi1n
        rw [if_neg (by omega), if_pos rfl] at h; omega
      -- Step to m = i (leaving i + 1)
      have hLi1 : (cliqueCutLists f.val (i - 1)).1 ++ (cliqueCutLists f.val (i - 1)).2.1 =
          p_out :: ((cliqueCutLists g.val (i - 1)).1 ++ (cliqueCutLists g.val (i - 1)).2.1) := by
        rw [hpx_rel, hpyp_rel]; rfl
      have hstep_fi : cliqueCutLists f.val i =
          ((((cliqueCutLists f.val (i - 1)).1 ++ (cliqueCutLists f.val (i - 1)).2.1).drop (yVal f.val (i + 1))).map
            (· ++ [xEdge (i + 1) (by omega) hi1n]),
           (cliqueCutLists f.val (i - 1)).2.2,
           (((cliqueCutLists f.val (i - 1)).1 ++ (cliqueCutLists f.val (i - 1)).2.1).take (yVal f.val (i + 1) + 1)).map
            (· ++ [yEdge (i + 1) hi1n])) := by
        have h1 : i = (i - 1) + 1 := by omega
        conv_lhs => rw [h1]
        dsimp only [cliqueCutLists]; rw [dif_pos (by omega)]
        simp only [show i - 1 + 2 = i + 1 by omega]
      have hstep_gi : cliqueCutLists g.val i =
          ((((cliqueCutLists g.val (i - 1)).1 ++ (cliqueCutLists g.val (i - 1)).2.1).drop (yVal f.val (i + 1) - 1)).map
            (· ++ [xEdge (i + 1) (by omega) hi1n]),
           (cliqueCutLists g.val (i - 1)).2.2,
           (((cliqueCutLists g.val (i - 1)).1 ++ (cliqueCutLists g.val (i - 1)).2.1).take (yVal f.val (i + 1))).map
            (· ++ [yEdge (i + 1) hi1n])) := by
        have h1 : i = (i - 1) + 1 := by omega
        conv_lhs => rw [h1]
        dsimp only [cliqueCutLists]; rw [dif_pos (by omega)]
        simp only [show i - 1 + 2 = i + 1 by omega, hy_i1, show yVal f.val (i + 1) - 1 + 1 = yVal f.val (i + 1) by omega]
      have hpx_i : (cliqueCutLists f.val i).1 = (cliqueCutLists g.val i).1 := by
        rw [hstep_fi, hstep_gi]; dsimp only; rw [hLi1]
        have hsub : yVal f.val (i + 1) = (yVal f.val (i + 1) - 1) + 1 := by omega
        conv_lhs => rw [hsub, List.drop_succ_cons]
      have hpyp_i : (cliqueCutLists g.val i).2.1 = (cliqueCutLists f.val i).2.1 ++ [p_in] := by
        rw [hstep_fi, hstep_gi]; exact hpy_rel
      have hpy_i : (cliqueCutLists f.val i).2.2 =
          (p_out ++ [yEdge (i + 1) hi1n]) :: (cliqueCutLists g.val i).2.2 := by
        rw [hstep_fi, hstep_gi]; dsimp only; rw [hLi1, List.take_succ_cons]; rfl
      by_cases hin2 : i = n - 2
      · subst hin2
        refine ⟨p_out ++ [yEdge (n - 2 + 1) hi1n], p_in, [yEdge (n - 2 + 1) hi1n], [], rfl, by simp, ?_, ?_, ?_, ?_⟩
        · rw [hpy_i]; simp
        · rw [hpyp_i]; simp
        · intro p hp hne
          simp only [hpx_i, hpyp_i, hpy_i, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
          rcases hp with (h1 | h2) | (rfl | h3)
          · left; left; exact h1
          · left; right; left; exact h2
          · exact absurd rfl hne
          · right; exact h3
        · intro p hp hne
          simp only [hpx_i, hpyp_i, hpy_i, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
          rcases hp with (h1 | (h2 | rfl)) | h3
          · left; left; exact h1
          · left; right; exact h2
          · exact absurd rfl hne
          · right; right; exact h3
      · -- Case i + 2 < n: step to m = i + 1 and invoke singleDiff_trace!
        have hi2n : i + 2 < n := by omega
        have hx_i2 : xVal g.val (i + 2) = xVal f.val (i + 2) + 1 := by
          have h := hmx (i + 2) (by omega) hi2n
          rw [if_neg (by omega), if_pos rfl] at h; omega
        have hy_i2 : yVal g.val (i + 2) = yVal f.val (i + 2) := by
          have h := hmy (i + 2) hi2n
          rw [if_neg (by omega), if_neg (by omega)] at h; omega
        have hLi2 : (cliqueCutLists g.val i).1 ++ (cliqueCutLists g.val i).2.1 =
            ((cliqueCutLists f.val i).1 ++ (cliqueCutLists f.val i).2.1) ++ [p_in] := by
          rw [← hpx_i, hpyp_i, List.append_assoc]
        have inv_i := cliqueCutLists_inv hn f i (by omega)
        have hLi2_len : ((cliqueCutLists f.val i).1 ++ (cliqueCutLists f.val i).2.1).length =
            xVal f.val (i + 2) + yVal f.val (i + 2) + 1 := by
          have hbal := shiftedFlow_inner (by omega : 2 ≤ i + 2) hi2n f
          have hpx : (cliqueCutLists f.val i).1.length = xVal f.val (i + 1) + 1 := inv_i.len_px
          have hpyp : (cliqueCutLists f.val i).2.1.length = yVal f.val i + 1 := by
            simpa [show i + 1 - 1 = i by omega] using inv_i.len_pyp
          have h1 : i + 2 - 1 = i + 1 := by omega
          have h2 : i + 2 - 2 = i := by omega
          rw [h1, h2] at hbal
          rw [List.length_append, hpx, hpyp]; omega
        have hstep_fi1 : cliqueCutLists f.val (i + 1) =
            ((((cliqueCutLists f.val i).1 ++ (cliqueCutLists f.val i).2.1).drop (yVal f.val (i + 2))).map
              (· ++ [xEdge (i + 2) (by omega) hi2n]),
             (cliqueCutLists f.val i).2.2,
             (((cliqueCutLists f.val i).1 ++ (cliqueCutLists f.val i).2.1).take (yVal f.val (i + 2) + 1)).map
              (· ++ [yEdge (i + 2) hi2n])) := by
          dsimp only [cliqueCutLists]; rw [dif_pos hi2n]
        have hstep_gi1 : cliqueCutLists g.val (i + 1) =
            ((((cliqueCutLists g.val i).1 ++ (cliqueCutLists g.val i).2.1).drop (yVal f.val (i + 2))).map
              (· ++ [xEdge (i + 2) (by omega) hi2n]),
             (cliqueCutLists g.val i).2.2,
             (((cliqueCutLists g.val i).1 ++ (cliqueCutLists g.val i).2.1).take (yVal f.val (i + 2) + 1)).map
              (· ++ [yEdge (i + 2) hi2n])) := by
          dsimp only [cliqueCutLists]; rw [dif_pos hi2n, hy_i2]
        have hpy_i1 : (cliqueCutLists f.val (i + 1)).2.2 = (cliqueCutLists g.val (i + 1)).2.2 := by
          rw [hstep_fi1, hstep_gi1]; dsimp only; rw [hLi2]
          set Li := (cliqueCutLists f.val i).1 ++ (cliqueCutLists f.val i).2.1
          congr 1; exact (List.take_append_of_le_length (by omega : yVal f.val (i + 2) + 1 ≤ Li.length)).symm
        have hpx_i1 : (cliqueCutLists g.val (i + 1)).1 =
            (cliqueCutLists f.val (i + 1)).1 ++ [p_in ++ [xEdge (i + 2) (by omega) hi2n]] := by
          rw [hstep_fi1, hstep_gi1]; dsimp only; rw [hLi2]
          set Li := (cliqueCutLists f.val i).1 ++ (cliqueCutLists f.val i).2.1
          rw [List.drop_append_of_le_length (by omega : yVal f.val (i + 2) ≤ Li.length), List.map_append]; rfl
        have hpyp_i1 : (cliqueCutLists f.val (i + 1)).2.1 =
            (p_out ++ [yEdge (i + 1) hi1n]) :: (cliqueCutLists g.val (i + 1)).2.1 := by
          rw [hstep_fi1, hstep_gi1]; exact hpy_i
        set A := (cliqueCutLists f.val (i + 1)).1
        set B := (cliqueCutLists g.val (i + 1)).2.1
        have hLf_eq : (cliqueCutLists f.val (i + 1)).1 ++ (cliqueCutLists f.val (i + 1)).2.1 =
            A ++ (p_out ++ [yEdge (i + 1) hi1n]) :: B := by
          rw [hpyp_i1]
        have hLg_eq : (cliqueCutLists g.val (i + 1)).1 ++ (cliqueCutLists g.val (i + 1)).2.1 =
            A ++ (p_in ++ [xEdge (i + 2) (by omega) hi2n]) :: B := by
          rw [hpx_i1, List.append_assoc]; rfl
        have inv_i1 := cliqueCutLists_inv hn f (i + 1) (by omega)
        have hA_len : A.length = xVal f.val (i + 2) + 1 := by
          simpa [A, show i + 1 + 1 = i + 2 by omega] using inv_i1.len_px
        have hLlen_eq : ((cliqueCutLists f.val (i + 1)).1 ++ (cliqueCutLists f.val (i + 1)).2.1).length =
            ((cliqueCutLists g.val (i + 1)).1 ++ (cliqueCutLists g.val (i + 1)).2.1).length := by
          rw [hLf_eq, hLg_eq]; simp
        have hidx_lt : A.length < ((cliqueCutLists f.val (i + 1)).1 ++ (cliqueCutLists f.val (i + 1)).2.1).length := by
          rw [hLf_eq]; simp
        have hfg_ge : ∀ v, (i + 1) + 2 ≤ v → v < n → xVal g.val v = xVal f.val v ∧ yVal g.val v = yVal f.val v := by
          intro v hv1 hv2
          have hx := hmx v (by omega) hv2
          have hy := hmy v hv2
          have h1 : ¬ (v = i) := by omega
          have h2 : ¬ (v = i + 1) := by omega
          have h3 : ¬ (v = i + 2) := by omega
          simp [h1, h2, h3] at hx hy; omega
        have hnz_start : noZeroOffsets f (n - (i + 1 + 2)) (i + 1 + 2)
            ((yVal f.val (i + 1 + 2) : ℤ) - ↑A.length) = true := by
          by_cases hi3n : i + 3 < n
          · have hbal3 := shiftedFlow_inner (by omega : 2 ≤ i + 3) hi3n f
            have h1 : i + 3 - 1 = i + 2 := by omega
            have h2 : i + 3 - 2 = i + 1 := by omega
            rw [h1, h2] at hbal3
            have hzeq : (yVal f.val (i + 1) : ℤ) - xAt f (i + 1 + 2) =
                (yVal f.val (i + 1 + 2) : ℤ) - ↑A.length := by
              rw [xAt_eq_xVal, hA_len]
              have : i + 1 + 2 = i + 3 := by omega
              rw [this]; push_cast; omega
            rwa [hzeq] at hnz1
          · exact noZeroOffsets_ge f _ _ _ (by omega)
        refine singleDiff_trace hn f g p_out p_in ((n - 2) - (i + 1)) (i + 1) (by omega) hfg_ge
          (p_out ++ [yEdge (i + 1) hi1n]) (p_in ++ [xEdge (i + 2) (by omega) hi2n])
          [yEdge (i + 1) hi1n] [xEdge (i + 2) (by omega) hi2n] rfl rfl
          (Or.inl ⟨hLlen_eq, hpy_i1, A.length, hidx_lt, ?_, ?_, ?_, hnz_start⟩)
        · simp only [hLf_eq, List.getElem_append_right (le_refl A.length), Nat.sub_self, List.getElem_cons_zero]
        · simp only [hLg_eq, List.getElem_append_right (le_refl A.length), Nat.sub_self, List.getElem_cons_zero]
        · intro k hk hki
          by_cases hka : k < A.length
          · simp only [hLf_eq, hLg_eq, List.getElem_append_left hka]
          · have hgt : A.length < k := by omega
            have hne0 : k - A.length ≠ 0 := by omega
            simp only [hLf_eq, hLg_eq, List.getElem_append_right (by omega : A.length ≤ k),
              List.getElem_cons, hne0, dite_false]
  obtain ⟨Q_f, Q_g, B_f, B_g, hQf_eq, hQg_eq, hQf_mem, hQg_mem, hoth_fg, hoth_gf⟩ := hQ
  obtain ⟨r_out, r_in, hrout_val, hrin_val, hout_f, hout_ng, hin_g, hin_nf, herase⟩ :=
    clique_erase_of_single_diff hn f g hfg_ne Q_f Q_g hQf_mem hQg_mem hoth_fg hoth_gf
  have hrout_pout : r_out.val = p_out ++ B_f := hrout_val.trans hQf_eq
  have hrin_pin : r_in.val = p_in ++ B_g := hrin_val.trans hQg_eq
  have hpout_vp : ValidPath 1 (i + 1) p_out := hpf_vp.snoc (by simp) (by simp)
  have hpin_vp : ValidPath 1 (min n (i + 2)) p_in := hpg_vp.snoc (by simp; omega) (by simp)
  have hBf_vp : ValidPath (i + 1) n B_f := (hrout_pout ▸ r_out.prop).of_prefix_append hpout_vp
  have hBg_vp : ValidPath (min n (i + 2)) n B_g := (hrin_pin ▸ r_in.prop).of_prefix_append hpin_vp
  have hcr : CrossesAt r_out r_in v₁ i :=
    ⟨hv1, hv1i, hi2, a₁, a₂, P, B_f, B_g, ha1, ha2, hP, hBf_vp, hBg_vp,
      by rw [hrout_pout]; simp [p_out, hpf_eq, List.append_assoc],
      by rw [hrin_pin]; simp [p_in, hpg_eq, List.append_assoc]⟩
  obtain ⟨hinR_out, hinR_in⟩ :=
    crossesAt_imp_inR_of_facetFlip hn hout_f hout_ng hin_g hin_nf herase hcr
  -- Show r_out splits at i and uniquely extends p_out in C(f), and dual for r_in in C(g)!
  have hr2_f : ∃ r₂ ∈ cliqueOf hn f, ∃ s₂, r₂.val = p_f ++ yEdge i hi2 :: s₂ := by
    have hpy_mem : p_f ++ [yEdge i hi2] ∈ (cliqueCutLists f.val (i - 1)).2.2 := by
      rw [hstep_f1]; dsimp only
      refine List.mem_map.mpr ⟨p_f, ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨s, by simp only [List.length_take]; omega, by simp [p_f]⟩
    obtain ⟨r₂, hr2, s₂, hr2eq⟩ := cliqueCutLists_extends hn f ((n - 2) - (i - 1)) (i - 1) (by omega)
      (p_f ++ [yEdge i hi2]) (by simp [List.mem_append, hpy_mem])
    exact ⟨r₂, hr2, s₂, by simpa [List.append_assoc] using hr2eq⟩
  have huniq_out : ∀ r' ∈ cliqueOf hn f, (∃ s', r'.val = p_f ++ xEdge i (by omega) hi2 :: s') → r' = r_out := by
    intro r' hr' ⟨s', hs'⟩
    by_contra hne
    have hr'_g : r' ∈ cliqueOf hn g := Finset.mem_of_mem_erase (herase ▸ Finset.mem_erase.mpr ⟨hne, hr'⟩)
    have hex_mem : xEdge i (by omega) hi2 ∈ r'.val := by rw [hs']; simp
    have hnot : xEdge i (by omega) hi2 ∉ p_f := fun hm => by
      have := (hpf_vp.mem_bounds hn hm).2; simp at this
    have hpref_eq : prefixThroughEdge (xEdge i (by omega) hi2) r'.val = p_out := by
      rw [hs', prefixThroughEdge_eq hnot]
    have hmem_g := (cliqueOf_mem_edge_prefix hn g (i - 1) (by omega) r' hr'_g
      (xEdge i (by omega) hi2) hex_mem).1 (xEdge_congr _ _ _ _ (by omega))
    rw [hpref_eq, hstep_g1] at hmem_g
    dsimp only at hmem_g
    obtain ⟨q, hq_drop, hqeq⟩ := List.mem_map.mp hmem_g
    have hqp : q = p_f := List.append_cancel_right hqeq
    subst hqp
    rw [List.mem_iff_getElem] at hq_drop
    obtain ⟨k, hk, hget⟩ := hq_drop
    simp only [List.getElem_drop] at hget
    have hlt := List.pairwise_iff_getElem.mp hL_pw s (s + 1 + k) (by omega)
      (by simp only [List.length_drop] at hk; omega) (by omega)
    rw [hget] at hlt
    change prefLt p_f p_f at hlt
    exact absurd hlt (by simp [prefLt, lexLtB_irrefl])
  have hr2_g : ∃ r₂ ∈ cliqueOf hn g, ∃ s₂, r₂.val = p_g ++ xEdge i (by omega) hi2 :: s₂ := by
    have hpx_mem : p_g ++ [xEdge i (by omega) hi2] ∈ (cliqueCutLists g.val (i - 1)).1 := by
      rw [hstep_g1]; dsimp only
      refine List.mem_map.mpr ⟨p_g, ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp only [List.length_drop]; omega, by simp [p_g]⟩
    obtain ⟨r₂, hr2, s₂, hr2eq⟩ := cliqueCutLists_extends hn g ((n - 2) - (i - 1)) (i - 1) (by omega)
      (p_g ++ [xEdge i (by omega) hi2]) (by simp [List.mem_append, hpx_mem])
    exact ⟨r₂, hr2, s₂, by simpa [List.append_assoc] using hr2eq⟩
  have huniq_in : ∀ r' ∈ cliqueOf hn g, (∃ s', r'.val = p_g ++ yEdge i hi2 :: s') → r' = r_in := by
    intro r' hr' ⟨s', hs'⟩
    by_contra hne
    have hr'_f : r' ∈ cliqueOf hn f := Finset.mem_of_mem_erase (herase.symm ▸ Finset.mem_erase.mpr ⟨hne, hr'⟩)
    have hey_mem : yEdge i hi2 ∈ r'.val := by rw [hs']; simp
    have hnot : yEdge i hi2 ∉ p_g := fun hm => by
      have := (hpg_vp.mem_bounds hn hm).2; simp at this; omega
    have hpref_eq : prefixThroughEdge (yEdge i hi2) r'.val = p_in := by
      rw [hs', prefixThroughEdge_eq hnot]
    have hmem_f := (cliqueOf_mem_edge_prefix hn f (i - 1) (by omega) r' hr'_f
      (yEdge i hi2) hey_mem).2.2 (yEdge_congr _ _ (by omega))
    rw [hpref_eq, hstep_f1] at hmem_f
    dsimp only at hmem_f
    obtain ⟨q, hq_take, hqeq⟩ := List.mem_map.mp hmem_f
    have hqp : q = p_g := List.append_cancel_right hqeq
    subst hqp
    rw [List.mem_iff_getElem] at hq_take
    obtain ⟨k, hk, hget⟩ := hq_take
    simp only [List.getElem_take] at hget
    have hlt := List.pairwise_iff_getElem.mp hL_pw k (s + 1)
      (by simp only [List.length_take] at hk; omega) hs1_lt
      (by simp only [List.length_take] at hk; omega)
    rw [hget] at hlt
    change prefLt p_g p_g at hlt
    exact absurd hlt (by simp [prefLt, lexLtB_irrefl])
  exact ⟨r_out, r_in, hout_f, hout_ng, hin_g, hin_nf, herase, ⟨v₁, hcr⟩, hinR_out, hinR_in,
    ⟨p_f, B_f, hpf_vp, by simpa [p_out, List.append_assoc] using hrout_pout, hr2_f, huniq_out⟩,
    ⟨p_g, B_g, hpg_vp, by simpa [p_in, List.append_assoc] using hrin_pin, hr2_g, huniq_in⟩⟩

/-! ### Converse: `InR_out` → `∃ g, PointsTo f g` and `InR_in` → `∃ f, PointsTo f g` -/

lemma inR_out_imp_exists_pointsTo {n : ℕ} (hn : 2 ≤ n) {f : ShiftedFlow n} {r_out : Route n}
    (hR : InR_out hn f r_out) :
    ∃ (g : ShiftedFlow n) (r_in : Route n),
      PointsTo f g ∧ r_out ∉ cliqueOf hn g ∧
      r_in ∈ cliqueOf hn g ∧ r_in ∉ cliqueOf hn f ∧
      (cliqueOf hn f).erase r_out = (cliqueOf hn g).erase r_in := by
  -- Pick maximal v₂ witnessing InR_out hn f r_out
  let P_v2 : ℕ → Prop := fun v₂ =>
    2 ≤ v₂ ∧ v₂ < n ∧ ∃ (v₁ : ℕ) (hv1 : 2 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2n : v₂ < n)
      (a P b : List (Edge n)),
      ValidPath 1 (v₁ - 1) a ∧ ValidPath v₁ v₂ P ∧ ValidPath (v₂ + 1) n b ∧
      r_out.val = a ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b ∧
      (∃ r₁ ∈ cliqueOf hn f, ∃ a₁, ValidPath 1 (max 1 (v₁ - 2)) a₁ ∧
        r₁.val = a₁ ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b) ∧
      (∃ r₂ ∈ cliqueOf hn f, ∃ b₂, ValidPath (min n (v₂ + 2)) n b₂ ∧
        r₂.val = a ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b₂)
  let S_v2 : Finset ℕ := (Finset.range n).filter P_v2
  have hS_ne : S_v2.Nonempty := by
    obtain ⟨_, v₁, v₂, hv1, hv12, hv2n, a, P, b, ha, hP, hb, hr, hr1, hr2⟩ := hR
    exact ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv2n, by omega, hv2n,
      v₁, hv1, hv12, hv2n, a, P, b, ha, hP, hb, hr, hr1, hr2⟩⟩
  let i := S_v2.max' hS_ne
  have hi_mem : i ∈ S_v2 := Finset.max'_mem S_v2 hS_ne
  have hi_max : ∀ w, P_v2 w → w ≤ i := fun w hw =>
    Finset.le_max' S_v2 w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw.2.1, hw⟩)
  obtain ⟨_, hi1, hi2, v₁, hv1, hv1i, _, a, P, b, ha, hP, hb, hr_eq, ⟨r₁, hr1C, a₁, ha1, hr1_eq⟩,
    ⟨r₂, hr2C, b₂, hb2, hr2_eq⟩⟩ := Finset.mem_filter.mp hi_mem
  have hrC : r_out ∈ cliqueOf hn f := hR.1
  let p := a ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P
  have hp_vp : ValidPath 1 i p := (ha.snoc (by simp) (by simp; omega)).append hP
  let p₁ := a₁ ++ [yEdge (v₁ - 2) (by omega)] ++ P
  have hp1_vp : ValidPath 1 i p₁ := (ha1.snoc (by simp) (by simp; omega)).append hP
  have hr_p : r_out.val = p ++ xEdge i (by omega) hi2 :: b := by rw [hr_eq]; simp [p, List.append_assoc]
  have hr1_p : r₁.val = p₁ ++ xEdge i (by omega) hi2 :: b := by rw [hr1_eq]; simp [p₁, List.append_assoc]
  have hr2_p : r₂.val = p ++ yEdge i hi2 :: b₂ := by rw [hr2_eq]; simp [p, List.append_assoc]
  -- 1. Prove xVal f.val i ≥ 1 (r_out and r₁ give two distinct prefixes for x_i)
  have hplt_p : prefLt p p₁ := by
    unfold prefLt
    have h1 : prefKey p = prefKey P ++ (false :: prefKey a) := by
      dsimp only [p]; rw [prefKey_append, prefKey_snoc]; rfl
    have h2 : prefKey p₁ = prefKey P ++ (true :: prefKey a₁) := by
      dsimp only [p₁]; rw [prefKey_append, prefKey_snoc]; rfl
    rw [h1, h2, lexLtB_append_left]; rfl
  have hp_ne_p1 : p ≠ p₁ := fun h => by
    rw [h] at hplt_p; simp [prefLt, lexLtB_irrefl] at hplt_p
  have hx_pos : 1 ≤ xVal f.val i := by
    have hcard := cliqueOf_edgePrefSet_card hn f (xEdge i (by omega) hi2)
    rw [← xVal_eq f.val i (by omega) hi2] at hcard
    have hnot_p : xEdge i (by omega) hi2 ∉ p := fun hm => by
      have := (hp_vp.mem_bounds hn hm).2; simp at this
    have hnot_p1 : xEdge i (by omega) hi2 ∉ p₁ := fun hm => by
      have := (hp1_vp.mem_bounds hn hm).2; simp at this
    have hm1 : p ++ [xEdge i (by omega) hi2] ∈ edgePrefSet (cliqueOf hn f) (xEdge i (by omega) hi2) := by
      refine Finset.mem_image.mpr ⟨r_out, Finset.mem_filter.mpr ⟨hrC, by rw [hr_p]; simp⟩, ?_⟩
      rw [hr_p, prefixThroughEdge_eq hnot_p]
    have hm2 : p₁ ++ [xEdge i (by omega) hi2] ∈ edgePrefSet (cliqueOf hn f) (xEdge i (by omega) hi2) := by
      refine Finset.mem_image.mpr ⟨r₁, Finset.mem_filter.mpr ⟨hr1C, by rw [hr1_p]; simp⟩, ?_⟩
      rw [hr1_p, prefixThroughEdge_eq hnot_p1]
    have hne : p ++ [xEdge i (by omega) hi2] ≠ p₁ ++ [xEdge i (by omega) hi2] :=
      fun h => hp_ne_p1 (List.append_cancel_right h)
    have h2 : 2 ≤ (edgePrefSet (cliqueOf hn f) (xEdge i (by omega) hi2)).card :=
      Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne⟩
    omega
  -- 2. Prove r_out is the UNIQUE route in C(f) extending p ++ [x_i]!
  have huniq : ∀ r' ∈ cliqueOf hn f, (∃ s', r'.val = (p ++ [xEdge i (by omega) hi2]) ++ s') → r' = r_out := by
    intro r' hr' ⟨s', hs'⟩
    by_contra hne
    -- r' and r_out share p ++ [x_i], diverge at some inner w > i!
    have hs'_vp : ValidPath (i + 1) n s' := (hs' ▸ r'.prop).of_prefix_append (hp_vp.snoc (by simp) (by simp))
    have hne_s : s' ≠ b := fun h => hne (Subtype.ext (by rw [hs', h, hr_p]; simp [List.append_assoc]))
    have hkey_ne : suffKey s' ≠ suffKey b := fun hk =>
      hne_s (suffKey_inj hn (n - (i + 1)) (i + 1) rfl (by omega) (by omega) s' b hs'_vp hb hk)
    rcases lexLtB_trichotomy (suffKey s') (suffKey b) with hlt | heq_k | hgt
    · -- s' < b: at first divergence w ≥ i + 1, s' takes y_w and b takes x_w!
      -- Then (v₁, w) with (r₁, r') witnesses P_v2 w with w > i, contradicting maximality of i!
      obtain ⟨w, mid, b_s', b_b, hiw, hwn, hmid, hbs', hbb, hs'eq, hbeq⟩ :=
        suffLt_extract hn (n - (i + 1)) (i + 1) rfl (by omega) (by omega) s' b hs'_vp hb hlt
      have hPw : P_v2 w := by
        refine ⟨by omega, hwn, v₁, hv1, by omega, hwn, a, P ++ [xEdge i (by omega) hi2] ++ mid, b_b,
          ha, (hP.snoc (by simp) (by simp)).append hmid, hbb, ?_, ?_, ?_⟩
        · rw [hr_p, hbeq]; simp [p, List.append_assoc]
        · exact ⟨r₁, hr1C, a₁, ha1, by rw [hr1_p, hbeq]; simp [p₁, List.append_assoc]⟩
        · exact ⟨r', hr', b_s', hbs', by rw [hs', hs'eq]; simp [p, List.append_assoc]⟩
      have := hi_max w hPw; omega
    · exact hkey_ne heq_k
    · -- b < s': at first divergence w ≥ i + 1, b takes y_w and s' takes x_w!
      -- Compare r' and r₁ at w: pref(r', w) = pref(r_out, w) < pref(r₁, w), while suff(r₁, w) = y_w::... < x_w::... = suff(r', w), contradicting Coherent r' r₁!
      obtain ⟨w, mid, b_b, b_s', hiw, hwn, hmid, hbb, hbs', hbeq, hs'eq⟩ :=
        suffLt_extract hn (n - (i + 1)) (i + 1) rfl (by omega) (by omega) b s' hb hs'_vp hgt
      let pw := p ++ [xEdge i (by omega) hi2] ++ mid
      let p1w := p₁ ++ [xEdge i (by omega) hi2] ++ mid
      have hpw_vp : ValidPath 1 w pw := (hp_vp.snoc (by simp) (by simp)).append hmid
      have hp1w_vp : ValidPath 1 w p1w := (hp1_vp.snoc (by simp) (by simp)).append hmid
      have hr'_w : r'.val = pw ++ (xEdge w (by omega) hwn :: b_s') := by
        rw [hs', hs'eq]; simp [pw, List.append_assoc]
      have hr1_w : r₁.val = p1w ++ (yEdge w hwn :: b_b) := by
        rw [hr1_p, hbeq]; simp [p1w, List.append_assoc]
      have hplt_w : prefLt pw p1w := by
        unfold prefLt; simp only [pw, p1w, List.append_assoc, prefKey_append]
        rw [lexLtB_append_left]; exact hplt_p
      have hcoh := cliqueOf_coherent hn f r' hr' r₁ hr1C w (by omega) hwn
        pw (xEdge w (by omega) hwn :: b_s') p1w (yEdge w hwn :: b_b) hr'_w hpw_vp hr1_w hp1w_vp
      rcases hcoh with ⟨_, hbad⟩ | ⟨hbad, _⟩
      · unfold suffLe at hbad; rw [lexLeB_iff] at hbad
        rcases hbad with h | h <;> simp [suffKey, lexLtB] at h
      · unfold prefLe at hbad; unfold prefLt at hplt_w; rw [lexLeB_iff] at hbad
        rcases hbad with h | h
        · rw [h] at hplt_w; simp [lexLtB_irrefl] at hplt_w
        · rw [lexLtB_asymm hplt_w] at h; contradiction
  -- 3. Identify p = L_i[yVal f i], so p ++ [x_i] is at index 0 of (cliqueCutLists f (i - 1)).1!
  have hstep_f1 : cliqueCutLists f.val (i - 1) =
      ((((cliqueCutLists f.val (i - 2)).1 ++ (cliqueCutLists f.val (i - 2)).2.1).drop (yVal f.val i)).map
        (· ++ [xEdge i (by omega) hi2]),
       (cliqueCutLists f.val (i - 2)).2.2,
       (((cliqueCutLists f.val (i - 2)).1 ++ (cliqueCutLists f.val (i - 2)).2.1).take (yVal f.val i + 1)).map
        (· ++ [yEdge i hi2])) := by
    have h1 : i - 1 = (i - 2) + 1 := by omega
    rw [h1]; dsimp only [cliqueCutLists]; rw [dif_pos (by omega)]
    simp only [show i - 2 + 2 = i by omega]
  set L := (cliqueCutLists f.val (i - 2)).1 ++ (cliqueCutLists f.val (i - 2)).2.1
  have inv_prev := cliqueCutLists_inv hn f (i - 2) (by omega)
  have hL_pw : L.Pairwise prefLt := by
    refine pairwise_append_prefLt inv_prev.pw_px inv_prev.pw_pyp fun x hx y hy => ?_
    obtain ⟨_, q1, rfl⟩ := inv_prev.mem_px x hx
    obtain ⟨_, q2, rfl⟩ := inv_prev.mem_pyp y hy
    unfold prefLt; rw [prefKey_snoc, prefKey_snoc]; rfl
  have hL_len : L.length = xVal f.val i + yVal f.val i + 1 := by
    have hbal := shiftedFlow_inner hi1 hi2 f
    have hpx : (cliqueCutLists f.val (i - 2)).1.length = xVal f.val (i - 1) + 1 := by
      simpa [show i - 2 + 1 = i - 1 by omega] using inv_prev.len_px
    have hpyp : (cliqueCutLists f.val (i - 2)).2.1.length = yVal f.val (i - 2) + 1 := by
      simpa [show i - 2 + 1 - 1 = i - 2 by omega] using inv_prev.len_pyp
    simp only [L, List.length_append, hpx, hpyp]; omega
  have hp_eq_split : p = L[yVal f.val i]'(by omega) := by
    have hnot_x : xEdge i (by omega) hi2 ∉ p := fun hm => by
      have := (hp_vp.mem_bounds hn hm).2; simp at this
    have hnot_y : yEdge i hi2 ∉ p := fun hm => by
      have := (hp_vp.mem_bounds hn hm).2; simp at this; omega
    have hmx := (cliqueOf_mem_edge_prefix hn f (i - 1) (by omega) r_out hrC (xEdge i (by omega) hi2)
      (by rw [hr_p]; simp)).1 (by simp [show i - 1 + 1 = i by omega])
    have hmy := (cliqueOf_mem_edge_prefix hn f (i - 1) (by omega) r₂ hr2C (yEdge i hi2)
      (by rw [hr2_p]; simp)).2.2 (by simp [show i - 1 + 1 = i by omega])
    rw [hr_p, prefixThroughEdge_eq hnot_x, hstep_f1] at hmx
    rw [hr2_p, prefixThroughEdge_eq hnot_y, hstep_f1] at hmy
    dsimp only at hmx hmy
    obtain ⟨qx, hqx, hqxeq⟩ := List.mem_map.mp hmx
    obtain ⟨qy, hqy, hqyeq⟩ := List.mem_map.mp hmy
    have h1 : qx = p := List.append_cancel_right hqxeq
    have h2 : qy = p := List.append_cancel_right hqyeq
    subst h1; subst h2
    rw [List.mem_iff_getElem] at hqx hqy
    obtain ⟨kx, hkx, hgx⟩ := hqx
    obtain ⟨ky, hky, hgy⟩ := hqy
    simp only [List.getElem_drop] at hgx
    simp only [List.getElem_take] at hgy
    have hidx_eq : yVal f.val i + kx = ky := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := List.pairwise_iff_getElem.mp hL_pw (yVal f.val i + kx) ky
          (by simp only [List.length_drop] at hkx; omega) (by simp only [List.length_take] at hky; omega) hlt
        rw [hgx, hgy] at h; simp [prefLt, lexLtB_irrefl] at h
      · have h := List.pairwise_iff_getElem.mp hL_pw ky (yVal f.val i + kx)
          (by simp only [List.length_take] at hky; omega) (by simp only [List.length_drop] at hkx; omega) hgt
        rw [hgx, hgy] at h; simp [prefLt, lexLtB_irrefl] at h
    have hkx0 : kx = 0 := by simp only [List.length_take] at hky; omega
    subst hkx0; simpa using hgx.symm
  -- 4. Apply `noZeroOffsets_of_unique_ext` at m = i - 1, idx = 0!
  have hidx0 : 0 < ((cliqueCutLists f.val (i - 1)).1 ++ (cliqueCutLists f.val (i - 1)).2.1).length := by
    rw [List.length_append, hstep_f1]; dsimp only
    simp only [List.length_map, List.length_drop]; omega
  have hget0 : ((cliqueCutLists f.val (i - 1)).1 ++ (cliqueCutLists f.val (i - 1)).2.1)[0]'hidx0 =
      p ++ [xEdge i (by omega) hi2] := by
    have hpx0 : 0 < (cliqueCutLists f.val (i - 1)).1.length := by
      rw [hstep_f1]; dsimp only; simp only [List.length_map, List.length_drop]; omega
    rw [List.getElem_append_left hpx0]
    simp only [hstep_f1, List.getElem_map, List.getElem_drop, Nat.add_zero, hp_eq_split]
  have hnz_raw := (noZeroOffsets_of_unique_ext hn f r_out hrC ((n - 2) - (i - 1)) (i - 1) (by omega)).1
    0 hidx0 (by rwa [hget0])
  have hnz : noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true := by
    rw [noZeroOffsets_fuel_indep f (n - (i + 1)) (i + 1) n (n - (i + 1)) _ rfl (by omega) le_rfl]
    rw [yAt_eq_yVal]
    simpa [show i - 1 + 2 = i + 1 by omega] using hnz_raw
  have hy_pos : i + 1 < n → 1 ≤ yVal f.val (i + 1) := by
    intro hi1n
    have h1 := hnz
    rw [noZeroOffsets_unfold f hi1n (by omega), yAt_eq_yVal] at h1
    by_contra h0
    have : (yVal f.val (i + 1) : ℤ) = 0 := by omega
    simp [this] at h1
  -- 5. Build g = f + moveChange i and apply `pointsTo_imp_facetFlip_detail`!
  obtain ⟨g, hgeq⟩ := mkShiftedFlow_add_moveChange hn f i hi1 hi2 hx_pos hy_pos
  have hpt : PointsTo f g := ⟨i, hi1, hi2, hnz, hgeq⟩
  obtain ⟨r_out', r_in, hout'_f, hout'_ng, hin_g, hin_nf, herase, _, _, _,
    ⟨p', s', hp'_vp, hrout'_eq, ⟨r₂', hr2'C, s₂', hr2'_eq⟩, _⟩, _⟩ :=
    pointsTo_imp_facetFlip_detail hn hi1 hi2 hnz hgeq
  obtain ⟨π, hπ_vp, _, _, hle_y, hge_x⟩ := exists_splitPrefix hn f hi1 hi2
  have hp_eq_π : p = π :=
    prefKey_inj hn i hi2 p π hp_vp hπ_vp
      (lexLeB_antisymm (hle_y r₂ hr2C p b₂ hr2_p hp_vp) (hge_x r_out hrC p b hr_p hp_vp))
  have hp'_eq_π : p' = π :=
    prefKey_inj hn i hi2 p' π hp'_vp hπ_vp
      (lexLeB_antisymm (hle_y r₂' hr2'C p' s₂' hr2'_eq hp'_vp) (hge_x r_out' hout'_f p' s' hrout'_eq hp'_vp))
  have hpp' : p' = p := hp'_eq_π.trans hp_eq_π.symm
  subst hpp'
  have hr_eq_r' : r_out' = r_out :=
    huniq r_out' hout'_f ⟨s', by simpa [List.append_assoc] using hrout'_eq⟩
  subst hr_eq_r'
  exact ⟨g, r_in, hpt, hout'_ng, hin_g, hin_nf, herase⟩

lemma inR_in_imp_exists_pointsTo {n : ℕ} (hn : 2 ≤ n) {g : ShiftedFlow n} {r_in : Route n}
    (hR : InR_in hn g r_in) :
    ∃ (f : ShiftedFlow n) (r_out : Route n),
      PointsTo f g ∧ r_in ∉ cliqueOf hn f ∧
      r_out ∈ cliqueOf hn f ∧ r_out ∉ cliqueOf hn g ∧
      (cliqueOf hn f).erase r_out = (cliqueOf hn g).erase r_in := by
  let P_v2 : ℕ → Prop := fun v₂ =>
    2 ≤ v₂ ∧ v₂ < n ∧ ∃ (v₁ : ℕ) (hv1 : 2 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2n : v₂ < n)
      (a P b : List (Edge n)),
      ValidPath 1 (max 1 (v₁ - 2)) a ∧ ValidPath v₁ v₂ P ∧ ValidPath (min n (v₂ + 2)) n b ∧
      r_in.val = a ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b ∧
      (∃ r₁ ∈ cliqueOf hn g, ∃ a₁, ValidPath 1 (v₁ - 1) a₁ ∧
        r₁.val = a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b) ∧
      (∃ r₂ ∈ cliqueOf hn g, ∃ b₂, ValidPath (v₂ + 1) n b₂ ∧
        r₂.val = a ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b₂)
  let S_v2 : Finset ℕ := (Finset.range n).filter P_v2
  have hS_ne : S_v2.Nonempty := by
    obtain ⟨_, v₁, v₂, hv1, hv12, hv2n, a, P, b, ha, hP, hb, hr, hr1, hr2⟩ := hR
    exact ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv2n, by omega, hv2n,
      v₁, hv1, hv12, hv2n, a, P, b, ha, hP, hb, hr, hr1, hr2⟩⟩
  let i := S_v2.max' hS_ne
  have hi_mem : i ∈ S_v2 := Finset.max'_mem S_v2 hS_ne
  have hi_max : ∀ w, P_v2 w → w ≤ i := fun w hw =>
    Finset.le_max' S_v2 w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw.2.1, hw⟩)
  obtain ⟨_, hi1, hi2, v₁, hv1, hv1i, _, a, P, b, ha, hP, hb, hr_eq, ⟨r₁, hr1C, a₁, ha1, hr1_eq⟩,
    ⟨r₂, hr2C, b₂, hb2, hr2_eq⟩⟩ := Finset.mem_filter.mp hi_mem
  have hrC : r_in ∈ cliqueOf hn g := hR.1
  let p := a ++ [yEdge (v₁ - 2) (by omega)] ++ P
  have hp_vp : ValidPath 1 i p := (ha.snoc (by simp) (by simp; omega)).append hP
  let p₁ := a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P
  have hp1_vp : ValidPath 1 i p₁ := (ha1.snoc (by simp) (by simp; omega)).append hP
  have hr_p : r_in.val = p ++ yEdge i hi2 :: b := by rw [hr_eq]; simp [p, List.append_assoc]
  have hr1_p : r₁.val = p₁ ++ yEdge i hi2 :: b := by rw [hr1_eq]; simp [p₁, List.append_assoc]
  have hr2_p : r₂.val = p ++ xEdge i (by omega) hi2 :: b₂ := by rw [hr2_eq]; simp [p, List.append_assoc]
  -- 1. Prove yVal g.val i ≥ 1 (r₁ and r_in give two distinct prefixes for y_i)
  have hplt_p : prefLt p₁ p := by
    unfold prefLt
    have h1 : prefKey p₁ = prefKey P ++ (false :: prefKey a₁) := by
      dsimp only [p₁]; rw [prefKey_append, prefKey_snoc]; rfl
    have h2 : prefKey p = prefKey P ++ (true :: prefKey a) := by
      dsimp only [p]; rw [prefKey_append, prefKey_snoc]; rfl
    rw [h1, h2, lexLtB_append_left]; rfl
  have hp1_ne_p : p₁ ≠ p := fun h => by
    rw [h] at hplt_p; simp [prefLt, lexLtB_irrefl] at hplt_p
  have hy_pos : 1 ≤ yVal g.val i := by
    have hcard := cliqueOf_edgePrefSet_card hn g (yEdge i hi2)
    rw [← yVal_eq g.val i hi2] at hcard
    have hnot_p : yEdge i hi2 ∉ p := fun hm => by
      have := (hp_vp.mem_bounds hn hm).2; simp at this; omega
    have hnot_p1 : yEdge i hi2 ∉ p₁ := fun hm => by
      have := (hp1_vp.mem_bounds hn hm).2; simp at this; omega
    have hm1 : p ++ [yEdge i hi2] ∈ edgePrefSet (cliqueOf hn g) (yEdge i hi2) := by
      refine Finset.mem_image.mpr ⟨r_in, Finset.mem_filter.mpr ⟨hrC, by rw [hr_p]; simp⟩, ?_⟩
      rw [hr_p, prefixThroughEdge_eq hnot_p]
    have hm2 : p₁ ++ [yEdge i hi2] ∈ edgePrefSet (cliqueOf hn g) (yEdge i hi2) := by
      refine Finset.mem_image.mpr ⟨r₁, Finset.mem_filter.mpr ⟨hr1C, by rw [hr1_p]; simp⟩, ?_⟩
      rw [hr1_p, prefixThroughEdge_eq hnot_p1]
    have hne : p ++ [yEdge i hi2] ≠ p₁ ++ [yEdge i hi2] :=
      fun h => hp1_ne_p (List.append_cancel_right h).symm
    have h2 : 2 ≤ (edgePrefSet (cliqueOf hn g) (yEdge i hi2)).card :=
      Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne⟩
    omega
  -- 2. Prove r_in is the UNIQUE route in C(g) extending p ++ [y_i]!
  have huniq : ∀ r' ∈ cliqueOf hn g, (∃ s', r'.val = (p ++ [yEdge i hi2]) ++ s') → r' = r_in := by
    intro r' hr' ⟨s', hs'⟩
    by_contra hne
    have hs'_vp : ValidPath (min n (i + 2)) n s' :=
      (hs' ▸ r'.prop).of_prefix_append (hp_vp.snoc (by simp; omega) (by simp))
    have hne_s : s' ≠ b := fun h => hne (Subtype.ext (by rw [hs', h, hr_p]; simp [List.append_assoc]))
    have hi2n_lt : min n (i + 2) < n := by
      by_contra hge
      have heq_n : min n (i + 2) = n := by omega
      rw [heq_n] at hs'_vp hb
      exact hne_s (hs'_vp.nil_of_eq hn |>.trans (hb.nil_of_eq hn).symm)
    have hmin_eq : min n (i + 2) = i + 2 := by omega
    rw [hmin_eq] at hs'_vp hb
    have hkey_ne : suffKey s' ≠ suffKey b := fun hk =>
      hne_s (suffKey_inj hn (n - (i + 2)) (i + 2) rfl (by omega) (by omega) s' b hs'_vp hb hk)
    rcases lexLtB_trichotomy (suffKey s') (suffKey b) with hlt | heq_k | hgt
    · -- s' < b: at first divergence w ≥ i + 2, s' takes y_w and b takes x_w!
      -- Compare r₁ and r' at w: pref(r₁, w) < pref(r', w), suff(r', w) = y_w::... < x_w::... = suff(r₁, w), contradicting Coherent r₁ r'!
      obtain ⟨w, mid, b_s', b_b, hiw, hwn, hmid, hbs', hbb, hs'eq, hbeq⟩ :=
        suffLt_extract hn (n - (i + 2)) (i + 2) rfl (by omega) (by omega) s' b hs'_vp hb hlt
      let pw := p ++ [yEdge i hi2] ++ mid
      let p1w := p₁ ++ [yEdge i hi2] ++ mid
      have hpw_vp : ValidPath 1 w pw := (hp_vp.snoc (by simp; omega) (by simp [hmin_eq])).append hmid
      have hp1w_vp : ValidPath 1 w p1w := (hp1_vp.snoc (by simp; omega) (by simp [hmin_eq])).append hmid
      have hr'_w : r'.val = pw ++ (yEdge w hwn :: b_s') := by
        rw [hs', hs'eq]; simp [pw, List.append_assoc]
      have hr1_w : r₁.val = p1w ++ (xEdge w (by omega) hwn :: b_b) := by
        rw [hr1_p, hbeq]; simp [p1w, List.append_assoc]
      have hplt_w : prefLt p1w pw := by
        unfold prefLt; simp only [p1w, pw, List.append_assoc, prefKey_append]
        rw [lexLtB_append_left]; exact hplt_p
      have hcoh := cliqueOf_coherent hn g r₁ hr1C r' hr' w (by omega) hwn
        p1w (xEdge w (by omega) hwn :: b_b) pw (yEdge w hwn :: b_s') hr1_w hp1w_vp hr'_w hpw_vp
      rcases hcoh with ⟨_, hbad⟩ | ⟨hbad, _⟩
      · unfold suffLe at hbad; rw [lexLeB_iff] at hbad
        rcases hbad with h | h <;> simp [suffKey, lexLtB] at h
      · unfold prefLe at hbad; unfold prefLt at hplt_w; rw [lexLeB_iff] at hbad
        rcases hbad with h | h
        · rw [h] at hplt_w; simp [lexLtB_irrefl] at hplt_w
        · rw [lexLtB_asymm hplt_w] at h; contradiction
    · exact hkey_ne heq_k
    · -- b < s': at first divergence w ≥ i + 2, b takes y_w and s' takes x_w!
      -- Then (v₁, w) with (r₁, r') witnesses P_v2 w with w > i, contradicting maximality of i!
      obtain ⟨w, mid, b_b, b_s', hiw, hwn, hmid, hbb, hbs', hbeq, hs'eq⟩ :=
        suffLt_extract hn (n - (i + 2)) (i + 2) rfl (by omega) (by omega) b s' hb hs'_vp hgt
      have hPw : P_v2 w := by
        refine ⟨by omega, hwn, v₁, hv1, by omega, hwn, a, P ++ [yEdge i hi2] ++ mid, b_b,
          ha, (hP.snoc (by simp; omega) (by simp [hmin_eq])).append hmid, hbb, ?_, ?_, ?_⟩
        · rw [hr_p, hbeq]; simp [p, List.append_assoc]
        · exact ⟨r₁, hr1C, a₁, ha1, by rw [hr1_p, hbeq]; simp [p₁, List.append_assoc]⟩
        · exact ⟨r', hr', b_s', hbs', by rw [hs', hs'eq]; simp [p, List.append_assoc]⟩
      have := hi_max w hPw; omega
  -- 3. Identify p = L_i(g)[yVal g i], so p ++ [y_i] is the LAST element of (cliqueCutLists g (i - 1)).2.2!
  have hstep_g1 : cliqueCutLists g.val (i - 1) =
      ((((cliqueCutLists g.val (i - 2)).1 ++ (cliqueCutLists g.val (i - 2)).2.1).drop (yVal g.val i)).map
        (· ++ [xEdge i (by omega) hi2]),
       (cliqueCutLists g.val (i - 2)).2.2,
       (((cliqueCutLists g.val (i - 2)).1 ++ (cliqueCutLists g.val (i - 2)).2.1).take (yVal g.val i + 1)).map
        (· ++ [yEdge i hi2])) := by
    have h1 : i - 1 = (i - 2) + 1 := by omega
    rw [h1]; dsimp only [cliqueCutLists]; rw [dif_pos (by omega)]
    simp only [show i - 2 + 2 = i by omega]
  set L := (cliqueCutLists g.val (i - 2)).1 ++ (cliqueCutLists g.val (i - 2)).2.1
  have inv_prev := cliqueCutLists_inv hn g (i - 2) (by omega)
  have hL_pw : L.Pairwise prefLt := by
    refine pairwise_append_prefLt inv_prev.pw_px inv_prev.pw_pyp fun x hx y hy => ?_
    obtain ⟨_, q1, rfl⟩ := inv_prev.mem_px x hx
    obtain ⟨_, q2, rfl⟩ := inv_prev.mem_pyp y hy
    unfold prefLt; rw [prefKey_snoc, prefKey_snoc]; rfl
  have hL_len : L.length = xVal g.val i + yVal g.val i + 1 := by
    have hbal := shiftedFlow_inner hi1 hi2 g
    have hpx : (cliqueCutLists g.val (i - 2)).1.length = xVal g.val (i - 1) + 1 := by
      simpa [show i - 2 + 1 = i - 1 by omega] using inv_prev.len_px
    have hpyp : (cliqueCutLists g.val (i - 2)).2.1.length = yVal g.val (i - 2) + 1 := by
      simpa [show i - 2 + 1 - 1 = i - 2 by omega] using inv_prev.len_pyp
    simp only [L, List.length_append, hpx, hpyp]; omega
  have hp_eq_split : p = L[yVal g.val i]'(by omega) := by
    have hnot_x : xEdge i (by omega) hi2 ∉ p := fun hm => by
      have := (hp_vp.mem_bounds hn hm).2; simp at this
    have hnot_y : yEdge i hi2 ∉ p := fun hm => by
      have := (hp_vp.mem_bounds hn hm).2; simp at this; omega
    have hmx := (cliqueOf_mem_edge_prefix hn g (i - 1) (by omega) r₂ hr2C (xEdge i (by omega) hi2)
      (by rw [hr2_p]; simp)).1 (by simp [show i - 1 + 1 = i by omega])
    have hmy := (cliqueOf_mem_edge_prefix hn g (i - 1) (by omega) r_in hrC (yEdge i hi2)
      (by rw [hr_p]; simp)).2.2 (by simp [show i - 1 + 1 = i by omega])
    rw [hr2_p, prefixThroughEdge_eq hnot_x, hstep_g1] at hmx
    rw [hr_p, prefixThroughEdge_eq hnot_y, hstep_g1] at hmy
    dsimp only at hmx hmy
    obtain ⟨qx, hqx, hqxeq⟩ := List.mem_map.mp hmx
    obtain ⟨qy, hqy, hqyeq⟩ := List.mem_map.mp hmy
    have h1 : qx = p := List.append_cancel_right hqxeq
    have h2 : qy = p := List.append_cancel_right hqyeq
    subst h1; subst h2
    rw [List.mem_iff_getElem] at hqx hqy
    obtain ⟨kx, hkx, hgx⟩ := hqx
    obtain ⟨ky, hky, hgy⟩ := hqy
    simp only [List.getElem_drop] at hgx
    simp only [List.getElem_take] at hgy
    have hidx_eq : yVal g.val i + kx = ky := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := List.pairwise_iff_getElem.mp hL_pw (yVal g.val i + kx) ky
          (by simp only [List.length_drop] at hkx; omega) (by simp only [List.length_take] at hky; omega) hlt
        rw [hgx, hgy] at h; simp [prefLt, lexLtB_irrefl] at h
      · have h := List.pairwise_iff_getElem.mp hL_pw ky (yVal g.val i + kx)
          (by simp only [List.length_take] at hky; omega) (by simp only [List.length_drop] at hkx; omega) hgt
        rw [hgx, hgy] at h; simp [prefLt, lexLtB_irrefl] at h
    have hkx0 : kx = 0 := by simp only [List.length_take] at hky; omega
    subst hkx0; simpa using hgx.symm
  -- 4. Prove i + 2 < n → 1 ≤ xVal g.val (i + 2) (because p ++ [y_i] is last of L_{i+2}(g) and cannot split!)
  have hidx_py : yVal g.val i < (cliqueCutLists g.val (i - 1)).2.2.length := by
    rw [hstep_g1]; dsimp only; simp only [List.length_map, List.length_take]; omega
  have hget_py : (cliqueCutLists g.val (i - 1)).2.2[yVal g.val i]'hidx_py = p ++ [yEdge i hi2] := by
    simp only [hstep_g1, List.getElem_map, List.getElem_take, hp_eq_split]
  have hnz_g_raw := (noZeroOffsets_of_unique_ext hn g r_in hrC ((n - 2) - (i - 1)) (i - 1) (by omega)).2
    (yVal g.val i) hidx_py (by rwa [hget_py])
  have hx_i2_pos : i + 2 < n → 1 ≤ xVal g.val (i + 2) := by
    intro hi2n
    have h1 := hnz_g_raw
    have hsum : (xVal g.val (i + 1) : ℤ) + 1 + yVal g.val i = (xVal g.val (i + 2) : ℤ) + yVal g.val (i + 2) := by
      have hbal := shiftedFlow_inner (by omega : 2 ≤ i + 2) hi2n g
      have h1' : i + 2 - 1 = i + 1 := by omega
      have h2' : i + 2 - 2 = i := by omega
      rw [h1', h2'] at hbal; omega
    have hi13 : i - 1 + 3 = i + 2 := by omega
    have hi12 : i - 1 + 2 = i + 1 := by omega
    rw [hi13, hi12] at h1
    rw [noZeroOffsets_unfold g hi2n le_rfl] at h1
    by_contra h0
    have h0' : (yVal g.val (i + 2) : ℤ) - ((xVal g.val (i + 1) : ℤ) + 1 + yVal g.val i) = 0 := by omega
    simp [h0'] at h1
  -- 5. Build f = g - moveChange i and prove noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true!
  obtain ⟨f, hgeq⟩ := mkShiftedFlow_sub_moveChange hn g i hi1 hi2 hy_pos hx_i2_pos
  obtain ⟨hmx, hmy⟩ := moveChange_eq_of_pointsTo hgeq
  have hnz_f : noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true := by
    by_cases hi1n : i + 1 < n
    · rw [noZeroOffsets_unfold f hi1n (by omega), yAt_eq_yVal]
      have hy_i1 : yVal f.val (i + 1) = yVal g.val (i + 1) + 1 := by
        have h := hmy (i + 1) hi1n
        rw [if_neg (by omega), if_pos rfl] at h; omega
      have hne0 : ¬ ((yVal f.val (i + 1) : ℤ) = 0) := by omega
      have hnlt : ¬ ((yVal f.val (i + 1) : ℤ) < 0) := by omega
      simp only [hne0, hnlt, ite_false]
      by_cases hi3n : i + 3 < n
      · -- Compare noZeroOffsets f from i + 3 with noZeroOffsets g from i + 3!
        -- First note f and g agree on all x_v, y_v for v ≥ i + 3, so noZeroOffsets f = noZeroOffsets g for j ≥ i + 3!
        have hnz_eq_ge : ∀ k j (z : ℤ), n - j = k → i + 3 ≤ j →
            noZeroOffsets f k j z = noZeroOffsets g k j z := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro j z hjk hj
            by_cases hjn : n ≤ j
            · rw [noZeroOffsets_ge f k j z hjn, noZeroOffsets_ge g k j z hjn]
            · rw [noZeroOffsets_unfold f (by omega) (by omega), noZeroOffsets_unfold g (by omega) (by omega)]
              by_cases hz0 : z = 0
              · simp [hz0]
              · simp only [hz0, ite_false]
                by_cases hzn : z < 0
                · simp only [hzn, ite_true]
                  have hy_eq : yAt f (j + 1) = yAt g (j + 1) := by
                    rw [yAt_eq_yVal, yAt_eq_yVal]
                    by_cases hj1 : j + 1 < n
                    · have h := hmy (j + 1) hj1
                      rw [if_neg (by omega), if_neg (by omega)] at h; omega
                    · simp [yVal, hj1]
                  rw [hy_eq]
                  exact ih (n - (j + 1)) (by omega) (j + 1) _ rfl (by omega)
                · simp only [hzn, ite_false]
                  have hx_eq : xAt f (j + 2) = xAt g (j + 2) := by
                    rw [xAt_eq_xVal, xAt_eq_xVal]
                    by_cases hj2 : j + 2 < n
                    · have h := hmx (j + 2) (by omega) hj2
                      rw [if_neg (by omega), if_neg (by omega)] at h; omega
                    · simp [xVal, hj2]
                  rw [hx_eq]
                  exact ih (n - (j + 2)) (by omega) (j + 2) _ rfl (by omega)
        -- Now evaluate 1 step of hnz_g_raw at i + 2 (which is < n since i + 3 < n)!
        have hi2n : i + 2 < n := by omega
        have hx_i2_ge : 1 ≤ xVal g.val (i + 2) := hx_i2_pos hi2n
        have hbal2 := shiftedFlow_inner (by omega : 2 ≤ i + 2) hi2n g
        have h1' : i + 2 - 1 = i + 1 := by omega
        have h2' : i + 2 - 2 = i := by omega
        rw [h1', h2'] at hbal2
        have hi13 : i - 1 + 3 = i + 2 := by omega
        have hi12 : i - 1 + 2 = i + 1 := by omega
        rw [hi13, hi12] at hnz_g_raw
        rw [noZeroOffsets_unfold g hi2n le_rfl] at hnz_g_raw
        have hneg2 : (yVal g.val (i + 2) : ℤ) - ((xVal g.val (i + 1) : ℤ) + 1 + yVal g.val i) < 0 := by omega
        have hne0_2 : ¬ ((yVal g.val (i + 2) : ℤ) - ((xVal g.val (i + 1) : ℤ) + 1 + yVal g.val i) = 0) := by omega
        simp only [hne0_2, hneg2, ite_false, ite_true] at hnz_g_raw
        -- Check the resulting z at i + 3 matches (yVal f (i + 1) - xAt f (i + 3))!
        have hbal3 := shiftedFlow_inner (by omega : 2 ≤ i + 3) hi3n g
        have h3a : i + 3 - 1 = i + 2 := by omega
        have h3b : i + 3 - 2 = i + 1 := by omega
        rw [h3a, h3b] at hbal3
        have hx_i3 : xVal f.val (i + 3) = xVal g.val (i + 3) := by
          have h := hmx (i + 3) (by omega) hi3n
          rw [if_neg (by omega), if_neg (by omega)] at h; omega
        have hzeq : (yVal f.val (i + 1) : ℤ) - xAt f (i + 1 + 2) =
            (yVal g.val (i + 2) : ℤ) - ((xVal g.val (i + 1) : ℤ) + 1 + yVal g.val i) + yAt g (i + 2 + 1) := by
          rw [xAt_eq_xVal, yAt_eq_yVal]
          have h1 : i + 1 + 2 = i + 3 := by omega
          have h2 : i + 2 + 1 = i + 3 := by omega
          rw [h1, h2]; omega
        rw [show i + 1 + 2 = i + 3 by omega]
        rw [hnz_eq_ge (n - (i + 3)) (i + 3) _ rfl le_rfl]
        simpa [show i + 2 + 1 = i + 3 by omega, ← hzeq] using hnz_g_raw
      · exact noZeroOffsets_ge f _ _ _ (by omega)
    · exact noZeroOffsets_ge f _ _ _ (by omega)
  -- 6. Apply `pointsTo_imp_facetFlip_detail` to `(f, g)` and identify `r_in' = r_in`!
  have hpt : PointsTo f g := ⟨i, hi1, hi2, hnz_f, hgeq⟩
  obtain ⟨r_out, r_in', hout_f, hout_ng, hin'_g, hin'_nf, herase, _, _, _, _,
    ⟨p', s', hp'_vp, hrin'_eq, ⟨r₂', hr2'C, s₂', hr2'_eq⟩, _⟩⟩ :=
    pointsTo_imp_facetFlip_detail hn hi1 hi2 hnz_f hgeq
  obtain ⟨π, hπ_vp, _, _, hle_y, hge_x⟩ := exists_splitPrefix hn g hi1 hi2
  have hp_eq_π : p = π :=
    prefKey_inj hn i hi2 p π hp_vp hπ_vp
      (lexLeB_antisymm (hle_y r_in hrC p b hr_p hp_vp) (hge_x r₂ hr2C p b₂ hr2_p hp_vp))
  have hp'_eq_π : p' = π :=
    prefKey_inj hn i hi2 p' π hp'_vp hπ_vp
      (lexLeB_antisymm (hle_y r_in' hin'_g p' s' hrin'_eq hp'_vp) (hge_x r₂' hr2'C p' s₂' hr2'_eq hp'_vp))
  have hpp' : p' = p := hp'_eq_π.trans hp_eq_π.symm
  subst hpp'
  have hr_eq_r' : r_in' = r_in :=
    huniq r_in' hin'_g ⟨s', by simpa [List.append_assoc] using hrin'_eq⟩
  subst hr_eq_r'
  exact ⟨f, r_out, hpt, hin'_nf, hout_f, hout_ng, herase⟩

/-! ### Exact bijections for `stepCount f true` and `stepCount g false` -/

/-- If `r_out` splits at `i` (with `r₂` leaving via `y_i`) and uniquely extends `p ++ [x_i]` in `C(f)`,
then `i` is uniquely determined among all such vertices! -/
lemma unique_split_idx_out {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r : Route n)
    {i₁ i₂ : ℕ} (hi1 : 2 ≤ i₁) (hi1n : i₁ < n) (hi2 : 2 ≤ i₂) (hi2n : i₂ < n)
    {p₁ s₁ p₂ s₂ : List (Edge n)}
    (hp1 : ValidPath 1 i₁ p₁) (hp2 : ValidPath 1 i₂ p₂)
    (hr1 : r.val = p₁ ++ xEdge i₁ (by omega) hi1n :: s₁)
    (hr2 : r.val = p₂ ++ xEdge i₂ (by omega) hi2n :: s₂)
    (hsplit1 : ∃ r₂ ∈ cliqueOf hn f, ∃ t, r₂.val = p₁ ++ yEdge i₁ hi1n :: t)
    (hsplit2 : ∃ r₂ ∈ cliqueOf hn f, ∃ t, r₂.val = p₂ ++ yEdge i₂ hi2n :: t)
    (huniq1 : ∀ r' ∈ cliqueOf hn f, (∃ t, r'.val = p₁ ++ xEdge i₁ (by omega) hi1n :: t) → r' = r)
    (huniq2 : ∀ r' ∈ cliqueOf hn f, (∃ t, r'.val = p₂ ++ xEdge i₂ (by omega) hi2n :: t) → r' = r) :
    i₁ = i₂ := by
  have hno_lt : ∀ (a b : ℕ) (ha1 : 2 ≤ a) (han : a < n) (hb1 : 2 ≤ b) (hbn : b < n)
      (pa sa pb sb : List (Edge n)),
      ValidPath 1 a pa → ValidPath 1 b pb →
      r.val = pa ++ xEdge a (by omega) han :: sa →
      r.val = pb ++ xEdge b (by omega) hbn :: sb →
      (∃ r₂ ∈ cliqueOf hn f, ∃ t, r₂.val = pb ++ yEdge b hbn :: t) →
      (∀ r' ∈ cliqueOf hn f, (∃ t, r'.val = pa ++ xEdge a (by omega) han :: t) → r' = r) →
      a < b → False := by
    intro a b ha1 han hb1 hbn pa sa pb sb hpa hpb hra hrb ⟨r₂, hr2C, t, hr2eq⟩ huniq hab
    -- Since a < b, pa ++ [x_a] is a prefix of pb!
    have hra' : r.val = (pa ++ [xEdge a (by omega) han]) ++ sa := by simpa [List.append_assoc] using hra
    have hpa' : ValidPath 1 (a + 1) (pa ++ [xEdge a (by omega) han]) := hpa.snoc (by simp) (by simp)
    rcases List.append_eq_append_iff.mp (hra'.symm.trans hrb) with ⟨M, hpb_eq, _⟩ | ⟨M, hpa_eq, _⟩
    · have hr2_ext : r₂.val = pa ++ xEdge a (by omega) han :: (M ++ yEdge b hbn :: t) := by
        rw [hr2eq, hpb_eq]; simp [List.append_assoc]
      have heq_r : r₂ = r := huniq r₂ hr2C ⟨M ++ yEdge b hbn :: t, hr2_ext⟩
      have hbad := (congrArg Subtype.val heq_r).symm.trans hr2eq |>.symm.trans hrb
      have hcan := List.append_cancel_left hbad
      injection hcan with he
      have : isX (yEdge (n := n) b hbn) = isX (xEdge (n := n) b (by omega) hbn) := congrArg isX he
      simp at this
    · have hM : ValidPath b (a + 1) M := (hpa_eq ▸ hpa').of_prefix_append hpb
      have := hM.le hn
      have hbeq : b = a + 1 := by omega
      rw [hbeq] at hM
      have hM0 : M = [] := hM.nil_of_eq hn
      subst hM0
      have hpb_eq : pb = pa ++ [xEdge a (by omega) han] := by simpa using hpa_eq.symm
      have hr2_ext : r₂.val = pa ++ xEdge a (by omega) han :: (yEdge b hbn :: t) := by
        rw [hr2eq, hpb_eq]; simp [List.append_assoc]
      have heq_r : r₂ = r := huniq r₂ hr2C ⟨yEdge b hbn :: t, hr2_ext⟩
      have hbad := (congrArg Subtype.val heq_r).symm.trans hr2eq |>.symm.trans hrb
      have hcan := List.append_cancel_left hbad
      injection hcan with he
      have : isX (yEdge (n := n) b hbn) = isX (xEdge (n := n) b (by omega) hbn) := congrArg isX he
      simp at this
  rcases lt_trichotomy i₁ i₂ with h | h | h
  · exact absurd h (hno_lt i₁ i₂ hi1 hi1n hi2 hi2n p₁ s₁ p₂ s₂ hp1 hp2 hr1 hr2 hsplit2 huniq1)
  · exact h
  · exact absurd h (hno_lt i₂ i₁ hi2 hi2n hi1 hi1n p₂ s₂ p₁ s₁ hp2 hp1 hr2 hr1 hsplit1 huniq2)

lemma unique_split_idx_in {n : ℕ} (hn : 2 ≤ n) (g : ShiftedFlow n) (r : Route n)
    {i₁ i₂ : ℕ} (hi1 : 2 ≤ i₁) (hi1n : i₁ < n) (hi2 : 2 ≤ i₂) (hi2n : i₂ < n)
    {p₁ s₁ p₂ s₂ : List (Edge n)}
    (hp1 : ValidPath 1 i₁ p₁) (hp2 : ValidPath 1 i₂ p₂)
    (hr1 : r.val = p₁ ++ yEdge i₁ hi1n :: s₁)
    (hr2 : r.val = p₂ ++ yEdge i₂ hi2n :: s₂)
    (hsplit1 : ∃ r₂ ∈ cliqueOf hn g, ∃ t, r₂.val = p₁ ++ xEdge i₁ (by omega) hi1n :: t)
    (hsplit2 : ∃ r₂ ∈ cliqueOf hn g, ∃ t, r₂.val = p₂ ++ xEdge i₂ (by omega) hi2n :: t)
    (huniq1 : ∀ r' ∈ cliqueOf hn g, (∃ t, r'.val = p₁ ++ yEdge i₁ hi1n :: t) → r' = r)
    (huniq2 : ∀ r' ∈ cliqueOf hn g, (∃ t, r'.val = p₂ ++ yEdge i₂ hi2n :: t) → r' = r) :
    i₁ = i₂ := by
  have hno_lt : ∀ (a b : ℕ) (ha1 : 2 ≤ a) (han : a < n) (hb1 : 2 ≤ b) (hbn : b < n)
      (pa sa pb sb : List (Edge n)),
      ValidPath 1 a pa → ValidPath 1 b pb →
      r.val = pa ++ yEdge a han :: sa →
      r.val = pb ++ yEdge b hbn :: sb →
      (∃ r₂ ∈ cliqueOf hn g, ∃ t, r₂.val = pb ++ xEdge b (by omega) hbn :: t) →
      (∀ r' ∈ cliqueOf hn g, (∃ t, r'.val = pa ++ yEdge a han :: t) → r' = r) →
      a < b → False := by
    intro a b ha1 han hb1 hbn pa sa pb sb hpa hpb hra hrb ⟨r₂, hr2C, t, hr2eq⟩ huniq hab
    have hra' : r.val = (pa ++ [yEdge a han]) ++ sa := by simpa [List.append_assoc] using hra
    have hpa' : ValidPath 1 (min n (a + 2)) (pa ++ [yEdge a han]) := hpa.snoc (by simp; omega) (by simp)
    rcases List.append_eq_append_iff.mp (hra'.symm.trans hrb) with ⟨M, hpb_eq, _⟩ | ⟨M, hpa_eq, _⟩
    · have hr2_ext : r₂.val = pa ++ yEdge a han :: (M ++ xEdge b (by omega) hbn :: t) := by
        rw [hr2eq, hpb_eq]; simp [List.append_assoc]
      have heq_r : r₂ = r := huniq r₂ hr2C ⟨M ++ xEdge b (by omega) hbn :: t, hr2_ext⟩
      have hbad := (congrArg Subtype.val heq_r).symm.trans hr2eq |>.symm.trans hrb
      have hcan := List.append_cancel_left hbad
      injection hcan with he
      have : isX (xEdge (n := n) b (by omega) hbn) = isX (yEdge (n := n) b hbn) := congrArg isX he
      simp at this
    · have hM : ValidPath b (min n (a + 2)) M := (hpa_eq ▸ hpa').of_prefix_append hpb
      have hle := hM.le hn
      -- Could b = a + 1 < a + 2? Wait: if b < min n (a + 2), then M is nonempty with ValidPath b (min n (a+2)) M,
      -- which would mean r passes through b after pa! Wait: pa ends at a, next edge of r is yEdge a : a -> a + 2,
      -- so r NEVER visits a + 1! Check M: M is a suffix of pa ++ [yEdge a], so last edge of M is yEdge a (tail a),
      -- contradicting hM.mem_bounds giving b ≤ tail (yEdge a) = a!
      have hMne : M ≠ [] := by
        intro h0; subst h0
        have hpb_eq : pb = pa ++ [yEdge a han] := by simpa using hpa_eq.symm
        have hr2_ext : r₂.val = pa ++ yEdge a han :: (xEdge b (by omega) hbn :: t) := by
          rw [hr2eq, hpb_eq]; simp [List.append_assoc]
        have heq_r : r₂ = r := huniq r₂ hr2C ⟨xEdge b (by omega) hbn :: t, hr2_ext⟩
        have hbad := (congrArg Subtype.val heq_r).symm.trans hr2eq |>.symm.trans hrb
        have hcan := List.append_cancel_left hbad
        injection hcan with he
        have : isX (xEdge (n := n) b (by omega) hbn) = isX (yEdge (n := n) b hbn) := congrArg isX he
        simp at this
      have hy_in_M : yEdge a han ∈ M := by
        have hlast := congrArg (fun l => l.getLast?) hpa_eq
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            List.getLast?_append_of_ne_nil _ hMne] at hlast
        have hget : M.getLast hMne = yEdge a han := by
          rw [List.getLast?_eq_some_getLast hMne] at hlast
          exact Option.some.inj hlast.symm
        rw [← hget]; exact List.getLast_mem hMne
      have := (hM.mem_bounds hn hy_in_M).1
      simp only [tail_yEdge] at this; omega
  rcases lt_trichotomy i₁ i₂ with h | h | h
  · exact absurd h (hno_lt i₁ i₂ hi1 hi1n hi2 hi2n p₁ s₁ p₂ s₂ hp1 hp2 hr1 hr2 hsplit2 huniq1)
  · exact h
  · exact absurd h (hno_lt i₂ i₁ hi2 hi2n hi1 hi1n p₂ s₂ p₁ s₁ hp2 hp1 hr2 hr1 hsplit1 huniq2)

lemma stepCount_true_eq_R_out_card {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) :
    stepCount f true = (R_out hn f).card := by
  unfold stepCount
  simp only [ite_true]
  -- Build a bijection between `{g : ShiftedFlow n // PointsTo f g}` and `{r : Route n // r ∈ R_out hn f}`
  have hex_r : ∀ g : {g : ShiftedFlow n // PointsTo f g},
      ∃ r : {r : Route n // r ∈ R_out hn f}, r.val ∈ cliqueOf hn f ∧ r.val ∉ cliqueOf hn g.val := by
    rintro ⟨g, i, hi1, hi2, hnz, heq⟩
    obtain ⟨r_out, _, hout_f, hout_ng, _, _, _, _, hinR, _, _, _⟩ :=
      pointsTo_imp_facetFlip_detail hn hi1 hi2 hnz heq
    exact ⟨⟨r_out, (mem_R_out_iff hn f r_out).mpr hinR⟩, hout_f, hout_ng⟩
  let φ : {g : ShiftedFlow n // PointsTo f g} → {r : Route n // r ∈ R_out hn f} :=
    fun g => (hex_r g).choose
  have hφ_spec : ∀ g, (φ g).val ∈ cliqueOf hn f ∧ (φ g).val ∉ cliqueOf hn g.val :=
    fun g => (hex_r g).choose_spec
  have hφ_bij : Function.Bijective φ := by
    constructor
    · -- Injective
      rintro ⟨g₁, i₁, hi1a, hi1b, hnz1, heq1⟩ ⟨g₂, i₂, hi2a, hi2b, hnz2, heq2⟩ hφeq
      obtain ⟨r₁, r_in1, hr1f, hr1ng, _, _, her1, _, _, _, ⟨p₁, s₁, hp1, hr1p, hsp1, hun1⟩, _⟩ :=
        pointsTo_imp_facetFlip_detail hn hi1a hi1b hnz1 heq1
      obtain ⟨r₂, r_in2, hr2f, hr2ng, _, _, her2, _, _, _, ⟨p₂, s₂, hp2, hr2p, hsp2, hun2⟩, _⟩ :=
        pointsTo_imp_facetFlip_detail hn hi2a hi2b hnz2 heq2
      -- φ g₁ = r₁ because r₁ is the unique element of C(f) \ C(g₁)!
      have h1 : (φ ⟨g₁, i₁, hi1a, hi1b, hnz1, heq1⟩).val = r₁ := by
        by_contra hne
        have hmem := (hφ_spec ⟨g₁, i₁, hi1a, hi1b, hnz1, heq1⟩).1
        have hmem_g : (φ ⟨g₁, i₁, hi1a, hi1b, hnz1, heq1⟩).val ∈ cliqueOf hn g₁ :=
          Finset.mem_of_mem_erase (her1 ▸ Finset.mem_erase.mpr ⟨hne, hmem⟩)
        exact (hφ_spec ⟨g₁, i₁, hi1a, hi1b, hnz1, heq1⟩).2 hmem_g
      have h2 : (φ ⟨g₂, i₂, hi2a, hi2b, hnz2, heq2⟩).val = r₂ := by
        by_contra hne
        have hmem := (hφ_spec ⟨g₂, i₂, hi2a, hi2b, hnz2, heq2⟩).1
        have hmem_g : (φ ⟨g₂, i₂, hi2a, hi2b, hnz2, heq2⟩).val ∈ cliqueOf hn g₂ :=
          Finset.mem_of_mem_erase (her2 ▸ Finset.mem_erase.mpr ⟨hne, hmem⟩)
        exact (hφ_spec ⟨g₂, i₂, hi2a, hi2b, hnz2, heq2⟩).2 hmem_g
      have hr12 : r₁ = r₂ := h1.symm.trans (congrArg Subtype.val hφeq) |>.trans h2
      subst hr12
      have hi12 : i₁ = i₂ := unique_split_idx_out hn f r₁ hi1a hi1b hi2a hi2b hp1 hp2 hr1p hr2p hsp1 hsp2 hun1 hun2
      subst hi12
      apply Subtype.ext; apply Subtype.ext; funext e
      exact Int.ofNat.inj ((heq1 e).trans (heq2 e).symm)
    · -- Surjective
      rintro ⟨r, hr⟩
      have hR : InR_out hn f r := (mem_R_out_iff hn f r).mp hr
      obtain ⟨g, r_in, hpt, hr_ng, _, _, her⟩ := inR_out_imp_exists_pointsTo hn hR
      refine ⟨⟨g, hpt⟩, Subtype.ext ?_⟩
      by_contra hne
      have hmem := (hφ_spec ⟨g, hpt⟩).1
      have hmem_g : (φ ⟨g, hpt⟩).val ∈ cliqueOf hn g :=
        Finset.mem_of_mem_erase (her ▸ Finset.mem_erase.mpr ⟨hne, hmem⟩)
      exact (hφ_spec ⟨g, hpt⟩).2 hmem_g
  rw [Nat.card_congr (Equiv.ofBijective φ hφ_bij)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

lemma stepCount_false_eq_R_in_card {n : ℕ} (hn : 2 ≤ n) (g : ShiftedFlow n) :
    stepCount g false = (R_in hn g).card := by
  unfold stepCount
  simp only [Bool.false_eq_true, ite_false]
  have hex_r : ∀ f : {f : ShiftedFlow n // PointsTo f g},
      ∃ r : {r : Route n // r ∈ R_in hn g}, r.val ∈ cliqueOf hn g ∧ r.val ∉ cliqueOf hn f.val := by
    rintro ⟨f, i, hi1, hi2, hnz, heq⟩
    obtain ⟨_, r_in, _, _, hin_g, hin_nf, _, _, _, hinR, _, _⟩ :=
      pointsTo_imp_facetFlip_detail hn hi1 hi2 hnz heq
    exact ⟨⟨r_in, (mem_R_in_iff hn g r_in).mpr hinR⟩, hin_g, hin_nf⟩
  let φ : {f : ShiftedFlow n // PointsTo f g} → {r : Route n // r ∈ R_in hn g} :=
    fun f => (hex_r f).choose
  have hφ_spec : ∀ f, (φ f).val ∈ cliqueOf hn g ∧ (φ f).val ∉ cliqueOf hn f.val :=
    fun f => (hex_r f).choose_spec
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨f₁, i₁, hi1a, hi1b, hnz1, heq1⟩ ⟨f₂, i₂, hi2a, hi2b, hnz2, heq2⟩ hφeq
      obtain ⟨_, r₁, _, _, hr1g, hr1nf, her1, _, _, _, _, ⟨p₁, s₁, hp1, hr1p, hsp1, hun1⟩⟩ :=
        pointsTo_imp_facetFlip_detail hn hi1a hi1b hnz1 heq1
      obtain ⟨_, r₂, _, _, hr2g, hr2nf, her2, _, _, _, _, ⟨p₂, s₂, hp2, hr2p, hsp2, hun2⟩⟩ :=
        pointsTo_imp_facetFlip_detail hn hi2a hi2b hnz2 heq2
      have h1 : (φ ⟨f₁, i₁, hi1a, hi1b, hnz1, heq1⟩).val = r₁ := by
        by_contra hne
        have hmem := (hφ_spec ⟨f₁, i₁, hi1a, hi1b, hnz1, heq1⟩).1
        have hmem_f : (φ ⟨f₁, i₁, hi1a, hi1b, hnz1, heq1⟩).val ∈ cliqueOf hn f₁ :=
          Finset.mem_of_mem_erase (her1.symm ▸ Finset.mem_erase.mpr ⟨hne, hmem⟩)
        exact (hφ_spec ⟨f₁, i₁, hi1a, hi1b, hnz1, heq1⟩).2 hmem_f
      have h2 : (φ ⟨f₂, i₂, hi2a, hi2b, hnz2, heq2⟩).val = r₂ := by
        by_contra hne
        have hmem := (hφ_spec ⟨f₂, i₂, hi2a, hi2b, hnz2, heq2⟩).1
        have hmem_f : (φ ⟨f₂, i₂, hi2a, hi2b, hnz2, heq2⟩).val ∈ cliqueOf hn f₂ :=
          Finset.mem_of_mem_erase (her2.symm ▸ Finset.mem_erase.mpr ⟨hne, hmem⟩)
        exact (hφ_spec ⟨f₂, i₂, hi2a, hi2b, hnz2, heq2⟩).2 hmem_f
      have hr12 : r₁ = r₂ := h1.symm.trans (congrArg Subtype.val hφeq) |>.trans h2
      subst hr12
      have hi12 : i₁ = i₂ := unique_split_idx_in hn g r₁ hi1a hi1b hi2a hi2b hp1 hp2 hr1p hr2p hsp1 hsp2 hun1 hun2
      subst hi12
      apply Subtype.ext; apply Subtype.ext; funext e
      have h1e : (g.val e : ℤ) = (f₁.val e : ℤ) + moveChange i₁ e := heq1 e
      have h2e : (g.val e : ℤ) = (f₂.val e : ℤ) + moveChange i₁ e := heq2 e
      exact Int.ofNat.inj (show (f₁.val e : ℤ) = (f₂.val e : ℤ) by omega)
    · rintro ⟨r, hr⟩
      have hR : InR_in hn g r := (mem_R_in_iff hn g r).mp hr
      obtain ⟨f, r_out, hpt, hr_nf, _, _, her⟩ := inR_in_imp_exists_pointsTo hn hR
      refine ⟨⟨f, hpt⟩, Subtype.ext ?_⟩
      by_contra hne
      have hmem := (hφ_spec ⟨f, hpt⟩).1
      have hmem_f : (φ ⟨f, hpt⟩).val ∈ cliqueOf hn f :=
        Finset.mem_of_mem_erase (her.symm ▸ Finset.mem_erase.mpr ⟨hne, hmem⟩)
      exact (hφ_spec ⟨f, hpt⟩).2 hmem_f
  rw [Nat.card_congr (Equiv.ofBijective φ hφ_bij)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ### Modified lexicographic order (`modlex`) for acyclicity of `PointsTo` -/

def xSum {n : ℕ} (f : ShiftedFlow n) : ℕ :=
  ∑ j : Fin (n - 1), xVal f.val (j.val + 1)

def lexNatLt : List ℕ → List ℕ → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexNatLt as bs)

lemma lexNatLt_irrefl (l : List ℕ) : ¬ lexNatLt l l := by
  induction l with
  | nil => simp [lexNatLt]
  | cons a as ih => simp [lexNatLt, ih]

lemma lexNatLt_trans : ∀ {a b c : List ℕ}, lexNatLt a b → lexNatLt b c → lexNatLt a c := by
  intro a
  induction a with
  | nil =>
    intro b c h1 h2
    cases b with
    | nil => exact absurd h1 (by simp [lexNatLt])
    | cons _ _ =>
      cases c with
      | nil => exact absurd h2 (by simp [lexNatLt])
      | cons _ _ => trivial
  | cons x xs ih =>
    intro b c h1 h2
    cases b with
    | nil => exact absurd h1 (by simp [lexNatLt])
    | cons y ys =>
      cases c with
      | nil => exact absurd h2 (by simp [lexNatLt])
      | cons z zs =>
        rcases h1 with hxy | ⟨rfl, h1'⟩ <;> rcases h2 with hyz | ⟨rfl, h2'⟩
        · exact Or.inl (lt_trans hxy hyz)
        · exact Or.inl hxy
        · exact Or.inl hyz
        · exact Or.inr ⟨rfl, ih h1' h2'⟩

lemma lexNatLt_trichotomy : ∀ a b : List ℕ, lexNatLt a b ∨ a = b ∨ lexNatLt b a := by
  intro a
  induction a with
  | nil =>
    intro b; cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl trivial
  | cons x xs ih =>
    intro b; cases b with
    | nil => exact Or.inr (Or.inr trivial)
    | cons y ys =>
      rcases lt_trichotomy x y with h | rfl | h
      · exact Or.inl (Or.inl h)
      · rcases ih ys with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inl h))

def xVec {n : ℕ} (f : ShiftedFlow n) : List ℕ :=
  List.ofFn (fun j : Fin (n - 1) => xVal f.val (j.val + 1))

def modlexLt {n : ℕ} (g f : ShiftedFlow n) : Prop :=
  xSum g < xSum f ∨ (xSum g = xSum f ∧ lexNatLt (xVec g) (xVec f))

lemma modlexLt_irrefl {n : ℕ} (f : ShiftedFlow n) : ¬ modlexLt f f := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lexNatLt_irrefl _ h

lemma modlexLt_trans {n : ℕ} {a b c : ShiftedFlow n}
    (h1 : modlexLt a b) (h2 : modlexLt b c) : modlexLt a c := by
  rcases h1 with h1 | ⟨he1, h1⟩ <;> rcases h2 with h2 | ⟨he2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1 ▸ h2)
  · exact Or.inr ⟨he1.trans he2, lexNatLt_trans h1 h2⟩

lemma modlexLt_of_pointsTo {n : ℕ} (hn : 2 ≤ n) {f g : ShiftedFlow n} (h : PointsTo f g) :
    modlexLt g f := by
  obtain ⟨i, hi1, hi2, _, heq⟩ := h
  obtain ⟨hmx, _⟩ := moveChange_eq_of_pointsTo heq
  -- Compare xSum g vs xSum f in ℤ!
  have hsum_z : (xSum g : ℤ) = (xSum f : ℤ) +
      ∑ j : Fin (n - 1), (if j.val + 1 = i then (-1 : ℤ) else if j.val + 1 = i + 2 then 1 else 0) := by
    unfold xSum
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hmx (j.val + 1) (by omega) (by omega)
  have hsum_m1 : (∑ j : Fin (n - 1), if j.val + 1 = i then (-1 : ℤ) else 0) = -1 := by
    rw [Finset.sum_eq_single ⟨i - 1, by omega⟩]
    · simp [show i - 1 + 1 = i by omega]
    · intro b _ hb
      have : b.val + 1 ≠ i := fun h0 => hb (Fin.ext (by dsimp only; omega))
      rw [if_neg this]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  by_cases hi2n : i + 2 < n
  · -- xSum g = xSum f, and xVec g < xVec f at coordinate i - 1!
    have hsum_p1 : (∑ j : Fin (n - 1), if j.val + 1 = i + 2 then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨i + 1, by omega⟩]
      · simp [show i + 1 + 1 = i + 2 by omega]
      · intro b _ hb
        have : b.val + 1 ≠ i + 2 := fun h0 => hb (Fin.ext (by dsimp only; omega))
        rw [if_neg this]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hsum_eq : xSum g = xSum f := by
      have hsplit : (∑ j : Fin (n - 1), (if j.val + 1 = i then (-1 : ℤ) else if j.val + 1 = i + 2 then 1 else 0)) =
          (∑ j : Fin (n - 1), if j.val + 1 = i then (-1 : ℤ) else 0) +
          (∑ j : Fin (n - 1), if j.val + 1 = i + 2 then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> omega
      rw [hsplit, hsum_m1, hsum_p1] at hsum_z; omega
    right
    refine ⟨hsum_eq, ?_⟩
    -- Prove lexNatLt (xVec g) (xVec f) from first mismatch at index i - 1!
    have hlex : ∀ (l₁ l₂ : List ℕ) (k : ℕ) (hlen : l₁.length = l₂.length) (hk : k < l₁.length),
        (∀ m (hm : m < k), l₁[m]'(by omega) = l₂[m]'(by omega)) →
        l₁[k]'hk < l₂[k]'(by omega) → lexNatLt l₁ l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro _ k _ hk; simp at hk
      | cons a as ih =>
        intro l₂ k hlen hk hpref hlt
        cases l₂ with
        | nil => simp at hlen
        | cons b bs =>
          cases k with
          | zero => exact Or.inl hlt
          | succ k' =>
            have hab : a = b := hpref 0 (Nat.zero_lt_succ k')
            exact Or.inr ⟨hab, ih bs k' (by simpa using hlen) (by simpa using hk)
              (fun m hm => by simpa using hpref (m + 1) (Nat.succ_lt_succ hm)) (by simpa using hlt)⟩
    refine hlex (xVec g) (xVec f) (i - 1) (by simp [xVec]) (by simp [xVec]; omega) ?_ ?_
    · intro m hm
      simp only [xVec, List.getElem_ofFn]
      have h := hmx (m + 1) (by omega) (by omega)
      have h1 : ¬ (m + 1 = i) := by omega
      have h2 : ¬ (m + 1 = i + 2) := by omega
      rw [if_neg h1, if_neg h2] at h; omega
    · simp only [xVec, List.getElem_ofFn, show i - 1 + 1 = i by omega]
      have h := hmx i (by omega) hi2
      simp at h; omega
  · -- i + 2 ≥ n: xSum g = xSum f - 1 < xSum f!
    left
    have hsum_0 : (∑ j : Fin (n - 1), (if j.val + 1 = i then (-1 : ℤ) else if j.val + 1 = i + 2 then 1 else 0)) = -1 := by
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hsum_m1
      have h2 : ¬ (j.val + 1 = i + 2) := by omega
      rw [if_neg h2]
    rw [hsum_0] at hsum_z; omega

lemma exists_modlex_max {n : ℕ} (S : Finset (ShiftedFlow n)) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ f ∈ S, ¬ modlexLt m f := by
  induction S using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm⟩ := ih hT
      by_cases hma : modlexLt m a
      · refine ⟨a, Finset.mem_insert_self _ _, fun f hf hlt => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hfT
        · exact modlexLt_irrefl _ hlt
        · exact hm f hfT (modlexLt_trans hma hlt)
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun f hf hlt => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hfT
        · exact hma hlt
        · exact hm f hfT hlt
    · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hT0
      exact ⟨a, Finset.mem_singleton_self a, fun f hf hlt => by
        rw [Finset.mem_singleton.mp hf] at hlt; exact modlexLt_irrefl a hlt⟩

lemma exists_modlex_min {n : ℕ} (S : Finset (ShiftedFlow n)) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ f ∈ S, ¬ modlexLt f m := by
  induction S using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm⟩ := ih hT
      by_cases ham : modlexLt a m
      · refine ⟨a, Finset.mem_insert_self _ _, fun f hf hlt => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hfT
        · exact modlexLt_irrefl _ hlt
        · exact hm f hfT (modlexLt_trans hlt ham)
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun f hf hlt => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hfT
        · exact ham hlt
        · exact hm f hfT hlt
    · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hT0
      exact ⟨a, Finset.mem_singleton_self a, fun f hf hlt => by
        rw [Finset.mem_singleton.mp hf] at hlt; exact modlexLt_irrefl a hlt⟩

lemma ValidPath.of_cons {n u v : ℕ} {e : Edge n} {s : List (Edge n)}
    (h : ValidPath (n := n) u v (e :: s)) : ValidPath (head e) v s := by
  cases h with
  | cons _ _ hh hs => exact hh ▸ hs

/-! ### `HypA_in`: minimal crossing + `π_b`-sandwich climb -/

lemma hypA_in_climb {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r' q₀ r_σx : Route n)
    {v₁ v₂ : ℕ} (hv1 : 2 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2n : v₂ < n)
    {a₁ P b₁ px py σ : List (Edge n)}
    (ha1 : ValidPath 1 (v₁ - 1) a₁) (hP : ValidPath v₁ v₂ P) (hb1 : ValidPath (v₂ + 1) n b₁)
    (hpx_vp : ValidPath 1 (v₁ - 1) px) (hpy_vp : ValidPath 1 (max 1 (v₁ - 2)) py)
    (hr'_eq : r'.val = a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b₁)
    (hryC : q₀ ∈ cliqueOf hn f) (hrxC : r_σx ∈ cliqueOf hn f)
    (hq0_σ : q₀.val = py ++ yEdge (v₁ - 2) (by omega) :: σ)
    (hrx_σ : r_σx.val = px ++ xEdge (v₁ - 1) (by omega) (by omega) :: σ) :
    ∀ k b, n - b = k → (hb1_le : v₂ ≤ b) → (hbn : b < n) →
      ∀ (Q s₀_rem a_b s_b : List (Edge n)),
        ValidPath v₁ b Q → ValidPath (min n (b + 2)) n s₀_rem →
        ValidPath 1 (max 1 (v₁ - 2)) a_b → ValidPath (min n (b + 2)) n s_b →
        σ = Q ++ yEdge b hbn :: s₀_rem →
        (∀ (a_q s_q : List (Edge n)), ValidPath 1 (max 1 (v₁ - 2)) a_q → ValidPath (min n (b + 2)) n s_q →
          ∃ b_q, ValidPath (min n (v₂ + 2)) n b_q ∧
            a_q ++ [yEdge (v₁ - 2) (by omega)] ++ Q ++ [yEdge b hbn] ++ s_q =
            a_q ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b_q) →
        (∃ qb ∈ cliqueOf hn f, qb.val = a_b ++ [yEdge (v₁ - 2) (by omega)] ++ Q ++ [yEdge b hbn] ++ s_b) →
        (∃ r₂ ∈ cliqueOf hn f, ∃ t₂, ValidPath (b + 1) n t₂ ∧
          r₂.val = a_b ++ [yEdge (v₁ - 2) (by omega)] ++ Q ++ [xEdge b (by omega) hbn] ++ t₂) →
        suffLe (yEdge b hbn :: s₀_rem) (yEdge b hbn :: s_b) →
        ∃ r_star ∈ R_in hn f, ¬ Coherent r' r_star := by
  have hcross_of_mem : ∀ (q : Route n) (a_q b_q : List (Edge n)),
      ValidPath 1 (max 1 (v₁ - 2)) a_q → ValidPath (min n (v₂ + 2)) n b_q →
      q.val = a_q ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b_q →
      ¬ Coherent r' q := fun q a_q b_q haq hbq hqeq =>
    not_coherent_of_crossesAt ⟨hv1, hv12, hv2n, a₁, a_q, P, b₁, b_q, ha1, haq, hP, hb1, hbq, hr'_eq, hqeq⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro b hbk hb1_le hbn Q s₀_rem a_b s_b hQ hs0 ha_b hs_b hσQ hP_pref ⟨qb, hqbC, hqb_eq⟩ ⟨r₂, hr2C, t₂, ht2, hr2_eq⟩ hsle
    unfold suffLe at hsle; rw [lexLeB_iff] at hsle
    rcases hsle with heq_k | hlt
    · have hs0_vp : ValidPath b n (yEdge b hbn :: s₀_rem) := .cons _ (by simp; omega) (by simp) hs0
      have hsb_vp : ValidPath b n (yEdge b hbn :: s_b) := .cons _ (by simp; omega) (by simp) hs_b
      have hseq := suffKey_inj hn (n - b) b rfl (by omega) (by omega) _ _ hs0_vp hsb_vp heq_k
      injection hseq with _ hsrem_eq
      subst hsrem_eq
      obtain ⟨b_q, hbq_vp, hqb_P⟩ := hP_pref a_b s₀_rem ha_b hs0
      refine ⟨qb, (mem_R_in_iff hn f qb).mpr ⟨hqbC, v₁, b, hv1, by omega, hbn, a_b, Q, s₀_rem, ha_b, hQ, hs0,
        hqb_eq,
        ⟨r_σx, hrxC, px, hpx_vp, by rw [hrx_σ, hσQ]; simp [List.append_assoc]⟩,
        ⟨r₂, hr2C, t₂, ht2, hr2_eq⟩⟩,
        hcross_of_mem qb a_b b_q ha_b hbq_vp (hqb_eq.trans hqb_P)⟩
    · have hs0_vp : ValidPath b n (yEdge b hbn :: s₀_rem) := .cons _ (by simp; omega) (by simp) hs0
      have hsb_vp : ValidPath b n (yEdge b hbn :: s_b) := .cons _ (by simp; omega) (by simp) hs_b
      obtain ⟨b', mid, t₀, t_b, hbb', hb'n, hmid, ht0, htb, hs0_eq, hsb_eq⟩ :=
        suffLt_extract hn (n - b) b rfl (by omega) (by omega) _ _ hs0_vp hsb_vp hlt
      have hb_lt_b' : b < b' := by
        by_contra hle
        have heq_b : b' = b := by omega
        subst heq_b
        have hmid0 : mid = [] := hmid.nil_of_eq hn
        subst hmid0
        simp only [List.nil_append, List.singleton_append] at hsb_eq
        injection hsb_eq with he
        have : isX (yEdge (n := n) b' hbn) = isX (xEdge (n := n) b' (by omega) hb'n) := congrArg isX he
        simp at this
      have hmid_ne : mid ≠ [] := by
        intro h0; have := ValidPath.eq_of_nil (h0 ▸ hmid); omega
      cases hmid_c : mid with
      | nil => exact absurd hmid_c hmid_ne
      | cons em mid' =>
        rw [hmid_c] at hs0_eq hsb_eq
        simp only [List.cons_append] at hs0_eq
        injection hs0_eq with hem hs0_rem_eq
        subst hem
        have hmid_vp' : ValidPath (min n (b + 2)) b' mid' := by
          simpa using (hmid_c ▸ hmid).of_cons
        obtain ⟨π', hπ'_vp, ⟨sy', hqy'_vp, hqy'C⟩, ⟨sx', hqx'_vp, hqx'C⟩, hπ'_max_y, hπ'_min_x⟩ :=
          exists_splitPrefix hn f (by omega) hb'n
        let q_y' : Route n := ⟨π' ++ yEdge b' hb'n :: sy', hqy'_vp⟩
        let q_x' : Route n := ⟨π' ++ xEdge b' (by omega) hb'n :: sx', hqx'_vp⟩
        let Q' := Q ++ yEdge b hbn :: mid'
        have hQ' : ValidPath v₁ b' Q' := hQ.append (hmid_c ▸ hmid)
        let p0' := py ++ [yEdge (v₁ - 2) (by omega)] ++ Q'
        let pb' := a_b ++ [yEdge (v₁ - 2) (by omega)] ++ Q'
        have hp0'_vp : ValidPath 1 b' p0' := (hpy_vp.snoc (by simp) (by simp; omega)).append hQ'
        have hpb'_vp : ValidPath 1 b' pb' := (ha_b.snoc (by simp) (by simp; omega)).append hQ'
        have hq0_b' : q₀.val = p0' ++ yEdge b' hb'n :: t₀ := by
          rw [hq0_σ, hσQ, hs0_rem_eq]; simp [p0', Q', List.append_assoc]
        have hqb_b' : qb.val = pb' ++ xEdge b' (by omega) hb'n :: t_b := by
          have hsb_rem_eq : s_b = mid' ++ [xEdge b' (by omega) hb'n] ++ t_b := by
            simp only [List.cons_append] at hsb_eq
            injection hsb_eq
          rw [hqb_eq, hsb_rem_eq]; simp [pb', Q', List.append_assoc]
        have hle1 : prefLe p0' π' := hπ'_max_y q₀ hryC p0' t₀ hq0_b' hp0'_vp
        have hle2 : prefLe π' pb' := hπ'_min_x qb hqbC pb' t_b hqb_b' hpb'_vp
        let N := yEdge (v₁ - 2) (by omega) :: Q'
        have hN_vp : ValidPath (max 1 (v₁ - 2)) b' N := .cons _ (by simp) (by simp; omega) hQ'
        have hp0'_N : p0' = py ++ N := by simp [p0', N, List.append_assoc]
        have hpb'_N : pb' = a_b ++ N := by simp [pb', N, List.append_assoc]
        have hs1 : lexLeB (prefKey N ++ prefKey py) (prefKey π') = true := by
          simpa [prefLe, hp0'_N, prefKey_append] using hle1
        have hs2 : lexLeB (prefKey π') (prefKey N ++ prefKey a_b) = true := by
          simpa [prefLe, hpb'_N, prefKey_append] using hle2
        obtain ⟨rest, hπ'_key, _, _⟩ := lexLeB_sandwich hs1 hs2
        obtain ⟨a_b', hπ'_eq_N, ha_b'⟩ :=
          validPath_suffix_of_prefKey_prefix hn N (max 1 (v₁ - 2)) b' hb'n hN_vp π' hπ'_vp rest hπ'_key
        have hπ'_eq : π' = a_b' ++ [yEdge (v₁ - 2) (by omega)] ++ Q' := by
          rw [hπ'_eq_N]; simp [N, List.append_assoc]
        have hσ_Q' : σ = Q' ++ yEdge b' hb'n :: t₀ := by
          rw [hσQ, hs0_rem_eq]; simp [Q', List.append_assoc]
        have hP_pref' : ∀ (a_q s_q : List (Edge n)), ValidPath 1 (max 1 (v₁ - 2)) a_q → ValidPath (min n (b' + 2)) n s_q →
            ∃ b_q, ValidPath (min n (v₂ + 2)) n b_q ∧
              a_q ++ [yEdge (v₁ - 2) (by omega)] ++ Q' ++ [yEdge b' hb'n] ++ s_q =
              a_q ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b_q := by
          intro a_q s_q haq hsq
          have hmid_full : ValidPath (min n (b + 2)) n (mid' ++ [yEdge b' hb'n] ++ s_q) :=
            (hmid_vp'.snoc (by simp; omega) (by simp)).append hsq
          obtain ⟨b_q, hbq_vp, heq_P⟩ := hP_pref a_q (mid' ++ [yEdge b' hb'n] ++ s_q) haq hmid_full
          exact ⟨b_q, hbq_vp, by simpa [Q', List.append_assoc] using heq_P⟩
        have hsx'_vp : ValidPath (b' + 1) n sx' := by
          simpa using (hqx'_vp.of_prefix_append hπ'_vp).of_cons
        have hsy'_vp : ValidPath (min n (b' + 2)) n sy' := by
          simpa using (hqy'_vp.of_prefix_append hπ'_vp).of_cons
        by_cases hp0'_eq : p0' = π'
        · obtain ⟨b_q, hbq_vp, hq0_P⟩ := hP_pref' py t₀ hpy_vp ht0
          refine ⟨q₀, (mem_R_in_iff hn f q₀).mpr ⟨hryC, v₁, b', hv1, by omega, hb'n, py, Q', t₀, hpy_vp, hQ', ht0,
            by rw [hq0_b']; simp [p0', List.append_assoc],
            ⟨r_σx, hrxC, px, hpx_vp, by rw [hrx_σ, hσ_Q']; simp [List.append_assoc]⟩,
            ⟨q_x', hqx'C, sx', hsx'_vp, by
              have : q_x'.val = π' ++ xEdge b' (by omega) hb'n :: sx' := rfl
              rw [this, ← hp0'_eq]; simp [p0', List.append_assoc]⟩⟩,
            hcross_of_mem q₀ py b_q hpy_vp hbq_vp (by rw [hq0_b']; simpa [p0', List.append_assoc] using hq0_P)⟩
        · have hlt' : prefLt p0' π' := by
            unfold prefLe at hle1; rw [lexLeB_iff] at hle1
            rcases hle1 with heq | hlt
            · exact absurd (prefKey_inj hn b' hb'n p0' π' hp0'_vp hπ'_vp heq) hp0'_eq
            · exact hlt
          have hsle' : suffLe (yEdge b' hb'n :: t₀) (yEdge b' hb'n :: sy') := by
            have hqy'_val : q_y'.val = π' ++ yEdge b' hb'n :: sy' := rfl
            have hcoh := cliqueOf_coherent hn f q₀ hryC q_y' hqy'C b' (by omega) hb'n
              p0' (yEdge b' hb'n :: t₀) π' (yEdge b' hb'n :: sy') hq0_b' hp0'_vp hqy'_val hπ'_vp
            rcases hcoh with ⟨_, h⟩ | ⟨hbad, _⟩
            · exact h
            · exfalso; unfold prefLe at hbad; unfold prefLt at hlt'; rw [lexLeB_iff] at hbad
              rcases hbad with h | h
              · rw [h] at hlt'; simp [lexLtB_irrefl] at hlt'
              · rw [lexLtB_asymm hlt'] at h; contradiction
          have hqy'_eq_full : q_y'.val = a_b' ++ [yEdge (v₁ - 2) (by omega)] ++ Q' ++ [yEdge b' hb'n] ++ sy' := by
            have : q_y'.val = π' ++ yEdge b' hb'n :: sy' := rfl
            rw [this, hπ'_eq]; simp [List.append_assoc]
          have hqx'_eq_full : q_x'.val = a_b' ++ [yEdge (v₁ - 2) (by omega)] ++ Q' ++ [xEdge b' (by omega) hb'n] ++ sx' := by
            have : q_x'.val = π' ++ xEdge b' (by omega) hb'n :: sx' := rfl
            rw [this, hπ'_eq]; simp [List.append_assoc]
          exact ih (n - b') (by omega) b' rfl (by omega) hb'n Q' t₀ a_b' sy' hQ' ht0 ha_b' hsy'_vp
            hσ_Q' hP_pref' ⟨q_y', hqy'C, hqy'_eq_full⟩ ⟨q_x', hqx'C, sx', hsx'_vp, hqx'_eq_full⟩ hsle'

lemma hypA_in {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r' : Route n)
    (hcr_ex : ∃ r ∈ cliqueOf hn f, ∃ v₁ v₂, CrossesAt r' r v₁ v₂) :
    ∃ r_star ∈ R_in hn f, ¬ Coherent r' r_star := by
  have hex_d : ∃ d, ∃ r ∈ cliqueOf hn f, ∃ v₁ v₂, v₂ - v₁ = d ∧ CrossesAt r' r v₁ v₂ := by
    obtain ⟨r, hr, v₁, v₂, hcr⟩ := hcr_ex
    exact ⟨v₂ - v₁, r, hr, v₁, v₂, rfl, hcr⟩
  let d := Nat.find hex_d
  have hd_spec : ∃ r ∈ cliqueOf hn f, ∃ v₁ v₂, v₂ - v₁ = d ∧ CrossesAt r' r v₁ v₂ :=
    Nat.find_spec hex_d
  have hd_min : ∀ d' < d, ¬ ∃ r ∈ cliqueOf hn f, ∃ v₁ v₂, v₂ - v₁ = d' ∧ CrossesAt r' r v₁ v₂ :=
    fun d' hd' => Nat.find_min hex_d hd'
  obtain ⟨r, hrC, v₁, v₂, hd_eq, hv1, hv12, hv2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, hb1, hb2, hr'_eq, hr_eq⟩ := hd_spec
  obtain ⟨σ, hσ_vp, ⟨px, hrx_vp, hrxC⟩, ⟨py, hry_vp, hryC⟩, _, hσ_min_y⟩ :=
    exists_mergeSuffix hn f hv1 (by omega)
  let r_σx : Route n := ⟨px ++ xEdge (v₁ - 1) (by omega) (by omega) :: σ, hrx_vp⟩
  let q₀ : Route n := ⟨py ++ yEdge (v₁ - 2) (by omega) :: σ, hry_vp⟩
  have hpx_vp : ValidPath 1 (v₁ - 1) px := by
    have heq1 : px ++ xEdge (v₁ - 1) (by omega) (by omega) :: σ =
        (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) ++ σ := by simp [List.append_assoc]
    have h1 : ValidPath 1 v₁ (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) :=
      (heq1 ▸ hrx_vp).of_append_suffix hσ_vp
    have h2 := h1.of_snoc.1; simpa [tail_xEdge] using h2
  have hpy_vp : ValidPath 1 (max 1 (v₁ - 2)) py := by
    have heq1 : py ++ yEdge (v₁ - 2) (by omega) :: σ =
        (py ++ [yEdge (v₁ - 2) (by omega)]) ++ σ := by simp [List.append_assoc]
    have h1 : ValidPath 1 v₁ (py ++ [yEdge (v₁ - 2) (by omega)]) :=
      (heq1 ▸ hry_vp).of_append_suffix hσ_vp
    have h2 := h1.of_snoc.1; simpa [tail_yEdge] using h2
  have hσ_starts : ∃ σ', ValidPath (min n (v₂ + 2)) n σ' ∧ σ = P ++ yEdge v₂ hv2n :: σ' := by
    let sr := P ++ yEdge v₂ hv2n :: b₂
    have hsr_vp : ValidPath v₁ n sr := hP.append (.cons _ (by simp; omega) (by simp) hb2)
    have hr_split : r.val = a₂ ++ yEdge (v₁ - 2) (by omega) :: sr := by
      rw [hr_eq]; simp [sr, List.append_assoc]
    have hle : suffLe σ sr := hσ_min_y r hrC a₂ sr hr_split hsr_vp
    unfold suffLe at hle; rw [lexLeB_iff] at hle
    rcases hle with heq_k | hlt
    · have hσ_eq : σ = sr := suffKey_inj hn (n - v₁) v₁ rfl hv1 (by omega) σ sr hσ_vp hsr_vp heq_k
      exact ⟨b₂, hb2, hσ_eq⟩
    · obtain ⟨w, mid, t₁, t₂, hv1w, hwn, hmid, ht1, ht2, hσ_eq, hsr_eq⟩ :=
        suffLt_extract hn (n - v₁) v₁ rfl hv1 (by omega) σ sr hσ_vp hsr_vp hlt
      by_cases hwv : w < v₂
      · exfalso
        have hsr_eq' : (mid ++ [xEdge w (by omega) hwn]) ++ t₂ = P ++ (yEdge v₂ hv2n :: b₂) := by
          simpa [sr, List.append_assoc] using hsr_eq.symm
        have hmidx : ValidPath v₁ (w + 1) (mid ++ [xEdge w (by omega) hwn]) := hmid.snoc (by simp) (by simp)
        have hP_split : ∃ rem, P = (mid ++ [xEdge w (by omega) hwn]) ++ rem ∧ ValidPath (w + 1) v₂ rem := by
          rcases List.append_eq_append_iff.mp hsr_eq' with ⟨rem, h1, _⟩ | ⟨rem, h1, _⟩
          · exact ⟨rem, h1, (h1 ▸ hP).of_prefix_append hmidx⟩
          · have hrem : ValidPath v₂ (w + 1) rem := (h1 ▸ hmidx).of_prefix_append hP
            have := hrem.le hn
            have heq_w : v₂ = w + 1 := by omega
            rw [heq_w] at hrem
            have hrem0 : rem = [] := hrem.nil_of_eq hn
            subst hrem0
            exact ⟨[], by simpa using h1.symm, heq_w ▸ .nil _⟩
        obtain ⟨rem, hP_eq, hrem_vp⟩ := hP_split
        have hb1' : ValidPath (w + 1) n (rem ++ [xEdge v₂ (by omega) hv2n] ++ b₁) :=
          (hrem_vp.snoc (by simp) (by simp)).append hb1
        have hcr_short : CrossesAt r' q₀ v₁ w :=
          ⟨hv1, hv1w, hwn, a₁, py, mid, rem ++ [xEdge v₂ (by omega) hv2n] ++ b₁, t₁,
            ha1, hpy_vp, hmid, hb1', ht1,
            by rw [hr'_eq, hP_eq]; simp [List.append_assoc],
            by change py ++ yEdge (v₁ - 2) (by omega) :: σ = _; rw [hσ_eq]; simp [List.append_assoc]⟩
        exact hd_min (w - v₁) (by omega) ⟨q₀, hryC, v₁, w, rfl, hcr_short⟩
      · by_cases hwv_eq : w = v₂
        · exfalso
          subst hwv_eq
          have hsr_eq' : mid ++ (xEdge w (by omega) hwn :: t₂) = P ++ (yEdge w hv2n :: b₂) := by
            simpa [sr, List.append_assoc] using hsr_eq.symm
          have hsx_vp : ValidPath w n (xEdge w (by omega) hwn :: t₂) := .cons _ (by simp) (by simp) ht2
          obtain ⟨_, hseq⟩ := ValidPath.split_unique hn hsr_eq' hmid hsx_vp hP
          injection hseq with he
          have : isX (xEdge (n := n) w (by omega) hwn) = isX (yEdge (n := n) w hv2n) := congrArg isX he
          simp at this
        · have hsr_eq' : P ++ (yEdge v₂ hv2n :: b₂) = mid ++ (xEdge w (by omega) hwn :: t₂) := by
            simpa [sr, List.append_assoc] using hsr_eq
          rcases List.append_eq_append_iff.mp hsr_eq' with ⟨M, hmid_eq, _⟩ | ⟨M, hP_eq, _⟩
          · cases M with
            | nil =>
              exfalso
              have hP_len : P = mid := by simpa using hmid_eq.symm
              subst hP_len
              have hsr_eq'' : P ++ (yEdge v₂ hv2n :: b₂) = P ++ (xEdge w (by omega) hwn :: t₂) := by
                simpa [List.append_assoc] using hsr_eq'
              have hsr_cancel := List.append_cancel_left hsr_eq''
              injection hsr_cancel with he
              have : isX (yEdge (n := n) v₂ hv2n) = isX (xEdge (n := n) w (by omega) hwn) := congrArg isX he
              simp at this
            | cons em M' =>
              have hsr_cancel : yEdge v₂ hv2n :: b₂ = em :: (M' ++ xEdge w (by omega) hwn :: t₂) := by
                have h1 : P ++ (yEdge v₂ hv2n :: b₂) = P ++ (em :: (M' ++ xEdge w (by omega) hwn :: t₂)) := by
                  simpa [hmid_eq, List.append_assoc] using hsr_eq'
                exact List.append_cancel_left h1
              injection hsr_cancel with hem _
              subst hem
              have hM'_vp : ValidPath (min n (v₂ + 2)) w M' := by
                simpa using ((hmid_eq ▸ hmid).of_prefix_append hP).of_cons
              have hσ_y : σ = P ++ yEdge v₂ hv2n :: (M' ++ [yEdge w hwn] ++ t₁) := by
                rw [hσ_eq, hmid_eq]; simp [List.append_assoc]
              exact ⟨M' ++ [yEdge w hwn] ++ t₁, (hM'_vp.snoc (by simp; omega) (by simp)).append ht1, hσ_y⟩
          · have hM : ValidPath w v₂ M := (hP_eq ▸ hP).of_prefix_append hmid
            have := hM.le hn; omega
  obtain ⟨σ', hσ'_vp, hσ_eq⟩ := hσ_starts
  obtain ⟨π, hπ_vp, ⟨sy, hqy_vp, hqyC⟩, ⟨sx, hqx_vp, hqxC⟩, hπ_max_y, _⟩ :=
    exists_splitPrefix hn f (by omega) hv2n
  let q_πy : Route n := ⟨π ++ yEdge v₂ hv2n :: sy, hqy_vp⟩
  let q_πx : Route n := ⟨π ++ xEdge v₂ (by omega) hv2n :: sx, hqx_vp⟩
  let p₀ := py ++ [yEdge (v₁ - 2) (by omega)] ++ P
  have hp0_vp : ValidPath 1 v₂ p₀ := (hpy_vp.snoc (by simp) (by simp; omega)).append hP
  have hq0_v2 : q₀.val = p₀ ++ yEdge v₂ hv2n :: σ' := by
    change py ++ yEdge (v₁ - 2) (by omega) :: σ = _; rw [hσ_eq]; simp [p₀, List.append_assoc]
  have hp0_le_π : prefLe p₀ π := hπ_max_y q₀ hryC p₀ σ' hq0_v2 hp0_vp
  have hsx_vp : ValidPath (v₂ + 1) n sx := by
    simpa using (hqx_vp.of_prefix_append hπ_vp).of_cons
  have hsy_vp : ValidPath (min n (v₂ + 2)) n sy := by
    simpa using (hqy_vp.of_prefix_append hπ_vp).of_cons
  by_cases hp0_eq_π : p₀ = π
  · refine ⟨q₀, (mem_R_in_iff hn f q₀).mpr ⟨hryC, v₁, v₂, hv1, hv12, hv2n, py, P, σ', hpy_vp, hP, hσ'_vp,
      by rw [hq0_v2]; simp [p₀, List.append_assoc],
      ⟨r_σx, hrxC, px, hpx_vp, by change px ++ xEdge (v₁ - 1) (by omega) (by omega) :: σ = _; rw [hσ_eq]; simp [List.append_assoc]⟩,
      ⟨q_πx, hqxC, sx, hsx_vp, by
        have : q_πx.val = π ++ xEdge v₂ (by omega) hv2n :: sx := rfl
        rw [this, ← hp0_eq_π]; simp [p₀, List.append_assoc]⟩⟩,
      not_coherent_of_crossesAt ⟨hv1, hv12, hv2n, a₁, py, P, b₁, σ', ha1, hpy_vp, hP, hb1, hσ'_vp,
        hr'_eq, by rw [hq0_v2]; simp [p₀, List.append_assoc]⟩⟩
  · have hp0_lt_π : prefLt p₀ π := by
      unfold prefLe at hp0_le_π; rw [lexLeB_iff] at hp0_le_π
      rcases hp0_le_π with heq | hlt
      · exact absurd (prefKey_inj hn v₂ hv2n p₀ π hp0_vp hπ_vp heq) hp0_eq_π
      · exact hlt
    have hπ_ends : ∃ a_π, ValidPath 1 (max 1 (v₁ - 2)) a_π ∧ π = a_π ++ [yEdge (v₁ - 2) (by omega)] ++ P := by
      obtain ⟨u, c₁, c₂, mid, hu2, huv2, hc1, hc2, hmid, hp0_u, hπ_u⟩ :=
        prefLt_extract hn v₂ hv2n p₀ π hp0_vp hπ_vp hp0_lt_π
      by_cases huv1 : v₁ < u
      · exfalso
        have hp0_u' : (py ++ [yEdge (v₁ - 2) (by omega)]) ++ P = c₁ ++ ([xEdge (u - 1) (by omega) (by omega)] ++ mid) := by
          simpa [p₀, List.append_assoc] using hp0_u
        have hpy_v1 : ValidPath 1 v₁ (py ++ [yEdge (v₁ - 2) (by omega)]) := hpy_vp.snoc (by simp) (by simp; omega)
        have hP_split : ∃ rem, P = rem ++ ([xEdge (u - 1) (by omega) (by omega)] ++ mid) ∧ ValidPath v₁ (u - 1) rem := by
          rcases List.append_eq_append_iff.mp hp0_u' with ⟨rem, hc1_eq, hP_eq⟩ | ⟨rem, hpy_eq, _⟩
          · exact ⟨rem, hP_eq, (hc1_eq ▸ hc1).of_prefix_append hpy_v1⟩
          · have hrem : ValidPath (u - 1) v₁ rem := (hpy_eq ▸ hpy_v1).of_prefix_append hc1
            have := hrem.le hn
            have heq_u : u - 1 = v₁ := by omega
            rw [heq_u] at hrem
            have hrem0 : rem = [] := hrem.nil_of_eq hn
            subst hrem0
            have hP_eq : P = [xEdge (u - 1) (by omega) (by omega)] ++ mid := by
              have h1 : (py ++ [yEdge (v₁ - 2) (by omega)]) ++ P =
                  (py ++ [yEdge (v₁ - 2) (by omega)]) ++ ([xEdge (u - 1) (by omega) (by omega)] ++ mid) := by
                simpa [show c₁ = py ++ [yEdge (v₁ - 2) (by omega)] by simpa using hpy_eq.symm] using hp0_u'
              exact List.append_cancel_left h1
            exact ⟨[], by simpa using hP_eq, heq_u ▸ .nil v₁⟩
        obtain ⟨rem, hP_eq, hrem_vp⟩ := hP_split
        have ha1' : ValidPath 1 (u - 1) (a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ rem) :=
          (ha1.snoc (by simp) (by simp; omega)).append hrem_vp
        have hcr_short : CrossesAt r' q_πy u v₂ :=
          ⟨hu2, huv2, hv2n, a₁ ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ rem, c₂, mid, b₁, sy,
            ha1', hc2, hmid, hb1, hsy_vp,
            by rw [hr'_eq, hP_eq]; simp [List.append_assoc],
            by change π ++ yEdge v₂ hv2n :: sy = _; rw [hπ_u]; simp [List.append_assoc]⟩
        exact hd_min (v₂ - u) (by omega) ⟨q_πy, hqyC, u, v₂, rfl, hcr_short⟩
      · by_cases huv1_eq : u = v₁
        · exfalso
          subst huv1_eq
          have h1 : (py ++ [yEdge (u - 2) (by omega)]) ++ P = (c₁ ++ [xEdge (u - 1) (by omega) (by omega)]) ++ mid := by
            simpa [p₀, List.append_assoc] using hp0_u
          have hpy_v1 : ValidPath 1 u (py ++ [yEdge (u - 2) (by omega)]) := hpy_vp.snoc (by simp) (by simp; omega)
          have hc1_v1 : ValidPath 1 u (c₁ ++ [xEdge (u - 1) (by omega) (by omega)]) := hc1.snoc (by simp) (by simp; omega)
          obtain ⟨hpeq, _⟩ := ValidPath.split_unique hn h1 hpy_v1 hP hc1_v1
          have hlast := congrArg (fun l => l.getLast?) hpeq
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, Option.some.injEq] at hlast
          have : isY (yEdge (n := n) (u - 2) (by omega)) = isY (xEdge (n := n) (u - 1) (by omega) (by omega)) :=
            congrArg isY hlast
          simp at this
        · have hp0_u' : (c₁ ++ [xEdge (u - 1) (by omega) (by omega)]) ++ mid = (py ++ [yEdge (v₁ - 2) (by omega)]) ++ P := by
            simpa [p₀, List.append_assoc] using hp0_u.symm
          have hc1_u : ValidPath 1 u (c₁ ++ [xEdge (u - 1) (by omega) (by omega)]) := hc1.snoc (by simp) (by simp; omega)
          have hpy_v1 : ValidPath 1 v₁ (py ++ [yEdge (v₁ - 2) (by omega)]) := hpy_vp.snoc (by simp) (by simp; omega)
          rcases List.append_eq_append_iff.mp hp0_u' with ⟨M, hpy_eq, hmid_eq⟩ | ⟨M, hc1_eq, _⟩
          · have hM : ValidPath u v₁ M := (hpy_eq ▸ hpy_v1).of_prefix_append hc1_u
            obtain ⟨M', em, hMeq, hM'_vp, _⟩ := hM.exists_last (by omega)
            have hlast := congrArg (fun l => l.getLast?) hpy_eq
            rw [hMeq, ← List.append_assoc,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton, List.getLast?_singleton] at hlast
            have hem : em = yEdge (v₁ - 2) (by omega) := Option.some.inj hlast.symm
            rw [hem] at hMeq hM'_vp
            have hM'_t : ValidPath u (max 1 (v₁ - 2)) M' := by simpa [tail_yEdge] using hM'_vp
            refine ⟨c₂ ++ [yEdge (u - 2) (by omega)] ++ M',
              (hc2.snoc (by simp) (by simp; omega)).append hM'_t, ?_⟩
            rw [hπ_u, hmid_eq, hMeq]; simp [List.append_assoc]
          · have hM : ValidPath v₁ u M := (hc1_eq ▸ hc1_u).of_prefix_append hpy_v1
            have := hM.le hn; omega
    obtain ⟨a_π, ha_π, hπ_eq⟩ := hπ_ends
    have hsy_le : suffLe (yEdge v₂ hv2n :: σ') (yEdge v₂ hv2n :: sy) := by
      have hqy_val : q_πy.val = π ++ yEdge v₂ hv2n :: sy := rfl
      have hcoh := cliqueOf_coherent hn f q₀ hryC q_πy hqyC v₂ (by omega) hv2n
        p₀ (yEdge v₂ hv2n :: σ') π (yEdge v₂ hv2n :: sy) hq0_v2 hp0_vp hqy_val hπ_vp
      rcases hcoh with ⟨_, h⟩ | ⟨hbad, _⟩
      · exact h
      · exfalso; unfold prefLe at hbad; unfold prefLt at hp0_lt_π; rw [lexLeB_iff] at hbad
        rcases hbad with h | h
        · rw [h] at hp0_lt_π; simp [lexLtB_irrefl] at hp0_lt_π
        · rw [lexLtB_asymm hp0_lt_π] at h; contradiction
    exact hypA_in_climb hn f r' q₀ r_σx hv1 hv12 hv2n ha1 hP hb1 hpx_vp hpy_vp hr'_eq hryC hrxC rfl rfl
      (n - v₂) v₂ rfl le_rfl hv2n P σ' a_π sy hP hσ'_vp ha_π hsy_vp hσ_eq
      (fun a_q s_q _ hsq => ⟨s_q, hsq, rfl⟩)
      ⟨q_πy, hqyC, by change π ++ yEdge v₂ hv2n :: sy = _; rw [hπ_eq]; simp [List.append_assoc]⟩
      ⟨q_πx, hqxC, sx, hsx_vp, by change π ++ xEdge v₂ (by omega) hv2n :: sx = _; rw [hπ_eq]; simp [List.append_assoc]⟩
      hsy_le

/-! ### `HypA_out`: exact dual of `HypA_in` -/

lemma hypA_out_climb {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r' q₀ r_σy : Route n)
    {v₁ v₂ : ℕ} (hv1 : 2 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2n : v₂ < n)
    {a₂ P b₂ px py σ : List (Edge n)}
    (ha2 : ValidPath 1 (max 1 (v₁ - 2)) a₂) (hP : ValidPath v₁ v₂ P) (hb2 : ValidPath (min n (v₂ + 2)) n b₂)
    (hpx_vp : ValidPath 1 (v₁ - 1) px) (hpy_vp : ValidPath 1 (max 1 (v₁ - 2)) py)
    (hr'_eq : r'.val = a₂ ++ [yEdge (v₁ - 2) (by omega)] ++ P ++ [yEdge v₂ hv2n] ++ b₂)
    (hrxC : q₀ ∈ cliqueOf hn f) (hryC : r_σy ∈ cliqueOf hn f)
    (hq0_σ : q₀.val = px ++ xEdge (v₁ - 1) (by omega) (by omega) :: σ)
    (hry_σ : r_σy.val = py ++ yEdge (v₁ - 2) (by omega) :: σ) :
    ∀ k b, n - b = k → (hb1_le : v₂ ≤ b) → (hbn : b < n) →
      ∀ (Q s₀_rem a_b s_b : List (Edge n)),
        ValidPath v₁ b Q → ValidPath (b + 1) n s₀_rem →
        ValidPath 1 (v₁ - 1) a_b → ValidPath (b + 1) n s_b →
        σ = Q ++ xEdge b (by omega) hbn :: s₀_rem →
        (∀ (a_q s_q : List (Edge n)), ValidPath 1 (v₁ - 1) a_q → ValidPath (b + 1) n s_q →
          ∃ b_q, ValidPath (v₂ + 1) n b_q ∧
            a_q ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ Q ++ [xEdge b (by omega) hbn] ++ s_q =
            a_q ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b_q) →
        (∃ qb ∈ cliqueOf hn f, qb.val = a_b ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ Q ++ [xEdge b (by omega) hbn] ++ s_b) →
        (∃ r₂ ∈ cliqueOf hn f, ∃ t₂, ValidPath (min n (b + 2)) n t₂ ∧
          r₂.val = a_b ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ Q ++ [yEdge b hbn] ++ t₂) →
        suffLe (xEdge b (by omega) hbn :: s_b) (xEdge b (by omega) hbn :: s₀_rem) →
        ∃ r_star ∈ R_out hn f, ¬ Coherent r' r_star := by
  have hcross_of_mem : ∀ (q : Route n) (a_q b_q : List (Edge n)),
      ValidPath 1 (v₁ - 1) a_q → ValidPath (v₂ + 1) n b_q →
      q.val = a_q ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b_q →
      ¬ Coherent r' q := fun q a_q b_q haq hbq hqeq h =>
    not_coherent_of_crossesAt ⟨hv1, hv12, hv2n, a_q, a₂, P, b_q, b₂, haq, ha2, hP, hbq, hb2, hqeq, hr'_eq⟩ (coherent_symm h)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro b hbk hb1_le hbn Q s₀_rem a_b s_b hQ hs0 ha_b hs_b hσQ hP_pref ⟨qb, hqbC, hqb_eq⟩ ⟨r₂, hr2C, t₂, ht2, hr2_eq⟩ hsle
    unfold suffLe at hsle; rw [lexLeB_iff] at hsle
    rcases hsle with heq_k | hlt
    · have hs0_vp : ValidPath b n (xEdge b (by omega) hbn :: s₀_rem) := .cons _ (by simp) (by simp) hs0
      have hsb_vp : ValidPath b n (xEdge b (by omega) hbn :: s_b) := .cons _ (by simp) (by simp) hs_b
      have hseq := suffKey_inj hn (n - b) b rfl (by omega) (by omega) _ _ hsb_vp hs0_vp heq_k
      injection hseq with _ hsrem_eq
      subst hsrem_eq
      obtain ⟨b_q, hbq_vp, hqb_P⟩ := hP_pref a_b s_b ha_b hs_b
      refine ⟨qb, (mem_R_out_iff hn f qb).mpr ⟨hqbC, v₁, b, hv1, by omega, hbn, a_b, Q, s_b, ha_b, hQ, hs_b,
        hqb_eq,
        ⟨r_σy, hryC, py, hpy_vp, by rw [hry_σ, hσQ]; simp [List.append_assoc]⟩,
        ⟨r₂, hr2C, t₂, ht2, hr2_eq⟩⟩,
        hcross_of_mem qb a_b b_q ha_b hbq_vp (hqb_eq.trans hqb_P)⟩
    · have hs0_vp : ValidPath b n (xEdge b (by omega) hbn :: s₀_rem) := .cons _ (by simp) (by simp) hs0
      have hsb_vp : ValidPath b n (xEdge b (by omega) hbn :: s_b) := .cons _ (by simp) (by simp) hs_b
      obtain ⟨b', mid, t_b, t₀, hbb', hb'n, hmid, htb, ht0, hsb_eq, hs0_eq⟩ :=
        suffLt_extract hn (n - b) b rfl (by omega) (by omega) _ _ hsb_vp hs0_vp hlt
      have hb_lt_b' : b < b' := by
        by_contra hle
        have heq_b : b' = b := by omega
        subst heq_b
        have hmid0 : mid = [] := hmid.nil_of_eq hn
        subst hmid0
        simp only [List.nil_append, List.singleton_append] at hsb_eq
        injection hsb_eq with he
        have : isX (xEdge (n := n) b' (by omega) hbn) = isX (yEdge (n := n) b' hb'n) := congrArg isX he
        simp at this
      have hmid_ne : mid ≠ [] := by
        intro h0; have := ValidPath.eq_of_nil (h0 ▸ hmid); omega
      cases hmid_c : mid with
      | nil => exact absurd hmid_c hmid_ne
      | cons em mid' =>
        rw [hmid_c] at hs0_eq hsb_eq
        simp only [List.cons_append] at hs0_eq
        injection hs0_eq with hem hs0_rem_eq
        subst hem
        have hmid_vp' : ValidPath (b + 1) b' mid' := by
          have h1 := (hmid_c ▸ hmid).of_cons
          rwa [head_xEdge] at h1
        obtain ⟨π', hπ'_vp, ⟨sy', hqy'_vp, hqy'C⟩, ⟨sx', hqx'_vp, hqx'C⟩, hπ'_max_y, hπ'_min_x⟩ :=
          exists_splitPrefix hn f (by omega) hb'n
        let q_y' : Route n := ⟨π' ++ yEdge b' hb'n :: sy', hqy'_vp⟩
        let q_x' : Route n := ⟨π' ++ xEdge b' (by omega) hb'n :: sx', hqx'_vp⟩
        let Q' := Q ++ xEdge b (by omega) hbn :: mid'
        have hQ' : ValidPath v₁ b' Q' := hQ.append (hmid_c ▸ hmid)
        let p0' := px ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ Q'
        let pb' := a_b ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ Q'
        have hp0'_vp : ValidPath 1 b' p0' := (hpx_vp.snoc (by simp) (by simp; omega)).append hQ'
        have hpb'_vp : ValidPath 1 b' pb' := (ha_b.snoc (by simp) (by simp; omega)).append hQ'
        have hq0_b' : q₀.val = p0' ++ xEdge b' (by omega) hb'n :: t₀ := by
          rw [hq0_σ, hσQ, hs0_rem_eq]; simp [p0', Q', List.append_assoc]
        have hqb_b' : qb.val = pb' ++ yEdge b' hb'n :: t_b := by
          have hsb_rem_eq : s_b = mid' ++ [yEdge b' hb'n] ++ t_b := by
            simp only [List.cons_append] at hsb_eq
            injection hsb_eq
          rw [hqb_eq, hsb_rem_eq]; simp [pb', Q', List.append_assoc]
        have hle1 : prefLe pb' π' := hπ'_max_y qb hqbC pb' t_b hqb_b' hpb'_vp
        have hle2 : prefLe π' p0' := hπ'_min_x q₀ hrxC p0' t₀ hq0_b' hp0'_vp
        let N := xEdge (v₁ - 1) (by omega) (by omega) :: Q'
        have hN_vp : ValidPath (v₁ - 1) b' N := .cons _ (by simp) (by simp; omega) hQ'
        have hpb'_N : pb' = a_b ++ N := by simp [pb', N, List.append_assoc]
        have hp0'_N : p0' = px ++ N := by simp [p0', N, List.append_assoc]
        have hs1 : lexLeB (prefKey N ++ prefKey a_b) (prefKey π') = true := by
          simpa [prefLe, hpb'_N, prefKey_append] using hle1
        have hs2 : lexLeB (prefKey π') (prefKey N ++ prefKey px) = true := by
          simpa [prefLe, hp0'_N, prefKey_append] using hle2
        obtain ⟨rest, hπ'_key, _, _⟩ := lexLeB_sandwich hs1 hs2
        obtain ⟨a_b', hπ'_eq_N, ha_b'⟩ :=
          validPath_suffix_of_prefKey_prefix hn N (v₁ - 1) b' hb'n hN_vp π' hπ'_vp rest hπ'_key
        have hπ'_eq : π' = a_b' ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ Q' := by
          rw [hπ'_eq_N]; simp [N, List.append_assoc]
        have hσ_Q' : σ = Q' ++ xEdge b' (by omega) hb'n :: t₀ := by
          rw [hσQ, hs0_rem_eq]; simp [Q', List.append_assoc]
        have hP_pref' : ∀ (a_q s_q : List (Edge n)), ValidPath 1 (v₁ - 1) a_q → ValidPath (b' + 1) n s_q →
            ∃ b_q, ValidPath (v₂ + 1) n b_q ∧
              a_q ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ Q' ++ [xEdge b' (by omega) hb'n] ++ s_q =
              a_q ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P ++ [xEdge v₂ (by omega) hv2n] ++ b_q := by
          intro a_q s_q haq hsq
          have hmid_full : ValidPath (b + 1) n (mid' ++ [xEdge b' (by omega) hb'n] ++ s_q) :=
            (hmid_vp'.snoc (by simp) (by simp)).append hsq
          obtain ⟨b_q, hbq_vp, heq_P⟩ := hP_pref a_q (mid' ++ [xEdge b' (by omega) hb'n] ++ s_q) haq hmid_full
          exact ⟨b_q, hbq_vp, by simpa [Q', List.append_assoc] using heq_P⟩
        have hsy'_vp : ValidPath (min n (b' + 2)) n sy' := by
          simpa using (hqy'_vp.of_prefix_append hπ'_vp).of_cons
        have hsx'_vp : ValidPath (b' + 1) n sx' := by
          simpa using (hqx'_vp.of_prefix_append hπ'_vp).of_cons
        by_cases hπ'_eq_p0' : π' = p0'
        · obtain ⟨b_q, hbq_vp, hq0_P⟩ := hP_pref' px t₀ hpx_vp ht0
          refine ⟨q₀, (mem_R_out_iff hn f q₀).mpr ⟨hrxC, v₁, b', hv1, by omega, hb'n, px, Q', t₀, hpx_vp, hQ', ht0,
            by rw [hq0_b']; simp [p0', List.append_assoc],
            ⟨r_σy, hryC, py, hpy_vp, by rw [hry_σ, hσ_Q']; simp [List.append_assoc]⟩,
            ⟨q_y', hqy'C, sy', hsy'_vp, by
              have : q_y'.val = π' ++ yEdge b' hb'n :: sy' := rfl
              rw [this, hπ'_eq_p0']; simp [p0', List.append_assoc]⟩⟩,
            hcross_of_mem q₀ px b_q hpx_vp hbq_vp (by rw [hq0_b']; simpa [p0', List.append_assoc] using hq0_P)⟩
        · have hlt' : prefLt π' p0' := by
            unfold prefLe at hle2; rw [lexLeB_iff] at hle2
            rcases hle2 with heq | hlt
            · exact absurd (prefKey_inj hn b' hb'n π' p0' hπ'_vp hp0'_vp heq) hπ'_eq_p0'
            · exact hlt
          have hsle' : suffLe (xEdge b' (by omega) hb'n :: sx') (xEdge b' (by omega) hb'n :: t₀) := by
            have hqx'_val : q_x'.val = π' ++ xEdge b' (by omega) hb'n :: sx' := rfl
            have hcoh := cliqueOf_coherent hn f q_x' hqx'C q₀ hrxC b' (by omega) hb'n
              π' (xEdge b' (by omega) hb'n :: sx') p0' (xEdge b' (by omega) hb'n :: t₀) hqx'_val hπ'_vp hq0_b' hp0'_vp
            rcases hcoh with ⟨_, h⟩ | ⟨hbad, _⟩
            · exact h
            · exfalso; unfold prefLe at hbad; unfold prefLt at hlt'; rw [lexLeB_iff] at hbad
              rcases hbad with h | h
              · rw [h] at hlt'; exact Bool.false_ne_true ((lexLtB_irrefl _).symm.trans hlt')
              · exact Bool.false_ne_true ((lexLtB_asymm hlt').symm.trans h)
          have hqx'_eq_full : q_x'.val = a_b' ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ Q' ++ [xEdge b' (by omega) hb'n] ++ sx' := by
            have : q_x'.val = π' ++ xEdge b' (by omega) hb'n :: sx' := rfl
            rw [this, hπ'_eq]; simp only [List.append_assoc, List.singleton_append]
          have hqy'_eq_full : q_y'.val = a_b' ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ Q' ++ [yEdge b' hb'n] ++ sy' := by
            have : q_y'.val = π' ++ yEdge b' hb'n :: sy' := rfl
            rw [this, hπ'_eq]; simp only [List.append_assoc, List.singleton_append]
          exact ih (n - b') (by omega) b' rfl (by omega) hb'n Q' t₀ a_b' sx' hQ' ht0 ha_b' hsx'_vp
            hσ_Q' hP_pref' ⟨q_x', hqx'C, hqx'_eq_full⟩ ⟨q_y', hqy'C, sy', hsy'_vp, hqy'_eq_full⟩ hsle'

lemma hypA_out {n : ℕ} (hn : 2 ≤ n) (f : ShiftedFlow n) (r' : Route n)
    (hcr_ex : ∃ r ∈ cliqueOf hn f, ∃ v₁ v₂, CrossesAt r r' v₁ v₂) :
    ∃ r_star ∈ R_out hn f, ¬ Coherent r' r_star := by
  have hex_d : ∃ d, ∃ r ∈ cliqueOf hn f, ∃ v₁ v₂, v₂ - v₁ = d ∧ CrossesAt r r' v₁ v₂ := by
    obtain ⟨r, hr, v₁, v₂, hcr⟩ := hcr_ex
    exact ⟨v₂ - v₁, r, hr, v₁, v₂, rfl, hcr⟩
  let d := Nat.find hex_d
  have hd_spec : ∃ r ∈ cliqueOf hn f, ∃ v₁ v₂, v₂ - v₁ = d ∧ CrossesAt r r' v₁ v₂ :=
    Nat.find_spec hex_d
  have hd_min : ∀ d' < d, ¬ ∃ r ∈ cliqueOf hn f, ∃ v₁ v₂, v₂ - v₁ = d' ∧ CrossesAt r r' v₁ v₂ :=
    fun d' hd' => Nat.find_min hex_d hd'
  obtain ⟨r, hrC, v₁, v₂, hd_eq, hv1, hv12, hv2n, a₁, a₂, P, b₁, b₂, ha1, ha2, hP, hb1, hb2, hr_eq, hr'_eq⟩ := hd_spec
  obtain ⟨σ, hσ_vp, ⟨px, hrx_vp, hrxC⟩, ⟨py, hry_vp, hryC⟩, hσ_max_x, _⟩ :=
    exists_mergeSuffix hn f hv1 (by omega)
  let q₀ : Route n := ⟨px ++ xEdge (v₁ - 1) (by omega) (by omega) :: σ, hrx_vp⟩
  let r_σy : Route n := ⟨py ++ yEdge (v₁ - 2) (by omega) :: σ, hry_vp⟩
  have hpx_vp : ValidPath 1 (v₁ - 1) px := by
    have heq1 : px ++ xEdge (v₁ - 1) (by omega) (by omega) :: σ =
        (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) ++ σ := by simp [List.append_assoc]
    have h1 : ValidPath 1 v₁ (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) :=
      (heq1 ▸ hrx_vp).of_append_suffix hσ_vp
    have h2 := h1.of_snoc.1; simpa [tail_xEdge] using h2
  have hpy_vp : ValidPath 1 (max 1 (v₁ - 2)) py := by
    have heq1 : py ++ yEdge (v₁ - 2) (by omega) :: σ =
        (py ++ [yEdge (v₁ - 2) (by omega)]) ++ σ := by simp [List.append_assoc]
    have h1 : ValidPath 1 v₁ (py ++ [yEdge (v₁ - 2) (by omega)]) :=
      (heq1 ▸ hry_vp).of_append_suffix hσ_vp
    have h2 := h1.of_snoc.1; simpa [tail_yEdge] using h2
  have hσ_starts : ∃ σ', ValidPath (v₂ + 1) n σ' ∧ σ = P ++ xEdge v₂ (by omega) hv2n :: σ' := by
    let sr := P ++ xEdge v₂ (by omega) hv2n :: b₁
    have hsr_vp : ValidPath v₁ n sr := hP.append (.cons _ (by simp) (by simp) hb1)
    have hr_split : r.val = a₁ ++ xEdge (v₁ - 1) (by omega) (by omega) :: sr := by
      rw [hr_eq]; simp [sr, List.append_assoc]
    have hle : suffLe sr σ := hσ_max_x r hrC a₁ sr hr_split hsr_vp
    unfold suffLe at hle; rw [lexLeB_iff] at hle
    rcases hle with heq_k | hlt
    · have hσ_eq : sr = σ := suffKey_inj hn (n - v₁) v₁ rfl hv1 (by omega) sr σ hsr_vp hσ_vp heq_k
      exact ⟨b₁, hb1, hσ_eq.symm⟩
    · obtain ⟨w, mid, t₁, t₂, hv1w, hwn, hmid, ht1, ht2, hsr_eq, hσ_eq⟩ :=
        suffLt_extract hn (n - v₁) v₁ rfl hv1 (by omega) sr σ hsr_vp hσ_vp hlt
      by_cases hwv : w < v₂
      · exfalso
        have hsr_eq' : (mid ++ [yEdge w hwn]) ++ t₁ = P ++ (xEdge v₂ (by omega) hv2n :: b₁) := by
          simpa [sr, List.append_assoc] using hsr_eq.symm
        have hmidy : ValidPath v₁ (min n (w + 2)) (mid ++ [yEdge w hwn]) := hmid.snoc (by simp; omega) (by simp)
        have hP_split : ∃ rem, P = (mid ++ [yEdge w hwn]) ++ rem ∧ ValidPath (min n (w + 2)) v₂ rem := by
          rcases List.append_eq_append_iff.mp hsr_eq' with ⟨rem, h1, _⟩ | ⟨rem, h1, _⟩
          · exact ⟨rem, h1, (h1 ▸ hP).of_prefix_append hmidy⟩
          · have hrem : ValidPath v₂ (min n (w + 2)) rem := (h1 ▸ hmidy).of_prefix_append hP
            have hrem0 : rem = [] := by
              by_cases heq_m : v₂ = min n (w + 2)
              · rw [heq_m] at hrem; exact hrem.nil_of_eq hn
              · have hne : rem ≠ [] := by intro h0; have := ValidPath.eq_of_nil (h0 ▸ hrem); omega
                have hy_in : yEdge w hwn ∈ rem := by
                  have hlast := congrArg (fun l => l.getLast?) h1
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
                      List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne] at hlast
                  rw [← Option.some.inj hlast.symm]; exact List.getLast_mem hne
                have := (hrem.mem_bounds hn hy_in).1; simp only [tail_yEdge] at this; omega
            subst hrem0
            have heq_m : v₂ = min n (w + 2) := ValidPath.eq_of_nil hrem
            exact ⟨[], by simpa using h1.symm, heq_m ▸ .nil v₂⟩
        obtain ⟨rem, hP_eq, hrem_vp⟩ := hP_split
        have hb2' : ValidPath (min n (w + 2)) n (rem ++ [yEdge v₂ hv2n] ++ b₂) :=
          (hrem_vp.snoc (by simp; omega) (by simp)).append hb2
        have hcr_short : CrossesAt q₀ r' v₁ w :=
          ⟨hv1, hv1w, hwn, px, a₂, mid, t₂, rem ++ [yEdge v₂ hv2n] ++ b₂,
            hpx_vp, ha2, hmid, ht2, hb2',
            by change px ++ xEdge (v₁ - 1) (by omega) (by omega) :: σ = _; rw [hσ_eq]; simp [List.append_assoc],
            by rw [hr'_eq, hP_eq]; simp [List.append_assoc]⟩
        exact hd_min (w - v₁) (by omega) ⟨q₀, hrxC, v₁, w, rfl, hcr_short⟩
      · by_cases hwv_eq : w = v₂
        · exfalso
          subst hwv_eq
          have hsr_eq' : mid ++ (yEdge w hwn :: t₁) = P ++ (xEdge w (by omega) hv2n :: b₁) := by
            simpa [sr, List.append_assoc] using hsr_eq.symm
          have hsy_vp : ValidPath w n (yEdge w hwn :: t₁) := .cons _ (by simp; omega) (by simp) ht1
          obtain ⟨_, hseq⟩ := ValidPath.split_unique hn hsr_eq' hmid hsy_vp hP
          injection hseq with he
          have : isX (yEdge (n := n) w hwn) = isX (xEdge (n := n) w (by omega) hv2n) := congrArg isX he
          simp at this
        · have hsr_eq' : P ++ (xEdge v₂ (by omega) hv2n :: b₁) = mid ++ (yEdge w hwn :: t₁) := by
            simpa [sr, List.append_assoc] using hsr_eq
          rcases List.append_eq_append_iff.mp hsr_eq' with ⟨M, hmid_eq, _⟩ | ⟨M, hP_eq, _⟩
          · cases M with
            | nil =>
              exfalso
              have hP_len : P = mid := by simpa using hmid_eq.symm
              subst hP_len
              have hsr_eq'' : P ++ (xEdge v₂ (by omega) hv2n :: b₁) = P ++ (yEdge w hwn :: t₁) := by
                simpa [List.append_assoc] using hsr_eq'
              have hsr_cancel := List.append_cancel_left hsr_eq''
              injection hsr_cancel with he
              have : isX (xEdge (n := n) v₂ (by omega) hv2n) = isX (yEdge (n := n) w hwn) := congrArg isX he
              simp at this
            | cons em M' =>
              have hsr_cancel : xEdge v₂ (by omega) hv2n :: b₁ = em :: (M' ++ yEdge w hwn :: t₁) := by
                have h1 : P ++ (xEdge v₂ (by omega) hv2n :: b₁) = P ++ (em :: (M' ++ yEdge w hwn :: t₁)) := by
                  simpa [hmid_eq, List.append_assoc] using hsr_eq'
                exact List.append_cancel_left h1
              injection hsr_cancel with hem _
              subst hem
              have hM'_vp : ValidPath (v₂ + 1) w M' := by
                have h1 := ((hmid_eq ▸ hmid).of_prefix_append hP).of_cons
                rwa [head_xEdge] at h1
              have hσ_x : σ = P ++ xEdge v₂ (by omega) hv2n :: (M' ++ [xEdge w (by omega) hwn] ++ t₂) := by
                rw [hσ_eq, hmid_eq]; simp [List.append_assoc]
              exact ⟨M' ++ [xEdge w (by omega) hwn] ++ t₂, (hM'_vp.snoc (by simp) (by simp)).append ht2, hσ_x⟩
          · have hM : ValidPath w v₂ M := (hP_eq ▸ hP).of_prefix_append hmid
            have := hM.le hn; omega
  obtain ⟨σ', hσ'_vp, hσ_eq⟩ := hσ_starts
  obtain ⟨π, hπ_vp, ⟨sy, hqy_vp, hqyC⟩, ⟨sx, hqx_vp, hqxC⟩, _, hπ_min_x⟩ :=
    exists_splitPrefix hn f (by omega) hv2n
  let q_πy : Route n := ⟨π ++ yEdge v₂ hv2n :: sy, hqy_vp⟩
  let q_πx : Route n := ⟨π ++ xEdge v₂ (by omega) hv2n :: sx, hqx_vp⟩
  let p₀ := px ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P
  have hp0_vp : ValidPath 1 v₂ p₀ := (hpx_vp.snoc (by simp) (by simp; omega)).append hP
  have hq0_v2 : q₀.val = p₀ ++ xEdge v₂ (by omega) hv2n :: σ' := by
    change px ++ xEdge (v₁ - 1) (by omega) (by omega) :: σ = _; rw [hσ_eq]; simp [p₀, List.append_assoc]
  have hπ_le_p0 : prefLe π p₀ := hπ_min_x q₀ hrxC p₀ σ' hq0_v2 hp0_vp
  have hsy_vp : ValidPath (min n (v₂ + 2)) n sy := by
    simpa using (hqy_vp.of_prefix_append hπ_vp).of_cons
  have hsx_vp : ValidPath (v₂ + 1) n sx := by
    simpa using (hqx_vp.of_prefix_append hπ_vp).of_cons
  by_cases hπ_eq_p0 : π = p₀
  · refine ⟨q₀, (mem_R_out_iff hn f q₀).mpr ⟨hrxC, v₁, v₂, hv1, hv12, hv2n, px, P, σ', hpx_vp, hP, hσ'_vp,
      by rw [hq0_v2]; simp [p₀, List.append_assoc],
      ⟨r_σy, hryC, py, hpy_vp, by change py ++ yEdge (v₁ - 2) (by omega) :: σ = _; rw [hσ_eq]; simp [List.append_assoc]⟩,
      ⟨q_πy, hqyC, sy, hsy_vp, by
        have : q_πy.val = π ++ yEdge v₂ hv2n :: sy := rfl
        rw [this, hπ_eq_p0]; simp [p₀, List.append_assoc]⟩⟩,
      fun h => not_coherent_of_crossesAt ⟨hv1, hv12, hv2n, px, a₂, P, σ', b₂, hpx_vp, ha2, hP, hσ'_vp, hb2,
        by rw [hq0_v2]; simp [p₀, List.append_assoc], hr'_eq⟩ (coherent_symm h)⟩
  · have hπ_lt_p0 : prefLt π p₀ := by
      unfold prefLe at hπ_le_p0; rw [lexLeB_iff] at hπ_le_p0
      rcases hπ_le_p0 with heq | hlt
      · exact absurd (prefKey_inj hn v₂ hv2n π p₀ hπ_vp hp0_vp heq) hπ_eq_p0
      · exact hlt
    have hπ_ends : ∃ a_π, ValidPath 1 (v₁ - 1) a_π ∧ π = a_π ++ [xEdge (v₁ - 1) (by omega) (by omega)] ++ P := by
      obtain ⟨u, c₁, c₂, mid, hu2, huv2, hc1, hc2, hmid, hπ_u, hp0_u⟩ :=
        prefLt_extract hn v₂ hv2n π p₀ hπ_vp hp0_vp hπ_lt_p0
      by_cases huv1 : v₁ < u
      · exfalso
        have hp0_u' : (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) ++ P = c₂ ++ ([yEdge (u - 2) (by omega)] ++ mid) := by
          simpa [p₀, List.append_assoc] using hp0_u
        have hpx_v1 : ValidPath 1 v₁ (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) := hpx_vp.snoc (by simp) (by simp; omega)
        have hP_split : ∃ rem, P = rem ++ ([yEdge (u - 2) (by omega)] ++ mid) ∧ ValidPath v₁ (max 1 (u - 2)) rem := by
          rcases List.append_eq_append_iff.mp hp0_u' with ⟨rem, hc2_eq, hP_eq⟩ | ⟨rem, hpx_eq, _⟩
          · exact ⟨rem, hP_eq, (hc2_eq ▸ hc2).of_prefix_append hpx_v1⟩
          · have hrem : ValidPath (max 1 (u - 2)) v₁ rem := (hpx_eq ▸ hpx_v1).of_prefix_append hc2
            have hrem0 : rem = [] := by
              by_cases heq_u : max 1 (u - 2) = v₁
              · rw [heq_u] at hrem; exact hrem.nil_of_eq hn
              · have hne : rem ≠ [] := by intro h0; have := ValidPath.eq_of_nil (h0 ▸ hrem); omega
                have h2 : rem ++ P = yEdge (u - 2) (by omega) :: mid := by
                  have h' : c₂ ++ (rem ++ P) = c₂ ++ (yEdge (u - 2) (by omega) :: mid) := by
                    simpa [hpx_eq, List.append_assoc] using hp0_u'
                  exact List.append_cancel_left h'
                cases hrem_c : rem with
                | nil => exact absurd hrem_c hne
                | cons er rem' =>
                  rw [hrem_c] at h2
                  injection h2 with her _
                  subst her
                  have hb := (hrem.mem_bounds hn (hrem_c ▸ List.mem_cons_self)).2
                  simp only [head_yEdge] at hb; omega
            subst hrem0
            have heq_u : max 1 (u - 2) = v₁ := ValidPath.eq_of_nil hrem
            have hP_eq : P = [yEdge (u - 2) (by omega)] ++ mid := by
              have h1 : (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) ++ P =
                  (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) ++ ([yEdge (u - 2) (by omega)] ++ mid) := by
                simpa [show c₂ = px ++ [xEdge (v₁ - 1) (by omega) (by omega)] by simpa using hpx_eq.symm] using hp0_u'
              exact List.append_cancel_left h1
            exact ⟨[], by simpa using hP_eq, heq_u ▸ .nil v₁⟩
        obtain ⟨rem, hP_eq, hrem_vp⟩ := hP_split
        have ha2' : ValidPath 1 (max 1 (u - 2)) (a₂ ++ [yEdge (v₁ - 2) (by omega)] ++ rem) :=
          (ha2.snoc (by simp) (by simp; omega)).append hrem_vp
        have hcr_short : CrossesAt q_πx r' u v₂ :=
          ⟨hu2, huv2, hv2n, c₁, a₂ ++ [yEdge (v₁ - 2) (by omega)] ++ rem, mid, sx, b₂,
            hc1, ha2', hmid, hsx_vp, hb2,
            by change π ++ xEdge v₂ (by omega) hv2n :: sx = _; rw [hπ_u]; simp [List.append_assoc],
            by rw [hr'_eq, hP_eq]; simp [List.append_assoc]⟩
        exact hd_min (v₂ - u) (by omega) ⟨q_πx, hqxC, u, v₂, rfl, hcr_short⟩
      · by_cases huv1_eq : u = v₁
        · exfalso
          subst huv1_eq
          have h1 : (px ++ [xEdge (u - 1) (by omega) (by omega)]) ++ P = (c₂ ++ [yEdge (u - 2) (by omega)]) ++ mid := by
            simpa [p₀, List.append_assoc] using hp0_u
          have hpx_v1 : ValidPath 1 u (px ++ [xEdge (u - 1) (by omega) (by omega)]) := hpx_vp.snoc (by simp) (by simp; omega)
          have hc2_v1 : ValidPath 1 u (c₂ ++ [yEdge (u - 2) (by omega)]) := hc2.snoc (by simp) (by simp; omega)
          obtain ⟨hpeq, _⟩ := ValidPath.split_unique hn h1 hpx_v1 hP hc2_v1
          have hlast := congrArg (fun l => l.getLast?) hpeq
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, Option.some.injEq] at hlast
          have : isY (xEdge (n := n) (u - 1) (by omega) (by omega)) = isY (yEdge (n := n) (u - 2) (by omega)) :=
            congrArg isY hlast
          simp at this
        · have hp0_u' : (c₂ ++ [yEdge (u - 2) (by omega)]) ++ mid = (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) ++ P := by
            simpa [p₀, List.append_assoc] using hp0_u.symm
          have hc2_u : ValidPath 1 u (c₂ ++ [yEdge (u - 2) (by omega)]) := hc2.snoc (by simp) (by simp; omega)
          have hpx_v1 : ValidPath 1 v₁ (px ++ [xEdge (v₁ - 1) (by omega) (by omega)]) := hpx_vp.snoc (by simp) (by simp; omega)
          rcases List.append_eq_append_iff.mp hp0_u' with ⟨M, hpx_eq, hmid_eq⟩ | ⟨M, hc2_eq, _⟩
          · have hM : ValidPath u v₁ M := (hpx_eq ▸ hpx_v1).of_prefix_append hc2_u
            obtain ⟨M', em, hMeq, hM'_vp, _⟩ := hM.exists_last (by omega)
            have hlast := congrArg (fun l => l.getLast?) hpx_eq
            rw [hMeq, ← List.append_assoc,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton, List.getLast?_singleton] at hlast
            have hem : em = xEdge (v₁ - 1) (by omega) (by omega) := Option.some.inj hlast.symm
            rw [hem] at hMeq hM'_vp
            have hM'_t : ValidPath u (v₁ - 1) M' := by simpa [tail_xEdge] using hM'_vp
            refine ⟨c₁ ++ [xEdge (u - 1) (by omega) (by omega)] ++ M',
              (hc1.snoc (by simp) (by simp; omega)).append hM'_t, ?_⟩
            rw [hπ_u, hmid_eq, hMeq]; simp [List.append_assoc]
          · have hM : ValidPath v₁ u M := (hc2_eq ▸ hc2_u).of_prefix_append hpx_v1
            have := hM.le hn; omega
    obtain ⟨a_π, ha_π, hπ_eq⟩ := hπ_ends
    have hsx_le : suffLe (xEdge v₂ (by omega) hv2n :: sx) (xEdge v₂ (by omega) hv2n :: σ') := by
      have hqx_val : q_πx.val = π ++ xEdge v₂ (by omega) hv2n :: sx := rfl
      have hcoh := cliqueOf_coherent hn f q_πx hqxC q₀ hrxC v₂ (by omega) hv2n
        π (xEdge v₂ (by omega) hv2n :: sx) p₀ (xEdge v₂ (by omega) hv2n :: σ') hqx_val hπ_vp hq0_v2 hp0_vp
      rcases hcoh with ⟨_, h⟩ | ⟨hbad, _⟩
      · exact h
      · exfalso; unfold prefLe at hbad; unfold prefLt at hπ_lt_p0; rw [lexLeB_iff] at hbad
        rcases hbad with h | h
        · rw [h] at hπ_lt_p0; simp [lexLtB_irrefl] at hπ_lt_p0
        · rw [lexLtB_asymm hπ_lt_p0] at h; contradiction
    exact hypA_out_climb hn f r' q₀ r_σy hv1 hv12 hv2n ha2 hP hb2 hpx_vp hpy_vp hr'_eq hrxC hryC rfl rfl
      (n - v₂) v₂ rfl le_rfl hv2n P σ' a_π sx hP hσ'_vp ha_π hsx_vp hσ_eq
      (fun a_q s_q _ hsq => ⟨s_q, hsq, rfl⟩)
      ⟨q_πx, hqxC, by change π ++ xEdge v₂ (by omega) hv2n :: sx = _; rw [hπ_eq]; simp [List.append_assoc]⟩
      ⟨q_πy, hqyC, sy, hsy_vp, by change π ++ yEdge v₂ hv2n :: sy = _; rw [hπ_eq]; simp [List.append_assoc]⟩
      hsx_le

/-! ### Unique half-open simplex partition for `R_in` and `R_out` -/

theorem existsUnique_halfOpen_in {n : ℕ} (hn : 2 ≤ n) (S : Finset (Route n))
    (hS : ∀ r₁ ∈ S, ∀ r₂ ∈ S, Coherent r₁ r₂) :
    ∃! f : ShiftedFlow n, R_in hn f ⊆ S ∧ S ⊆ cliqueOf hn f := by
  have : Finite (ShiftedFlow n) := finiteShiftedFlow hn
  let _ : Fintype (ShiftedFlow n) := Fintype.ofFinite (ShiftedFlow n)
  let FS : Finset (ShiftedFlow n) := Finset.univ.filter fun f => S ⊆ cliqueOf hn f
  have hFS_ne : FS.Nonempty := by
    obtain ⟨f, hf⟩ := exists_cliqueOf_subset hn S hS
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
  obtain ⟨f, hf_mem, hf_max⟩ := exists_modlex_max FS hFS_ne
  have hf_sub : S ⊆ cliqueOf hn f := (Finset.mem_filter.mp hf_mem).2
  have hf_R : R_in hn f ⊆ S := by
    intro r hr
    by_contra hrS
    obtain ⟨f', r_out, hpt, _, _, _, her⟩ := inR_in_imp_exists_pointsTo hn ((mem_R_in_iff hn f r).mp hr)
    have hS_f' : S ⊆ cliqueOf hn f' := by
      intro q hq
      have hq_ne : q ≠ r := fun h => hrS (h ▸ hq)
      exact Finset.mem_of_mem_erase (her ▸ Finset.mem_erase.mpr ⟨hq_ne, hf_sub hq⟩)
    have hf'_mem : f' ∈ FS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_f'⟩
    exact hf_max f' hf'_mem (modlexLt_of_pointsTo hn hpt)
  refine ⟨f, ⟨hf_R, hf_sub⟩, fun g ⟨hg_R, hg_sub⟩ => ?_⟩
  by_contra hgf
  have hneq : cliqueOf hn g ≠ cliqueOf hn f := fun h => hgf (cliqueOf_injective hn h)
  have hex_rg : ∃ r_g ∈ cliqueOf hn g, r_g ∉ cliqueOf hn f := by
    by_contra hall
    push Not at hall
    exact hneq (Finset.eq_of_subset_of_card_le hall (by rw [cliqueOf_card hn g, cliqueOf_card hn f]))
  obtain ⟨r_g, hrg_C, hrg_nf⟩ := hex_rg
  have hex_qf : ∃ q_f ∈ cliqueOf hn f, ¬ Coherent r_g q_f := by
    by_contra hall
    push Not at hall
    exact hrg_nf (cliqueOf_maximal hn f r_g hall)
  obtain ⟨q_f, hqf_C, hnc⟩ := hex_qf
  obtain ⟨v₁, v₂, hcr | hcr⟩ := crossesAt_of_not_coherent hn hnc
  · obtain ⟨r_star, hr_star, hnc'⟩ := hypA_in hn f r_g ⟨q_f, hqf_C, v₁, v₂, hcr⟩
    exact hnc' (cliqueOf_coherent hn g r_g hrg_C r_star (hg_sub (hf_R hr_star)))
  · obtain ⟨r_star, hr_star, hnc'⟩ := hypA_in hn g q_f ⟨r_g, hrg_C, v₁, v₂, hcr⟩
    exact hnc' (cliqueOf_coherent hn f q_f hqf_C r_star (hf_sub (hg_R hr_star)))

theorem existsUnique_halfOpen_out {n : ℕ} (hn : 2 ≤ n) (S : Finset (Route n))
    (hS : ∀ r₁ ∈ S, ∀ r₂ ∈ S, Coherent r₁ r₂) :
    ∃! f : ShiftedFlow n, R_out hn f ⊆ S ∧ S ⊆ cliqueOf hn f := by
  have : Finite (ShiftedFlow n) := finiteShiftedFlow hn
  let _ : Fintype (ShiftedFlow n) := Fintype.ofFinite (ShiftedFlow n)
  let FS : Finset (ShiftedFlow n) := Finset.univ.filter fun f => S ⊆ cliqueOf hn f
  have hFS_ne : FS.Nonempty := by
    obtain ⟨f, hf⟩ := exists_cliqueOf_subset hn S hS
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
  obtain ⟨f, hf_mem, hf_min⟩ := exists_modlex_min FS hFS_ne
  have hf_sub : S ⊆ cliqueOf hn f := (Finset.mem_filter.mp hf_mem).2
  have hf_R : R_out hn f ⊆ S := by
    intro r hr
    by_contra hrS
    obtain ⟨g, r_in, hpt, _, _, _, her⟩ := inR_out_imp_exists_pointsTo hn ((mem_R_out_iff hn f r).mp hr)
    have hS_g : S ⊆ cliqueOf hn g := by
      intro q hq
      have hq_ne : q ≠ r := fun h => hrS (h ▸ hq)
      exact Finset.mem_of_mem_erase (her.symm ▸ Finset.mem_erase.mpr ⟨hq_ne, hf_sub hq⟩)
    have hg_mem : g ∈ FS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_g⟩
    exact hf_min g hg_mem (modlexLt_of_pointsTo hn hpt)
  refine ⟨f, ⟨hf_R, hf_sub⟩, fun g ⟨hg_R, hg_sub⟩ => ?_⟩
  by_contra hgf
  have hneq : cliqueOf hn g ≠ cliqueOf hn f := fun h => hgf (cliqueOf_injective hn h)
  have hex_rg : ∃ r_g ∈ cliqueOf hn g, r_g ∉ cliqueOf hn f := by
    by_contra hall
    push Not at hall
    exact hneq (Finset.eq_of_subset_of_card_le hall (by rw [cliqueOf_card hn g, cliqueOf_card hn f]))
  obtain ⟨r_g, hrg_C, hrg_nf⟩ := hex_rg
  have hex_qf : ∃ q_f ∈ cliqueOf hn f, ¬ Coherent r_g q_f := by
    by_contra hall
    push Not at hall
    exact hrg_nf (cliqueOf_maximal hn f r_g hall)
  obtain ⟨q_f, hqf_C, hnc⟩ := hex_qf
  obtain ⟨v₁, v₂, hcr | hcr⟩ := crossesAt_of_not_coherent hn hnc
  · obtain ⟨r_star, hr_star, hnc'⟩ := hypA_out hn g q_f ⟨r_g, hrg_C, v₁, v₂, hcr⟩
    exact hnc' (cliqueOf_coherent hn f q_f hqf_C r_star (hf_sub (hg_R hr_star)))
  · obtain ⟨r_star, hr_star, hnc'⟩ := hypA_out hn f r_g ⟨q_f, hqf_C, v₁, v₂, hcr⟩
    exact hnc' (cliqueOf_coherent hn g r_g hrg_C r_star (hg_sub (hf_R hr_star)))

/-! ### Stars-and-bars cardinality and Pascal's-rule power series identity -/

lemma sum_choose_add (n : ℕ) : ∀ m : ℕ,
    (∑ j ∈ Finset.range (m + 1), Nat.choose (j + n) n) = Nat.choose (m + n + 1) (n + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + n + 1 = (m + n + 1) + 1 by omega]
    have h := Nat.choose_succ_succ (m + n + 1) n
    simp only [Nat.succ_eq_add_one] at h
    rw [show m + 1 + n = m + n + 1 by omega]
    omega

lemma card_fin_sum_eq : ∀ (n m : ℕ),
    Nat.card { w : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), w i = m } = Nat.choose (m + n) n := by
  intro n
  induction n with
  | zero =>
    intro m
    let e : { w : Fin 1 → ℕ // ∑ i : Fin 1, w i = m } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => m, by simp⟩
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext; funext i
          have hi : i = 0 := Fin.ext (by omega)
          subst hi; simpa using hw.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]; simp
  | succ n ih =>
    intro m
    let e : { w : Fin (n + 2) → ℕ // ∑ i : Fin (n + 2), w i = m } ≃
        Σ a : Fin (m + 1), { w' : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), w' i = m - a.val } :=
      { toFun := fun ⟨w, hw⟩ =>
          have h0 : w 0 ≤ m := by
            have hs := Fin.sum_univ_succ w; rw [hw] at hs; omega
          ⟨⟨w 0, by omega⟩, ⟨fun i => w i.succ, by
            have hs := Fin.sum_univ_succ w; rw [hw] at hs; dsimp only; omega⟩⟩
        invFun := fun ⟨a, ⟨w', hw'⟩⟩ =>
          ⟨Fin.cons a.val w', by
            rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hw']
            have := a.isLt; omega⟩
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext; funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun ⟨a, ⟨w', hw'⟩⟩ => by
          apply Sigma.ext
          · apply Fin.ext; simp
          · apply heq_of_eq; apply Subtype.ext; funext i; simp }
    have : ∀ a : Fin (m + 1),
        Finite { w' : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), w' i = m - a.val } := by
      intro a
      exact Finite.of_injective
        (fun w => fun i : Fin (n + 1) => (⟨w.val i, by
          have hle : w.val i ≤ ∑ j : Fin (n + 1), w.val j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have := w.prop; omega⟩ : Fin (m - a.val + 1)))
        (fun w₁ w₂ h => by
          apply Subtype.ext; funext i
          exact congrArg Fin.val (congrFun h i))
    rw [Nat.card_congr e, Nat.card_sigma]
    have hsum : (∑ a : Fin (m + 1), Nat.card { w' : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), w' i = m - a.val }) =
        ∑ a : Fin (m + 1), Nat.choose (m - a.val + n) n := by
      refine Finset.sum_congr rfl fun a _ => ih (m - a.val)
    rw [hsum, Fin.sum_univ_eq_sum_range (fun a => Nat.choose (m - a + n) n) (m + 1)]
    have hrev : (∑ a ∈ Finset.range (m + 1), Nat.choose (m - a + n) n) =
        ∑ j ∈ Finset.range (m + 1), Nat.choose (j + n) n := by
      refine Finset.sum_nbij (fun a => m - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
        dsimp only at heq; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨m - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro a _; rfl
    rw [hrev, sum_choose_add n m]
    rw [show m + n + 1 = m + (n + 1) by omega]

/-! ### Half-open simplex partition of `CohMulti n t` -/

noncomputable def R_of {n : ℕ} (hn : 2 ≤ n) (b : Bool) (f : ShiftedFlow n) : Finset (Route n) :=
  if b then R_out hn f else R_in hn f

lemma R_of_subset {n : ℕ} (hn : 2 ≤ n) (b : Bool) (f : ShiftedFlow n) :
    R_of hn b f ⊆ cliqueOf hn f := by
  cases b
  · exact R_in_subset hn f
  · exact R_out_subset hn f

lemma stepCount_eq_R_of_card {n : ℕ} (hn : 2 ≤ n) (b : Bool) (f : ShiftedFlow n) :
    stepCount f b = (R_of hn b f).card := by
  cases b
  · exact stepCount_false_eq_R_in_card hn f
  · exact stepCount_true_eq_R_out_card hn f

lemma existsUnique_halfOpen {n : ℕ} (hn : 2 ≤ n) (b : Bool) (S : Finset (Route n))
    (hS : ∀ r₁ ∈ S, ∀ r₂ ∈ S, Coherent r₁ r₂) :
    ∃! f : ShiftedFlow n, R_of hn b f ⊆ S ∧ S ⊆ cliqueOf hn f := by
  cases b
  · exact existsUnique_halfOpen_in hn S hS
  · exact existsUnique_halfOpen_out hn S hS

lemma card_simplex_weights {n : ℕ} (hn : 2 ≤ n) (b : Bool) (f : ShiftedFlow n) (t : ℕ) :
    Nat.card { w : cliqueOf hn f → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R_of hn b f → 1 ≤ w r } =
      if stepCount f b ≤ t then Nat.choose (t - stepCount f b + n) n else 0 := by
  rw [stepCount_eq_R_of_card hn b f]
  set R := R_of hn b f
  set C := cliqueOf hn f
  have hRC : R ⊆ C := R_of_subset hn b f
  have hsum_ind : (∑ r : C, if r.val ∈ R then (1 : ℕ) else 0) = R.card := by
    rw [Finset.sum_coe_sort C (fun r => if r ∈ R then (1 : ℕ) else 0)]
    rw [← Finset.sum_filter]
    have hfilt : C.filter (fun r => r ∈ R) = R := by
      ext r; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hRC h
    rw [hfilt]; simp
  by_cases hle : R.card ≤ t
  · rw [if_pos hle]
    let e_shift : { w : C → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R → 1 ≤ w r } ≃
        { w' : C → ℕ // ∑ r, w' r = t - R.card } :=
      { toFun := fun ⟨w, hsum, hpos⟩ =>
          ⟨fun r => w r - if r.val ∈ R then 1 else 0, by
            have hadd : (∑ r : C, (w r - if r.val ∈ R then 1 else 0)) +
                (∑ r : C, if r.val ∈ R then 1 else 0) = ∑ r : C, w r := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : r.val ∈ R
              · simp [hr]; have := hpos r hr; omega
              · simp [hr]
            rw [hsum_ind, hsum] at hadd; dsimp only; omega⟩
        invFun := fun ⟨w', hsum'⟩ =>
          ⟨fun r => w' r + if r.val ∈ R then 1 else 0,
            by rw [Finset.sum_add_distrib, hsum', hsum_ind]; omega,
            fun r hr => by simp [hr]⟩
        left_inv := fun ⟨w, _, hpos⟩ => by
          apply Subtype.ext; funext r
          by_cases hr : r.val ∈ R
          · simp [hr]; have := hpos r hr; omega
          · simp [hr]
        right_inv := fun ⟨w', _⟩ => by
          apply Subtype.ext; funext r
          by_cases hr : r.val ∈ R <;> simp [hr] }
    let eC : C ≃ Fin (n + 1) := C.equivFinOfCardEq (cliqueOf_card hn f)
    let e_fin : { w' : C → ℕ // ∑ r, w' r = t - R.card } ≃
        { w' : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), w' i = t - R.card } :=
      { toFun := fun ⟨w', hw'⟩ =>
          ⟨fun i => w' (eC.symm i), by
            rw [← hw']
            exact Equiv.sum_comp eC.symm w'⟩
        invFun := fun ⟨w', hw'⟩ =>
          ⟨fun r => w' (eC r), by
            rw [← hw']
            exact Equiv.sum_comp eC w'⟩
        left_inv := fun ⟨w', _⟩ => by apply Subtype.ext; funext r; simp
        right_inv := fun ⟨w', _⟩ => by apply Subtype.ext; funext i; simp }
    rw [Nat.card_congr (e_shift.trans e_fin), card_fin_sum_eq]
  · rw [if_neg hle]
    have hemp : IsEmpty { w : C → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R → 1 ≤ w r } := by
      refine ⟨fun ⟨w, hsum, hpos⟩ => ?_⟩
      have hge : R.card ≤ t := by
        rw [← hsum_ind, ← hsum]
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hr : r.val ∈ R
        · simp [hr, hpos r hr]
        · simp [hr]
      exact hle hge
    let _ : Fintype { w : C → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R → 1 ≤ w r } := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

lemma multiset_card_sum {α ι : Type*} (s : Finset ι) (g : ι → Multiset α) :
    (∑ i ∈ s, g i).card = ∑ i ∈ s, (g i).card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

lemma card_unitFlow_eq_sum {n : ℕ} (hn : 2 ≤ n) (b : Bool) (t : ℕ) :
    Nat.card (Flow n (unitSupply n t)) =
      ∑ k ∈ Finset.range (t + 1),
        Nat.card { f : ShiftedFlow n // stepCount f b = k } * Nat.choose (t - k + n) n := by
  have : Finite (ShiftedFlow n) := finiteShiftedFlow hn
  let _ : Fintype (ShiftedFlow n) := Fintype.ofFinite (ShiftedFlow n)
  have huniq_f : ∀ M : CohMulti n t,
      ∃! f : ShiftedFlow n, R_of hn b f ⊆ M.val.toFinset ∧ M.val.toFinset ⊆ cliqueOf hn f := by
    intro M
    refine existsUnique_halfOpen hn b M.val.toFinset fun r₁ h1 r₂ h2 => ?_
    exact M.prop.2 r₁ (Multiset.mem_toFinset.mp h1) r₂ (Multiset.mem_toFinset.mp h2)
  have hbuild_count : ∀ (f : ShiftedFlow n) (w : cliqueOf hn f → ℕ) (q : Route n),
      (∑ r : cliqueOf hn f, Multiset.replicate (w r) r.val).count q =
        if h : q ∈ cliqueOf hn f then w ⟨q, h⟩ else 0 := by
    intro f w q
    rw [Multiset.count_sum']
    by_cases hq : q ∈ cliqueOf hn f
    · rw [dif_pos hq, Finset.sum_eq_single ⟨q, hq⟩]
      · simp
      · intro r _ hr
        have hne : r.val ≠ q := fun h => hr (Subtype.ext h)
        simp [Multiset.count_replicate, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hq]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : r.val ≠ q := fun h => hq (h ▸ r.prop)
      simp [Multiset.count_replicate, hne]
  let e : CohMulti n t ≃
      Σ f : ShiftedFlow n,
        { w : cliqueOf hn f → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R_of hn b f → 1 ≤ w r } :=
    { toFun := fun M =>
        let f := (huniq_f M).choose
        have hf : R_of hn b f ⊆ M.val.toFinset ∧ M.val.toFinset ⊆ cliqueOf hn f :=
          (huniq_f M).choose_spec.1
        ⟨f, ⟨fun r => M.val.count r.val,
          by
            have h1 : (∑ r : cliqueOf hn f, M.val.count r.val) =
                ∑ r ∈ cliqueOf hn f, M.val.count r :=
              Finset.sum_coe_sort (cliqueOf hn f) (fun r => M.val.count r)
            have h2 : (∑ r ∈ cliqueOf hn f, M.val.count r) = ∑ r ∈ M.val.toFinset, M.val.count r := by
              refine (Finset.sum_subset hf.2 fun r _ hnot => ?_).symm
              exact Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hnot)
            dsimp only
            rw [h1, h2, Multiset.toFinset_sum_count_eq]
            exact M.prop.1,
          fun r hr => by
            have hmem : r.val ∈ M.val := Multiset.mem_toFinset.mp (hf.1 hr)
            exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hmem)⟩⟩
      invFun := fun ⟨f, ⟨w, hsum, hpos⟩⟩ =>
        let M : Multiset (Route n) := ∑ r : cliqueOf hn f, Multiset.replicate (w r) r.val
        have hcard : Multiset.card M = t := by
          dsimp only [M]
          rw [multiset_card_sum]
          simp only [Multiset.card_replicate]
          exact hsum
        have hcoh : ∀ r₁ ∈ M, ∀ r₂ ∈ M, Coherent r₁ r₂ := by
          intro r₁ h1 r₂ h2
          have h1' : r₁ ∈ cliqueOf hn f := by
            by_contra hnot
            have h0 := hbuild_count f w r₁
            rw [dif_neg hnot] at h0
            exact absurd h0 (Nat.pos_iff_ne_zero.mp (Multiset.count_pos.mpr h1))
          have h2' : r₂ ∈ cliqueOf hn f := by
            by_contra hnot
            have h0 := hbuild_count f w r₂
            rw [dif_neg hnot] at h0
            exact absurd h0 (Nat.pos_iff_ne_zero.mp (Multiset.count_pos.mpr h2))
          exact cliqueOf_coherent hn f r₁ h1' r₂ h2'
        ⟨M, hcard, hcoh⟩
      left_inv := fun M => by
        apply Subtype.ext
        ext q
        dsimp only
        rw [hbuild_count]
        by_cases hq : q ∈ cliqueOf hn (huniq_f M).choose
        · rw [dif_pos hq]
        · rw [dif_neg hq]
          have hnot : q ∉ M.val := fun hm => hq ((huniq_f M).choose_spec.1.2 (Multiset.mem_toFinset.mpr hm))
          exact (Multiset.count_eq_zero.mpr hnot).symm
      right_inv := fun ⟨f, ⟨w, hsum, hpos⟩⟩ => by
        let M_sub : CohMulti n t :=
          ⟨∑ r : cliqueOf hn f, Multiset.replicate (w r) r.val,
            by rw [multiset_card_sum]; simp only [Multiset.card_replicate]; exact hsum,
            fun r₁ h1 r₂ h2 => by
              have hmem : ∀ q ∈ ∑ r : cliqueOf hn f, Multiset.replicate (w r) r.val, q ∈ cliqueOf hn f := by
                intro q hq
                by_contra hnot
                have h0 := hbuild_count f w q
                rw [dif_neg hnot] at h0
                exact absurd h0 (Nat.pos_iff_ne_zero.mp (Multiset.count_pos.mpr hq))
              exact cliqueOf_coherent hn f r₁ (hmem r₁ h1) r₂ (hmem r₂ h2)⟩
        have hsub : R_of hn b f ⊆ M_sub.val.toFinset ∧ M_sub.val.toFinset ⊆ cliqueOf hn f := by
          constructor
          · intro r hr
            rw [Multiset.mem_toFinset, ← Multiset.count_pos]
            change 0 < (∑ x : cliqueOf hn f, Multiset.replicate (w x) x.val).count r
            rw [hbuild_count, dif_pos (R_of_subset hn b f hr)]
            have := hpos ⟨r, R_of_subset hn b f hr⟩ hr; omega
          · intro r hr
            rw [Multiset.mem_toFinset] at hr
            by_contra hnot
            have h0 := hbuild_count f w r
            rw [dif_neg hnot] at h0
            exact absurd h0 (Nat.pos_iff_ne_zero.mp (Multiset.count_pos.mpr hr))
        have hf_eq : (huniq_f M_sub).choose = f := (huniq_f M_sub).choose_spec.2 f hsub |>.symm
        have hsigma_eq : ∀ {f₁ f₂ : ShiftedFlow n}
            (w₁ : { w : cliqueOf hn f₁ → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R_of hn b f₁ → 1 ≤ w r })
            (w₂ : { w : cliqueOf hn f₂ → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R_of hn b f₂ → 1 ≤ w r }),
            f₁ = f₂ →
            (∀ r (h₁ : r ∈ cliqueOf hn f₁) (h₂ : r ∈ cliqueOf hn f₂), w₁.val ⟨r, h₁⟩ = w₂.val ⟨r, h₂⟩) →
            (⟨f₁, w₁⟩ : Σ f : ShiftedFlow n,
              { w : cliqueOf hn f → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R_of hn b f → 1 ≤ w r }) = ⟨f₂, w₂⟩ := by
          rintro f₁ _ w₁ w₂ rfl hw
          congr 1; apply Subtype.ext; funext r; exact hw r.val r.prop r.prop
        exact hsigma_eq _ _ hf_eq fun r _ h2 => by
          change (∑ x : cliqueOf hn f, Multiset.replicate (w x) x.val).count r = w ⟨r, h2⟩
          rw [hbuild_count, dif_pos h2] }
  have : ∀ f : ShiftedFlow n,
      Finite { w : cliqueOf hn f → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R_of hn b f → 1 ≤ w r } := by
    intro f
    exact Finite.of_injective
      (fun w => fun r : cliqueOf hn f => (⟨w.val r, by
        have hle : w.val r ≤ ∑ q : cliqueOf hn f, w.val q :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        have := w.prop.1; omega⟩ : Fin (t + 1)))
      (fun w₁ w₂ h => by
        apply Subtype.ext; funext r
        exact congrArg Fin.val (congrFun h r))
  rw [Nat.card_congr (flowEquivCohMulti (t := t) hn), Nat.card_congr e, Nat.card_sigma]
  have h1 : (∑ f : ShiftedFlow n,
      Nat.card { w : cliqueOf hn f → ℕ // (∑ r, w r = t) ∧ ∀ r, r.val ∈ R_of hn b f → 1 ≤ w r }) =
      ∑ f : ShiftedFlow n, if stepCount f b ≤ t then Nat.choose (t - stepCount f b + n) n else 0 := by
    refine Finset.sum_congr rfl fun f _ => card_simplex_weights hn b f t
  rw [h1]
  have hgroup : (∑ f : ShiftedFlow n, if stepCount f b ≤ t then Nat.choose (t - stepCount f b + n) n else 0) =
      ∑ k ∈ Finset.range (t + 1),
        (Finset.univ.filter fun f : ShiftedFlow n => stepCount f b = k).card * Nat.choose (t - k + n) n := by
    rw [← Finset.sum_filter]
    have hpart : (Finset.univ.filter fun f : ShiftedFlow n => stepCount f b ≤ t) =
        (Finset.range (t + 1)).biUnion (fun k => Finset.univ.filter fun f : ShiftedFlow n => stepCount f b = k) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro h; exact ⟨stepCount f b, by omega, rfl⟩
      · rintro ⟨k, hk, hfk⟩; omega
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hconst : (∑ f ∈ Finset.univ.filter (fun f : ShiftedFlow n => stepCount f b = k),
          Nat.choose (t - stepCount f b + n) n) =
          ∑ _f ∈ Finset.univ.filter (fun f : ShiftedFlow n => stepCount f b = k),
          Nat.choose (t - k + n) n := by
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [(Finset.mem_filter.mp hf).2]
      rw [hconst, Finset.sum_const, smul_eq_mul]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hgroup]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### Pascal's-rule power series identity and Main Theorem -/

noncomputable def binomSeries (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (Nat.choose (m + n) n : ℤ)

lemma coeff_one_sub_X_mul (F : PowerSeries ℤ) (t : ℕ) :
    PowerSeries.coeff t ((1 - PowerSeries.X) * F) =
      if t = 0 then PowerSeries.coeff 0 F
      else PowerSeries.coeff t F - PowerSeries.coeff (t - 1) F := by
  rw [sub_mul, one_mul, map_sub]
  cases t with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ t => simp [PowerSeries.coeff_succ_X_mul]

lemma one_sub_X_mul_binomSeries_succ (n : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℤ) * binomSeries (n + 1) = binomSeries n := by
  ext t
  rw [coeff_one_sub_X_mul]
  cases t with
  | zero => simp [binomSeries]
  | succ t =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, binomSeries, PowerSeries.coeff_mk]
    have h := Nat.choose_succ_succ (t + n + 1) n
    have h1 : t + 1 + (n + 1) = (t + n + 1) + 1 := by omega
    have h2 : t + (n + 1) = t + n + 1 := by omega
    have h3 : t + 1 + n = t + n + 1 := by omega
    rw [h1, h2, h3, h]; push_cast; ring

lemma one_sub_X_pow_mul_binomSeries (n : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * binomSeries n = 1 := by
  induction n with
  | zero =>
    ext t
    rw [pow_one, coeff_one_sub_X_mul]
    cases t with
    | zero => simp [binomSeries]
    | succ t => simp [binomSeries]
  | succ n ih =>
    rw [pow_succ, mul_assoc, one_sub_X_mul_binomSeries_succ, ih]

lemma ehrhart_eq_enumerator_mul_binomSeries {n : ℕ} (hn : 2 ≤ n) (b : Bool) :
    ehrhart n = enumerator n b * binomSeries n := by
  ext t
  simp only [ehrhart, enumerator, binomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m =>
    (Nat.card {f : ShiftedFlow n // stepCount f b = k} : ℤ) * (Nat.choose (m + n) n : ℤ)) t]
  rw [card_unitFlow_eq_sum hn b t, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; rfl

theorem main_proof (n : ℕ) (hn : 2 ≤ n) :
    let numerator := (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * ehrhart n
    enumerator n true = numerator ∧ enumerator n false = numerator := by
  dsimp only
  have hfor : ∀ b : Bool, enumerator n b = (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * ehrhart n := by
    intro b
    rw [ehrhart_eq_enumerator_mul_binomSeries hn b]
    calc enumerator n b
        = enumerator n b * 1 := (mul_one _).symm
      _ = enumerator n b * ((1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * binomSeries n) := by
            rw [one_sub_X_pow_mul_binomSeries]
      _ = (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * (enumerator n b * binomSeries n) := by ring
  exact ⟨hfor true, hfor false⟩

end LocalZig

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_20048.main :=
  LocalZig.bridge_main LocalZig.main_proof
