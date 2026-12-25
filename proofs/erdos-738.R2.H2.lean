import OMAReductions.R_erdos_738_R2
import Mathlib

/-
Proof of erdos-738.R2.H2 (Claim 14 / PoolsBound and AfterInitial).
Adapted under Apache License 2.0 from RaphaelSteiner21/gyarfas-sumner
(commit 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104, PALOMAR-2026-12-16-000053,
Jędrzej Hodor, Freddie Illingworth, Piotr Micek, and Raphael Steiner) and
dumbjack/erdos-738-lean (Erdos738Bridge.lean, de Bruijn-Erdős compactness bridge).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
section
namespace GS.Designation
open SimpleGraph Positions
variable {g : Graph} {r : ℕ}
structure Book (p : Blocks g r) (L : Finset (Fin r)) (h n K c u v m : ℕ)
    (W : Set p.B) (U : Set g.V) where
  q : Proxy p
  big : ∀ x ∈ U, K+n*c < q.ν (p.support x)
  sub : U ⊆ p.X
  A : Type
  J : p.B → Finset A
  width : ∀ b, (J b).card ≤ v
  names : ∀ b, (J b).Nonempty
  traces : ∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ v
  label : p.B → Fin m → Fin r × Bool
  uses : ∀ b ∈ W, ∀ i, (label b i).1 ∈ L
  value : Fin m → p.B → g.V
  rows : ∀ i, ∀ b ∈ W, value i b ∈ p.X
  touch : ∀ i, ∀ b ∈ W, g.G.Adj (value i b) (p.pos (b,(label b i).1))
  mass : ∀ i, ∀ b ∈ W, K+n*c < q.ν (p.support (value i b))
  anti : 2 ≤ h → ∀ i j, ∀ b ∈ W, ∀ b' ∈ W, ¬ g.G.Adj (value i b) (value j b')
  avoids : 2 ≤ h → ∀ i, ∀ b ∈ W, ∀ y ∈ U, ¬ g.G.Adj (value i b) y
  tag : Fin m → p.B → Finset A
  H : Fin m → g.V → Finset A
  narrow : ∀ i y, (H i y).card ≤ u
  tagSub : ∀ i, ∀ b ∈ W, tag i b ⊆ J b
  record : ∀ i, ∀ b ∈ W, ∀ b' ∈ W, b' ∈ p.support (value i b) → ¬ Disjoint (tag i b) (J b')
  overlap : ∀ i, ∀ b ∈ W, ∀ y, (y ∈ U ∨ ∃ j > i, ∃ b' ∈ W, y = value j b') →
    Disjoint (tag i b) (H i y) → q.ν (p.support (value i b) ∩ p.support y) ≤ c
  same : ∀ i j, i < j → ∀ b ∈ W, (label b j).2 = true → Disjoint (tag i b) (H i (value j b))
  second : ∀ i, ∀ b ∈ W, (label b i).2 = false → ∀ t, t ≤ n → ∀ Y : Fin t → g.V, ∀ j : Fin t,
    Y j = value i b → (∀ j' < j, ∃ i' < i, ∃ b' ∈ W, Y j' = value i' b') →
    (∀ j' > j, Y j' ∈ U ∨ ∃ i' > i, ∃ b' ∈ W, Y j' = value i' b') →
    Nonempty (SecondRecord p Y j K)
def Books {F : Graph → Prop} {d h σ K : ℕ} {w : ℕ → ℕ}
    (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n c u m : ℕ) :=
  ∃ v, ∀ b, ∃ (i : ℕ) (W : Set (s.p i).B) (U : Set (s.g i).V),
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ b < (s.p i).κ W U ∧
    Nonempty (Book (s.p i) L h n K c u v m W U)
end GS.Designation
end
section
namespace GS.Designation
open SimpleGraph Positions
noncomputable section
variable {g : Graph} {r d h n K c u v m q t a : ℕ} {p : Blocks g r}
  {L : Finset (Fin r)} {W : Set p.B} {U : Set g.V}
  {B : Book p L h n K c u v m W U}
theorem selectRounds (D : Finset (Fin m)) (size : q ≤ D.card) :
    ∃ f : Fin q → Fin m, StrictMono f ∧ ∀ i, f i ∈ D := by
  obtain ⟨S,sub,eq⟩ := Finset.exists_subset_card_eq size
  exact ⟨S.orderEmbOfFin eq,(S.orderEmbOfFin eq).strictMono,
    fun i => sub (S.orderEmbOfFin_mem eq i)⟩
structure Plan (B : Book p L h n K c u v m W U) (q t a : ℕ) where
  block : p.B
  label : Fin r × Bool
  round : Fin q → Fin m
  inc : StrictMono round
  owner : Fin q → Fin a
  mono : Monotone owner
  default : Fin a
  old : Fin t → g.V
  oldMem : ∀ j, old j ∈ U
  top : Finset p.B
  inside : (top : Set p.B) ⊆ W
  pool : Fin a → Finset p.B
  active : ∀ i, (pool i : Set p.B) ⊆ W
  spread : ∀ i, Separated B.J (pool i)
  same : ∀ i, ∀ b ∈ pool i, ∀ j, B.label b (round j) = label
  count : q+t ≤ n
  room : ∀ i, top.card*v + a*v + (q+t)*(q+t)*u < (pool i).card
namespace Plan
variable (s : Plan B q t a)
def own : Fin (q+t) → Fin a :=
  Fin.addCases (motive := fun _ => Fin a) s.owner (fun _ => s.default)
def val : Fin (q+t) → p.B → g.V :=
  Fin.addCases (motive := fun _ => p.B → g.V) (fun i => B.value (s.round i))
    (fun j _ => s.old j)
def stamp : Fin (q+t) → p.B → Finset B.A :=
  Fin.addCases (motive := fun _ => p.B → Finset B.A) (fun i => B.tag (s.round i))
    (fun _ _ => ∅)
def avoid : Fin (q+t) → g.V → Finset B.A :=
  Fin.addCases (motive := fun _ => g.V → Finset B.A) (fun i => B.H (s.round i))
    (fun _ _ => ∅)
theorem left (i : Fin q) : (Fin.castAdd t i).val < q := i.isLt
theorem right (j : Fin t) : ¬ (Fin.natAdd q j).val < q := by simp
theorem indexed (i : Fin (q+t)) (hi : i.val < q) :
    ∃ j : Fin q, i = Fin.castAdd t j := ⟨⟨i.val,hi⟩,rfl⟩
theorem previous (i : Fin (q+t)) (hi : ¬ i.val < q) :
    ∃ j : Fin t, i = Fin.natAdd q j :=
  ⟨⟨i.val-q,by omega⟩,Fin.ext (by simp;omega)⟩
def data : RoundData p (q+t) a K where
  block := s.block
  position := s.label.1
  leaf i := i.val < q
  owner := s.own
  top := s.top
  pool := s.pool
  value := s.val
  A := B.A
  J := B.J
  tag := s.stamp
  exceptions := s.avoid
  nonempty := B.names
  spread := s.spread
  v := v
  u := u
  width := B.width
  room := s.room
  ordered := by
    intro i j lt hj
    have hi : i.val < q := Nat.lt_trans lt hj
    refine ⟨hi,?_⟩
    obtain ⟨i,rfl⟩ := indexed _ hi
    obtain ⟨j,rfl⟩ := indexed _ hj
    simpa only [own,Fin.addCases_left] using s.mono (show i ≤ j from le_of_lt lt)
  fixed := by
    intro i hi b b'
    obtain ⟨i,rfl⟩ := previous _ hi
    simp only [val,Fin.addCases_right]
  rows := by
    intro i b hb
    by_cases hi : i.val < q
    · obtain ⟨i,rfl⟩ := indexed _ hi
      simp only [val,Fin.addCases_left]
      exact B.rows _ _ (s.active _ hb)
    · obtain ⟨i,rfl⟩ := previous _ hi
      simp only [val,Fin.addCases_right]
      exact B.sub (s.oldMem i)
  touch := by
    intro i hi b hb
    obtain ⟨i,rfl⟩ := indexed _ hi
    have e := B.touch (s.round i) b (s.active _ hb)
    rw [s.same _ _ hb i] at e
    simpa only [val,Fin.addCases_left] using e
  tagSub := by
    intro i hi b hb
    obtain ⟨i,rfl⟩ := indexed _ hi
    simp only [stamp,Fin.addCases_left]
    exact B.tagSub _ b (s.active _ hb)
  record := by
    intro i hi b hb b' hb'
    obtain ⟨i,rfl⟩ := indexed _ hi
    simp only [val,stamp,Fin.addCases_left]
    apply B.record _ b (s.active _ hb)
    rcases hb' with hu|⟨a,ha⟩
    · exact s.inside hu
    · exact s.active a ha
  narrow := by
    intro i y
    by_cases hi : i.val < q
    · obtain ⟨i,rfl⟩ := indexed _ hi
      simpa only [avoid,Fin.addCases_left] using B.narrow (s.round i) y
    · obtain ⟨j,rfl⟩ := previous _ hi
      simp [avoid]
@[simp] theorem newVal (i : Fin q) (b) :
    s.data.value (Fin.castAdd t i) b = B.value (s.round i) b := by simp [data,val]
@[simp] theorem oldVal (j : Fin t) (b) :
    s.data.value (Fin.natAdd q j) b = s.old j := by simp [data,val]
@[simp] theorem newOwn (i : Fin q) :
    s.data.owner (Fin.castAdd t i) = s.owner i := by simp [data,own]
@[simp] theorem newTag (i : Fin q) (b) :
    s.data.tag (Fin.castAdd t i) b = B.tag (s.round i) b := by simp [data,stamp]
@[simp] theorem newExc (i : Fin q) (x) :
    s.data.exceptions (Fin.castAdd t i) x = B.H (s.round i) x := by simp [data,avoid]
theorem later (i : Fin q) (j : Fin (q+t)) (lt : Fin.castAdd t i < j)
    (b) (hb : b ∈ s.data.pool (s.data.owner j)) :
    s.data.value j b ∈ U ∨ ∃ l > s.round i, ∃ x ∈ W, s.data.value j b = B.value l x := by
  by_cases hj : j.val < q
  · obtain ⟨j,rfl⟩ := indexed _ hj
    exact Or.inr ⟨s.round j,s.inc (show i < j from lt),b,s.active _ hb,s.newVal _ _⟩
  · obtain ⟨j,rfl⟩ := previous _ hj
    rw [s.oldVal]
    exact Or.inl (s.oldMem _)
theorem kinds : s.data.Kinds := by
  cases kind : s.label.2 with
  | true =>
    refine Or.inl ⟨B.q,c,?_,?_,?_⟩
    · intro i hi b hb
      obtain ⟨i,rfl⟩ := indexed i hi
      rw [s.newVal]
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ s.count) _)
        (B.mass _ _ (s.active _ hb))
    · intro i j lt hi b hb b' hb'
      obtain ⟨i,rfl⟩ := indexed i hi
      rw [s.newVal,s.newTag,s.newExc]
      exact B.overlap _ _ (s.active _ hb) _ (s.later _ _ lt _ hb')
    · intro i j lt hi hj _ b hb
      obtain ⟨i,rfl⟩ := indexed i hi
      obtain ⟨j,rfl⟩ := indexed j hj
      rw [s.newTag,s.newExc,s.newVal]
      exact B.same _ _ (s.inc (show i < j from lt)) b (s.active _ hb)
        (by rw [s.same _ _ hb j,kind])
  | false =>
    right
    intro f good i hi
    obtain ⟨i,rfl⟩ := indexed i hi
    let b := f (s.data.owner (Fin.castAdd t i))
    have hb : b ∈ s.data.pool (s.data.owner (Fin.castAdd t i)) := good _
    refine B.second (s.round i) b (s.active _ hb) (by rw [s.same _ _ hb i,kind])
      _ s.count _ _ (s.newVal i b) ?_ ?_
    · intro j lt
      obtain ⟨j,rfl⟩ := indexed j (Nat.lt_trans lt i.isLt)
      exact ⟨s.round j,s.inc (show j < i from lt),_,s.active _ (good _),s.newVal _ _⟩
    · intro j lt
      exact s.later _ _ lt _ (good _)
theorem deletion (high : 2 ≤ h) (i j) (hi : s.data.leaf i)
    (x) (hx : x ∈ s.data.pool (s.data.owner i)) (y) (hy : y ∈ s.data.pool (s.data.owner j)) :
    ¬ g.G.Adj (s.data.value i x) (s.data.value j y) := by
  obtain ⟨i,rfl⟩ := indexed _ hi
  rw [s.newVal]
  by_cases hj : j.val < q
  · obtain ⟨j,rfl⟩ := indexed _ hj
    rw [s.newVal]
    exact B.anti high _ _ _ (s.active _ hx) _ (s.active _ hy)
  · obtain ⟨j,rfl⟩ := previous _ hj
    rw [s.oldVal]
    exact B.avoids high _ _ (s.active _ hx) _ (s.oldMem j)
end Plan
variable {F : Graph → Prop} {σ k : ℕ} {w : ℕ → ℕ}
theorem star {s : FailedC F (d+1) 1 r σ K w}
    (prod : Books s L t ((k+d).choose k) c u (r*2*((k+d).choose k))) :
    Nonempty (StarSurvivors s k) := by
  let n := (k+d).choose k
  let m := r*2*n
  obtain ⟨v,more⟩ := prod
  let M := v+n*n*u
  obtain ⟨j,W,U,_,large,⟨B⟩⟩ := more (Fintype.card (ChoiceLabel r m)*(M*v*v))
  refine ⟨⟨j,m,le_rfl,W,U,B.A,B.J,B.label,v,v,M,B.width,fun b _ => B.names b,
    B.traces,large,?_⟩⟩
  intro P sub big sep z D size flat
  obtain ⟨f,inc,mem⟩ := selectRounds D size
  obtain ⟨x,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  let a : Plan B n 0 1 := {
    block := x
    label := z
    round := f
    inc := inc
    owner := fun _ => 0
    mono := monotone_const
    default := 0
    old := Fin.elim0
    oldMem := fun i => Fin.elim0 i
    top := ∅
    inside := by simp
    pool := fun _ => P
    active := fun _ => sub
    spread := fun _ => sep
    same := fun _ b hb i => flat b hb _ (mem i)
    count := le_rfl
    room := fun _ => by simpa [M] using big }
  exact ⟨a.data,rfl,fun _ => rfl,fun i => i.isLt,a.kinds⟩
open Layer
namespace Shape
variable (a : RoundData p n m K)
def graph : SimpleGraph a.Slot where
  Adj := a.edge
  symm := by
    constructor
    rintro (i|b) (j|b') e
    · exact ⟨e.2.1,e.1,e.2.2.symm⟩
    · exact e
    · exact e
    · exact e
  loopless := by
    constructor
    rintro (i|b) e
    · exact e.2.2.ne rfl
    · exact e
inductive Old : g.V → a.Slot → Prop
  | row (i : Fin n) (hi : ¬ a.leaf i) : Old (a.value i a.block) (.inl i)
  | block (b : ↥a.top) : Old (p.pos (b.val,a.position)) (.inr (.inl b))
variable {a}
theorem actual {x : g.V} {i : a.Slot} (hi : Old a x i) :
    a.realize (fun _ => a.block) i = x := by cases hi <;> rfl
theorem oldEdge {x y : g.V} {i j : a.Slot} (hi : Old a x i) (hj : Old a y j) :
    (graph a).Adj i j ↔ g.G.Adj x y := by
  cases hi <;> cases hj
  case row.row i hi j hj => exact ⟨fun e => e.2.2,fun e => ⟨hi,hj,e⟩⟩
  case row.block i hi b => exact ⟨fun e => e.2,fun e => ⟨hi,e⟩⟩
  case block.row b i hi => exact ⟨fun e => e.2.symm,fun e => ⟨hi,e.symm⟩⟩
  case block.block b c => exact iff_of_false id (p.independent _ _ _)
theorem disjoint {x : g.V} {i : a.Slot} (hi : Old a x i)
    {j : Fin n} (hj : a.leaf j) :
    i ≠ .inl j ∧ ¬ (graph a).Adj i (.inl j) := by
  cases hi with
  | row u hu =>
    exact ⟨fun h => hu ((Sum.inl.inj h).symm ▸ hj),fun e => e.2.1 hj⟩
  | block b => exact ⟨by simp,fun e => e.1 hj⟩
def tip (x : EndPt d h × Fin d) : EndPt d (h+1) := ⟨child x,child_depth x⟩
def childEquiv (d h) : EndPt d h × Fin d ≃ EndPt d (h+1) :=
  Equiv.ofBijective tip ⟨fun _ _ eq => child_inj (congrArg Subtype.val eq),by
    intro x
    obtain ⟨z,hz⟩ := exact_depth x
    exact ⟨z,Subtype.ext hz.symm⟩⟩
theorem size (d h) : Nat.card (EndPt d h) = d^h := by
  induction h with
  | zero =>
    let u : EndPt d 0 := ⟨⟨[],by simp⟩,rfl⟩
    have e : EndPt d 0 ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => u
      left_inv := fun x => Subtype.ext (Subtype.ext (List.length_eq_zero_iff.mp x.property).symm)
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    simp
  | succ h ih =>
    rw [← Nat.card_congr (childEquiv d h), Nat.card_prod,ih,Nat.card_fin,pow_succ]
structure Layout (a : RoundData p n m K) (d h : ℕ) where
  tree : Full d h ↪g g.G
  cover : ∀ x, ∃ i, Old a (tree x) i
  distinct : ∀ i j, ¬ a.leaf i → ¬ a.leaf j → a.value i a.block = a.value j a.block → i = j
  parent : EndPt d h × Fin d ≃ Fin m
  rows : ∀ z : EndPt d h, tree z.val ∈ p.X
  attach : ∀ i, ¬ a.leaf i → ∀ z, ∀ b ∈ a.pool (parent z),
    g.G.Adj (a.value i a.block) (p.pos (b,a.position)) ↔ a.value i a.block = tree z.1.val
  number : EndPt d (h+1) × Fin d ↪ Fin n
  newRow : ∀ z, a.leaf (number z)
  group : ∀ z, a.owner (number z) = parent ((childEquiv d h).symm z.1)
variable (H : Layout a d h)
theorem attachOld (x : Addr d h) (i : a.Slot) (hi : Old a (H.tree x) i)
    (z : EndPt d h × Fin d) :
    (graph a).Adj i (.inr (.inr (H.parent z))) ↔ x = z.1.val := by
  rw [← H.tree.injective.eq_iff]
  generalize he : H.tree x = y at hi ⊢
  cases hi with
  | row j hj =>
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (a.room (H.parent z)))
    constructor
    · rintro (⟨bad,_⟩|⟨_,all⟩)
      · exact (hj bad).elim
      · exact (H.attach j hj z b hb).mp (all b hb)
    · intro e
      exact Or.inr ⟨hj,fun b' hb' => (H.attach j hj z b' hb').mpr e⟩
  | block b =>
    apply iff_of_false id
    intro e
    exact p.outside _ (e.symm ▸ H.rows z.1)
theorem template (H : Layout a d h) : Nonempty (a.Template d (h+2)) := by
  choose slot old using H.cover
  have inj : Function.Injective slot := by
    intro x y e
    apply H.tree.injective
    rw [← actual (old x),← actual (old y),e]
  let t : Full d h ↪g graph a := ⟨⟨slot,inj⟩,fun {x y} =>
    (oldEdge (old x) (old y)).trans H.tree.map_rel_iff⟩
  let pr := fun z => (Sum.inr (Sum.inr (H.parent z)) : a.Slot)
  have diff (x z) : t x ≠ pr z := by
    change slot x ≠ _
    generalize eq : slot x = i
    have hi := eq ▸ old x
    generalize H.tree x = y at hi
    cases hi <;> simp [pr]
  obtain ⟨s,prev,next⟩ := graft t pr
    (fun _ _ e => H.parent.injective (Sum.inr.inj (Sum.inr.inj e))) diff
    (fun x z => attachOld H x _ (old x) z) (fun _ _ => id)
  let row := fun z => (Sum.inl (H.number z) : a.Slot)
  have dif (x z) : s x ≠ row z := by
    rcases Layer.split x with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [prev]
      exact (disjoint (old y) (H.newRow z)).1
    · rw [next]
      simp [pr,row]
  have attach (x z) : (graph a).Adj (s x) (row z) ↔ x = z.1.val := by
    rcases Layer.split x with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [prev]
      apply iff_of_false (disjoint (old y) (H.newRow z)).2
      intro he
      have len := congrArg (fun v : Addr d (h+1) => v.val.length) he
      change y.val.length = z.1.val.val.length at len
      rw [z.1.property] at len
      have := y.property
      omega
    · rw [next]
      change (a.leaf (H.number z) ∧ a.owner (H.number z) = H.parent y ∨
        (¬ a.leaf (H.number z) ∧ _)) ↔ _
      simp only [H.newRow,true_and,not_true_eq_false,false_and,or_false,H.group,
        H.parent.injective.eq_iff]
      rw [Equiv.symm_apply_eq]
      exact ⟨fun e => (congrArg Subtype.val e).symm,
        fun e => Subtype.ext e.symm⟩
  obtain ⟨g',_,leaves⟩ := graft s row (fun _ _ he => H.number.injective (Sum.inl.inj he))
    dif attach (fun z _ adj => adj.1 (H.newRow z))
  refine ⟨⟨g'.toEmbedding,fun _ _ => g'.map_rel_iff,?_,H.distinct,?_⟩⟩
  · intro x hx
    obtain ⟨z,hz⟩ := exact_depth (⟨x,hx⟩ : EndPt d (h+2))
    change x = child z at hz
    subst x
    exact ⟨H.number z,H.newRow z,leaves z⟩
  · intro i hi b
    obtain ⟨z,rfl⟩ := H.parent.surjective b
    exact fun x hx h y hy => (H.attach i hi z y hy).mpr ((H.attach i hi z x hx).mp h)
end Shape
namespace Shape
def slot (x : Fin a) (i : Fin d) : Fin (a*d) :=
  ⟨i.val + d*x.val,by
    have b := Nat.mul_le_mul_left d (show x.val + 1 ≤ a from x.isLt)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d a] at b
    omega⟩
theorem owner (x : Fin a) (i : Fin d) : (slot x i).divNat = x := by
  apply Fin.ext
  change (i.val + d*x.val)/d = x.val
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,Nat.zero_add]
theorem unique {x y : Fin a} {i j : Fin d} (eq : slot x i = slot y j) :
    x = y ∧ i = j := by
  refine ⟨by rw [← owner x i,eq,owner],?_⟩
  have e := congrArg (fun j : Fin (a*d) => j.val % d) eq
  simpa only [slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt,Fin.ext_iff] using e
def numbers (parent : EndPt d h × Fin d ≃ Fin a) (t : ℕ) :
    EndPt d (h+1) × Fin d ↪ Fin (a*d+t) where
  toFun z := Fin.castAdd t (slot (parent ((childEquiv d h).symm z.1)) z.2)
  inj' := by
    intro z w he
    obtain ⟨eq,l⟩ := unique (Fin.castAdd_inj.mp he)
    exact Prod.ext ((childEquiv d h).symm.injective (parent.injective eq)) l
end Shape
def room (d h u v : ℕ) : ℕ :=
  Nat.card (Addr d h)*v + d^(h+1)*v +
    (d^(h+2) + Nat.card (Addr d h))*(d^(h+2) + Nat.card (Addr d h))*u
theorem buildHigh (hd : 2 ≤ d)
    (B : Book p L (h+2) (d^(h+2) + Nat.card (Addr d h)) K c u v m W U)
    (W' : Set p.B) (sw : W' ⊆ W) (Y : Set g.V) (sy : Y ⊆ U)
    (z : Fin r × Bool) (D : Finset (Fin m)) (size : d^(h+2) ≤ D.card)
    (flat : Homogeneous p B.label W' z D)
    (T : TopPools p Y W' z.1 B.J d h (room d h u v)) :
    ∃ j l, ∃ a : RoundData p j l K, a.position = z.1 ∧ a.top = T.top ∧
      a.Kinds ∧ Nonempty (a.Template d (h+2)) ∧
      ∀ i i', a.leaf i → ∀ b ∈ a.pool (a.owner i), ∀ b' ∈ a.pool (a.owner i'),
        ¬ g.G.Adj (a.value i b) (a.value i' b') := by
  classical
  let a := d^(h+1)
  let q := a*d
  let R := {x : Addr d h // T.tree x ∈ Y}
  let t := Nat.card R
  have total : q = d^(h+2) := (pow_succ _ _).symm
  have oldCount : t ≤ Nat.card (Addr d h) :=
    Nat.card_le_card_of_injective (fun x : R => x.val) Subtype.val_injective
  have sum : q+t ≤ d^(h+2)+Nat.card (Addr d h) := by omega
  let := Fintype.ofFinite R
  let := Fintype.ofFinite (EndPt d h × Fin d)
  let row : R ≃ Fin t := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let parent : EndPt d h × Fin d ≃ Fin a := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card,Nat.card_prod,Shape.size,Nat.card_fin,← pow_succ])
  obtain ⟨round,inc,mem⟩ := selectRounds D (total.le.trans size)
  have choosePool (i : Fin a) := T.choices (parent.symm i).1.val (parent.symm i).1.property
  choose pool large sep hit using choosePool
  let base : Fin a := ⟨0,pow_pos (by omega) _⟩
  obtain ⟨x,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (large base))
  let s : Plan B q t a := {
    block := x
    label := z
    round := round
    inc := inc
    owner := Fin.divNat
    mono := fun _ _ le => Nat.div_le_div_right (Fin.val_le_of_le le)
    default := base
    old := fun i => T.tree (row.symm i).val
    oldMem := fun i => sy (row.symm i).property
    top := T.top
    inside := T.inside.trans sw
    pool := pool
    active := fun i b hb => sw (hit i b hb).1
    spread := sep
    same := fun i b hb j => flat b (hit i b hb).1 _ (mem j)
    count := sum
    room := fun i => lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right v T.small) le_rfl)
        (Nat.mul_le_mul_right u (Nat.mul_le_mul sum sum))) (large i) }
  refine ⟨q+t,a,s.data,rfl,rfl,s.kinds,?_,s.deletion (by omega)⟩
  apply Shape.template
  refine {
    tree := T.tree
    cover := ?_
    distinct := ?_
    parent := parent
    rows := fun y => B.sub (sy (T.leaves y.val y.property))
    attach := ?_
    number := Shape.numbers parent t
    newRow := fun y => (Shape.slot _ y.2).isLt
    group := ?_ }
  · intro y
    rcases T.layout y with hy|⟨b,hb,eq⟩
    · let i := row ⟨y,hy⟩
      have ni : ¬ s.data.leaf (Fin.natAdd q i) := Plan.right i
      have old := Shape.Old.row (a := s.data) _ ni
      rw [s.oldVal] at old
      have eq : s.old i = T.tree y := by
        change T.tree (row.symm (row (⟨y,hy⟩ : R))).val = _
        rw [row.symm_apply_apply]
      rw [eq] at old
      exact ⟨_,old⟩
    · rw [eq]
      exact ⟨_,Shape.Old.block (a := s.data) ⟨b,hb⟩⟩
  · intro i j hi hj eq
    obtain ⟨i,rfl⟩ := Plan.previous i hi
    obtain ⟨j,rfl⟩ := Plan.previous j hj
    rw [s.oldVal,s.oldVal] at eq
    exact congrArg (Fin.natAdd q) (row.symm.injective (Subtype.ext (T.tree.injective eq)))
  · intro i hi j b hb
    obtain ⟨i,rfl⟩ := Plan.previous i hi
    rw [s.oldVal]
    have hrow : s.old i ∈ Set.range T.tree ∩ Y :=
      ⟨⟨(row.symm i).val,rfl⟩,(row.symm i).property⟩
    have eq := (hit _ b hb).2.2 _ hrow
    rw [parent.symm_apply_apply] at eq
    exact eq
  · intro y
    change s.data.owner (Fin.castAdd t (Shape.slot (parent ((Shape.childEquiv d h).symm y.1)) y.2)) = _
    rw [s.newOwn]
    exact Shape.owner _ _
theorem high {s : FailedC F d (h+2) r σ K w} (hd : 2 ≤ d)
    (prod : Books s L t (d^(h+2)+Nat.card (Addr d h)) c u (r*2*d^(h+2))) :
    ∃ M, ∀ n, ∃ v, ∀ b, Nonempty (PendingHigh s L t M n v b) := by
  obtain ⟨v,more⟩ := prod
  let m := r*2*d^(h+2)
  refine ⟨room d h u v,fun n => ⟨v,fun b => ?_⟩⟩
  obtain ⟨i,W,U,stage,large,⟨B⟩⟩ := more (Fintype.card (ChoiceLabel r m)*(n+b))
  exact ⟨⟨i,m,le_rfl,W,U,B.sub,stage,B.A,B.J,B.label,B.uses,B.width,fun b _ => B.names b,
    B.traces,large,buildHigh hd B⟩⟩
def Book.reduce {n' : ℕ} (B : Book p L h n K c u v m W U) (le : n' ≤ n) :
    Book p L h n' K c u v m W U :=
  { B with
    big := fun _ hx => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right c le) K)
      (B.big _ hx)
    mass := fun i b hb => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right c le) K)
      (B.mass i b hb)
    second := fun i b hb label j hj => B.second i b hb label j (hj.trans le) }
theorem Books.reduce {s : FailedC F d h r σ K w} {n' : ℕ}
    (books : Books s L t n c u m) (le : n' ≤ n) : Books s L t n' c u m := by
  obtain ⟨v,more⟩ := books
  refine ⟨v,fun b => ?_⟩
  obtain ⟨i,W,U,tw,gt,⟨B⟩⟩ := more b
  exact ⟨i,W,U,tw,gt,⟨B.reduce le⟩⟩
end
end GS.Designation
end
section
namespace GS.Records
open SimpleGraph Positions
open scoped Classical
noncomputable section
variable {r h n K B E σ : ℕ} {w : ℕ → ℕ}
    {g : Graph} {p : Blocks g r} {U : Set g.V}
def culled (R : Record p h n K B E U) (S : Set g.V) :=
  R.C.filter fun z => z ∈ S
theorem mem_culled {R : Record p h n K B E U} {S : Set g.V} {z : g.V} :
    z ∈ culled R S ↔ z ∈ R.C ∧ z ∈ S := Finset.mem_filter
def nonpermanent (R : Record p h n K B E U) (z : g.V) :=
  (R.R z).filter fun x => x ∉ Set.range R.permanent
def removed (R : Record p h n K B E U) (D : Finset R.A) :=
  {u | ∃ x ∈ D, x ∈ R.I u}
def remain (R : Record p h n K B E U) (D : Finset R.A) :=
  {y | y ∈ R.Y ∧ p.ρ (removed R D ∩ p.support y) ≤ B*B}
theorem eraseCost (R : Record p h n K B E U) (sub : U ⊆ p.X)
    (D : Finset R.A) (size : D.card ≤ B) :
    χ g.G (R.Y \ remain R D) ≤ B*B := by
  have le : p.κ (removed R D) R.Y ≤ B*B :=
    (p.kappa_mono (Set.Subset.refl _) (R.rows.trans (R.sub.trans sub))).trans
      ((kappaSum p (fun x => {u | x ∈ R.I u}) _ D B (fun x _ => R.traces x)).trans
        (Nat.mul_le_mul_right _ size))
  refine (chi_mono _ ?_).trans ((p.kappa_le _ _ _).mp le)
  exact fun _ h => ⟨h.1,lt_of_not_ge fun hn => h.2 ⟨h.1,hn⟩⟩
def eraseRecord (R : Record p h n K B E U) (S : Set g.V) (D : Finset R.A)
    (safe : ∀ x ∈ D, x ∉ Set.range R.permanent) :
    Record p h n K B (E+B*B) U where
  domain := R.domain
  sub := R.sub
  C := culled R S
  adm := by
    have inc : culled R S ⊆ R.C := Finset.filter_subset _ _
    refine ⟨fun _ hz => R.adm.sub (inc hz),fun hh _ hz _ hy => R.adm.ind hh _ (inc hz) _ (inc hy),?_⟩
    intro A sub size
    exact (Finset.card_le_card (Finset.filter_subset_filter _ inc)).trans (R.adm.test A sub size)
  Y := remain R D
  rows := fun _ h => R.rows h.1
  anti := fun hh _ h z hz => R.anti hh _ h.1 _ (Finset.mem_filter.mp hz).1
  A := R.A
  I := R.I
  R := fun z => R.R z \ D
  permanent := R.permanent
  owns := by
    intro z y
    have hn : R.permanent y ∉ D := fun h => safe _ h ⟨y,rfl⟩
    rw [Finset.mem_sdiff,R.owns,and_iff_left hn]
  lengths := ⟨fun z => (Finset.card_le_card Finset.sdiff_subset).trans (R.lengths.1 z),R.lengths.2⟩
  traces := R.traces
  exceptional := R.exceptional ∪ removed R D
  error := by
    intro y hy
    rw [Set.union_inter_distrib_right]
    exact (p.subadd _ _).trans (Nat.add_le_add (R.error y hy.1) hy.2)
  meet := by
    intro z hz u hu no
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp
      (R.meet z (Finset.mem_filter.mp hz).1 u hu (fun h => no (Or.inl h)))
    exact Finset.not_disjoint_iff.mpr ⟨x,hx,Finset.mem_sdiff.mpr
      ⟨hy,fun he => no (Or.inr ⟨x,he,hx⟩)⟩⟩
def charge (R : Record p h n K B E U) (W : Set p.B) (L : Finset (Fin r))
    (S : Set g.V) := p.κ (W ∩ touched p L (culled R S)) R.Y
theorem chargeZero (R : Record p h n K B E U) (W : Set p.B) (L : Finset (Fin r)) :
    charge R W L ∅ = 0 := by
  exact Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [culled,touched,chi_zero]))
theorem eraseOne (R : Record p h n K B E U) (sub : U ⊆ p.X)
    (reg : p.Regular σ w) (W : Set p.B) (L : Finset (Fin r))
    (S : Set g.V) (D : Finset R.A) (b T : ℕ)
    (big : b+B*B < charge R W L S) (common : ∀ z ∈ S, D ⊆ nonpermanent R z)
    (low : ∀ a ∉ D, charge R W L {z | z ∈ S ∧ a ∈ nonpermanent R z} ≤ T) :
    ∃ Q : Record p h n K B (E+B*B) U,
      b < p.κ (W ∩ touched p L Q.C) Q.Y ∧
      ∀ a, p.κ {u | u ∈ W ∧ ∃ z ∈ Q.C, u ∈ good p L z ∧ a ∈ Q.R z} Q.Y ≤ max σ T := by
  have ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by
    rw [h,chargeZero] at big
    omega
  obtain ⟨z,hz⟩ := ne
  have size := ((Finset.card_le_card (common _ hz)).trans
    (Finset.card_le_card (Finset.filter_subset _ _))).trans (R.lengths.1 z)
  have safe : ∀ x ∈ D, x ∉ Set.range R.permanent :=
    fun _ hx => (Finset.mem_filter.mp (common _ hz hx)).2
  let Q := eraseRecord R S D safe
  have rows : Q.Y ⊆ R.Y := fun _ h => h.1
  refine ⟨Q,?_,?_⟩
  · by_contra! le
    apply big.not_ge
    refine (p.kappa_mono (Set.Subset.refl _)
      (show R.Y ⊆ Q.Y ∪ (R.Y \ Q.Y) from fun _ h =>
        (em _).imp_right (fun hn => ⟨h,hn⟩))).trans
      ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add le ?_))
    exact (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans (eraseCost R sub D size))
  intro a
  by_cases per : a ∈ Set.range R.permanent
  · obtain ⟨y,rfl⟩ := per
    have sy := rows.trans (R.rows.trans (R.sub.trans sub))
    refine (p.kappa_mono ?_ sy).trans ((trace reg R.adm (R.sub.trans sub) y).trans
      (le_max_left _ _))
    rintro u ⟨_,z,hc,⟨i,_,he⟩,hz⟩
    have eq := (R.owns z y).mp (Finset.mem_sdiff.mp hz).1
    subst y
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,i,he⟩
  by_cases ha : a ∈ D
  · refine le_trans (p.kappa_rows _ _) ?_
    refine (chi_mono _ (U := ∅) ?_).trans (by simp [chi_zero])
    rintro y ⟨_,u,⟨_,z,_,_,hz⟩,_⟩
    exact ((Finset.mem_sdiff.mp hz).2 ha).elim
  · refine (p.kappa_mono ?_ rows).trans ((low a ha).trans (le_max_right _ _))
    rintro u ⟨hw,z,hc,he,hz⟩
    obtain ⟨hc,hs⟩ := Finset.mem_filter.mp hc
    exact ⟨hw,z,mem_culled.mpr ⟨hc,hs,Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hz).1,per⟩⟩,he⟩
theorem eraseSequence (g : ℕ → Graph) (p : ∀ i, Blocks (g i) r)
    (W : ∀ i, Set (p i).B) (U : ∀ i, Set (g i).V) (L : Finset (Fin r))
    (reg : ∀ i, (p i).Regular σ w) (sub : ∀ i, U i ⊆ (p i).X)
    (recd : ∀ i, Record (p i) h n K B E (U i))
    (large : ∀ i, i < (p i).κ (W i ∩ touched (p i) L (recd i).C) (recd i).Y) :
    ∃ T, ∀ b, ∃ i > b, ∃ R : Record (p i) h n K B (E+B*B) (U i),
      b < (p i).κ (W i ∩ touched (p i) L R.C) R.Y ∧
      ∀ a, (p i).κ {u | u ∈ W i ∧ ∃ z ∈ R.C, u ∈ good (p i) L z ∧ a ∈ R.R z} R.Y ≤ T := by
  have big : ∀ j, ∃ i, j < charge (recd i) (W i) L Set.univ := by
    intro j
    exact ⟨j,by simpa [charge,culled] using large j⟩
  obtain ⟨T,choose⟩ := eraseCommon (fun i => nonpermanent (recd i))
    (fun i => charge (recd i) (W i) L) (fun i => chargeZero _ _ _) B
    (fun i x => (Finset.card_le_card (Finset.filter_subset _ _)).trans ((recd i).lengths.1 x)) big
  refine ⟨max σ T,?_⟩
  intro b
  let f := fun i => (p i).κ (W i) (recd i).Y
  obtain ⟨i,S,D,gt,hD,low⟩ := choose (max (b+B*B) ((Finset.range (b+1)).sup f))
  have late : b < i := by
    by_contra! le
    apply gt.not_ge
    exact ((p i).kappa_mono Set.inter_subset_left (Set.Subset.refl _)).trans
      ((Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))).trans
        (le_max_right _ _))
  exact ⟨i,late,eraseOne (recd i) (sub i) (reg i) (W i) L S D b T
    (lt_of_le_of_lt (le_max_left _ _) gt) hD low⟩
end
end GS.Records
end
section
namespace GS.Overlap
open Records Positions
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d : ℕ} {p : Blocks g r} {X : Set g.V}
  {A : Type} {w : ℕ → ℕ} {F : Graph → Prop}
def heavy (q : Proxy p) (C : Finset g.V) (i : Fin r) (S : Set p.B) (t : ℕ) :=
  {x | x ∈ C ∧ t < q.ν (S ∩ p.slice i x)}
theorem heavyMono (q : Proxy p) (C : Finset g.V) (i : Fin r)
    {S T : Set p.B} (sub : S ⊆ T) {t u : ℕ} (le : t ≤ u) :
    heavy q C i S u ⊆ heavy q C i T t := fun _ hx =>
  ⟨hx.1,lt_of_le_of_lt le (lt_of_lt_of_le hx.2
    (q.mono (Set.inter_subset_inter sub (Set.Subset.refl _))))⟩
variable (q : Proxy p) (C : Finset g.V) (J : g.V → Finset A) (i : Fin r)
theorem existsSmall (S : Set p.B) : ∃ t, mat J (heavy q C i S t) ≤ t := by
  refine ⟨q.ν S,(matCard _ _).trans ?_⟩
  have he : heavy q C i S (q.ν S) = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
    h.2.not_ge (q.mono Set.inter_subset_left)
  simp [he]
def score (S : Set p.B) := Nat.find (existsSmall q C J i S)
theorem score_le (S : Set p.B) (t : ℕ) :
    score q C J i S ≤ t ↔ mat J (heavy q C i S t) ≤ t := by
  refine ⟨fun h => ?_,Nat.find_min' (existsSmall q C J i S)⟩
  exact (matMono J (heavyMono q C i (Set.Subset.refl _) h)).trans
    ((Nat.find_spec (existsSmall q C J i S)).trans h)
theorem score_dom (S : Set p.B) : score q C J i S ≤ q.ν S := by
  rw [score_le]
  have he : heavy q C i S (q.ν S) = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
    h.2.not_ge (q.mono Set.inter_subset_left)
  exact (matCard _ _).trans (by simp [he])
def next (q : Proxy p) (C : Finset g.V) (J : g.V → Finset A) (i : Fin r) : Proxy p where
  ν := score q C J i
  mono := by
    intro S T sub
    rw [score_le]
    exact (matMono _ (heavyMono _ _ _ sub le_rfl)).trans ((score_le _ _ _ _ T _).mp le_rfl)
  dom := fun S => (score_dom _ _ _ _ _).trans (q.dom S)
  add := by
    intro S T
    rw [score_le]
    have hs := (score_le q C J i S _).mp le_rfl
    have ht := (score_le q C J i T _).mp le_rfl
    refine le_trans (matMono J ?_) ((matSub J _ _).trans (Nat.add_le_add hs ht))
    rintro x ⟨hx,gt⟩
    rw [Set.union_inter_distrib_right] at gt
    have := q.add (S ∩ p.slice i x) (T ∩ p.slice i x)
    exact or_iff_not_imp_left.mpr fun hh => ⟨hx, by
      have low := le_of_not_gt fun h => hh ⟨hx,h⟩
      omega⟩
theorem options (S : Set p.B) (t : ℕ) : t < (next q C J i).ν S ↔
    ∃ D : Finset g.V, t < D.card ∧ Separated J D ∧
      ∀ x ∈ D, x ∈ C ∧ t < q.ν (S ∩ p.slice i x) := by
  change t < score q C J i S ↔ _
  rw [← not_le,score_le,not_le]
  constructor
  · intro gt
    obtain ⟨D,hd,e⟩ := matWitness J (heavy q C i S t)
    exact ⟨D,e.symm ▸ gt,hd.2,fun _ hx => hd.1 hx⟩
  · rintro ⟨D,gt,sep,sub⟩
    exact gt.trans_le (matBound J ⟨fun _ hx => sub _ hx,sep⟩)
def Witness (q : Proxy p) (w : ℕ → ℕ) :=
  ∀ t S, t < q.ν S → ∃ Z ⊆ S, Set.ncard Z ≤ w t ∧ t < q.ν Z
theorem supportWitness (hw : Witness q w) :
    Witness (next q C J i) (fun t => (t+1)*w t) := by
  intro t S gt
  obtain ⟨D,size,sep,h⟩ := (options q C J i S t).mp gt
  obtain ⟨Y,sub,num⟩ := Finset.exists_subset_card_eq (s := D) (show t+1 ≤ D.card from size)
  have one (x) (hx : x ∈ Y) := hw t _ (h x (sub hx)).2
  choose! Z contained bound big using one
  let U := {b | ∃ x ∈ Y, b ∈ Z x}
  have := p.fin
  refine ⟨U,?_,?_,(options _ _ _ _ _ _).mpr ⟨Y,by omega,
    fun x hx y hy => sep x (sub hx) y (sub hy),?_⟩⟩
  · rintro b ⟨x,hx,hb⟩
    exact (contained x hx hb).1
  · let D' := fun x => (Set.toFinite (Z x)).toFinset
    have eq : U = ↑(Y.biUnion D') := by ext; simp [U,D']
    simp only [eq,Set.ncard_coe_finset,← num]
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_card_nsmul _ _ _
    intro x hx
    exact (Set.ncard_eq_toFinset_card (Z x)).symm.le.trans (bound x hx)
  · intro x hx
    exact ⟨(h x (sub hx)).1,(big x hx).trans_le (q.mono fun u hu =>
      ⟨⟨x,hx,hu⟩,(contained x hx hu).2⟩)⟩
def base (p : Blocks g r) : Proxy p := ⟨p.ρ,p.mono,p.subadd,fun _ => le_rfl⟩
inductive Chain (p : Blocks g r) (h n K B E t : ℕ) : ℕ → Proxy p → Set g.V → Prop
| start (X : Set g.V) (sub : X ⊆ p.X) : Chain p h n K B E t 0 (base p) X
| step {l : ℕ} {q : Proxy p} {X : Set g.V} (prev : Chain p h n K B E t l q X) {U : Set g.V} (sub : U ⊆ X)
    (rec : Record p h n K B E U) (i : Fin r)
    (big : ∀ x ∈ U, t < q.ν (p.slice i x)) :
    Chain p h n K B E t (l+1) (next q rec.C rec.R i) rec.Y
def Stops (s : FailedC F d h r σ k w) (n K B E : ℕ) :=
  ∃ l t, ∀ j q X, Chain (s.p j) h n K B E t l q X →
    ∀ Y ⊆ X, (∀ x ∈ Y, t < q.ν ((s.p j).support x)) → χ (s.g j).G Y ≤ t
def ControlledOverlap (q : Proxy p) (X : Set g.V) (h n K B E c : ℕ) :=
  ∀ U ⊆ X, ∀ rec : Record p h n K B E U,
    ∃ Y ⊆ rec.Y, χ g.G (rec.Y \ Y) ≤ c ∧
      ∃ H : g.V → Finset rec.A, (∀ y, (H y).card ≤ c*B) ∧
        ∀ z ∈ rec.C, ∀ y ∈ Y, Disjoint (rec.R z) (H y) →
          q.ν (p.support z ∩ p.support y) ≤ c
end
end GS.Overlap
end
section
namespace GS.Designation
open SimpleGraph Positions Records Overlap
open scoped Classical
noncomputable section
variable {g : Graph} {r h d n K c u v m B E K' T σ t : ℕ} {w : ℕ → ℕ}
    {p : Blocks g r} {L : Finset (Fin r)} {W : Set p.B} {U D : Set g.V}
    {F : Graph → Prop}
namespace Book
def active (W : Set p.B) (L : Finset (Fin r)) (x : g.V) := W ∩ good p L x
variable (a : Book p L h n K c u v m W U)
def accepts (b : p.B) (x : g.V) := ∀ i, Disjoint (a.tag i b) (a.H i x)
def reserve (C : Finset g.V) :=
  {b | ∃ x ∈ C, b ∈ active (p:=p) W L x ∧ a.accepts b x}
def many (x : g.V) (e : ℕ) :=
  ∀ S : Finset a.A, S.card ≤ n*(m*u+v) →
    K + n*e < p.ρ {b | b ∈ active (p:=p) W L x ∧ Disjoint (a.J b) S}
theorem secondWitness (C : Finset g.V) (z : g.V) (hz : z ∈ C) (e : ℕ)
    (many : a.many z e) {s : ℕ} (le : s ≤ n) (Y : Fin s → g.V) (j : Fin s)
    (y : Y j = z)
    (early : ∀ i < j, ∃ l, ∃ b ∈ W, Y i = a.value l b)
    (late : ∀ i > j, p.ρ (a.reserve C ∩ p.support (Y i)) ≤ e) :
    Nonempty (SecondRecord p Y j K) := by
  subst z
  have one (i : Fin s) : ∃ R : Finset a.A, R.card ≤ v ∧
      (i < j → ∀ b ∈ W, b ∈ p.support (Y i) → ¬ Disjoint (a.J b) R) := by
    by_cases hi : i < j
    · obtain ⟨l,b,hb,eq⟩ := early i hi
      refine ⟨a.tag l b,(Finset.card_le_card (a.tagSub _ _ hb)).trans (a.width b),?_⟩
      intro _ b' hb' hy dis
      rw [eq] at hy
      exact a.record l b hb b' hb' hy dis.symm
    · exact ⟨∅,by simp,fun h => (hi h).elim⟩
  choose hits bound ht using one
  let avoid := Finset.univ.biUnion (fun l => a.H l (Y j))
  have sz : avoid.card ≤ m*u := by
    simpa using RoundData.sizeUnion Finset.univ _ u (fun l => a.narrow l (Y j))
  refine ⟨⟨a.A,a.J,hits,avoid,active (p:=p) W L (Y j),a.reserve C,e,m*u,v,n,
    j.isLt.le.trans le,sz.trans (Nat.le_mul_of_pos_left (m*u) ((Nat.zero_lt_of_lt j.isLt).trans_le le)),
    fun i _ => bound i,?_,?_,fun i hi b hb => ht i hi b hb.1,late,fun S hS => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right e le) K) (many S hS)⟩⟩
  · rintro b ⟨_,i,_,adj⟩
    exact ⟨i,adj⟩
  · intro b hb dis
    exact ⟨Y j,hz,hb,fun i => dis.mono (a.tagSub i b hb.1)
      (Finset.subset_biUnion_of_mem (fun l => a.H l (Y j)) (Finset.mem_univ i))⟩
structure Step (R : Record p h n K' B E D) (T : ℕ) where
  domain : D ⊆ U
  V : Set p.B
  Y : Set g.V
  sub : V ⊆ W
  sy : Y ⊆ R.Y
  clean : ∀ b ∈ V, b ∉ R.exceptional
  z : p.B → g.V
  pos : p.B → Fin r
  sees : ∀ b ∈ V, z b ∈ R.C ∧ pos b ∈ L ∧ g.G.Adj (z b) (p.pos (b,pos b))
  H : g.V → Finset R.A
  width : ∀ y, (H y).card ≤ u
  overlap : ∀ b ∈ V, ∀ y ∈ Y, Disjoint (R.R (z b)) (H y) →
    a.q.ν (p.support (z b) ∩ p.support y) ≤ c
  traces : ∀ x, p.κ {b | b ∈ V ∧ x ∈ R.R (z b)} Y ≤ T
  first : Bool
  accepts : first = true → ∀ b ∈ V, a.accepts b (z b)
  penalty : ℕ
  many : first = false → ∀ b ∈ V, a.many (z b) penalty
  low : first = false → ∀ y ∈ Y, p.ρ (a.reserve R.C ∩ p.support y) ≤ penalty
namespace Step
variable {a} {R : Record p h n K' B E D} (s : Step a R T)
theorem rows : s.Y ⊆ U := s.sy.trans (R.rows.trans (R.sub.trans s.domain))
theorem des (b : p.B) (hb : b ∈ s.V) : s.z b ∈ U :=
  s.domain (R.sub (R.adm.sub (s.sees _ hb).1))
def value : Fin (m+1) → p.B → g.V := Fin.lastCases s.z a.value
def label (b : p.B) : Fin (m+1) → Fin r × Bool :=
  Fin.lastCases (s.pos b,s.first) (a.label b)
theorem future {i : Fin m} {y : g.V}
    (later : y ∈ s.Y ∨ ∃ j > i.castSucc, ∃ b' ∈ s.V, y = s.value j b') :
    y ∈ U ∨ ∃ j > i, ∃ b' ∈ W, y = a.value j b' := by
  rcases later with hy|⟨j,lt,b,hb,rfl⟩
  · exact Or.inl (s.rows hy)
  induction j using Fin.lastCases with
  | last => exact Or.inl (by simpa [value] using s.des b hb)
  | cast j => exact Or.inr ⟨j,Fin.castSucc_lt_castSucc_iff.mp lt,b,s.sub hb,by simp [value]⟩
theorem second :
    ∀ i, ∀ b ∈ s.V, (s.label b i).2 = false → ∀ t, t ≤ n → ∀ Y : Fin t → g.V, ∀ j : Fin t,
    Y j = s.value i b → (∀ j' < j, ∃ i' < i, ∃ b' ∈ s.V, Y j' = s.value i' b') →
    (∀ j' > j, Y j' ∈ s.Y ∨ ∃ i' > i, ∃ b' ∈ s.V, Y j' = s.value i' b') →
    Nonempty (SecondRecord p Y j K) := by
  intro i b hb hi t le Y j val past later
  induction i using Fin.lastCases with
  | last =>
    simp only [value,label,Fin.lastCases_last] at val hi
    refine a.secondWitness R.C _ (s.sees _ hb).1 _ (s.many hi _ hb) le Y j val ?_ ?_
    · intro l hl
      obtain ⟨i,lt,b',h',eq⟩ := past _ hl
      induction i using Fin.lastCases with
      | last => exact lt.false.elim
      | cast i => exact ⟨i,b',s.sub h',by simpa [value] using eq⟩
    · intro l hl
      apply s.low hi
      rcases later l hl with hy|⟨i,lt,_⟩
      · exact hy
      · exact ((Fin.le_last i).not_gt lt).elim
  | cast i =>
    simp only [value,label,Fin.lastCases_castSucc] at val hi
    refine a.second i b (s.sub hb) hi t le Y j val ?_ (fun l hl => s.future (later l hl))
    intro l hl
    obtain ⟨i',lt,b',h',eq⟩ := past _ hl
    induction i' using Fin.lastCases with
    | last => exact ((Fin.le_last i.castSucc).not_gt lt).elim
    | cast i' => exact ⟨i',Fin.castSucc_lt_castSucc_iff.mp lt,b',s.sub h',by simpa [value] using eq⟩
def J (b : p.B) : Finset (a.A ⊕ R.A) :=
  (a.J b).map Function.Embedding.inl ∪ (R.I b ∪ R.R (s.z b)).map Function.Embedding.inr
def tag : Fin (m+1) → p.B → Finset (a.A ⊕ R.A) :=
  Fin.lastCases (fun b => (R.R (s.z b)).map Function.Embedding.inr)
    (fun i b => (a.tag i b).map Function.Embedding.inl)
def except : Fin (m+1) → g.V → Finset (a.A ⊕ R.A) :=
  Fin.lastCases (fun y => (s.H y).map Function.Embedding.inr)
    (fun i y => (a.H i y).map Function.Embedding.inl)
theorem trace (x) : p.κ {b | b ∈ s.V ∧ x ∈ s.J b} s.Y ≤ v+B+B+T := by
  cases x with
  | inl x =>
    apply le_trans _ (show p.κ {b | b ∈ W ∧ x ∈ a.J b} U ≤ v+B+B+T from
      (a.traces _).trans (by omega))
    apply p.kappa_mono _ s.rows
    intro b hb
    exact ⟨s.sub hb.1,by simpa [J] using hb.2⟩
  | inr x =>
    let V₁ := {b | x ∈ R.I b}
    let V₂ := {b | b ∈ s.V ∧ x ∈ R.R (s.z b)}
    have inc : {b | b ∈ s.V ∧ Sum.inr x ∈ s.J b} ⊆ V₁ ∪ V₂ := by
      intro b hb
      have h : x ∈ R.I b ∨ x ∈ R.R (s.z b) := by simpa [J] using hb.2
      exact h.imp_right (fun he => ⟨hb.1,he⟩)
    have tr : p.κ V₁ s.Y ≤ B :=
      (p.kappa_mono (Set.Subset.refl _) (s.rows.trans a.sub)).trans (R.traces _)
    refine (p.kappa_mono inc (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
      ((Nat.add_le_add tr (s.traces _)).trans (by omega)))
theorem oldsub (b) : (a.J b).map Function.Embedding.inl ⊆ s.J b :=
  Finset.subset_union_left
theorem newsub (b) : (R.I b).map Function.Embedding.inr ⊆ s.J b :=
  (Finset.map_subset_map.mpr Finset.subset_union_left).trans Finset.subset_union_right
def append : Book p L h n K c u (v+B+B+T) (m+1) s.V s.Y where
  q := a.q
  big := fun x hx => a.big x (s.rows hx)
  sub := s.rows.trans a.sub
  A := a.A ⊕ R.A
  J := s.J
  width := by
    intro b
    unfold J
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map,Finset.card_map]
    apply (Nat.add_le_add (a.width b) ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (R.lengths.2 _) (R.lengths.1 _)))).trans
    omega
  names := fun b => (a.names b).map.mono (s.oldsub b)
  traces := s.trace
  label := s.label
  uses := by
    intro b hb i
    induction i using Fin.lastCases with
    | last => simpa [label] using (s.sees _ hb).2.1
    | cast i => simpa [label] using a.uses _ (s.sub hb) i
  value := s.value
  rows := by
    intro i b hb
    induction i using Fin.lastCases with
    | last => simpa [value] using a.sub (s.des _ hb)
    | cast i => simpa [value] using a.rows i _ (s.sub hb)
  touch := by
    intro i b hb
    induction i using Fin.lastCases with
    | last => simpa [label,value] using (s.sees _ hb).2.2
    | cast i => simpa [label,value] using a.touch i _ (s.sub hb)
  mass := by
    intro i b hb
    induction i using Fin.lastCases with
    | last => simpa [value] using a.big _ (s.des _ hb)
    | cast i => simpa [value] using a.mass i _ (s.sub hb)
  anti := by
    intro hh i j b hb b' hb'
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only
      [value,Fin.lastCases_last,Fin.lastCases_castSucc]
    · exact R.adm.ind hh _ (s.sees _ hb).1 _ (s.sees _ hb').1
    · exact fun e => a.avoids hh _ _ (s.sub hb') _ (s.des _ hb) e.symm
    · exact a.avoids hh _ _ (s.sub hb) _ (s.des _ hb')
    · exact a.anti hh _ _ _ (s.sub hb) _ (s.sub hb')
  avoids := by
    intro hh i b hb y hy
    induction i using Fin.lastCases with
    | last =>
      simp only [value,Fin.lastCases_last]
      exact fun e => R.anti hh _ (s.sy hy) _ (s.sees _ hb).1 e.symm
    | cast i => simpa [value] using a.avoids hh i _ (s.sub hb) _ (s.rows hy)
  tag := s.tag
  H := s.except
  narrow := by
    intro i y
    induction i using Fin.lastCases with
    | last => simpa [except] using s.width y
    | cast i => simpa [except] using a.narrow i y
  tagSub := by
    intro i b hb
    induction i using Fin.lastCases with
    | last =>
      simp only [tag,Fin.lastCases_last]
      exact (Finset.map_subset_map.mpr Finset.subset_union_right).trans Finset.subset_union_right
    | cast i =>
      simp only [tag,Fin.lastCases_castSucc]
      exact (Finset.map_subset_map.mpr (a.tagSub i b (s.sub hb))).trans (s.oldsub b)
  record := by
    intro i b hb b' hb' hy dis
    induction i using Fin.lastCases with
    | last =>
      simp only [value,tag,Fin.lastCases_last] at hy dis
      apply R.meet _ (s.sees _ hb).1 _ hy (s.clean _ hb')
      exact (Finset.disjoint_map _).mp (dis.mono_right (s.newsub _)).symm
    | cast i =>
      simp only [value,tag,Fin.lastCases_castSucc] at hy dis
      apply a.record _ _ (s.sub hb) _ (s.sub hb') hy
      exact (Finset.disjoint_map _).mp (dis.mono_right (s.oldsub _))
  overlap := by
    intro i b hb y hy dis
    induction i using Fin.lastCases with
    | last =>
      simp only [value,tag,except,Fin.lastCases_last,Finset.disjoint_map] at dis ⊢
      exact s.overlap _ hb _ (hy.resolve_right fun ⟨i,h,_⟩ => (Fin.le_last i).not_gt h) dis
    | cast i =>
      simp only [value,tag,except,Fin.lastCases_castSucc,Finset.disjoint_map] at dis ⊢
      exact a.overlap _ _ (s.sub hb) _ (s.future hy) dis
  same := by
    intro i j ij b hb kind
    induction i using Fin.lastCases with
    | last => exact ((Fin.le_last j).not_gt ij).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [value,tag,except,label,Fin.lastCases_castSucc,Fin.lastCases_last,
          Finset.disjoint_map] at kind ⊢
        exact s.accepts kind b hb i
      | cast j =>
        simp only [value,tag,except,label,Fin.lastCases_castSucc,Finset.disjoint_map] at kind ⊢
        exact a.same i j (Fin.castSucc_lt_castSucc_iff.mp ij) b (s.sub hb) kind
  second := s.second
end Step
end Book
theorem shrinkRows {k b : ℕ} (size : k+b < p.κ W U)
    (loss : χ g.G (U \ D) ≤ b) : k < p.κ W D := by
  by_contra! no
  have inc : U ⊆ D ∪ (U \ D) := fun x hx => (em (x ∈ D)).imp_right (fun h => ⟨hx,h⟩)
  exact size.not_ge ((p.kappa_mono (Set.Subset.refl _) inc).trans
    ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add no
      ((p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ hx => hx.1)).trans loss)))))
theorem shrinkBlocks {k b : ℕ} {S : Set p.B} (size : k+b < p.κ W U)
    (loss : p.κ S U ≤ b) : k < p.κ (W \ S) U := by
  by_contra! no
  have inc : W ⊆ (W \ S) ∪ S := fun x hx => (em (x ∈ S)).symm.imp_left (fun h => ⟨hx,h⟩)
  exact size.not_ge ((p.kappa_mono inc (Set.Subset.refl _)).trans
    ((p.kappa_subadd _ _ _).trans (Nat.add_le_add no loss)))
theorem kappaZero (p : Blocks g r) {S : Set p.B} {U : Set g.V} {b : ℕ}
    (h : ∀ x ∈ U, p.ρ (S ∩ p.support x) ≤ b) : p.κ S U ≤ b := by
  apply (p.kappa_le _ _ _).mpr
  have empty : {x | x ∈ U ∧ b < p.ρ (S ∩ p.support x)} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ hx => hx.2.not_ge (h _ hx.1))
  simp [Blocks.small,empty,chi_zero]
namespace Book
theorem dichotomy (a : Book p L h n K c u v m W U) (R : Record p h n K' B E D)
    {Y : Set g.V} (sub : Y ⊆ R.Y)
    (k e : ℕ) (ek : k+E ≤ e)
    (big : k+E+e+e < p.κ (W ∩ touched p L R.C) Y) :
    ∃ (V : Set p.B) (Z : Set g.V) (first : Bool), V ⊆ W ∧ Z ⊆ Y ∧
      k < p.κ V Z ∧ (∀ b ∈ V, b ∉ R.exceptional) ∧
      (∀ b ∈ V, ∃ z ∈ R.C, b ∈ good p L z ∧ (first = true → a.accepts b z)) ∧
      (first = false → ∀ y ∈ Z, p.ρ (a.reserve R.C ∩ p.support y) ≤ e) := by
  let S := W ∩ touched p L R.C
  let A := a.reserve R.C
  have err := kappaZero p (S:=R.exceptional) (U:=Y) (b:=E)
    (fun x hx => R.error x (sub hx))
  by_cases small : p.κ A Y ≤ e
  · let Z := {y | y ∈ Y ∧ p.ρ (A ∩ p.support y) ≤ e}
    have loss : χ g.G (Y \ Z) ≤ e := by
      refine (chi_mono _ ?_).trans ((p.kappa_le A Y e).mp small)
      exact fun _ h => ⟨h.1,lt_of_not_ge fun le => h.2 ⟨h.1,le⟩⟩
    have rem : k+E+e < p.κ (S \ A) Y := shrinkBlocks big small
    have num := shrinkRows (D:=Z) rem loss
    have zy : Z ⊆ Y := fun _ h => h.1
    have bnd := (p.kappa_mono (Set.Subset.refl _) zy).trans err
    refine ⟨(S \ A) \ R.exceptional,Z,false,fun _ h => h.1.1.1,zy,
      shrinkBlocks num bnd,fun _ h => h.2,?_,fun _ _ hy => hy.2⟩
    intro b hb
    obtain ⟨z,hz,good⟩ := hb.1.1.2
    exact ⟨z,hz,good,by simp⟩
  · have large : k+E < p.κ A Y := ek.trans_lt (lt_of_not_ge small)
    refine ⟨A \ R.exceptional,Y,true,?_,Set.Subset.refl _,shrinkBlocks large err,
      fun _ h => h.2,?_,by simp⟩
    · rintro b ⟨⟨z,_,hb,_⟩,_⟩
      exact hb.1
    · rintro b ⟨⟨z,hz,hb,ok⟩,_⟩
      exact ⟨z,hz,hb.2,fun _ => ok⟩
theorem step (a : Book p L h n K c (c*B) v m W U) (R : Record p h n K' B E D)
    (ctl : ControlledOverlap a.q U h n K' B E c)
    (dom : D ⊆ U) (k e : ℕ) (ek : k+E ≤ e)
    (many : ∀ x ∈ D, a.many x e)
    (big : k+E+e+e+c < p.κ (W ∩ touched p L R.C) R.Y)
    (traces : ∀ x, p.κ {b | b ∈ W ∧ ∃ z ∈ R.C, b ∈ good p L z ∧ x ∈ R.R z} R.Y ≤ T) :
    ∃ s : Step a R T, k < p.κ s.V s.Y := by
  obtain ⟨Y,sub,cost,H,hw,overH⟩ := ctl D dom R
  obtain ⟨V,Z,flag,vw,zy,num,clean,touch,low⟩ := a.dichotomy R sub k e ek
    (shrinkRows big cost)
  have ne : V.Nonempty := Set.nonempty_iff_ne_empty.mpr fun empty =>
    num.not_ge ((p.kappa_rows _ _).trans (by simp [empty,chi_zero]))
  obtain ⟨b,hb⟩ := ne
  obtain ⟨x,_,⟨i,_⟩,_⟩ := touch b hb
  have one (b : p.B) : ∃ z i, b ∈ V → z ∈ R.C ∧ i ∈ L ∧
      g.G.Adj z (p.pos (b,i)) ∧ (flag = true → a.accepts b z) := by
    by_cases h : b ∈ V
    · obtain ⟨z,hz,⟨i,hi,e⟩,acc⟩ := touch b h
      exact ⟨z,i,fun _ => ⟨hz,hi,e,acc⟩⟩
    · exact ⟨x,i,fun hv => (h hv).elim⟩
  choose z pos info using one
  have sy := zy.trans sub
  refine ⟨⟨dom,V,Z,vw,sy,clean,z,pos,?_,H,hw,?_,?_,flag,?_,e,?_,low⟩,num⟩
  · intro b hb
    obtain ⟨hz,hi,e,_⟩ := info b hb
    exact ⟨hz,hi,e⟩
  · exact fun b hb y hy => overH _ (info _ hb).1 _ (zy hy)
  · intro x
    refine (p.kappa_mono ?_ sy).trans (traces x)
    intro b hb
    obtain ⟨hz,hi,e,_⟩ := info b hb.1
    exact ⟨vw hb.1,z b,hz,⟨pos b,hi,e⟩,hb.2⟩
  · exact fun hf b hb => (info _ hb).2.2.2 hf
  · exact fun _ b hb => many _ (R.sub (R.adm.sub (info _ hb).1))
def start (q : Proxy p) (sub : U ⊆ p.X)
    (big : ∀ x ∈ U, K+n*c < q.ν (p.support x)) : Book p L h n K c u 1 0 W U where
  q := q
  sub := sub
  big := big
  A := p.B
  J := fun b => {b}
  width := by simp
  names := by simp
  traces := by
    intro b
    apply kappaZero
    intro y _
    refine (p.card _).trans ?_
    have inc : {x | x ∈ W ∧ b ∈ ({x} : Finset p.B)} ∩ p.support y ⊆ {b} :=
      fun _ hx => (Finset.mem_singleton.mp hx.1.2).symm
    exact (Set.ncard_le_ncard inc).trans (by simp)
  label := fun _ => Fin.elim0
  uses := fun _ _ i => Fin.elim0 i
  value := Fin.elim0
  rows := fun i => Fin.elim0 i
  touch := fun i => Fin.elim0 i
  mass := fun i => Fin.elim0 i
  anti := fun _ i => Fin.elim0 i
  avoids := fun _ i => Fin.elim0 i
  tag := Fin.elim0
  H := Fin.elim0
  narrow := fun i => Fin.elim0 i
  tagSub := fun i => Fin.elim0 i
  record := fun i => Fin.elim0 i
  overlap := fun i => Fin.elim0 i
  same := fun i => Fin.elim0 i
  second := fun i => Fin.elim0 i
end Book
structure Work (s : FailedC F d h r σ K w) (L : Finset (Fin r))
    (H : ∀ i, Set (s.g i).V → Prop) (t n K' B E c v m : ℕ) where
  i : ℕ
  W : Set (s.p i).B
  U : Set (s.g i).V
  a : Book (s.p i) L h n K c (c*B) v m W U
  ls : TwoLists (s.p i) W U (lost (s.p i) L) t
  dom : ∀ Z ⊆ U, H i Z
  ctl : ControlledOverlap a.q U h n K' B (E+B*B) c
variable {s : FailedC F d h r σ K w} {H : ∀ i, Set (s.g i).V → Prop}
def Large (s : FailedC F d h r σ K w) (L : Finset (Fin r))
    (H : ∀ i, Set (s.g i).V → Prop) (t n K' B E c v m : ℕ) :=
  ∀ j, ∃ z : Work s L H t n K' B E c v m, j < (s.p z.i).κ z.W z.U
theorem prepare (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (large : Large s L H t n K' B E c v m) (j : ℕ) :
    ∃ z : Work s L H t n K' B E c v m, ∃ D ⊆ z.U, (∀ x ∈ D, z.a.many x j) ∧
      ∃ R : Record (s.p z.i) h n K' B E D,
        j < (s.p z.i).κ (z.W ∩ touched (s.p z.i) L R.C) R.Y := by
  let v' := v + n*(m*(c*B)+v)
  obtain ⟨M,hm⟩ := esc v' (K+n*j)
  obtain ⟨N,hn⟩ := prod j
  obtain ⟨z,big⟩ := large (N+M)
  let p := s.p z.i
  obtain ⟨U,sub,high,thick⟩ := (p.kappa_large _ _ _).mp big
  let D := {x | x ∈ U ∧ z.a.many x j}
  have du : D ⊆ U := fun _ h => h.1
  have trace (a) : p.κ {b | b ∈ z.W ∧ a ∈ z.a.J b} U ≤ v' :=
    (p.kappa_mono (Set.Subset.refl _) sub).trans
      ((z.a.traces a).trans (Nat.le_add_right _ _))
  have loss : χ (s.g z.i).G (U \ D) ≤ M := by
    refine (chi_mono _ ?_).trans
      (hm z.i z.W U (sub.trans z.a.sub)
        (Positions.restrictLists z.ls (Set.Subset.refl _) sub)
        (fun x hx => (Nat.le_add_left M N).trans_lt (thick x hx)) z.a.J
        (fun b => (z.a.width b).trans (Nat.le_add_right _ _)) trace)
    intro x hx
    have fail : ¬ z.a.many x j := fun h => hx.2 ⟨hx.1,h⟩
    unfold Book.many at fail
    push Not at fail
    obtain ⟨S,sz,low⟩ := fail
    exact ⟨hx.1,S,sz.trans (Nat.le_add_left _ _),low⟩
  have tall : N+M < p.κ z.W U :=
    (p.kappa_large _ _ _).mpr ⟨U,Set.Subset.refl _,high,thick⟩
  have num := shrinkRows tall loss
  have dz := du.trans sub
  exact ⟨z,D,dz,fun _ hx => hx.2,hn z.i z.W D (dz.trans z.a.sub)
    (Positions.restrictLists z.ls (Set.Subset.refl _) dz) (z.dom D dz) num⟩
theorem advance (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (large : Large s L H t n K' B E c v m) :
    ∃ v', Large s L H t n K' B E c v' (m+1) := by
  choose z D sub many R num using prepare esc prod large
  obtain ⟨T,erased⟩ := eraseSequence (fun j => s.g (z j).i)
    (fun j => s.p (z j).i) (fun j => (z j).W) D L
    (fun j => s.reg (z j).i) (fun j => (sub j).trans (z j).a.sub) R num
  refine ⟨v+B+B+T,?_⟩
  intro k
  let e := k + (E+B*B)
  obtain ⟨j,late,R',gt,tr⟩ := erased (k+(E+B*B)+e+e+c)
  have past (x) (hx : x ∈ D j) : (z j).a.many x e := by
    intro S hs
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left n (show e ≤ j by omega)) _)
      (many j x hx S hs)
  obtain ⟨d,sz⟩ := (z j).a.step R' (z j).ctl (sub j) k e le_rfl past gt tr
  exact ⟨⟨(z j).i,d.V,d.Y,d.append,Positions.restrictLists (z j).ls d.sub d.rows,
    fun Z hz => (z j).dom Z (hz.trans d.rows),
    fun Z hz => (z j).ctl Z (hz.trans d.rows)⟩,sz⟩
theorem designate (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (ready : ∀ b, ∃ i W U q, U ⊆ (s.p i).X ∧ TwoLists (s.p i) W U (lost (s.p i) L) t ∧
      (∀ Z ⊆ U, H i Z) ∧ ControlledOverlap q U h n K' B (E+B*B) c ∧
      (∀ x ∈ U, K+n*c < q.ν ((s.p i).support x)) ∧ b < (s.p i).κ W U)
    (m : ℕ) : Books s L t n c (c*B) m := by
  have seq (j : ℕ) : ∃ v, Large s L H t n K' B E c v j := by
    induction j with
    | zero =>
      refine ⟨1,?_⟩
      intro b
      obtain ⟨i,W,U,q,sub,ls,dom,ctl,big,num⟩ := ready b
      exact ⟨⟨i,W,U,Book.start q sub big,ls,dom,ctl⟩,num⟩
    | succ j ih =>
      obtain ⟨_,large⟩ := ih
      exact advance esc prod large
  obtain ⟨v,large⟩ := seq m
  refine ⟨v,?_⟩
  intro b
  obtain ⟨z,big⟩ := large b
  exact ⟨z.i,z.W,z.U,z.ls,big,⟨z.a⟩⟩
end
end GS.Designation
end
section
namespace GS.Overlap
open Records Positions
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d t c : ℕ} {p : Blocks g r} {X : Set g.V}
  {w : ℕ → ℕ} {F : Graph → Prop}
theorem hitting (q : Proxy p) (u : Record p h n K B E X) (y : g.V) (t : ℕ)
    (low : ∀ i, (next q u.C u.R i).ν (p.support y) ≤ t) :
    ∃ H : Finset u.A, H.card ≤ r*t*B ∧
      ∀ z ∈ u.C, Disjoint (u.R z) H → q.ν (p.support z ∩ p.support y) ≤ r*t := by
  let E := fun i => heavy q u.C i (p.support y) t
  have num (i) : mat u.R (E i) ≤ t := (score_le _ _ _ _ _ t).mp (low i)
  choose D hd eq using fun i => matWitness u.R (E i)
  let M := Finset.univ.biUnion D
  have bd : M.card ≤ r*t := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (D i).card) t
      (fun i _ => (eq i).le.trans (num i))
  refine ⟨M.biUnion u.R, (RoundData.sizeUnion _ _ _ u.lengths.1).trans
    (Nat.mul_le_mul_right _ bd),?_⟩
  intro z hz dis
  have avoid (i) : q.ν (p.support y ∩ p.slice i z) ≤ t := by
    by_contra! high
    have fresh : z ∉ D i := by
      intro mem
      have own := (u.owns z z).mpr rfl
      exact Finset.disjoint_left.mp dis own (Finset.mem_biUnion.mpr
        ⟨z,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩,own⟩)
    have valid : Eligible u.R (E i) (insert z (D i)) := by
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|mx
        · exact ⟨hz,high⟩
        · exact (hd i).1 mx
      · have sub (x) (hx : x ∈ D i) : u.R x ⊆ M.biUnion u.R :=
          Finset.subset_biUnion_of_mem _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
        intro x hx v hv ne
        rcases Finset.mem_insert.mp hx with rfl|mx <;> rcases Finset.mem_insert.mp hv with rfl|mv
        · exact (ne rfl).elim
        · exact dis.mono_right (sub v mv)
        · exact (dis.mono_right (sub x mx)).symm
        · exact (hd i).2 x mx v mv ne
    have b := matBound _ valid
    rw [Finset.card_insert_of_notMem fresh,eq] at b
    omega
  let U := fun S : Finset (Fin r) => {v | v ∈ p.support y ∧ ∃ i ∈ S, v ∈ p.slice i z}
  have aux (S) : q.ν (U S) ≤ S.card*t := by
    induction S using Finset.induction_on with
    | empty =>
      exact (q.dom _).trans ((p.card _).trans (by simp [U]))
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      refine le_trans (q.mono ?_) ((q.add _ _).trans (Nat.add_le_add ih (avoid i)))
      rintro v ⟨hy,j,hj,hv⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr ⟨hy,hv⟩
      · exact Or.inl ⟨hy,j,hj,hv⟩
  have b := aux Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at b
  refine le_trans (q.mono ?_) b
  rintro v ⟨⟨i,hv⟩,hy⟩
  exact ⟨hy,i,Finset.mem_univ _,hv⟩
theorem stableRows (q : Proxy p) (X : Set g.V) (a b : ℕ)
    (big : Fintype.card (Fin r → Bool)*b < χ g.G X) :
    ∃ Y ⊆ X, b < χ g.G Y ∧ ∀ i, (∀ x ∈ Y, a < q.ν (p.slice i x)) ∨
      (∀ x ∈ Y, q.ν (p.slice i x) ≤ a) := by
  let test := fun x (i : Fin r) => decide (a < q.ν (p.slice i x))
  let Z := fun f => {x | x ∈ X ∧ test x = f}
  by_cases small : ∀ f, χ g.G (Z f) ≤ b
  · have le := chi_cover g.G Finset.univ Z b (fun f _ => small f)
    rw [Finset.card_univ] at le
    refine (big.not_ge ((chi_mono _ ?_).trans le)).elim
    exact fun x hx => ⟨test x,Finset.mem_univ _,hx,rfl⟩
  push Not at small
  obtain ⟨f,hf⟩ := small
  refine ⟨Z f,fun _ hx => hx.1,hf,?_⟩
  intro i
  by_cases h : f i = true
  · exact Or.inl fun x hx => of_decide_eq_true ((congrFun hx.2 i).trans h)
  · exact Or.inr fun x hx => le_of_not_gt fun gt =>
      h ((congrFun hx.2 i).symm.trans (decide_eq_true gt))
variable {s : FailedC F d h r σ k w} {L : Finset (Fin r)}
    {H : ∀ i, Set (s.g i).V → Prop}
def Long (s : FailedC F d h r σ k w) (L : Finset (Fin r)) (t : ℕ)
    (H : ∀ i, Set (s.g i).V → Prop) (n K B E l : ℕ) :=
  ∀ a, ∃ j W X Y q, Chain (s.p j) h n K B E a l q X ∧ Y ⊆ X ∧ Y ⊆ (s.p j).X ∧
    TwoLists (s.p j) W Y (lost (s.p j) L) t ∧ (∀ Z ⊆ Y, H j Z) ∧
    (∀ y ∈ Y, a < q.ν ((s.p j).support y)) ∧ a < (s.p j).κ W Y
theorem weaken {l a b} {q : Proxy p} (ch : Chain p h n K B E a l q X) (le : b ≤ a) :
    Chain p h n K B E b l q X := by
  induction ch with
  | start Y sub => exact .start Y sub
  | step prev sub u i big ih => exact .step ih sub u i (fun _ hx => le.trans_lt (big _ hx))
theorem longest (rich : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ j < (s.p i).κ W U ∧ ∀ Z ⊆ U, H i Z)
    (stop : Stops s n K B E) :
    ∃ l, Long s L t H n K B E l ∧ ¬ Long s L t H n K B E (l+1) := by
  have zero : Long s L t H n K B E 0 := by
    intro a
    obtain ⟨i,W,U,sub,ls,big,hi⟩ := rich a
    obtain ⟨Y,sy,yb,ys⟩ := ((s.p i).kappa_large _ _ _).mp big
    exact ⟨i,W,U,Y,base _,.start U sub,sy,sy.trans sub,
      Positions.restrictLists ls (Set.Subset.refl _) sy,fun Z sz => hi _ (sz.trans sy),
      fun y hy => (ys y hy).trans_le ((s.p i).mono Set.inter_subset_right),
      ((s.p i).kappa_large _ _ _).mpr ⟨Y,Set.Subset.refl _,yb,ys⟩⟩
  by_contra! no
  obtain ⟨l,a,hl⟩ := stop
  have all : ∀ b, Long s L t H n K B E b := Nat.rec zero no
  obtain ⟨i,W,X,Y,q,ch,sy,_,_,_,large,big⟩ := all l a
  obtain ⟨Z,sz,gt,_⟩ := ((s.p i).kappa_large _ _ _).mp big
  exact gt.not_ge ((chi_mono _ sz).trans (hl i q X ch Y sy large))
theorem claim16 (rich : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ j < (s.p i).κ W U ∧ ∀ Z ⊆ U, H i Z)
    (stop : Stops s n K B E) :
    ∃ c, ∀ b, ∃ i W U q, U ⊆ (s.p i).X ∧ TwoLists (s.p i) W U (lost (s.p i) L) t ∧
      (∀ Z ⊆ U, H i Z) ∧ ControlledOverlap q U h n K B E c ∧
      (∀ x ∈ U, k+n*c < q.ν ((s.p i).support x)) ∧ b < (s.p i).κ W U := by
  obtain ⟨l,long,no⟩ := longest rich stop
  unfold Long at no
  push Not at no
  obtain ⟨a,ha⟩ := no
  refine ⟨r*a,?_⟩
  intro b
  let M := a + b + k+n*(r*a) + Fintype.card (Fin r → Bool)*b
  obtain ⟨i,W,X,Y,q,ch,xy,sub,ls,dom,large,big⟩ := long M
  obtain ⟨Z,zy,zbig,cost⟩ := ((s.p i).kappa_large _ _ _).mp big
  obtain ⟨U,uz,ub,flat⟩ := stableRows q Z a b (lt_of_le_of_lt (by dsimp [M]; omega) zbig)
  have uy := uz.trans zy
  have keep (V) (sv : V ⊆ U) := Positions.restrictLists ls (Set.Subset.refl _) (sv.trans uy)
  have mass (x) (hx : x ∈ U) := cost x (uz hx)
  refine ⟨i,W,U,q,uy.trans sub,keep U (Set.Subset.refl _),fun V sv => dom _ (sv.trans uy),?_,
    fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (large x (uy hx)),
    ((s.p i).kappa_large _ _ _).mpr ⟨U,Set.Subset.refl _,ub,
      fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (mass x hx)⟩⟩
  intro V vu recd
  have sy := recd.rows.trans (recd.sub.trans vu)
  let R := fun j => next q recd.C recd.R j
  let bad := fun j => {y | y ∈ recd.Y ∧ a < (R j).ν ((s.p i).support y)}
  have low (j) : χ (s.g i).G (bad j) ≤ a := by
    rcases flat j with hi|lo
    · have hq : Chain (s.p i) h n K B E a (l+1) (R j) recd.Y :=
        .step (weaken ch (by dsimp [M]; omega)) (vu.trans (uy.trans xy)) recd j
          (fun x hx => hi _ (vu hx))
      have u : bad j ⊆ U := fun _ hy => sy hy.1
      have small := ha i W recd.Y (bad j) (R j) hq (fun _ hy => hy.1)
        (u.trans (uy.trans sub)) (keep _ u) (fun S ss => dom _ (ss.trans (u.trans uy)))
        (fun _ hy => hy.2)
      exact le_of_not_gt fun gt => small.not_gt (((s.p i).kappa_large _ _ _).mpr
        ⟨_,Set.Subset.refl _,gt,fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (mass x (u hx))⟩)
    · have emp : bad j = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro y ⟨_,gt⟩
        obtain ⟨D,sz,_,good⟩ := (options _ _ _ _ _ _).mp gt
        obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt sz)
        have u := vu (recd.sub (recd.adm.sub (good z hz).1))
        exact (good z hz).2.not_ge ((q.mono Set.inter_subset_right).trans (lo _ u))
      simp [emp,chi_zero]
  let Y' := {y | y ∈ recd.Y ∧ ∀ j, (R j).ν ((s.p i).support y) ≤ a}
  refine ⟨Y',fun _ hy => hy.1,?_,?_⟩
  · have bound := chi_cover (s.g i).G Finset.univ bad a (fun j _ => low j)
    rw [Finset.card_univ,Fintype.card_fin] at bound
    refine (chi_mono _ ?_).trans bound
    rintro y ⟨hy,hn⟩
    have ex : ¬ ∀ j, (R j).ν ((s.p i).support y) ≤ a := fun he => hn ⟨hy,he⟩
    push Not at ex
    obtain ⟨j,hj⟩ := ex
    exact ⟨j,Finset.mem_univ _,hy,hj⟩
  · choose! H hH hsmall using fun y (hy : y ∈ Y') => hitting q recd y a hy.2
    refine ⟨fun y => if y ∈ Y' then H y else ∅,?_,?_⟩
    · intro y
      dsimp only
      split
      · exact hH y ‹_›
      · simp
    · intro z hz y hy
      dsimp only
      rw [if_pos hy]
      exact hsmall y hy z hz
end
end GS.Overlap
end
section
namespace GS.Overlap
open Records SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d u m c a z t l Q : ℕ} {p : Blocks g r}
    {U X : Set g.V} {W : Set p.B} {i : Fin r} {w : ℕ → ℕ} {F : Graph → Prop}
    {I : Type} [Fintype I] {S : I → Set p.B} {T : Finset g.V} {Z : Finset p.B}
structure Selected (p : Blocks g r) (h n K B u : ℕ) (i : Fin r)
    (T : Finset g.V) (Z : Finset p.B) (S : I → Set p.B) where
  row : Fin u → I → g.V
  block : I → p.B
  blocks : ∀ j, block j ∈ S j
  adj : ∀ k j, g.G.Adj (row k j) (p.pos (block j,i))
  inj : ∀ k j l v, row k j = row l v → k = l ∧ j = v
  avoid : ∀ k j, row k j ∉ T
  inside : ∀ k j, row k j ∈ p.X
  anti : 2 ≤ h → ∀ k j l v, ¬ g.G.Adj (row k j) (row l v)
  antitop : 2 ≤ h → ∀ k j y, y ∈ T → ¬ g.G.Adj (row k j) y
  miss : ∀ k j b, b ∈ Z → b ∉ p.support (row k j)
  priv : ∀ k j (A : Finset g.V), ↑A ⊆ (↑T : Set g.V) ∪ Set.range (Function.uncurry row) →
    A.card ≤ n → K < p.ρ (p.kept (↑A) (row k j))
  few : ∀ v k, (Finset.univ.filter fun j => block v ∈ p.support (row k j)).card ≤ B
def reserveCost (c a b : ℕ) := c*(2^(a+c)*b)
def badCost (c a z n B : ℕ) := a + z*B + c*B + 2^(a+c)*n
def budget (c B n b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | u+1, a, z => max (c * badCost c a z n B)
    (budget c B n b u (a+c) (z + reserveCost c a b))
def Supply (p : Blocks g r) (h n K B u : ℕ) (w : ℕ → ℕ)
    (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r) : Prop :=
  ∀ {I : Type} [Fintype I] (c a z Q : ℕ), Fintype.card I ≤ c →
    budget c B n (w K) u a z ≤ Q →
    ∀ (T : Finset g.V) (Z : Finset p.B), T.card ≤ a → Z.card ≤ z → ↑T ⊆ X → ↑Z ⊆ W →
    ∀ S : I → Set p.B, (∀ j, S j ⊆ W) → (∀ j, Q < q.ν (S j)) →
      Nonempty (Selected p h n K B u i T Z S)
section Pick
theorem countMeet {α β : Type} (D : Finset α) (J : α → Finset β)
    (sep : Separated J D) (A : Finset β) :
    (D.filter fun x => ¬ Disjoint (J x) A).card ≤ A.card := by
  let R := D.filter fun x => ¬ Disjoint (J x) A
  by_cases ne : Nonempty β
  · let := ne
    have pick (x) (hx : x ∈ R) := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2
    choose! f hf hg using pick
    apply Finset.card_le_card_of_injOn f (fun x hx => hg x hx)
    intro x hx y hy eq
    by_contra hne
    have dis := sep _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1 hne
    exact Finset.disjoint_left.mp dis (hf _ hx) (eq.symm ▸ hf _ hy)
  · have empty : R = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact ne ⟨(Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2).choose⟩
    exact (show R.card ≤ A.card by simp [empty])
def testsFor (n : ℕ) (D : Finset g.V) :=
  D.powerset.filter (fun A => A.card ≤ n)
theorem testCount (D : Finset g.V) (bound : D.card ≤ a+c) :
    (testsFor n D).card ≤ 2^(a+c) := by
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) bound
variable (R : Record p h n K B E U)
theorem sampleRows (D : I → Finset g.V)
    (sep : ∀ j, Separated R.R (D j)) (sub : ∀ j, D j ⊆ R.C)
    (top : ↑T ⊆ R.domain) (ready : ∀ b ∈ Z, b ∉ R.exceptional)
    (ci : Fintype.card I ≤ c) (ta : T.card ≤ a) (zz : Z.card ≤ z)
    (big : ∀ j, c * badCost c a z n B < (D j).card) :
    ∃ f : I → g.V, (∀ j, f j ∈ D j) ∧ Function.Injective f ∧
      (∀ j, f j ∉ T) ∧ (∀ j b, b ∈ Z → b ∉ p.support (f j)) ∧
      (∀ j v, j ≠ v → Disjoint (R.R (f j)) (R.R (f v))) ∧
      ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K < p.ρ (p.support (f j) \ seen p A) := by
  let X := ∀ j, ↥(D j)
  let val := fun (f : X) j => (f j).val
  let others := fun (j : I) f => (Finset.univ.erase j).image (val f)
  let hit := fun j L => (D j).filter fun y => ¬ Disjoint (R.R y) L
  let test := fun A => R.C.filter fun y => p.ρ (p.support y \ seen p A) ≤ K
  let excl := fun j (f : X) =>
    ((T ∪ Z.biUnion (fun b => hit j (R.I b))) ∪
      (others j f).biUnion (fun y => hit j (R.R y))) ∪
      (testsFor n (T ∪ others j f)).biUnion test
  let bad := fun j f => Finset.univ.filter fun y : D j => y.val ∈ excl j f
  have stable (j) (f : X) (v : D j) : bad j (Function.update f j v) = bad j f := by
    have eq : others j (Function.update f j v) = others j f := by
      apply Finset.image_congr
      intro l hl
      simp only [val,Function.update_of_ne (Finset.mem_erase.mp hl).1]
    simp only [bad,excl,eq]
  have few (j) (f : X) : (bad j f).card ≤ badCost c a z n B := by
    have oc : (others j f).card ≤ c :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans ci)
    have tc : (T ∪ others j f).card ≤ a+c :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ta oc)
    have low (A) (hA : A ∈ testsFor n (T ∪ others j f)) : (test A).card ≤ n := by
      obtain ⟨ha,le⟩ := Finset.mem_filter.mp hA
      refine R.adm.test A ?_ le
      intro x hx
      rcases Finset.mem_union.mp ((Finset.mem_powerset.mp ha) hx) with y|y
      · exact top y
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp y
      exact R.adm.sub (sub l (f l).property)
    refine le_trans (Finset.card_le_card_of_injOn (t := excl j f) Subtype.val
      (fun _ hx => (Finset.mem_filter.mp hx).2) Subtype.val_injective.injOn) ?_
    unfold excl badCost
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ta ?_)) ?_)) ?_)
    · exact (Finset.card_biUnion_le_card_mul _ _ B (fun b _ =>
        (countMeet (D j) R.R (sep j) _).trans (R.lengths.2 b))).trans
        (Nat.mul_le_mul_right B zz)
    · exact (Finset.card_biUnion_le_card_mul _ _ B (fun y _ =>
        (countMeet (D j) R.R (sep j) _).trans (R.lengths.1 y))).trans
        (Nat.mul_le_mul_right B oc)
    · exact (Finset.card_biUnion_le_card_mul _ _ n low).trans
        (Nat.mul_le_mul_right n (testCount _ tc))
  obtain ⟨f,hf⟩ := sample (fun i => ↥(D i)) bad stable few
    (fun i => by simpa using lt_of_le_of_lt (Nat.mul_le_mul_right _ ci) (big i))
  have no (j) : val f j ∉ excl j f :=
    fun h => hf j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have dis (j v) (ne : j ≠ v) : Disjoint (R.R (val f j)) (R.R (val f v)) := by
    by_contra hn
    apply no j
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨val f v,Finset.mem_image.mpr
      ⟨v,Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩,rfl⟩,
      Finset.mem_filter.mpr ⟨(f j).property,hn⟩⟩
  refine ⟨val f,fun j => (f j).property,?_,?_,?_,dis,?_⟩
  · intro j v eq
    by_contra ne
    exact Finset.disjoint_left.mp (dis j v ne) ((R.owns _ _).mpr rfl)
      ((R.owns _ _).mpr eq)
  · exact fun j h => no j (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ h)))
  · intro j b hb h
    apply no j
    have nn := R.meet _ (sub _ (f j).property) b h (ready b hb)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨(f j).property,
        fun d => nn d.symm⟩⟩)))
  · intro j A s l
    by_contra! low
    exact no j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr s,l⟩,
      Finset.mem_filter.mpr ⟨sub j (f j).property,low⟩⟩))
end Pick
def Termination (s : FailedC F d h r σ K w) (n B m : ℕ) : Prop :=
  ∃ t, ∀ j (q : Proxy (s.p j)) (X : Set (s.g j).V) (W : Set (s.p j).B) (i : Fin r),
    X ⊆ (s.p j).X → Witness q (fun u => (u+1)^(r*m)*w u) →
    Supply (s.p j) h n K B m w q X W i →
    t < χ (s.g j).G X → (∀ x ∈ X, t < q.ν (W ∩ (s.p j).slice i x)) → False
theorem reserve {b : ℕ} (reg : p.Regular σ w) (f : I → g.V)
    (ci : Fintype.card I ≤ c) (ta : T.card ≤ a)
    (loss : ∀ j, p.ρ (p.support (f j) \ W) ≤ b)
    (test : ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K+b < p.ρ (p.support (f j) \ seen p A)) :
    ∃ H : Finset p.B, ↑H ⊆ W ∧ H.card ≤ reserveCost c a (w K) ∧
      ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K < p.ρ (↑H ∩ (p.support (f j) \ seen p A)) := by
  let := p.fin
  let D := fun j => T ∪ (Finset.univ.erase j).image f
  let L := fun j => testsFor n (D j)
  have ll (j) : (L j).card ≤ 2^(a+c) := testCount _
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ta (Finset.card_image_le.trans ((Finset.card_le_univ _).trans ci))))
  have one (j) (A : Finset g.V) (ha : A ∈ L j) :
      ∃ V : Finset p.B, ↑V ⊆ W ∩ (p.support (f j) \ seen p A) ∧ V.card ≤ w K ∧ K < p.ρ ↑V := by
    obtain ⟨sub,le⟩ := Finset.mem_filter.mp ha
    have gt := test j A (Finset.mem_powerset.mp sub) le
    have high : K < p.ρ (W ∩ (p.support (f j) \ seen p A)) := by
      by_contra! low
      refine gt.not_ge ((p.mono ?_).trans ((p.subadd _ _).trans (Nat.add_le_add low (loss j))))
      intro u hu
      exact (em (u ∈ W)).imp (fun h => ⟨h,hu⟩) (fun h => ⟨hu.1,h⟩)
    obtain ⟨V,hv,card,good⟩ := reg.2.2 _ _ high
    refine ⟨(Set.toFinite V).toFinset,?_⟩
    rw [Set.Finite.coe_toFinset,← Set.ncard_eq_toFinset_card]
    exact ⟨hv,card,good⟩
  choose! V inside bound ok using one
  let H := Finset.univ.biUnion fun j => (L j).biUnion (V j)
  refine ⟨H,?_,?_,?_⟩
  · intro u hu
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨A,ha,hv⟩ := Finset.mem_biUnion.mp h
    exact (inside j A ha hv).1
  · refine (Finset.card_biUnion_le_card_mul _ _ (2^(a+c) * w K) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using ci))
    intro j _
    exact (Finset.card_biUnion_le_card_mul _ _ _ (bound j)).trans
      (Nat.mul_le_mul_right _ (ll j))
  · intro j A sub le
    have ha : A ∈ L j := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,le⟩
    refine (ok j A ha).trans_le (p.mono ?_)
    intro u hu
    exact ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨A,ha,hu⟩⟩,
      (inside j A ha hu).2⟩
theorem fewLists {A : Type} (J : I → Finset A) (D : Finset A)
    (dis : ∀ j v, j ≠ v → Disjoint (J j) (J v)) {P : I → Prop}
    (hit : ∀ j, P j → ¬ Disjoint D (J j)) :
    (Finset.univ.filter P).card ≤ D.card :=
  (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    show ¬ Disjoint (J j) D from fun e => hit j (Finset.mem_filter.mp hj).2 e.symm⟩)).trans
    (countMeet Finset.univ J (fun j _ v _ => dis j v) D)
theorem prepend {f : I → g.V} {H : Finset p.B}
    (tail : Selected p h n K B u i (T ∪ Finset.univ.image f) (Z ∪ H)
      (fun j => S j ∩ p.slice i (f j)))
    (inj : Function.Injective f)
    (sub : ∀ j, f j ∈ p.X) (avoid : ∀ j, f j ∉ T)
    (ind : 2 ≤ h → ∀ j v, ¬ g.G.Adj (f j) (f v))
    (anti : 2 ≤ h → ∀ j y, y ∈ T → ¬ g.G.Adj (f j) y)
    (miss : ∀ j b, b ∈ Z → b ∉ p.support (f j))
    (priv : ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K < p.ρ (↑H ∩ (p.support (f j) \ seen p A)))
    (few : ∀ v, (Finset.univ.filter fun j => tail.block v ∈ p.support (f j)).card ≤ B) :
    Nonempty (Selected p h n K B (u+1) i T Z S) := by
  let r : Fin (u+1) → I → g.V := Fin.cons f tail.row
  have zero (j) : r 0 j = f j := rfl
  have succ (k : Fin u) (j) : r k.succ j = tail.row k j := rfl
  have ft (j) : f j ∈ T ∪ Finset.univ.image f :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ _))
  have up (A : Finset g.V) (sub : ↑A ⊆ (↑T : Set g.V) ∪ Set.range (Function.uncurry r)) :
      ↑A ⊆ (↑(T ∪ Finset.univ.image f) : Set g.V) ∪ Set.range (Function.uncurry tail.row) := by
    intro y hy
    rcases sub hy with h|⟨⟨k,j⟩,rfl⟩
    · exact Or.inl (Finset.mem_union_left _ h)
    cases k using Fin.cases with
    | zero => exact Or.inl (ft _)
    | succ k => exact Or.inr ⟨(k,j),rfl⟩
  refine ⟨⟨r,tail.block,fun j => (tail.blocks j).1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact Fin.forall_fin_succ.mpr ⟨fun j => (tail.blocks j).2,tail.adj⟩
  · intro k j l v eq
    cases k using Fin.cases <;> cases l using Fin.cases
    · exact ⟨rfl,inj eq⟩
    · rename_i l
      exact (tail.avoid l v (by rw [← succ,← eq,zero]; exact ft j)).elim
    · rename_i k
      exact (tail.avoid k j (by rw [← succ,eq,zero]; exact ft v)).elim
    · rename_i k l
      obtain ⟨rfl,rfl⟩ := tail.inj k j l v eq
      exact ⟨rfl,rfl⟩
  · exact Fin.forall_fin_succ.mpr ⟨avoid,fun k j h => tail.avoid k j (Finset.mem_union_left _ h)⟩
  · exact Fin.forall_fin_succ.mpr ⟨sub,tail.inside⟩
  · intro hh k j l v
    cases k using Fin.cases <;> cases l using Fin.cases
    · exact ind hh j v
    · exact fun e => tail.antitop hh _ v _ (ft j) e.symm
    · exact tail.antitop hh _ j _ (ft v)
    · exact tail.anti hh _ j _ v
  · intro hh
    exact Fin.forall_fin_succ.mpr ⟨anti hh,
      fun k j y hy => tail.antitop hh k j y (Finset.mem_union_left _ hy)⟩
  · exact Fin.forall_fin_succ.mpr ⟨miss,
      fun k j b hb => tail.miss k j b (Finset.mem_union_left _ hb)⟩
  · intro k j A ha le
    cases k using Fin.cases with
    | succ k => exact tail.priv k j A (up A ha) le
    | zero =>
      let M := T ∪ (Finset.univ.erase j).image f
      refine (priv j (A ∩ M) Finset.inter_subset_right
        ((Finset.card_le_card Finset.inter_subset_left).trans le)).trans_le (p.mono ?_)
      rintro b ⟨hb,hb',hn⟩
      refine ⟨hb',?_⟩
      intro y hy ne
      rcases ha hy with ht|⟨⟨l,v⟩,rfl⟩
      · exact fun seen => hn ⟨y,Finset.mem_inter.mpr ⟨hy,Finset.mem_union_left _ ht⟩,seen⟩
      cases l using Fin.cases with
      | zero =>
        have vj : v ≠ j := fun e => ne (congrArg f e)
        exact fun seen => hn ⟨f v,Finset.mem_inter.mpr ⟨hy,Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨vj,Finset.mem_univ _⟩,rfl⟩)⟩,seen⟩
      | succ l => exact tail.miss l v b (Finset.mem_union_right _ hb)
  · exact fun v => Fin.forall_fin_succ.mpr ⟨few v,tail.few v⟩
variable {q q' : Proxy p}
theorem supplyZero : Supply p h n K B 0 w q X W i := by
  intro I _ c a z Q ci budget T Z ta zz sub inside S mem high
  let := p.fin
  have ok (j) : (S j).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp ((Nat.zero_lt_of_lt (high j)).trans_le ((q.dom _).trans (p.card _)))
  choose b hb using ok
  exact ⟨⟨fun k => Fin.elim0 k,b,hb,fun k => Fin.elim0 k,fun k => Fin.elim0 k,
    fun k => Fin.elim0 k,fun k => Fin.elim0 k,fun _ k => Fin.elim0 k,
    fun _ k => Fin.elim0 k,fun k => Fin.elim0 k,fun k => Fin.elim0 k,
    fun _ k => Fin.elim0 k⟩⟩
theorem Supply.restrict (old : Supply p h n K B u w q X W i)
    {X' : Set g.V} {W' : Set p.B} (xs : X' ⊆ X) (ws : W' ⊆ W)
    (dom : ∀ S, q'.ν S ≤ q.ν S) : Supply p h n K B u w q' X' W' i := by
  intro I _ c a z Q ci budget T Z ta zz sub inside S mem high
  exact old c a z Q ci budget T Z ta zz (sub.trans xs) (inside.trans ws)
    S (fun j => (mem j).trans ws) (fun j => (high j).trans_le (dom _))
theorem Supply.step {b : ℕ} (old : Supply p h n K B u w q X W i)
    (reg : p.Regular σ w) (sub : X ⊆ p.X) (loss : ∀ x ∈ X, p.ρ (p.support x \ W) ≤ b)
    (R : Record p h n (K+b) B E U) (us : U ⊆ X) :
    Supply p h n K B (u+1) w (next q R.C R.R i) R.Y (W \ R.exceptional) i := by
  intro I _ c a z Q ci budget T Z ta zz top inside S mem high
  rw [Overlap.budget,max_le_iff] at budget
  have one (j) := (options q R.C R.R i _ Q).mp (high j)
  choose D big sep good using one
  have top' : ↑T ⊆ R.domain := top.trans R.rows
  have subC (j) : D j ⊆ R.C := fun _ hx => (good j _ hx).1
  obtain ⟨f,hf,inj,av,miss,dis,test⟩ := sampleRows R D sep subC top'
    (fun b hb => (inside hb).2) ci ta zz (fun j => lt_of_le_of_lt budget.1 (big j))
  have fc (j) : f j ∈ R.C := subC j (hf j)
  have fx (j) : f j ∈ X := us (R.sub (R.adm.sub (fc j)))
  obtain ⟨H,hw,card,priv⟩ := reserve reg f ci ta (fun j => loss _ (fx j)) test
  have ts : ↑(T ∪ Finset.univ.image f) ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with ht|ht
    · exact us (R.sub (top' ht))
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact fx j
  have zs : ↑(Z ∪ H) ⊆ W := by
    intro b hb
    exact (Finset.mem_union.mp hb).elim (fun a => (inside a).1) (fun a => hw a)
  obtain ⟨tail⟩ := old c (a+c) (z + reserveCost c a (w K)) Q ci budget.2
    (T ∪ Finset.univ.image f) (Z ∪ H)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ta
      (Finset.card_image_le.trans (by simpa using ci))))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add zz card)) ts zs
    (fun j => S j ∩ p.slice i (f j)) (fun j _ h => (mem j h.1).1)
    (fun j => (good j _ (hf j)).2)
  refine prepend tail inj (fun j => sub (fx j)) av
    (fun hh j v => R.adm.ind hh _ (fc j) _ (fc v))
    (fun hh j y hy e => R.anti hh _ (top hy) _ (fc j) e.symm) miss priv ?_
  intro v
  have outside := (mem v (tail.blocks v).1).2
  exact (fewLists (fun j => R.R (f j)) (R.I (tail.block v)) dis
    (fun j h => R.meet _ (fc j) _ h outside)).trans (R.lengths.2 _)
def Ended (p : Blocks g r) (h n K B m t : ℕ) (w : ℕ → ℕ) :=
  ∀ (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r),
    X ⊆ p.X → Witness q (fun u => (u+1)^(r*m)*w u) →
    Supply p h n K B m w q X W i →
    t < χ g.G X → (∀ x ∈ X, t < q.ν (W ∩ p.slice i x)) → False
theorem countChain (reg : p.Regular σ w) (stop : Ended p h n K B m t w)
    (ch : Chain p h n (K+r*m*E) B E (t+r*m*E) l q X)
    (len : l ≤ r*m+1) (large : t+r*m*E < χ g.G X) :
    X ⊆ p.X ∧ Witness q (fun u => (u+1)^l*w u) ∧
    ∃ (W : Set p.B) (N : Fin r → ℕ), (∑ i, N i) = l ∧
      (∀ x ∈ X, p.ρ (p.support x \ W) ≤ l*E) ∧
      ∀ i, N i ≤ m ∧ Supply p h n K B (N i) w q X W i := by
  induction ch with
  | start X sub =>
    refine ⟨sub,?_,Set.univ,fun _ => 0,by simp,?_,fun _ => ⟨Nat.zero_le _,supplyZero⟩⟩
    · intro u S gt
      simpa only [pow_zero,one_mul,base] using reg.2.2 u S gt
    · intro x _
      exact (p.card _).trans (by simp)
  | @step l q X prev U us R i big ih =>
    have ys := R.rows.trans R.sub
    have lu : t+r*m*E < χ g.G U := large.trans_le (chi_mono _ ys)
    have ll : l ≤ r*m := by omega
    obtain ⟨sub,hw,W,N,sum,loss,all⟩ := ih (by omega) (lu.trans_le (chi_mono _ us))
    have low (x) (hx : x ∈ X) : p.ρ (p.support x \ W) ≤ r*m*E :=
      (loss x hx).trans (Nat.mul_le_mul_right E ll)
    have strict : N i < m := by
      by_contra! hge
      have eq : N i = m := le_antisymm (all i).1 hge
      have wit : Witness q (fun u => (u+1)^(r*m)*w u) := by
        intro u S gt
        obtain ⟨A,sub,small,v⟩ := hw u S gt
        exact ⟨A,sub,small.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ll)),v⟩
      have sp : Supply p h n K B m w q U W i := by
        rw [← eq]
        exact Supply.restrict (all i).2 us Set.Subset.rfl (fun _ => le_rfl)
      apply stop q U W i (us.trans sub) wit sp (lt_of_le_of_lt (Nat.le_add_right _ _) lu)
      intro x hx
      by_contra! small
      refine (big x hx).not_ge ((q.mono ?_).trans ((q.add _ _).trans
        (Nat.add_le_add small ((q.dom _).trans (low x (us hx))))))
      intro b hb
      exact (em (b ∈ W)).imp (fun h => ⟨h,hb⟩) (fun h => ⟨⟨i,hb⟩,h⟩)
    refine ⟨ys.trans (us.trans sub),?_,W \ R.exceptional,
      fun j => N j + if i = j then 1 else 0,?_,?_,?_⟩
    · have wh := supportWitness q R.C R.R i hw
      simpa only [pow_succ',Nat.mul_assoc] using wh
    · simp [Finset.sum_add_distrib,sum]
    · intro x hx
      rw [Nat.succ_mul]
      refine (p.mono ?_).trans ((p.subadd _ _).trans
        (Nat.add_le_add (loss x (us (ys hx))) (R.error x hx)))
      rintro b ⟨hb,no⟩
      exact (em (b ∈ W)).elim (fun h => Or.inr ⟨by by_contra hn; exact no ⟨h,hn⟩,hb⟩)
        (fun h => Or.inl ⟨hb,h⟩)
    · intro j
      by_cases e : i = j
      · subst j
        simp only
        exact ⟨strict,Supply.step (all i).2 reg sub low R us⟩
      · simp only [if_neg e,Nat.add_zero]
        exact ⟨(all j).1,Supply.restrict (all j).2 (ys.trans us) Set.sdiff_subset
          (score_dom q R.C R.R i)⟩
theorem stops {s : FailedC F d h r σ K w} (term : Termination s n B m) (E : ℕ) :
    Stops s n (K+r*m*E) B E := by
  obtain ⟨t,ht⟩ := term
  refine ⟨r*m+1,t+r*m*E,?_⟩
  intro j q X ch Y sub _
  by_contra! gt
  have ended : Ended (s.p j) h n K B m t w := ht j
  obtain ⟨_,_,W,N,eq,_,all⟩ :=
    countChain (s.reg j) ended ch le_rfl (gt.trans_le (chi_mono _ sub))
  have le : ∑ i, N i ≤ r*m := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (all i).1))
  omega
theorem lowTerm {s : FailedC F (d+1) 1 r σ K w}
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k) (n B : ℕ)
    (enough : (k+d).choose k ≤ n) : Termination s n B ((k+d).choose k) := by
  let m := (k+d).choose k
  let t := budget 1 B n (w K) m 0 0
  refine ⟨t,?_⟩
  intro j q X W i _ _ supply large high
  have ne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e
    rw [e,chi_zero] at large
    omega)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z⟩ := supply (I := Unit) 1 0 0 t (by simp) le_rfl ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (fun _ => W)
    (fun _ => Set.Subset.rfl) (fun _ => (high _ hx).trans_le (q.mono Set.inter_subset_left))
  let f := fun l => z.row l ()
  let S := Finset.univ.image f
  have inj : Function.Injective f := fun l v e => (z.inj l () v () e).1
  have count : S.card = m := by simp [S,Finset.card_image_of_injective _ inj,m]
  rcases ramsey (s.g j).G S k d count.ge with ⟨A,_,hc⟩|⟨A,sub,size,ind⟩
  · exact ((clique_iff _ _).mp (clique j)) A hc
  let e : A ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using size)
  have one (v : Fin (d+1)) : ∃ l, f l = (e.symm v).val := by
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp (sub (e.symm v).property)
    exact ⟨l,eq⟩
  choose row eq using one
  apply s.fails j
  refine inducedStar (z.block ()) i (fun v => f (row v)) ?_
    (fun _ => z.inside _ _) (fun _ => z.adj _ _) ?_ ?_
  · intro v u he
    dsimp only at he
    rw [eq,eq] at he
    exact e.symm.injective (Subtype.ext he)
  · intro v u adj
    rw [eq,eq] at adj
    exact (s.g j).G.isIndepSet_iff.mp ind (e.symm v).property (e.symm u).property adj.ne adj
  · intro v
    have st : (↑S : Set (s.g j).V) ⊆ ↑(∅ : Finset (s.g j).V) ∪
        Set.range (Function.uncurry z.row) := by
      intro y hy
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hy
      exact Or.inr ⟨(l,()),rfl⟩
    refine (z.priv (row v) () S st (count.trans_le enough)).trans_le ((s.p j).mono ?_)
    rintro b ⟨hb,hn⟩
    refine ⟨hb,?_⟩
    rintro _ ⟨u,rfl⟩ ne
    exact hn _ (Finset.mem_image_of_mem f (Finset.mem_univ (row u))) ne
theorem lowStops {s : FailedC F (d+1) 1 r σ K w}
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k) (n B : ℕ)
    (enough : (k+d).choose k ≤ n) : Stops s n K B 0 := by
  simpa only [Nat.mul_zero,Nat.add_zero] using stops (lowTerm clique n B (s := s) enough) 0
end
end GS.Overlap
end
section
namespace GS.Overlap
open Records SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r d h n K B : ℕ} {p : Blocks g r}
    {i : Fin r} {T : Finset g.V} {Z : Finset p.B}
theorem prune {J : Type} [Fintype J] {m : ℕ} {S : J × Fin m → Set p.B}
    (a : Selected p (h+2) n K B d i T Z S)
    (room : Fintype.card J * (Fintype.card J * (d*B)) < m) :
    ∃ f : J → Fin m, ∀ j k, j ≠ k → ∀ x, a.block (j,f j) ∉ p.support (a.row x (k,f k)) := by
  let victims := fun (k : J) (v : J × Fin m) (x : Fin d) =>
    Finset.univ.filter fun t => a.block v ∈ p.support (a.row x (k,t))
  let targets := fun k v => Finset.univ.biUnion (victims k v)
  let bad := fun (k : J) (f : J → Fin m) =>
    (Finset.univ.erase k).biUnion (fun j => targets k (j,f j))
  have cost (k v x) : (victims k v x).card ≤ B := by
    refine (Finset.card_le_card_of_injOn (fun t => (k,t)) ?_ ?_).trans (a.few v x)
    · exact fun _ ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  have total (k v) : (targets k v).card ≤ d*B := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ (victims k v) B (fun x _ => cost k v x)
  have stable (k : J) (f : J → Fin m) (v : Fin m) : bad k (Function.update f k v) = bad k f := by
    unfold bad
    apply Finset.biUnion_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have few (k f) : (bad k f).card ≤ Fintype.card J * (d*B) :=
    (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => total _ _)).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_univ _))
  obtain ⟨f,hf⟩ := sample (fun _ : J => Fin m) bad stable few (fun _ => by simpa using room)
  refine ⟨f,?_⟩
  intro j k ne x e
  exact hf k (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩⟩)
end
end GS.Overlap
end
section
namespace GS
namespace Records
open SimpleGraph Layer
open scoped Classical
noncomputable section
namespace Serving
variable {A B : Type} {J T : B → Finset A} {R : Set B} {u m n : ℕ}
theorem peel (u : ℕ) (q : ℕ → ℕ) :
    ∃ l, ∀ {A B : Type} (J T : B → Finset A) (R : Set B) (μ : Set B → ℕ),
      μ ∅ = 0 → Monotone μ → (∀ U V, μ (U ∪ V) ≤ μ U + μ V) →
      (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
      l < μ R →
      ∃ S ⊆ R, ∃ D : Finset A, ∃ b, q b < μ S ∧
        (∀ x ∈ S, D ⊆ J x ∪ T x) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ J x, a ∈ T y → a ∉ D) ∧
        ∀ a, μ {x | x ∈ S ∧ a ∈ (J x ∪ T x) \ D} ≤ b := by
  induction u with
  | zero =>
    refine ⟨q 0,?_⟩
    intro A B J T R μ zero mono add width safe big
    refine ⟨R,Set.Subset.refl _,∅,0,big,by simp,by simp,?_⟩
    intro a
    have e : {x | x ∈ R ∧ a ∈ (J x ∪ T x) \ ∅} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx,h⟩
      simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (width x hx))] at h
    rw [e]
    exact zero.le
  | succ u ih =>
    obtain ⟨l,ih⟩ := ih
    refine ⟨q (l+l),?_⟩
    intro A B J T R μ zero mono add width safe big
    by_cases low : ∀ a, μ {x | x ∈ R ∧ a ∈ J x ∪ T x} ≤ l+l
    · exact ⟨R,Set.Subset.refl _,∅,l+l,big,by simp,by simp,by simpa using low⟩
    push Not at low
    obtain ⟨a,ha⟩ := low
    have choose : ∃ S ⊆ R, l < μ S ∧ ((∀ x ∈ S, a ∈ J x) ∨ (∀ x ∈ S, a ∈ T x)) := by
      let U := {x | x ∈ R ∧ a ∈ J x}
      let V := {x | x ∈ R ∧ a ∈ T x}
      have inc : {x | x ∈ R ∧ a ∈ J x ∪ T x} ⊆ U ∪ V := fun x hx =>
        (Finset.mem_union.mp hx.2).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨hx.1,h⟩)
      by_cases hi : l < μ U
      · exact ⟨U,Set.sep_subset _ _,hi,Or.inl (fun _ h => h.2)⟩
      have bound := ha.trans_le ((mono inc).trans (add U V))
      exact ⟨V,Set.sep_subset _ _,by omega,Or.inr (fun _ h => h.2)⟩
    obtain ⟨S,sub,hs,side⟩ := choose
    have mem (x) (hx : x ∈ S) : a ∈ J x ∪ T x :=
      Finset.mem_union.mpr (side.imp (fun h => h _ hx) (fun h => h _ hx))
    have eq (x) : (J x).erase a ∪ (T x).erase a = (J x ∪ T x).erase a := by
      ext; simp; tauto
    have small (x) (hx : x ∈ S) : ((J x).erase a ∪ (T x).erase a).card ≤ u := by
      rw [eq,Finset.card_erase_of_mem (mem x hx)]
      have := width x (sub hx)
      omega
    obtain ⟨Z,hz,D,b,gt,common,ok,cost⟩ :=
      ih (fun x => (J x).erase a) (fun x => (T x).erase a) S μ zero mono add small
        (fun x hx => (safe x (sub hx)).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hs
    refine ⟨Z,hz.trans sub,insert a D,b,gt,?_,?_,?_⟩
    · intro x hx
      have lo := common x hx
      rw [eq] at lo
      exact Finset.insert_subset (mem x (hz hx)) (lo.trans (Finset.erase_subset _ _))
    · intro x hx y hy z jx ty
      have ne : z ≠ a := by
        rintro rfl
        rcases side with j|t
        · exact Finset.disjoint_left.mp (safe y (sub (hz hy))) (j _ (hz hy)) ty
        exact Finset.disjoint_left.mp (safe x (sub (hz hx))) jx (t _ (hz hx))
      exact fun h => ok x hx y hy z (Finset.mem_erase.mpr ⟨ne,jx⟩)
        (Finset.mem_erase.mpr ⟨ne,ty⟩) ((Finset.mem_insert.mp h).resolve_left ne)
    · intro z
      refine le_trans (mono ?_) (cost z)
      rintro x ⟨hx,h⟩
      refine ⟨hx,?_⟩
      rw [eq]
      simp at h ⊢; tauto
theorem coverMatching [Finite B] (L : B → Finset A) (S : Set B) :
    ∃ E : Finset B, Eligible L S E ∧ E.card = mat L S ∧
      ∀ x ∈ S, x ∉ E → ¬ Disjoint (L x) (E.biUnion L) := by
  obtain ⟨D,hd,eq⟩ := matWitness L S
  refine ⟨D,hd,eq,?_⟩
  intro x hx no dis
  have eligible : Eligible L S (insert x D) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hx
      exact hd.1 hy
    intro i hi j hj ij
    rcases Finset.mem_insert.mp hi with rfl|mi <;>
      rcases Finset.mem_insert.mp hj with rfl|mj
    · exact (ij rfl).elim
    · exact dis.mono_right (Finset.subset_biUnion_of_mem L mj)
    · exact (dis.mono_right (Finset.subset_biUnion_of_mem L mi)).symm
    exact hd.2 i mi j mj ij
  have bound := matBound L eligible
  rw [Finset.card_insert_of_notMem no,eq] at bound
  omega
theorem sunflower (u m : ℕ) :
    ∃ l, ∀ {A B : Type} [Finite B] (J T : B → Finset A) (R : Set B),
      (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
      l < R.ncard →
      ∃ (P : Finset B) (D : Finset A), (↑P : Set B) ⊆ R ∧ m < P.card ∧
        (∀ x ∈ P, D ⊆ J x ∪ T x) ∧
        (∀ x ∈ P, ∀ y ∈ P, Disjoint (J x) (T y)) ∧
        Separated (fun x => (J x ∪ T x) \ D) P := by
  obtain ⟨l,applyPeel⟩ := peel u (fun b => m + m*u*b)
  refine ⟨l,?_⟩
  intro A B _ J T R width safe big
  let := Fintype.ofFinite B
  obtain ⟨S,sub,D,b,gt,common,ok,tr⟩ :=
    applyPeel J T R Set.ncard (Set.ncard_empty _)
      (fun _ _ h => Set.ncard_le_ncard h) Set.ncard_union_le width safe big
  let L := fun x => (J x ∪ T x) \ D
  obtain ⟨P,hp,_,hits⟩ := coverMatching L S
  refine ⟨P,D,hp.1.trans sub,?_,fun _ h => common _ (hp.1 h),?_,hp.2⟩
  · by_contra! small
    let F := P.biUnion L
    let trace := fun a => {x | x ∈ S ∧ a ∈ L x}
    have card : F.card ≤ m*u := by
      exact (Finset.card_biUnion_le_card_mul _ _ u (fun x hx =>
        (Finset.card_le_card Finset.sdiff_subset).trans (width _ (sub (hp.1 hx))))).trans
          (Nat.mul_le_mul_right _ small)
    have inc : S.toFinset ⊆ P ∪ F.biUnion (fun a => (trace a).toFinset) := by
      intro x hx
      have mem := Set.mem_toFinset.mp hx
      by_cases h : x ∈ P
      · exact Finset.mem_union_left _ h
      obtain ⟨a,ha,hf⟩ := Finset.not_disjoint_iff.mp (hits x mem h)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a,hf,Set.mem_toFinset.mpr ⟨mem,ha⟩⟩)
    rw [Set.ncard_eq_toFinset_card'] at gt
    apply gt.not_ge
    refine (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add small ((Finset.card_biUnion_le_card_mul _ _ b ?_).trans
        (Nat.mul_le_mul_right _ card))))
    intro a _
    rw [← Set.ncard_eq_toFinset_card']
    exact tr a
  · intro x hx y hy
    by_cases e : x = y
    · subst y; exact safe _ (sub (hp.1 hx))
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have no := ok x (hp.1 hx) y (hp.1 hy) a ha hb
    exact Finset.disjoint_left.mp (hp.2 _ hx _ hy e)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha,no⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb,no⟩)
variable {g : Graph} {r h d D K a v : ℕ} {p : Blocks g r} {i : Fin r}
    {U Y : Set g.V} {C : Finset g.V} {W : Set p.B} {w : ℕ → ℕ}
    {F : Graph → Prop} {σ : ℕ}
structure Canopy (p : Blocks g r) (Y : Set g.V) (W : Set p.B)
    (i : Fin r) (J T : p.B → Finset A) (d h : ℕ) where
  tree : Full d h ↪g g.G
  top : Finset p.B
  sub : ↑top ⊆ W
  layout : ∀ u, tree u ∈ Y ∨ ∃ b ∈ top, tree u = p.pos (b,i)
  childAt : shoots d h → p.B
  mem : ∀ z, childAt z ∈ W
  outside : ∀ z, childAt z ∉ top
  inj : Function.Injective childAt
  edge : ∀ x z, g.G.Adj (tree x) (p.pos (childAt z,i)) ↔ x = z.1.val
  guard : ∀ z b, b ∈ top ∨ b ∈ Set.range childAt → Disjoint (J b) (T (childAt z))
theorem finishCanopy {R : Finset p.B} {J : p.B → Finset A}
    (sub : U ⊆ p.X) (adm : Admissible p (h+2) n K U C)
    (hn : places d (h+1) ≤ n) (large : Nat.card (shoots d (h+1))*n < D)
    (wit : Witnesses p C J i R D v) (sw : W ⊆ ↑R)
    (can : Canopy p (outsideRows g (h+2) U C) W i J wit.T d h) :
    p.Result d (h+2) K := by
  let := Fintype.ofFinite (Addr d (h+1))
  let := Fintype.ofFinite (shoots d (h+1))
  let b := can.childAt
  let s := fun z => p.pos (b z,i)
  have bs (z) : b z ∈ R := sw (can.mem z)
  have outside (x z) : can.tree x ≠ s z := by
    intro eq
    rcases can.layout x with hx|⟨v,hv,ev⟩
    · rw [eq] at hx
      exact p.outside _ (sub hx.1.1)
    have e : b z = v := congrArg Prod.fst (p.pos.injective (eq.symm.trans ev))
    apply can.outside z
    change b z ∈ can.top
    rwa [e]
  have inj : Function.Injective s := fun _ _ e =>
    can.inj (congrArg Prod.fst (p.pos.injective e))
  obtain ⟨f,old,new⟩ := graft can.tree s inj outside can.edge (fun _ _ => p.independent _ _ _)
  let j := fun z : shoots d (h+1) => (exact_depth z.1).choose
  have loc (z : shoots d (h+1)) : z.1.val = child (j z) := (exact_depth z.1).choose_spec
  let m := Fintype.card (shoots d (h+1))
  let e : shoots d (h+1) ≃ Fin m := Fintype.equivFin _
  let P := fun l => wit.pool (b (j (e.symm l)))
  let V := outsideRows g (h+2) U C
  let X := (Finset.univ.image f).filter (· ∈ V)
  have inside (l) : P l ⊆ C := wit.sub _ (bs _)
  have count : X.card + m ≤ n := by
    have card : X.card ≤ Nat.card (Addr d (h+1)) := by
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      simp [Nat.card_eq_fintype_card]
    unfold places at hn
    rw [Nat.card_eq_fintype_card (α := shoots d (h+1))] at hn
    exact (Nat.add_le_add_right card _).trans hn
  have big (l) : m*n < (P l).card := by
    rw [Nat.card_eq_fintype_card] at large
    unfold P
    rw [wit.size _ (bs _)]
    exact large
  obtain ⟨y,hy,distinct,avoid⟩ := adm.samplePrivate P inside X
    (fun _ hx => (Finset.mem_filter.mp hx).2.1.1) count big
  have inC (z) : y (e z) ∈ C := inside _ (hy _)
  have inP (z) : y (e z) ∈ wit.pool (b (j z)) := by
    have a := hy (e z)
    simpa only [P,e.symm_apply_apply] using a
  let := Fintype.ofFinite (shoots d h)
  have layout (x) : f x ∈ V ∨ ∃ u ∈ can.top ∪ Finset.univ.image b, f x = p.pos (u,i) := by
    let := Fintype.ofFinite (shoots d h)
    rcases split x with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [old]
      rcases can.layout w with h|⟨u,hu,rfl'⟩
      · exact Or.inl h
      exact Or.inr ⟨u,Finset.mem_union_left _ hu,rfl'⟩
    rw [new]
    exact Or.inr ⟨b w,Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩),rfl⟩
  have miss (z : shoots d (h+1)) (u) (hu : u ∈ can.top ∨ u ∈ Set.range b)
      (ne : b (j z) ≠ u) : ¬ g.G.Adj (p.pos (u,i)) (y (e z)) := by
    have mem : u ∈ R := by
      rcases hu with h|⟨v,rfl⟩
      · exact sw (can.sub h)
      exact bs _
    exact fun e' => wit.meet _ (bs _) u mem ne ⟨_,inP z,e'.symm⟩ (can.guard _ u hu)
  have diff (x z) : f x ≠ y (e z) := by
    intro eq
    rcases layout x with h|⟨u,_,hu⟩
    · exact h.2 (eq.symm ▸ inC z)
    exact p.outside _ ((eq.symm.trans hu) ▸ sub (adm.sub (inC z)))
  have attach (x z) : g.G.Adj (f x) (y (e z)) ↔ x = z.1.val := by
    constructor
    · intro edge
      rcases split x with ⟨v,rfl⟩|⟨v,rfl⟩
      · rw [old] at edge
        rcases can.layout v with hv|⟨u,hu,eq⟩
        · exact (hv.1.2 ⟨by omega,_,inC z,edge⟩).elim
        rw [eq] at edge
        exact (miss z u (Or.inl hu) (fun e => can.outside _ (e.symm ▸ hu)) edge).elim
      rw [new] at edge
      by_cases eq : b (j z) = b v
      · rw [loc,can.inj eq]
      exact (miss z _ (Or.inr ⟨v,rfl⟩) eq edge).elim
    · rintro rfl
      rw [loc,new]
      exact (show g.G.Adj (y (e z)) (s (j z)) from wit.contact _ (bs _) _ (inP z)).symm
  obtain ⟨f',old',new'⟩ := graft f (y ∘ e) (distinct.comp e.injective) diff attach
    (fun z w => adm.ind (by omega) _ (inC z) _ (inC w))
  refine ⟨i,f',?_,?_⟩
  · intro x
    rcases split x with ⟨v,rfl⟩|⟨z,rfl⟩
    · rw [old']
      exact (layout v).imp (fun h => sub h.1.1) (fun ⟨u,_,hu⟩ => ⟨u,hu⟩)
    rw [new']
    exact Or.inl (sub (adm.sub (inC z)))
  intro x hx
  obtain ⟨z,hz⟩ := exact_depth (d:=d) (h:=h+1) ⟨x,hx⟩
  change x = child z at hz
  rw [hz,new',Function.comp_apply]
  refine ⟨sub (adm.sub (inC z)),lt_of_lt_of_le (avoid (e z)) (p.mono ?_)⟩
  rintro u ⟨hu,miss⟩
  refine ⟨hu,?_⟩
  rintro _ ⟨⟨v,rfl⟩,hv⟩ ne mem'
  apply miss
  refine ⟨f' v,?_,mem'⟩
  rcases split v with ⟨v,rfl⟩|⟨t,rfl⟩
  · rw [old'] at hv ⊢
    rcases layout v with h|⟨u,_,eq⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,h⟩)
    exact (p.outside _ (eq ▸ hv)).elim
  rw [new',Function.comp_apply] at ne ⊢
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨e t,Finset.mem_erase.mpr ⟨fun h => ne (congrArg y h),Finset.mem_univ _⟩,rfl⟩)
def room (d h u v : ℕ) := Nat.card (Addr d h)*u + Nat.card (shoots d h)*v
theorem canopyLarge {J T : p.B → Finset A}
    (width : ∀ x, (J x ∪ T x).card ≤ u)
    (safe : ∀ x ∈ W, Disjoint (J x) (T x))
    (names : ∀ x ∈ W, (J x ∪ T x).Nonempty)
    (top : TopPools p Y W i (fun x => J x ∪ T x) d h (room d h u u)) :
    Nonempty (Canopy p Y W i J T d h) := by
  let L := fun x => J x ∪ T x
  let E := top.top.biUnion L
  have count : E.card ≤ Nat.card (Addr d h)*u :=
    (Finset.card_biUnion_le_card_mul _ _ u (fun x _ => width x)).trans
      (Nat.mul_le_mul_right _ top.small)
  choose P size sep ok using fun x : EndPt d h => top.choices x.val x.property
  obtain ⟨f,hf,dis⟩ := chooseAll (I:=shoots d h) L (fun z => P z.1) E u width
    (fun z => sep z.1) (fun z => (Nat.add_le_add_right count _).trans_lt (size z.1))
  have good (z) := ok z.1 (f z) (hf z).1
  have inj : Function.Injective f := by
    intro z w eq
    by_contra ne
    obtain ⟨a,ha⟩ := names _ (good z).1
    exact Finset.disjoint_left.mp (dis z w ne) ha (eq ▸ ha)
  refine ⟨⟨top.tree,top.top,top.inside,top.layout,f,fun z => (good z).1,
    fun z => (good z).2.1,inj,?_,?_⟩⟩
  · intro x z
    constructor
    · intro edge
      rcases top.layout x with h|⟨u,_,e⟩
      · exact top.tree.injective (((good z).2.2 _ ⟨⟨x,rfl⟩,h⟩).mp edge)
      rw [e] at edge
      exact (p.independent _ _ _ edge).elim
    · rintro rfl
      exact ((good z).2.2 _ ⟨⟨_,rfl⟩,top.leaves _ z.1.property⟩).mpr rfl
  · rintro z b (hb|⟨w,rfl⟩)
    · exact (hf z).2.symm.mono
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem L hb)) Finset.subset_union_right
    by_cases e : w = z
    · subst w; exact safe _ (good z).1
    exact (dis _ _ e).mono Finset.subset_union_left Finset.subset_union_right
structure Bouquet (J T : B → Finset A) (R : Set B) (u m : ℕ) where
  H : Finset A
  width : H.card ≤ u
  hit : ∀ x ∈ R, ¬ Disjoint (J x ∪ T x) H
  trace : ∀ a ∈ H, ∃ x ∈ R, a ∈ J x ∪ T x
  pool : Finset B
  sub : ↑pool ⊆ R
  big : m < pool.card
  core : Finset A
  part : core ⊆ H
  sep : Separated (fun x => (J x ∪ T x) \ core) pool
  ok : ∀ x ∈ pool, ∀ y ∈ pool, Disjoint (J x) (T y)
theorem bouquets (u m n : ℕ) :
    ∃ l, ∀ {A B : Type} [Finite B] (J T : B → Finset A) (R : Set B),
      (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
      (∀ x ∈ R, (J x ∪ T x).Nonempty) →
      mat (fun x => J x ∪ T x) R ≤ n → l < R.ncard →
      Nonempty (Bouquet J T R (n*u+u) m) := by
  obtain ⟨l,hl⟩ := sunflower u m
  refine ⟨l,?_⟩
  intro A B _ J T R width safe names low high
  obtain ⟨P,D,sub,big,common,ok,sep⟩ := hl J T R width safe high
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt big)
  let L := fun x => J x ∪ T x
  obtain ⟨E,he,eq,hit⟩ := coverMatching L R
  refine ⟨⟨E.biUnion L ∪ D,?_,?_,?_,P,sub,big,D,Finset.subset_union_right,sep,ok⟩⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_
      ((Finset.card_le_card (common _ hz)).trans (width _ (sub hz))))
    refine (Finset.card_biUnion_le_card_mul _ _ u (fun x hx => width _ (he.1 hx))).trans ?_
    exact Nat.mul_le_mul_right _ (eq.le.trans low)
  · intro x hx dis
    by_cases e : x ∈ E
    · obtain ⟨c,hc⟩ := names _ hx
      exact Finset.disjoint_left.mp dis hc (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨x,e,hc⟩))
    exact hit x hx e (dis.mono_right Finset.subset_union_left)
  · intro a ha
    rcases Finset.mem_union.mp ha with he'|hd
    · obtain ⟨x,hx,mem⟩ := Finset.mem_biUnion.mp he'
      exact ⟨x,he.1 hx,mem⟩
    exact ⟨z,sub hz,common z hz hd⟩
theorem canopySmall {J T : p.B → Finset A}
    (width : ∀ x, (J x ∪ T x).card ≤ u)
    (kits : ∀ y : Y, Bouquet J T (W ∩ p.slice i y.val) v (room d h v (u+1)))
    (tree : Full d h ↪g g.G) (mem : ∀ x, tree x ∈ Y)
    (avoid : ∀ z : EndPt d h, ∀ x, z.val ≠ x →
      Disjoint (kits ⟨tree z.val,mem _⟩).H (kits ⟨tree x,mem _⟩).H) :
    Nonempty (Canopy p Y W i J T d h) := by
  let := Fintype.ofFinite (Addr d h)
  let k := fun x => kits ⟨tree x,mem x⟩
  let H := fun x => (k x).H
  let D := Finset.univ.biUnion H
  have count : D.card ≤ Nat.card (Addr d h)*v :=
    (Finset.card_biUnion_le_card_mul _ _ v (fun x _ => (k x).width)).trans (by
      simp [Nat.card_eq_fintype_card])
  let L := fun b => J b ∪ T b
  let diff := fun x b => L b \ (k x).core
  let lab := fun z : Addr d h × p.B =>
    (insert (.inr z.2) ((diff z.1 z.2).map Function.Embedding.inl) : Finset (A ⊕ p.B))
  let pack (x : Addr d h) : p.B ↪ Addr d h × p.B :=
    ⟨fun b => (x,b),fun _ _ eq => congrArg Prod.snd eq⟩
  let pool := fun x => (k x).pool.map (pack x)
  have narrow (z) : (lab z).card ≤ u+1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    rw [Finset.card_map]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (width _)
  have sep (x) (b) (hb : b ∈ pool x) (c) (hc : c ∈ pool x) (ne : b ≠ c) :
      Disjoint (lab b) (lab c) := by
    obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c,mc,rfl⟩ := Finset.mem_map.mp hc
    have n : b ≠ c := fun e => ne (congrArg (pack x) e)
    apply Finset.disjoint_left.mpr
    rintro (a|a) ha ha' <;> simp [lab,pack] at ha ha'
    · exact Finset.disjoint_left.mp ((k x).sep b mb c mc n) ha ha'
    exact n (ha.symm.trans ha')
  obtain ⟨f,hf,pair⟩ := chooseAll (I:=shoots d h) lab (fun z => pool z.1.val)
    (D.map Function.Embedding.inl) (u+1) narrow (fun z => sep z.1.val)
    (fun z => by rw [Finset.card_map]; unfold pool; rw [Finset.card_map]
                 exact (Nat.add_le_add_right count _).trans_lt (k z.1.val).big)
  let b := fun z => (f z).2
  have pick (z : shoots d h) : b z ∈ (k z.1.val).pool ∧ f z = (z.1.val,b z) := by
    obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp (hf z).1
    unfold b
    rw [← eq]
    exact ⟨hv,rfl⟩
  have good (z : shoots d h) := (k z.1.val).sub (pick z).1
  have inj : Function.Injective b := by
    intro z w eq
    by_contra ne
    exact Finset.disjoint_left.mp (pair _ _ ne) (Finset.mem_insert_self _ _)
      (Finset.mem_insert.mpr (Or.inl (congrArg Sum.inr eq)))
  have clear (z : shoots d h) (a) (ha : a ∈ diff z.1.val (b z)) (x) : a ∉ H x := by
    intro hx
    have dis := (hf z).2
    rw [(pick z).2] at dis
    exact Finset.disjoint_left.mp dis (Finset.mem_insert_of_mem
      (Finset.mem_map_of_mem _ ha)) (Finset.mem_map_of_mem _
        (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩))
  have misses (z : shoots d h) (x) (ne : z.1.val ≠ x) : Disjoint (L (b z)) (H x) := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    by_cases h : a ∈ (k z.1.val).core
    · exact Finset.disjoint_left.mp (avoid _ _ ne) ((k z.1.val).part h) hx
    exact clear z a (Finset.mem_sdiff.mpr ⟨ha,h⟩) x hx
  refine ⟨⟨tree,∅,by simp,fun x => Or.inl (mem x),b,fun z => (good z).1,by simp,inj,?_,?_⟩⟩
  · intro x z
    constructor
    · intro e
      by_contra ne
      exact (k x).hit _ ⟨(good z).1,e⟩ (misses z x (Ne.symm ne))
    · rintro rfl; exact (good z).2
  · rintro z y (h|⟨w,rfl⟩)
    · exact (Finset.notMem_empty _ h).elim
    by_cases eq : w.1.val = z.1.val
    · have hw := (pick w).1
      rw [eq] at hw
      exact (k z.1.val).ok _ hw _ (pick z).1
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    have left := Finset.mem_union_left (T (b w)) ha
    have right := Finset.mem_union_right (J (b z)) ha'
    have dw : a ∈ diff w.1.val (b w) := Finset.mem_sdiff.mpr ⟨left,
      fun h => Finset.disjoint_left.mp (misses z _ (Ne.symm eq)) right ((k w.1.val).part h)⟩
    have dz : a ∈ diff z.1.val (b z) := Finset.mem_sdiff.mpr ⟨right,
      fun h => Finset.disjoint_left.mp (misses w _ eq) left ((k z.1.val).part h)⟩
    have dis := pair w z (fun e => eq (congrArg (fun u : shoots d h => u.1.val) e))
    rw [(pick w).2,(pick z).2] at dis
    exact Finset.disjoint_left.mp dis
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ dw))
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ dz))
def Canopy.enlarge {J T : p.B → Finset A} (can : Canopy p Y W i J T d h)
    (sub : Y ⊆ U) : Canopy p U W i J T d h :=
  {can with layout := fun x => (can.layout x).imp_left (fun h => sub h)}
variable {Z : Type} {G : SimpleGraph Z} {β : ℕ → ℕ} {k : ℕ}
theorem lowDegree (norm : Normal G k F β) (hg : F g) (sub : Y ⊆ p.X) (i : Fin r)
    (W : Set p.B) (M : ℕ) :
    χ g.G {y | y ∈ reached p i Y W ∧ (W ∩ p.slice i y).ncard ≤ M} ≤ β M := by
  let := p.fin
  let f := fun b => p.pos (b,i)
  let S := f '' W
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst (p.pos.injective e)
  refine le_trans (chi_mono _ ?_) (norm.sparse g hg S M)
  rintro x ⟨⟨hx,b,hb,e⟩,low⟩
  refine ⟨?_,(Set.ncard_pos (Set.toFinite _)).mpr ⟨f b,⟨b,hb,rfl⟩,e⟩,?_⟩
  · rintro ⟨b,_,rfl⟩
    exact p.outside _ (sub hx)
  have inc : S ∩ g.G.neighborSet x ⊆ f '' (W ∩ p.slice i x) := by
    rintro _ ⟨⟨b,hb,rfl⟩,e⟩
    exact ⟨b,⟨hb,e⟩,rfl⟩
  exact (Set.ncard_le_ncard inc).trans ((Set.ncard_image_of_injective _ inj).le.trans low)
theorem construct (norm : Normal G k F β) (hd : 2 ≤ d)
    (ver : Vertex F h) (cov : Cover F h) (σ u a : ℕ) :
    ∃ N, ∀ g, F g → ∀ r (p : Blocks g r) (w : ℕ → ℕ), p.Regular σ w →
      ∀ (i : Fin r) (Y : Set g.V), Y ⊆ p.X → ∀ W : Set p.B,
      ∀ {A : Type} (J T : p.B → Finset A),
        (∀ x, (J x ∪ T x).card ≤ u) → (∀ x ∈ W, Disjoint (J x) (T x)) →
        (∀ x ∈ W, (J x ∪ T x).Nonempty) →
        (∀ z, χ g.G (reached p i Y {x | x ∈ W ∧ z ∈ J x ∪ T x}) ≤ a) →
        N < χ g.G (reached p i Y W) → Nonempty (Canopy p Y W i J T d h) := by
  obtain ⟨n,top⟩ := topThreshold hd cov σ (room d h u u)
  let v := n*u+u
  let m := room d h v (u+1)
  obtain ⟨M,bouquet⟩ := bouquets u m n
  obtain ⟨l,tree⟩ := ver d hd v a
  refine ⟨n + β M + l,?_⟩
  intro g hg r p w reg i Y sub W A J T width safe names trace big
  let := p.fin
  let L := fun b => J b ∪ T b
  let Q := reached p i Y W
  let rich := {x | x ∈ Q ∧ n < mat L (W ∩ p.slice i x)}
  have sr : rich ⊆ Y := fun _ h => h.1.1
  by_cases high : n < χ g.G rich
  · obtain ⟨pools⟩ := top g hg r p w reg rich (sr.trans sub) i W L high (fun _ h => h.2)
    obtain ⟨can⟩ := canopyLarge width safe names pools
    exact ⟨can.enlarge sr⟩
  let poor := {x | x ∈ Q ∧ mat L (W ∩ p.slice i x) ≤ n ∧ M < (W ∩ p.slice i x).ncard}
  have sp : poor ⊆ Y := fun _ h => h.1.1
  have high' : l < χ g.G poor := by
    by_contra! low
    apply big.not_ge
    refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add
      ((chi_union _ _ _).trans (Nat.add_le_add (not_lt.mp high)
        (lowDegree norm hg sub i W M))) low))
    intro x hx
    rcases lt_or_ge n (mat L (W ∩ p.slice i x)) with lt|le
    · exact Or.inl (Or.inl ⟨hx,lt⟩)
    rcases lt_or_ge M (W ∩ p.slice i x).ncard with gt|lo
    · exact Or.inr ⟨hx,le,gt⟩
    exact Or.inl (Or.inr ⟨hx,lo⟩)
  let kits := fun x : poor =>
    Classical.choice (bouquet J T (W ∩ p.slice i x.val) (fun b _ => width b)
      (fun b h => safe b h.1) (fun b h => names b h.1) x.property.2.1 x.property.2.2)
  have tr (z) : χ (g.sub poor).G {x : poor | z ∈ (kits x).H} ≤ a := by
    obtain ⟨f,hf,pf⟩ := (chi_le _ _ _).mp (trace z)
    have inc (x : poor) (hx : z ∈ (kits x).H) :
        x.val ∈ reached p i Y {b | b ∈ W ∧ z ∈ J b ∪ T b} := by
      obtain ⟨b,hb,mem⟩ := (kits x).trace z hx
      exact ⟨sp x.property,b,⟨hb.1,mem⟩,hb.2⟩
    exact (chi_le _ _ _).mpr ⟨fun x : poor => f x.val,fun x hx => hf _ (inc x hx),
      fun x hx y hy => pf _ (inc x hx) _ (inc y hy)⟩
  obtain ⟨f,hf⟩ := tree (g.sub poor) (norm.hereditary _ hg poor) (by rw [chi_sub]; exact high')
    (fun x : poor => (kits x).H) (fun x => (kits x).width) tr
  let t : Full d h ↪g g.G :=
    ⟨⟨fun x => (show poor from f x).val,fun _ _ e => f.injective (Subtype.ext e)⟩,f.map_rel_iff⟩
  obtain ⟨can⟩ := canopySmall (Y:=poor) width kits t (fun x => (show poor from f x).property)
    (fun z x ne => hf z.val z.property x ne)
  exact ⟨can.enlarge sp⟩
theorem erasure (norm : Normal G k F β) (hd : 2 ≤ d)
    (ver : Vertex F h) (cov : Cover F h) (σ u : ℕ) :
    ∃ N, ∀ g, F g → ∀ r (p : Blocks g r) (w : ℕ → ℕ), p.Regular σ w →
      ∀ (i : Fin r) (Y : Set g.V), Y ⊆ p.X → ∀ R : Set p.B,
      ∀ {A : Type} (J T : p.B → Finset A),
        (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
        N < χ g.G (reached p i Y R) → Nonempty (Canopy p Y R i J T d h) := by
  choose q run using fun a => construct norm hd ver cov σ (u+1) (a + β 1)
  obtain ⟨N,applyPeel⟩ := peel u q
  refine ⟨N,?_⟩
  intro g hg r p w reg i Y sub R A J T width safe big
  let μ := fun S => χ g.G (reached p i Y S)
  have zero : μ ∅ = 0 := by simp [μ,reached,chi_zero]
  have mono : Monotone μ := by
    intro S S' inc
    apply chi_mono
    rintro y ⟨hy,b,hb,he⟩
    exact ⟨hy,b,inc hb,he⟩
  have add (S V) : μ (S ∪ V) ≤ μ S + μ V := by
    refine le_trans (chi_mono _ ?_) (chi_union _ _ _)
    rintro y ⟨hy,b,hb,he⟩
    exact hb.imp (fun h => ⟨hy,b,h,he⟩) (fun h => ⟨hy,b,h,he⟩)
  obtain ⟨W,sw,D,a,gt,_,ok,cost⟩ := applyPeel J T R μ zero mono add width safe big
  let : DecidableEq (A ⊕ p.B) := Classical.typeDecidableEq _
  let left := fun x => (if x ∈ W then
    insert (.inr x) (((J x) \ D).map Function.Embedding.inl) else ∅ : Finset (A ⊕ p.B))
  let right := fun x => (if x ∈ W then
    ((T x \ D).map Function.Embedding.inl) else ∅ : Finset (A ⊕ p.B))
  have memL (x) (hx : x ∈ W) (a) : Sum.inl a ∈ left x ↔ a ∈ J x ∧ a ∉ D := by
    simp [left,hx]
  have memR (x) (hx : x ∈ W) (a) : Sum.inl a ∈ right x ↔ a ∈ T x ∧ a ∉ D := by
    simp [right,hx]
  have names (x) (hx : x ∈ W) (b) : Sum.inr b ∈ left x ∪ right x ↔ b = x := by
    simp [left,right,hx]
  have narrow (x) : (left x ∪ right x).card ≤ u+1 := by
    by_cases hx : x ∈ W
    · have inc : left x ∪ right x ⊆ insert (Sum.inr x) ((J x ∪ T x).map Function.Embedding.inl) := by
        rintro (a|b) ha
        · rw [Finset.mem_union,memL _ hx,memR _ hx] at ha
          exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _
            (Finset.mem_union.mpr (ha.imp And.left And.left)))
        exact Finset.mem_insert.mpr (Or.inl (congrArg Sum.inr ((names _ hx b).mp ha)))
      refine (Finset.card_le_card inc).trans ((Finset.card_insert_le _ _).trans ?_)
      rw [Finset.card_map]; exact Nat.succ_le_succ (width x (sw hx))
    simp [left,right,hx]
  have sep (x) (hx : x ∈ W) : Disjoint (left x) (right x) := by
    apply Finset.disjoint_left.mpr
    rintro (a|b) hl hr
    · exact Finset.disjoint_left.mp (safe x (sw hx))
        ((memL _ hx _).mp hl).1 ((memR _ hx _).mp hr).1
    simp [right,hx] at hr
  have tr (z : A ⊕ p.B) : μ {b | b ∈ W ∧ z ∈ left b ∪ right b} ≤ a + β 1 := by
    cases z with
    | inl z =>
      refine le_trans (mono ?_) ((cost z).trans (Nat.le_add_right _ _))
      rintro x ⟨hx,mem⟩
      rw [Finset.mem_union,memL _ hx,memR _ hx] at mem
      exact ⟨hx,Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (mem.imp And.left And.left),
        mem.elim And.right And.right⟩⟩
    | inr b =>
      refine le_trans (chi_mono _ ?_) (((chi_le _ _ _).mpr
        (localFromM norm _ hg (p.pos (b,i)))).trans (Nat.le_add_left _ _))
      rintro y ⟨_,x,⟨hx,mem⟩,e⟩
      rw [(names _ hx _).mp mem]
      exact (show g.G.Adj y (p.pos (x,i)) from e).symm
  obtain ⟨can⟩ := run a g hg r p w reg i Y sub W left right narrow sep
    (fun x hx => ⟨_,(names x hx _).mpr rfl⟩) tr gt
  refine ⟨⟨can.tree,can.top,can.sub.trans sw,can.layout,can.childAt,fun z => sw (can.mem z),
    can.outside,can.inj,can.edge,?_⟩⟩
  intro z x hx
  have h : x ∈ W := by
    rcases hx with ht|⟨v,rfl⟩
    · exact can.sub ht
    exact can.mem _
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have no := ok _ h _ (can.mem z) a ha hb
  exact Finset.disjoint_left.mp (can.guard z x hx) ((memL _ h _).mpr ⟨ha,no⟩)
    ((memR _ (can.mem z) _).mpr ⟨hb,no⟩)
end Serving
theorem claim14 {Z : Type} {G : SimpleGraph Z} {β : ℕ → ℕ} {k : ℕ} {F : Graph → Prop}
    (norm : Normal G k F β) : PoolsBound F := by
  intro h d hd r _ σ K w s ver cov n hn a H
  let D := Nat.card (shoots d (h+1))*n+1
  obtain ⟨c,make⟩ := Serving.erasure norm hd ver cov σ (a + D*(H*a))
  refine ⟨D,c,?_⟩
  rintro j U sub C adm A J width i R ⟨wit⟩
  by_contra! big
  obtain ⟨can⟩ := make _ (s.member j) r _ w (s.reg j) i (outsideRows _ (h+2) U C)
    (fun _ h => sub h.1.1) ↑R J wit.T
    (fun x hx => (Finset.card_union_le _ _).trans (Nat.add_le_add (width x) (wit.width x hx)))
    wit.safe big
  exact s.fails j (Serving.finishCanopy sub adm hn (Nat.lt_succ_self _) wit
    (Set.Subset.refl _) can)
end
end Records
end GS
end
section
namespace GS.Overlap
open SimpleGraph Records Layer
open scoped Classical
noncomputable section
variable {g : Graph} {r h d n K σ B Q : ℕ} {p : Blocks g r} {w : ℕ → ℕ}
   {X : Set g.V} {W : Set p.B} {F : Graph → Prop} {q : Proxy p} {i : Fin r}
def zoom (p : Blocks g r) (q : Proxy p) (X : Set g.V) (sub : X ⊆ p.X)
    (W : Set p.B) (i : Fin r) : Blocks g 1 := by
  letI := p.fin
  exact { p.atPosition X sub i W (fun _ => (∅ : Finset Unit)) with
    ρ := fun S : Set W => q.ν (Subtype.val '' S)
    mono := fun _ _ h => q.mono (Set.image_mono h)
    subadd := fun S T => by
      refine le_trans (q.mono ?_) (q.add _ _)
      rintro _ ⟨x,hx,rfl⟩
      exact hx.imp (fun h => ⟨x,h,rfl⟩) (fun h => ⟨x,h,rfl⟩)
    card := fun S => (q.dom _).trans ((p.card _).trans (Set.ncard_image_le)) }
theorem zoom_reg (reg : p.Regular σ w) (sub : X ⊆ p.X) {v : ℕ → ℕ} (wit : Witness q v)
    (W : Set p.B) (i : Fin r) : (zoom p q X sub W i).Regular σ v := by
  let := p.fin
  have orig := p.posRegular reg X sub i W (fun _ => (∅ : Finset Unit))
  refine ⟨orig.1,orig.2.1,?_⟩
  intro t U gt
  obtain ⟨Z,sz,small,big⟩ := wit t (Subtype.val '' U) gt
  let A : Set W := Subtype.val ⁻¹' Z
  have incl : A ⊆ U := by
    intro x hx
    obtain ⟨z,hz,eq⟩ := sz hx
    exact Subtype.val_injective eq ▸ hz
  have eq : Subtype.val '' A = Z := Set.image_preimage_eq_of_subset
    (sz.trans (Set.image_subset_range _ _))
  refine ⟨A,incl,?_,?_⟩
  · have nc := Set.ncard_image_of_injective A (f := Subtype.val) Subtype.val_injective
    rw [eq] at nc
    exact nc.ge.trans small
  · change t < q.ν (Subtype.val '' A)
    rwa [eq]
theorem zoom_mass (sub : X ⊆ p.X) (y : g.V) :
    q.ν (W ∩ p.slice i y) ≤
      (zoom p q X sub W i).ρ ((zoom p q X sub W i).support y) := by
  apply q.mono
  exact fun b hb => ⟨⟨b,hb.1⟩,⟨0,hb.2⟩,rfl⟩
structure Canopy (p : Blocks g r) (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r)
    (d h Q : ℕ) where
  f : Full d h ↪g g.G
  T : Finset g.V
  Z : Finset p.B
  sites : EndPt d h → Set p.B
  rows : ↑T ⊆ X
  used : ↑Z ⊆ W
  numT : T.card ≤ Nat.card (Addr d h)
  numZ : Z.card ≤ Nat.card (Addr d h)
  shape : ∀ x, f x ∈ T ∨ ∃ b ∈ Z, f x = p.pos (b,i)
  ins : ∀ u, sites u ⊆ W
  mass : ∀ u, Q < q.ν (sites u)
  fresh : ∀ u, ∀ b ∈ sites u, b ∉ Z
  adj : ∀ u, ∀ b ∈ sites u, ∀ x, g.G.Adj (f x) (p.pos (b,i)) ↔ x = u.val
theorem canopy (sub : X ⊆ p.X)
    (res : (zoom p q X sub W i).Result d h (Q + Nat.card (Addr d h))) :
    Nonempty (Canopy p q X W i d h Q) := by
  let := p.fin
  let := Fintype.ofFinite p.B
  let := Fintype.ofFinite (Addr d h)
  obtain ⟨_,f,shape,leaf⟩ := res
  let T := (Finset.univ.image f).filter (· ∈ X)
  let Z := Finset.univ.filter (fun b : p.B => b ∈ W ∧ p.pos (b,i) ∈ Set.range f)
  have sz : Z.card ≤ Nat.card (Addr d h) := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    refine le_trans ?_ (Finset.card_image_le (f := f))
    apply Finset.card_le_card_of_injOn (fun b => p.pos (b,i))
    · intro b hb
      obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hb).2.2
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩
    · exact fun _ _ _ _ eq => congrArg Prod.fst (p.pos.injective eq)
  let D := fun u : EndPt d h => (zoom p q X sub W i).kept (Set.range f ∩ X) (f u.val)
  let S := fun u => Subtype.val '' D u
  refine ⟨⟨f,T,Z,fun u => S u \ ↑Z,fun _ hx => (Finset.mem_filter.mp hx).2,
    fun _ hz => (Finset.mem_filter.mp hz).2.1,?_,sz,?_,?_,?_,fun _ _ h => h.2,?_⟩⟩
  · rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  · intro x
    rcases shape x with h|⟨b,hb⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),h⟩)
    · exact Or.inr ⟨b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property,x,hb⟩,hb⟩
  · rintro u _ ⟨⟨b,hb,rfl⟩,_⟩
    exact b.property
  · intro u
    have big : Q + Nat.card (Addr d h) < q.ν (S u) := (leaf u.val u.property).2
    have cov : S u ⊆ (S u \ ↑Z) ∪ ↑Z := fun _ hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩
    have cost := (q.dom ↑Z).trans ((p.card _).trans (Set.ncard_coe_finset _).le)
    have add := (q.mono cov).trans (q.add _ _)
    exact lt_of_not_ge fun le => big.not_ge (add.trans (Nat.add_le_add le (cost.trans sz)))
  · rintro u _ ⟨⟨b,hb,rfl⟩,_⟩ x
    constructor
    · intro adj
      rcases shape x with hx|⟨z,hz⟩
      · exact f.injective (by_contra fun ne => hb.2 (f x) ⟨⟨x,rfl⟩,hx⟩ ne ⟨0,adj⟩)
      · rw [hz] at adj
        exact (p.independent i z.val b.val adj).elim
    · rintro rfl
      obtain ⟨_,he⟩ := hb.1
      exact he
abbrev Site (d h : ℕ) := EndPt d h × Fin d
def tip (z : Site d h) : EndPt d (h+1) := ⟨child z,child_depth z⟩
def back (v : EndPt d (h+1)) := (exact_depth v).choose
theorem right (v : EndPt d (h+1)) : child (back v) = v.val := (exact_depth v).choose_spec.symm
theorem back_inj : Function.Injective (@back d h) := by
  intro x y he
  apply Subtype.ext
  rw [← right x,← right y,he]
theorem back_tip (z : Site d h) : back (tip z) = z := child_inj (right _)
theorem finishHigh (hd : 2 ≤ d) (hn : Nat.card (Addr d (h+2)) ≤ n)
    (sub : X ⊆ p.X) (t : Canopy p q X W i d h Q)
    [Fintype (Site d h)] {m : ℕ}
    (a : Selected p (h+2) n K B d i t.T t.Z
      (fun x : Site d h × Fin m => t.sites x.1.1))
    (u : Site d h → Fin m)
    (avoid : ∀ j k, j ≠ k → ∀ x, a.block (j,u j) ∉ p.support (a.row x (k,u k))) :
    p.Result d (h+2) K := by
  let := Fintype.ofFinite (Addr d (h+2))
  let b := fun z : Site d h => a.block (z,u z)
  let y := fun z => p.pos (b z,i)
  let R := fun (z : Site d (h+1)) => a.row z.2 (back z.1,u (back z.1))
  have bi : Function.Injective b := by
    intro j k he
    by_contra ne
    let x : Fin d := ⟨0,by omega⟩
    apply avoid j k ne x
    change b j ∈ _
    rw [he]
    exact ⟨i,a.adj _ _⟩
  have yi : Function.Injective y := fun _ _ he => bi (congrArg Prod.fst (p.pos.injective he))
  have yout (z) : y z ∉ p.X := p.outside _
  have ri : Function.Injective R := by
    intro j k he
    obtain ⟨eq1,eq2⟩ := a.inj j.2 (back j.1,u (back j.1)) k.2 (back k.1,u (back k.1)) he
    exact Prod.ext (back_inj (congrArg Prod.fst eq2)) eq1
  have ry (z v) : g.G.Adj (y z) (R v) ↔ z = back v.1 := by
    constructor
    · intro h
      exact by_contra fun ne => avoid z _ ne v.2 ⟨i,h.symm⟩
    · rintro rfl
      exact (a.adj _ _).symm
  have xy (x z) : t.f x ≠ y z := by
    intro he
    rcases t.shape x with hx|⟨v,hv,hx⟩
    · exact yout z (he ▸ sub (t.rows hx))
    · have eq : v = b z := congrArg Prod.fst (p.pos.injective (hx.symm.trans he))
      exact t.fresh z.1 _ (a.blocks (z,u z)) (show b z ∈ t.Z from eq ▸ hv)
  obtain ⟨f,fo,fn'⟩ := graft t.f y yi xy (fun x z => t.adj _ _ (a.blocks (z,u z)) x)
    (fun _ _ => p.independent _ _ _)
  have old (x) (v) : ¬ g.G.Adj (t.f x) (R v) := by
    intro edge
    rcases t.shape x with hx|⟨l,hl,hx⟩
    · exact a.antitop (by omega) _ _ _ hx edge.symm
    · rw [hx] at edge
      exact a.miss _ _ _ hl ⟨i,edge.symm⟩
  have diff (x) (v) : f x ≠ R v := by
    rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [fo]
      intro e
      rcases t.shape x with hx|⟨l,_,hx⟩
      · exact a.avoid _ _ (e ▸ hx)
      · exact p.outside (l,i) ((e.symm.trans hx) ▸ a.inside v.2 (back v.1,u (back v.1)))
    · rw [fn']
      exact fun eq => yout z (eq.symm ▸ a.inside v.2 (back v.1,u (back v.1)))
  have attach (x) (v : Site d (h+1)) : g.G.Adj (f x) (R v) ↔ x = v.1.val := by
    rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [fo]
      refine iff_of_false (old _ _) ?_
      intro eq
      have depth := v.1.property
      rw [← eq] at depth
      change x.val.length = h+1 at depth
      have := x.property
      omega
    · rw [fn',ry,← right v.1]
      exact child_inj.eq_iff.symm
  obtain ⟨f',fo',fn''⟩ := graft f R ri diff attach (fun _ _ => a.anti (by omega) _ _ _ _)
  have shape (x) : f' x ∈ t.T ∨ f' x ∈ Set.range (Function.uncurry a.row) ∨
      ∃ b, f' x = p.pos (b,i) := by
    rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [fo']
      rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
      · rw [fo]
        exact (t.shape x).imp_right fun ⟨v,_,eq⟩ => Or.inr ⟨v,eq⟩
      · exact Or.inr (Or.inr ⟨b z,fn' z⟩)
    · exact Or.inr (Or.inl ⟨(z.2,(back z.1,u (back z.1))),(fn'' _).symm⟩)
  refine ⟨i,f',?_,?_⟩
  · intro x
    rcases shape x with hx|⟨⟨z,j⟩,e⟩|ht
    · exact Or.inl (sub (t.rows hx))
    · exact Or.inl (e ▸ a.inside z j)
    · exact Or.inr ht
  · intro x hx
    obtain ⟨z,rfl⟩ := exact_depth (⟨x,hx⟩ : EndPt d (h+2))
    rw [fn'']
    let U := Set.range f' ∩ p.X
    let A := (Set.toFinite U).toFinset
    have subA : ↑A ⊆ (↑t.T : Set g.V) ∪ Set.range (Function.uncurry a.row) := by
      rw [show (↑A : Set g.V) = U by simp [A]]
      rintro v ⟨⟨x,rfl⟩,hv⟩
      rcases shape x with h|h|⟨u,e⟩
      · exact .inl h
      · exact .inr h
      · exact (p.outside _ (e ▸ hv)).elim
    have size : A.card ≤ n := by
      rw [← Set.ncard_eq_toFinset_card]
      exact (Set.ncard_le_ncard (Set.inter_subset_left (s := Set.range f') (t := p.X))).trans
        ((Set.ncard_range_of_injective f'.injective).le.trans hn)
    refine ⟨a.inside _ _,?_⟩
    have ok := a.priv z.2 (back z.1,u (back z.1)) A subA size
    simpa only [A,Set.Finite.coe_toFinset] using ok
theorem highTerm {s : FailedC F d (h+2) r σ K w} (hd : 2 ≤ d) (cover : Cover F h)
    (n B : ℕ) (enough : Nat.card (Addr d (h+2)) ≤ n) : Termination s n B d := by
  let := Fintype.ofFinite (Site d h)
  let L := Fintype.card (Site d h)
  let m := L * (L * (d*B)) + 1
  let I := Site d h × Fin m
  let N := Nat.card (Addr d h)
  let Q := budget (Fintype.card I) B n (w K) d N N
  obtain ⟨t,step⟩ := cover d hd 1 Nat.zero_lt_one σ (Q+N) (fun u => (u+1)^(r*d)*w u)
  refine ⟨t,?_⟩
  intro j q X W i sub wit supply big high
  obtain ⟨z⟩ := canopy (Q := Q) sub (step _ (s.member j) (zoom (s.p j) q X sub W i)
    (zoom_reg (s.reg j) sub wit W i) big
    (fun y hy => (high y hy).trans_le (zoom_mass sub y)))
  let S := fun x : I => z.sites x.1.1
  obtain ⟨sel⟩ := supply (Fintype.card I) N N Q le_rfl le_rfl z.T z.Z
    z.numT z.numZ z.rows z.used S (fun x => z.ins _) (fun x => z.mass _)
  obtain ⟨u,avoid⟩ := prune sel (Nat.lt_succ_self _)
  exact s.fails j (finishHigh hd enough sub z sel u avoid)
end
end GS.Overlap
end

namespace GS
open SimpleGraph Records Positions Overlap Designation

private theorem afterInitial_proof {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β) :
    AfterInitial F k := by
  constructor
  · intro d _ r _ σ K w s _ _ _ rich esc prod
    let m := (k+d).choose k
    let B := 1+σ+r*(m*m)
    have term := lowTerm (s := s) (fun i => a.clique _ (s.member i)) m B le_rfl
    have endChain := stops term (0+B*B)
    have large : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
        TwoLists (s.p i) W U (lost (s.p i) Finset.univ) 0 ∧
        j < (s.p i).κ W U ∧ ∀ Z : Set (s.g i).V, Z ⊆ U → True := by
      intro j
      obtain ⟨i,W,U,sub,ls,big⟩ := rich j
      exact ⟨i,W,U,sub,ls,big,fun _ _ => trivial⟩
    obtain ⟨c,ready⟩ := claim16 (H := fun _ _ => True) large endChain
    exact Designation.star (designate esc (prod m le_rfl _ (Nat.le_add_right _ _)) ready _)
  · intro h d hd r _ σ K w s _ _ _ _ cov L t good initial
    let a0 := d^(h+2)+Nat.card (Addr d h)
    let n := max a0 (max (places d (h+1)) (Nat.card (Addr d (h+2))))
    obtain ⟨e,B,E,large,prod⟩ := initial n (le_max_of_le_right (le_max_left _ _))
    let H := fun i U => Clean (s.p i) (h+2) n K U e
    have rich : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
        TwoLists (s.p i) W U (lost (s.p i) L) t ∧
        j < (s.p i).κ W U ∧ ∀ Z ⊆ U, H i Z := by
      intro j
      obtain ⟨i,W,U,sub,ls,big,clean⟩ := large j
      exact ⟨i,W,U,sub,ls,big,fun Z sz Y sy => clean Y (sy.trans sz)⟩
    have term := highTerm (s := s) hd cov n B (le_max_of_le_right (le_max_right _ _))
    obtain ⟨c,ready⟩ := claim16 (H := H) rich (stops term (E+B*B))
    have book := designate good.escape (prod _ (Nat.le_add_right _ _)) ready (r*2*d^(h+2))
    exact Designation.high hd (book.reduce (le_max_left _ _))

end GS

theorem OMA.solution : OMA.R_erdos_738_R2.H2 :=
  ⟨fun a => GS.Records.claim14 a,
   fun a => GS.afterInitial_proof a⟩
